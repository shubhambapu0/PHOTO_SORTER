#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Smart file organizer.

Pick drives / folders / files -> it scans them (with live progress), detects the
folders that already exist (Images, Pictures, Duplicates, Archives ...), spots
duplicates against files that are already sorted, opens archives, and puts
everything into the matching folders.

Install:  pip install pillow watchdog
Optional: pip install pillow-heif   (read HEIC/HEIF photo dates)
          pip install py7zr         (extract .7z archives)
"""

import csv
import hashlib
import json
import os
import queue
import re
import shutil
import sqlite3
import tarfile
import tempfile
import threading
import time
import zipfile
from collections import Counter, defaultdict
from dataclasses import dataclass, fields
from datetime import datetime
from pathlib import Path

from PIL import Image
from watchdog.events import FileSystemEventHandler
from watchdog.observers import Observer

try:
    from pillow_heif import register_heif_opener
    register_heif_opener()
except ImportError:
    pass

try:
    import py7zr
except ImportError:
    py7zr = None

RESAMPLE = getattr(Image, "Resampling", Image).LANCZOS

IMAGE_EXT = {".jpg", ".jpeg", ".png", ".bmp", ".gif", ".webp", ".heic", ".heif",
             ".tif", ".tiff", ".dng", ".cr2", ".nef", ".arw"}
VIDEO_EXT = {".mp4", ".avi", ".mov", ".mkv", ".3gp", ".m4v", ".wmv", ".webm", ".mpg", ".mpeg", ".flv"}
DOCUMENT_TYPES = {
    ".pdf": "PDF", ".doc": "Word", ".docx": "Word", ".xls": "Excel", ".xlsx": "Excel",
    ".csv": "Excel", ".ppt": "PowerPoint", ".pptx": "PowerPoint", ".txt": "Text", ".rtf": "Text",
}
MUSIC_EXT = {".mp3", ".wav", ".flac", ".aac", ".m4a", ".ogg", ".wma"}
ARCHIVE_EXT = {".zip", ".rar", ".7z", ".tar", ".gz", ".bz2", ".xz", ".tgz"}
TEMP_EXT = {".crdownload", ".part", ".partial", ".tmp", ".download", ".temp"}

# Programs / system files are never moved when scanning folders or drives (moving them breaks things).
PROTECTED_EXT = {".exe", ".dll", ".sys", ".msi", ".lnk", ".bat", ".cmd", ".com", ".drv", ".ini",
                 ".inf", ".cat", ".reg", ".scr", ".so", ".dylib", ".jar"}
# Folders that are never entered when scanning (lower-case names).
SKIP_DIRS = {"windows", "program files", "program files (x86)", "programdata", "$recycle.bin",
             "system volume information", "appdata", "recovery", "msocache", "perflogs",
             "node_modules", "__pycache__", "site-packages", "venv", ".venv", "__macosx",
             "proc", "sys", "dev", "usr", "bin", "sbin", "etc", "var", "lib", "boot",
             "system", "library", "applications"}

# Library folder names this tool uses, and other names it will recognise and reuse if they exist.
FOLDER_ALIASES = {
    "Images": ("image", "pictures", "picture", "photos", "photo", "pics"),
    "Videos": ("video", "movies", "movie", "clips"),
    "Documents": ("document", "docs", "doc"),
    "Music": ("audio", "songs", "song"),
    "Archives": ("archive", "zips", "zip", "compressed"),
    "Duplicates": ("duplicate", "dupes", "dups", "dupe"),
    "Others": ("other", "misc", "miscellaneous"),
}

DB_NAME = "file_sorter_library.sqlite3"
LOG_NAME = "sorter_log.txt"
TMP_DIR_NAME = ".sorter_tmp"
SETTINGS_PATH = Path.home() / ".auto_file_sorter.json"

MAX_ARCHIVE_DEPTH = 3                    # zip inside zip inside zip ...
MAX_UNPACKED_BYTES = 20 * 1024 ** 3      # refuse "zip bombs" larger than 20 GB
MAX_MEMBERS = 100000
SIMILAR_DISTANCE = 4                     # max differing bits (out of 64) to call photos "similar"

SCREENSHOT_RE = re.compile(r"screen[ _-]?shot", re.I)
SCREENREC_RE = re.compile(r"screen[ _-]?record", re.I)
WHATSAPP_RE = re.compile(r"whatsapp|(?:^|[-_ ])wa\d{3,}", re.I)
DATE_IN_NAME_RE = re.compile(r"(?<!\d)((?:19|20)\d{2})[-_.]?(0[1-9]|1[0-2])[-_.]?(0[1-9]|[12]\d|3[01])(?!\d)")
JUNK_NAMES = {".ds_store", "thumbs.db", "desktop.ini"}


@dataclass(frozen=True)
class Options:
    extract_archives: bool = True    # unpack zip/tar/7z and sort what is inside
    delete_archives: bool = False    # remove the archive once unpacked
    smart_albums: bool = False       # Screenshots / WhatsApp / Screen Recordings folders
    month_folders: bool = False      # Images/2024/03-March instead of Images/2024
    similar: bool = False            # flag look-alike photos for review
    delete_duplicates: bool = False  # delete exact duplicates instead of Duplicates folder
    copy_mode: bool = False          # copy files, leave the originals in place
    rename_by_date: bool = False     # 2024-03-15_10-20-30.jpg
    cleanup_empty: bool = True       # remove emptied folders after a batch sort
    dry_run: bool = False            # preview only - change nothing


class ArchiveError(Exception):
    pass


# --------------------------------------------------------------------------- helpers

def content_hash(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def human_size(number):
    size = float(number)
    for unit in ("B", "KB", "MB", "GB"):
        if size < 1024 or unit == "GB":
            return f"{size:.0f} {unit}" if unit == "B" else f"{size:.1f} {unit}"
        size /= 1024


def human_time(seconds):
    seconds = int(seconds)
    if seconds < 60:
        return f"{seconds}s"
    if seconds < 3600:
        return f"{seconds // 60}m {seconds % 60:02d}s"
    return f"{seconds // 3600}h {(seconds % 3600) // 60:02d}m"


def unique_destination(path):
    if not path.exists():
        return path
    number = 1
    while True:
        candidate = path.with_name(f"{path.stem} ({number}){path.suffix}")
        if not candidate.exists():
            return candidate
        number += 1


def filename_date(name):
    """IMG_20240315_101500.jpg, IMG-20240315-WA0001.jpg, 2024-03-15 10.15.00.png ..."""
    match = DATE_IN_NAME_RE.search(name)
    if not match:
        return None
    try:
        value = datetime(int(match.group(1)), int(match.group(2)), int(match.group(3)))
    except ValueError:
        return None
    if 1990 <= value.year <= datetime.now().year + 1:
        return value
    return None


def _text(value):
    if isinstance(value, bytes):
        value = value.decode("utf-8", "ignore")
    return str(value).replace("\x00", "").strip()


def exif_date(exif):
    sources = []
    try:
        sources.append(exif.get_ifd(0x8769))  # Exif sub-IFD holds DateTimeOriginal
    except Exception:
        pass
    sources.append(exif)
    for source in sources:
        for tag in (36867, 36868, 306):  # DateTimeOriginal, DateTimeDigitized, DateTime
            value = source.get(tag)
            if not value:
                continue
            try:
                parsed = datetime.strptime(_text(value)[:19], "%Y:%m:%d %H:%M:%S")
            except ValueError:
                continue
            if parsed.year >= 1990:
                return parsed
    return None


def _to_degrees(values):
    d, m, s = (float(v) for v in values)
    return d + m / 60.0 + s / 3600.0


def exif_gps(exif):
    try:
        gps = exif.get_ifd(0x8825)
        if not gps or 2 not in gps or 4 not in gps:
            return None, None
        lat = _to_degrees(gps[2])
        lon = _to_degrees(gps[4])
        if _text(gps.get(1, "N")).upper().startswith("S"):
            lat = -lat
        if _text(gps.get(3, "E")).upper().startswith("W"):
            lon = -lon
        return round(lat, 6), round(lon, 6)
    except Exception:
        return None, None


def dhash(image):
    """64-bit perceptual hash: similar-looking photos get similar hashes."""
    pixels = image.convert("L").resize((9, 8), RESAMPLE).tobytes()
    bits = 0
    for row in range(8):
        for col in range(8):
            left = pixels[row * 9 + col]
            right = pixels[row * 9 + col + 1]
            bits = (bits << 1) | (1 if left > right else 0)
    return bits


def image_info(path):
    """Date taken, camera, GPS, size and perceptual hash for a photo (best effort)."""
    info = {}
    try:
        with Image.open(path) as image:
            info["width"], info["height"] = image.size
            try:
                exif = image.getexif()
                info["date"] = exif_date(exif)
                make = _text(exif.get(271, ""))
                model = _text(exif.get(272, ""))
                camera = model if model.startswith(make) else f"{make} {model}"
                info["camera"] = camera.strip() or None
                info["lat"], info["lon"] = exif_gps(exif)
            except Exception:
                pass
            try:
                value = dhash(image)
                # flat/blank images all hash alike - useless for similarity, so skip them
                if 6 <= bin(value).count("1") <= 58:
                    info["dhash"] = value
            except Exception:
                pass
    except Exception:
        pass
    return info


def file_mtime(path):
    return datetime.fromtimestamp(path.stat().st_mtime)


def destination_parts(path, when, options):
    """Folder (relative to the library root) where this file belongs."""
    ext = path.suffix.lower()
    year = str(when.year)
    if ext in IMAGE_EXT:
        return ("Images", year)
    if ext in VIDEO_EXT:
        return ("Videos", year)
    if ext in DOCUMENT_TYPES:
        return ("Documents", DOCUMENT_TYPES[ext])
    if ext in MUSIC_EXT:
        return ("Music",)
    if ext in ARCHIVE_EXT:
        return ("Archives",)
    label = re.sub(r"[^\w+-]", "_", ext.lstrip(".").upper()) or "No extension"
    return ("Others", label)


def archive_kind(path):
    name = path.name.lower()
    if name.endswith(".zip") and zipfile.is_zipfile(path):
        return "zip"
    if name.endswith((".tar", ".tar.gz", ".tgz", ".tar.bz2", ".tar.xz", ".gz", ".bz2", ".xz")):
        if tarfile.is_tarfile(path):
            return "tar"
    if name.endswith(".7z") and py7zr is not None:
        return "7z"
    return None


def safe_target(dest, member_name):
    """Map an archive member name to a path strictly inside dest (blocks ../ and absolute paths)."""
    parts = []
    for part in re.split(r"[\\/]+", member_name):
        part = part.replace(":", "_").strip()
        if part in ("", ".", ".."):
            continue
        parts.append(part)
    if not parts:
        return None
    if parts[0] == "__MACOSX" or parts[-1].lower() in JUNK_NAMES or parts[-1].startswith("._"):
        return None
    target = dest.joinpath(*parts)
    try:
        target.resolve().relative_to(dest.resolve())
    except ValueError:
        return None
    return target


def init_db(db):
    db.execute(
        "CREATE TABLE IF NOT EXISTS library ("
        "id INTEGER PRIMARY KEY, source TEXT, destination TEXT, sha256 TEXT UNIQUE, "
        "category TEXT, taken_at TEXT, camera TEXT, lat REAL, lon REAL, "
        "width INTEGER, height INTEGER, dhash TEXT, moved_at TEXT)"
    )
    db.execute(
        "CREATE TABLE IF NOT EXISTS history ("
        "id INTEGER PRIMARY KEY, run_id TEXT, source TEXT, destination TEXT, "
        "action TEXT, from_archive INTEGER)"
    )
    db.commit()


# --------------------------------------------------------------------------- undo / report

def undo_last_run(root, emit):
    """Move files from the most recent run back to where they came from."""
    db_file = Path(root) / DB_NAME
    if not db_file.exists():
        emit(f"Nothing to undo in {root}: no library database found.")
        return 0
    db = sqlite3.connect(str(db_file))
    try:
        init_db(db)
        row = db.execute("SELECT MAX(run_id) FROM history").fetchone()
        run_id = row[0] if row else None
        if not run_id:
            emit(f"Nothing to undo in {root}.")
            return 0
        rows = db.execute(
            "SELECT source, destination, action, from_archive FROM history "
            "WHERE run_id = ? ORDER BY id DESC", (run_id,)
        ).fetchall()
        restored = removed = kept = missing = 0
        # if an archive was deleted in this run it cannot be restored, so keep what came out of it
        archive_lost = any(action == "deleted" for _s, _d, action, _f in rows)
        for source, destination, action, from_archive in rows:
            if action == "deleted":
                continue
            dest_path = Path(destination)
            if from_archive:
                if archive_lost:
                    kept += 1
                elif dest_path.exists():  # the archive is restored, so these can be extracted again
                    try:
                        dest_path.unlink()
                        removed += 1
                        db.execute("DELETE FROM library WHERE destination = ?", (destination,))
                    except OSError as error:
                        emit(f"Could not remove {dest_path.name}: {error}")
                continue
            if not dest_path.exists():
                missing += 1
                continue
            try:
                if action == "copy":
                    dest_path.unlink()
                else:
                    target = unique_destination(Path(source))
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.move(str(dest_path), str(target))
                restored += 1
                db.execute("DELETE FROM library WHERE destination = ?", (destination,))
            except OSError as error:
                emit(f"Could not undo {dest_path.name}: {error}")
        db.execute("DELETE FROM history WHERE run_id = ?", (run_id,))
        db.commit()
        message = f"Undo finished in {root}: {restored} file(s) restored"
        if removed:
            message += f", {removed} file(s) extracted from archives removed"
        if kept:
            message += f", {kept} extracted file(s) kept (their archive was deleted)"
        if missing:
            message += f", {missing} no longer found"
        emit(message + ".")
        return restored
    finally:
        db.close()


def export_report(roots, csv_path):
    """Write the library (dates, cameras, GPS, sizes) of one or more roots to a CSV file."""
    if isinstance(roots, (str, Path)):
        roots = [roots]
    all_rows = []
    for root in roots:
        db_file = Path(root) / DB_NAME
        if not db_file.exists():
            continue
        db = sqlite3.connect(str(db_file))
        try:
            init_db(db)
            all_rows.extend(db.execute(
                "SELECT destination, category, taken_at, camera, lat, lon, width, height, sha256, moved_at "
                "FROM library ORDER BY taken_at"
            ).fetchall())
        finally:
            db.close()
    with open(csv_path, "w", newline="", encoding="utf-8-sig") as handle:
        writer = csv.writer(handle)
        writer.writerow(["path", "category", "taken_at", "camera", "latitude", "longitude",
                         "width", "height", "sha256", "organized_at"])
        writer.writerows(all_rows)
    return len(all_rows)


# --------------------------------------------------------------------------- sorter

class Sorter:
    def __init__(self, root, emit, stop_event, options, watch_folder=None):
        self.root = Path(root)
        self.watch_folder = Path(watch_folder) if watch_folder else None
        if not options.dry_run:
            self.root.mkdir(parents=True, exist_ok=True)
        self.emit = emit
        self.stop_event = stop_event
        self.options = options
        self.tmp_root = self.root / TMP_DIR_NAME
        self.stats = Counter()
        self._dry_seen = {}
        self._progress = None
        self._progress_state = (0, 0)
        self._managed = None             # {"Images": Path(...), ...} folders that already exist
        self._managed_norm = set()
        self._indexed = False
        self._existing_sizes = defaultdict(list)   # size -> files already sorted in the library
        self._existing_hashes = {}
        self._dir_cache = {}
        self.run_id = datetime.now().strftime("%Y%m%d%H%M%S%f")
        self.lock = threading.Lock()
        db_path = self.root / DB_NAME
        # a preview must not leave a database behind in your folder
        target = ":memory:" if options.dry_run and not db_path.exists() else str(db_path)
        self.db = sqlite3.connect(target, check_same_thread=False)
        init_db(self.db)

    def log(self, text):
        self.emit(text)
        if not self.options.dry_run:
            try:
                with open(self.root / LOG_NAME, "a", encoding="utf-8") as handle:
                    handle.write(f"{datetime.now():%Y-%m-%d %H:%M:%S}  {text}\n")
            except OSError:
                pass

    def close(self):
        with self.lock:
            self.db.close()
        shutil.rmtree(self.tmp_root, ignore_errors=True)

    def summary(self):
        s = self.stats
        text = (f"{s['organized']} organized, {s['duplicates']} duplicate(s), {s['similar']} similar, "
                f"{s['extracted']} archive(s) extracted, {s['skipped']} program/system file(s) skipped, "
                f"{s['errors']} error(s)")
        return ("Preview (nothing changed): " if self.options.dry_run else "") + text

    def live_counts(self):
        s = self.stats
        return (f"Sorted {s['organized']}   |   Duplicates {s['duplicates']}   |   "
                f"Archives opened {s['extracted']}   |   Similar {s['similar']}   |   Errors {s['errors']}")

    def _say(self, message):
        """Send a progress message without changing the done/total counters."""
        if self._progress:
            done, total = self._progress_state
            self._progress(done, total, message)

    # ---- existing folders (detected, reused) and already-sorted files

    def _child_dirs(self, parent):
        cache = self._dir_cache.get(parent)
        if cache is None:
            cache = {}
            try:
                for entry in os.scandir(parent):
                    if entry.is_dir():
                        cache[entry.name.lower()] = Path(entry.path)
            except OSError:
                pass
            self._dir_cache[parent] = cache
        return cache

    def _managed_dirs(self):
        """Library folders that already exist in the root, under any recognised name."""
        if self._managed is None:
            children = self._child_dirs(self.root)
            found = {}
            for canonical, aliases in FOLDER_ALIASES.items():
                for name in (canonical.lower(),) + aliases:
                    if name in children:
                        found[canonical] = children[name]
                        break
            self._managed = found
            self._managed_norm = {os.path.normcase(os.path.abspath(str(p))) for p in found.values()}
        return self._managed

    def _resolve_folder(self, parts):
        """Existing folder if one matches (case-insensitive / alias), otherwise create it."""
        current = self.root
        for depth, name in enumerate(parts):
            children = self._child_dirs(current)
            names = (name.lower(),) + (FOLDER_ALIASES.get(name, ()) if depth == 0 else ())
            found = next((children[n] for n in names if n in children), None)
            if found is None:
                found = current / name
                if not self.options.dry_run:
                    found.mkdir(parents=True, exist_ok=True)
                    children[name.lower()] = found
            current = found
        return current

    def index_existing(self, tell=None):
        """Remember what is already inside the existing library folders (for duplicate detection)."""
        if self._indexed:
            return
        self._indexed = True
        managed = self._managed_dirs()
        for canonical, path in managed.items():
            if path.name == canonical:
                self.log(f"Found existing folder: {path.name}")
            else:
                self.log(f"Found existing folder '{path.name}' - will use it for {canonical}")
        count = 0
        for top in managed.values():
            for dirpath, dirnames, filenames in os.walk(top):
                dirnames[:] = [d for d in dirnames if not d.startswith(".")]
                for name in filenames:
                    if self.stop_event.is_set():
                        return
                    path = Path(dirpath) / name
                    try:
                        size = path.stat().st_size
                    except OSError:
                        continue
                    self._existing_sizes[size].append(path)
                    count += 1
                    if tell and count % 500 == 0:
                        tell(0, 0, f"Indexing files that are already sorted... {count:,}")
        if count:
            self.log(f"Indexed {count:,} file(s) already inside the existing folders.")

    # ---- waiting / eligibility

    def _wait_until_ready(self, path):
        previous = -1
        stable_since = time.monotonic()
        while not self.stop_event.is_set():
            try:
                size = path.stat().st_size
            except OSError:
                return False
            if size == previous and time.monotonic() - stable_since >= 1:
                return True
            if size != previous:
                previous = size
                stable_since = time.monotonic()
            time.sleep(0.25)
        return False

    @staticmethod
    def _skippable(path):
        name = path.name
        return (name.startswith(".") or name.startswith("~$") or name.lower() in JUNK_NAMES
                or path.suffix.lower() in TEMP_EXT or name.startswith(DB_NAME) or name == LOG_NAME)

    def _eligible(self, source):
        try:
            if not source.is_file():
                return False
            if self.watch_folder is None or source.parent.resolve() != self.watch_folder.resolve():
                return False
        except OSError:
            return False
        return not self._skippable(source)

    # ---- watch mode entry point

    def organize(self, source):
        source = Path(source)
        if not self._eligible(source):
            return
        for attempt in range(3):
            if not self._wait_until_ready(source):
                return
            try:
                self._process(source)
                return
            except PermissionError as error:  # file still locked by another program
                if attempt == 2:
                    self.stats["errors"] += 1
                    self.log(f"Error processing {source.name}: {error}")
                else:
                    time.sleep(2)
            except (OSError, sqlite3.Error, ValueError) as error:
                self.stats["errors"] += 1
                self.log(f"Error processing {source.name}: {error}")
                return

    # ---- batch mode entry point

    def _prune_dir(self, path, name):
        lowered = name.lower()
        if name.startswith((".", "$")) or lowered in SKIP_DIRS:
            return True
        # folders that are already part of the library are not sorted again
        return os.path.normcase(os.path.abspath(str(path))) in self._managed_norm

    def collect_files(self, source, tell=None):
        source = Path(source).expanduser()
        self._managed_dirs()
        if source.is_file():
            if self._skippable(source):
                return []
            if source.suffix.lower() in PROTECTED_EXT:
                self.stats["skipped"] += 1
                return []
            return [source]
        found = []
        visited = 0
        for dirpath, dirnames, filenames in os.walk(source):
            if self.stop_event.is_set():
                break
            dirnames[:] = [d for d in dirnames if not self._prune_dir(Path(dirpath) / d, d)]
            for name in sorted(filenames):
                path = Path(dirpath) / name
                if self._skippable(path):
                    continue
                if path.suffix.lower() in PROTECTED_EXT:
                    self.stats["skipped"] += 1
                    continue
                found.append(path)
            visited += 1
            if tell and visited % 10 == 1:
                tell(0, 0, f"Scanning... {len(found):,} file(s) found  ({dirpath})")
        return found

    def _report_analysis(self, files):
        counts = Counter(destination_parts(f, datetime.now(), self.options)[0] for f in files)
        detail = ", ".join(f"{n:,} {name}" for name, n in counts.most_common()) or "nothing to sort"
        self.log(f"Scan complete: {len(files):,} file(s) to sort - {detail}.")
        if self.stats["skipped"]:
            self.log(f"Left alone: {self.stats['skipped']:,} program/system file(s) (.exe, .dll, ...).")

    def run_batch(self, sources, progress=None):
        self._progress = progress

        def tell(done, total, message):
            self._progress_state = (done, total)
            if progress:
                progress(done, total, message)

        tell(0, 0, "Looking for existing folders...")
        self.index_existing(tell)
        files = []
        for source in sources:
            if self.stop_event.is_set():
                break
            if not Path(source).expanduser().exists():
                self.log(f"Skipped missing path: {source}")
                continue
            tell(0, 0, f"Scanning {source} ...")
            files.extend(self.collect_files(source, tell))
        if self.stop_event.is_set():
            self.log("Cancelled.")
            return
        total = len(files)
        self._report_analysis(files)
        tell(0, total, "Starting...")

        for index, item in enumerate(files, 1):
            if self.stop_event.is_set():
                self.log("Cancelled.")
                break
            try:
                size_text = human_size(item.stat().st_size)
            except OSError:
                size_text = "?"
            tell(index - 1, total, f"Sorting {item.name} ({size_text})")
            if item.exists():  # may be gone if it was listed twice
                try:
                    self._process(item)
                except (OSError, sqlite3.Error, ValueError, ArchiveError) as error:
                    self.stats["errors"] += 1
                    self.log(f"Error processing {item.name}: {error}")
            tell(index, total, f"Finished {item.name}")
        o = self.options
        if o.cleanup_empty and not o.copy_mode and not o.dry_run and not self.stop_event.is_set():
            for source in sources:
                self._remove_empty_dirs(Path(source).expanduser())

    @staticmethod
    def _remove_empty_dirs(top):
        if not top.is_dir():
            return
        for dirpath, _dirnames, _filenames in os.walk(top, topdown=False):
            if Path(dirpath) == top:
                continue
            try:
                os.rmdir(dirpath)  # only succeeds when the folder is empty
            except OSError:
                pass

    # ---- core pipeline

    def _process(self, path, depth=0, from_archive=False):
        size = path.stat().st_size
        digest = content_hash(path)

        existing = self._find_duplicate(digest, size, path)
        if existing:
            self._handle_duplicate(path, existing, from_archive)
            return

        kind = archive_kind(path) if self.options.extract_archives else None
        if kind:
            self._handle_archive(path, digest, kind, depth, from_archive)
            return
        self._file_away(path, digest, from_archive)

    def _find_duplicate(self, digest, size, path):
        if digest in self._dry_seen:
            return self._dry_seen[digest]
        with self.lock:
            row = self.db.execute("SELECT destination FROM library WHERE sha256 = ?", (digest,)).fetchone()
            if row and not Path(row[0]).exists():  # user moved/deleted it; forget the stale entry
                self.db.execute("DELETE FROM library WHERE sha256 = ?", (digest,))
                self.db.commit()
                row = None
        if row:
            return row[0]
        # files that were already sitting in the existing library folders (same size first, then hash)
        for candidate in self._existing_sizes.get(size, ()):
            if candidate == path or not candidate.exists():
                continue
            try:
                if candidate.exists() and path.exists() and os.path.samefile(candidate, path):
                    continue
            except OSError:
                pass
            known = self._existing_hashes.get(candidate)
            if known is None:
                try:
                    known = content_hash(candidate)
                except OSError:
                    continue
                self._existing_hashes[candidate] = known
            if known == digest:
                return str(candidate)
        return None

    def _find_similar(self, hash_value):
        with self.lock:
            rows = self.db.execute("SELECT destination, dhash FROM library WHERE dhash IS NOT NULL").fetchall()
        for destination, stored in rows:
            if bin(int(stored, 16) ^ hash_value).count("1") <= SIMILAR_DISTANCE and Path(destination).exists():
                return destination
        return None

    def _transfer(self, path, destination, from_archive):
        """Copy or move; files extracted from an archive are always moved out of the temp folder."""
        if self.options.copy_mode and not from_archive:
            shutil.copy2(str(path), str(destination))
            return "copy"
        shutil.move(str(path), str(destination))
        return "move"

    def _add_history(self, source, destination, action, from_archive):
        with self.lock:
            self.db.execute(
                "INSERT INTO history(run_id, source, destination, action, from_archive) VALUES (?,?,?,?,?)",
                (self.run_id, str(source), str(destination), action, 1 if from_archive else 0),
            )
            self.db.commit()

    def _handle_duplicate(self, path, existing, from_archive):
        o = self.options
        self.stats["duplicates"] += 1
        if o.dry_run:
            self.log(f"[preview] Duplicate: {path.name} (same as {existing})")
            return
        if o.copy_mode and not from_archive:
            self.log(f"Skipped duplicate: {path.name} (same as {existing})")
            return
        if o.delete_duplicates:
            path.unlink()
            self.log(f"Deleted duplicate: {path.name} (same as {existing})")
            return
        folder = self._resolve_folder(("Duplicates",))
        target = unique_destination(folder / path.name)
        source = path
        action = self._transfer(path, target, from_archive)
        self._add_history(source, target, action, from_archive)
        self.log(f"Duplicate -> {self._shown(target)} (same as {existing})")

    def _file_away(self, path, digest, from_archive):
        meta = image_info(path) if path.suffix.lower() in IMAGE_EXT else {}
        when = meta.get("date") or filename_date(path.name) or file_mtime(path)

        if self.options.similar and meta.get("dhash") is not None:
            similar = self._find_similar(meta["dhash"])
            if similar:
                meta["dhash"] = None  # don't use review-folder copies as references
                self._store(path, digest, ("Duplicates", "Similar"), meta, when, "Similar", from_archive)
                self.log(f"  similar to {similar} - kept for review")
                return
        parts = destination_parts(path, when, self.options)
        self._store(path, digest, parts, meta, when, parts[0], from_archive)

    def _target_name(self, path, when, category):
        if self.options.rename_by_date and category in ("Images", "Videos"):
            return f"{when:%Y-%m-%d_%H-%M-%S}{path.suffix.lower()}"
        return path.name

    def _shown(self, destination):
        try:
            return destination.relative_to(self.root)
        except ValueError:
            return destination

    def _store(self, path, digest, parts, meta, when, category, from_archive):
        folder = self._resolve_folder(parts)
        name = self._target_name(path, when, category)

        if self.options.dry_run:
            destination = folder / name
            self._dry_seen[digest] = str(destination)
            self.stats["similar" if category == "Similar" else "organized"] += 1
            self.log(f"[preview] {path.name} -> {self._shown(destination)}")
            return destination

        destination = unique_destination(folder / name)
        source = path
        action = self._transfer(path, destination, from_archive)
        dhash_value = meta.get("dhash")
        with self.lock:
            self.db.execute(
                "INSERT OR REPLACE INTO library(source, destination, sha256, category, taken_at, camera, "
                "lat, lon, width, height, dhash, moved_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                (str(source), str(destination), digest, category,
                 when.isoformat(timespec="seconds") if when else None,
                 meta.get("camera"), meta.get("lat"), meta.get("lon"),
                 meta.get("width"), meta.get("height"),
                 "%016x" % dhash_value if dhash_value is not None else None,
                 datetime.now().isoformat(timespec="seconds")),
            )
            self.db.commit()
        self._add_history(source, destination, action, from_archive)
        self.stats["similar" if category == "Similar" else "organized"] += 1
        self.log(f"{'Copied' if action == 'copy' else 'Moved'}: {self._shown(destination)}")
        return destination

    # ---- archives

    def _handle_archive(self, path, digest, kind, depth, from_archive):
        o = self.options
        if o.dry_run:
            self.stats["extracted"] += 1
            self._dry_seen[digest] = str(self._resolve_folder(("Archives",)) / path.name)
            self.log(f"[preview] Would extract {path.name} and sort its contents")
            return

        if depth >= MAX_ARCHIVE_DEPTH:
            self.log(f"Archive nested too deeply, keeping as-is: {path.name}")
            self._store(path, digest, ("Archives",), {}, file_mtime(path), "Archives", from_archive)
            return

        self.tmp_root.mkdir(parents=True, exist_ok=True)
        tmp = Path(tempfile.mkdtemp(prefix="x_", dir=str(self.tmp_root)))
        try:
            self.log(f"Extracting: {path.name}")
            self._say(f"Extracting {path.name} ...")
            try:
                self._extract(path, kind, tmp)
            except (ArchiveError, zipfile.BadZipFile, tarfile.TarError, RuntimeError, EOFError, OSError) as error:
                self.stats["errors"] += 1
                self.log(f"Could not extract {path.name} ({error}); moved to Archives/Unextracted")
                self._store(path, digest, ("Archives", "Unextracted"), {}, file_mtime(path),
                            "Archives", from_archive)
                return

            files = sorted(f for f in tmp.rglob("*") if f.is_file())
            count = 0
            for item in files:
                if self.stop_event.is_set():
                    break
                self._say(f"{path.name}: sorting item {count + 1} of {len(files)} ({item.name})")
                try:
                    self._process(item, depth + 1, from_archive=True)
                    count += 1
                except (OSError, sqlite3.Error, ValueError) as error:
                    self.stats["errors"] += 1
                    self.log(f"Error processing {item.name} from {path.name}: {error}")
            self.stats["extracted"] += 1
            self.log(f"Finished {path.name}: {count} file(s) organized")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

        if o.delete_archives:
            if from_archive or not o.copy_mode:
                path.unlink()
                if not from_archive:
                    self._add_history(path, "", "deleted", False)
                self.log(f"Deleted archive after extracting: {path.name}")
            else:
                self.log(f"Copy mode: original archive {path.name} left in place, no copy kept")
        else:
            self._store(path, digest, ("Archives",), {}, file_mtime(path), "Archives", from_archive)

    def _check_limits(self, total_bytes, members):
        if members > MAX_MEMBERS:
            raise ArchiveError("too many files inside")
        if total_bytes > MAX_UNPACKED_BYTES:
            raise ArchiveError("unpacked size too large (possible zip bomb)")
        if shutil.disk_usage(str(self.root)).free < total_bytes * 1.1:
            raise ArchiveError("not enough free disk space")

    def _extract(self, path, kind, dest):
        if kind == "zip":
            self._extract_zip(path, dest)
        elif kind == "tar":
            self._extract_tar(path, dest)
        elif kind == "7z":
            self._extract_7z(path, dest)

    def _extract_zip(self, path, dest):
        with zipfile.ZipFile(path) as archive:
            infos = [i for i in archive.infolist() if not i.is_dir()]
            if any(i.flag_bits & 0x1 for i in infos):
                raise ArchiveError("password protected")
            self._check_limits(sum(i.file_size for i in infos), len(infos))
            for info in infos:
                target = safe_target(dest, info.filename)
                if target is None:
                    continue
                target = unique_destination(target)
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.open(info) as source, open(target, "wb") as out:
                    shutil.copyfileobj(source, out)
                try:  # keep the original modification time (used as a date fallback)
                    stamp = time.mktime(tuple(info.date_time) + (0, 0, -1))
                    os.utime(target, (stamp, stamp))
                except (OverflowError, ValueError, OSError):
                    pass

    def _extract_tar(self, path, dest):
        with tarfile.open(path) as archive:
            members = [m for m in archive.getmembers() if m.isfile()]  # skips links/devices
            self._check_limits(sum(m.size for m in members), len(members))
            for member in members:
                target = safe_target(dest, member.name)
                if target is None:
                    continue
                target = unique_destination(target)
                target.parent.mkdir(parents=True, exist_ok=True)
                source = archive.extractfile(member)
                if source is None:
                    continue
                with source, open(target, "wb") as out:
                    shutil.copyfileobj(source, out)
                try:
                    os.utime(target, (member.mtime, member.mtime))
                except OSError:
                    pass

    def _extract_7z(self, path, dest):
        try:
            with py7zr.SevenZipFile(path) as archive:
                if archive.needs_password():
                    raise ArchiveError("password protected")
                entries = archive.list()
                self._check_limits(sum((e.uncompressed or 0) for e in entries), len(entries))
                archive.extractall(path=str(dest))
        except ArchiveError:
            raise
        except Exception as error:
            raise ArchiveError(str(error))


class SortHandler(FileSystemEventHandler):
    def __init__(self, sorter):
        self.sorter = sorter
        self.pending = queue.Queue()
        self.worker = threading.Thread(target=self._process, daemon=True)
        self.worker.start()

    def _process(self):
        try:
            self.sorter.index_existing()  # learn what is already in the library folders
        except Exception as error:
            self.sorter.log(f"Could not index existing files: {error}")
        while not self.sorter.stop_event.is_set():
            try:
                path = self.pending.get(timeout=0.25)
            except queue.Empty:
                continue
            try:
                self.sorter.organize(path)
            except Exception as error:  # never let the worker thread die
                self.sorter.stats["errors"] += 1
                self.sorter.log(f"Unexpected error: {error}")

    def on_created(self, event):
        if not event.is_directory:
            self.pending.put(event.src_path)

    def on_moved(self, event):  # files moved/renamed into the folder (e.g. finished downloads)
        if not event.is_directory:
            self.pending.put(event.dest_path)


# --------------------------------------------------------------------------- GUI

OPTION_LABELS = [
    ("extract_archives", "Extract zip / tar / 7z archives and sort their contents"),
    ("delete_archives", "Delete the archive after extracting it"),
    ("similar", "Detect similar photos (review in Duplicates/Similar)"),
    ("delete_duplicates", "Delete exact duplicates (else Duplicates folder)"),
    ("copy_mode", "Copy instead of move (keep the originals)"),
    ("rename_by_date", "Rename photos/videos to their date and time"),
    ("cleanup_empty", "Remove emptied folders after sorting"),
    ("dry_run", "PREVIEW ONLY - show what would happen, change nothing"),
]


def _inside(child, parent):
    try:
        child.relative_to(parent)
        return True
    except ValueError:
        return False


class App:
    def __init__(self, root):
        import tkinter as tk
        from tkinter import filedialog, messagebox, ttk

        self.tk = tk
        self.root = root
        self.filedialog = filedialog
        self.messagebox = messagebox
        settings = self._load_settings()

        self.folder = tk.StringVar(value=settings.get("folder", ""))
        self.output_folder = tk.StringVar(value=settings.get("output_folder", ""))
        defaults = Options()
        self.option_vars = {
            f.name: tk.BooleanVar(value=bool(settings.get("options", {}).get(f.name, getattr(defaults, f.name))))
            for f in fields(Options)
        }
        self.status = tk.StringVar(value="Idle. Add drives/folders above, then press Scan & sort.")
        self.counts_var = tk.StringVar(value="")
        self.watch_status = tk.StringVar(value="Not watching.")
        self.batch_paths = []
        self.last_roots = list(settings.get("last_roots", []))
        self.messages = queue.Queue()  # worker threads talk to the GUI only through this queue
        self.stop_event = threading.Event()
        self.batch_stop = threading.Event()
        self.batch_running = False
        self.observer = None
        self.sorter = None
        self.handler = None
        self._indeterminate = False
        self._job_started = time.monotonic()

        root.title("Auto File Sorter")
        width = 840
        height = min(780, max(560, root.winfo_screenheight() - 90))
        root.geometry(f"{width}x{height}")
        root.minsize(700, 520)
        frame = ttk.Frame(root, padding=12)
        frame.pack(fill="both", expand=True)

        # 1. what to sort
        pick = ttk.LabelFrame(frame, text="1. Choose drives / folders / files to sort", padding=8)
        pick.pack(fill="x", pady=(0, 8))
        row = ttk.Frame(pick)
        row.pack(fill="x")
        ttk.Button(row, text="Add drive / folder...", command=self.add_batch_folder).pack(side="left")
        ttk.Button(row, text="Add files...", command=self.add_batch_files).pack(side="left", padx=6)
        ttk.Button(row, text="Remove selected", command=self.remove_batch_item).pack(side="left")
        ttk.Button(row, text="Clear", command=self.clear_batch).pack(side="left", padx=6)
        self.batch_list = tk.Listbox(pick, height=4, selectmode="extended")
        self.batch_list.pack(fill="x", pady=(6, 6))
        ttk.Label(pick, text="Put sorted items into (optional). Blank = inside each chosen folder itself, "
                             "reusing folders that already exist there:").pack(anchor="w")
        row = ttk.Frame(pick)
        row.pack(fill="x", pady=(2, 0))
        ttk.Entry(row, textvariable=self.output_folder).pack(side="left", fill="x", expand=True)
        ttk.Button(row, text="Browse...", command=self.choose_output_folder).pack(side="left", padx=(8, 0))

        # 2. run + live progress
        run = ttk.LabelFrame(frame, text="2. Scan and sort", padding=8)
        run.pack(fill="x", pady=(0, 8))
        row = ttk.Frame(run)
        row.pack(fill="x")
        self.sort_button = ttk.Button(row, text="Scan & sort", command=self.sort_selected)
        self.sort_button.pack(side="left")
        self.cancel_button = ttk.Button(row, text="Cancel", command=self.cancel_batch, state="disabled")
        self.cancel_button.pack(side="left", padx=6)
        self.undo_button = ttk.Button(row, text="Undo last run", command=self.undo)
        self.undo_button.pack(side="left", padx=(16, 6))
        self.export_button = ttk.Button(row, text="Export report (CSV)", command=self.export)
        self.export_button.pack(side="left")
        ttk.Label(run, textvariable=self.status, wraplength=780).pack(anchor="w", pady=(8, 2))
        self.progress = ttk.Progressbar(run, mode="determinate")
        self.progress.pack(fill="x")
        ttk.Label(run, textvariable=self.counts_var).pack(anchor="w", pady=(4, 0))

        # options
        options = ttk.LabelFrame(frame, text="Options", padding=8)
        options.pack(fill="x", pady=(0, 8))
        self.option_widgets = []
        for index, (key, label) in enumerate(OPTION_LABELS):
            widget = ttk.Checkbutton(options, text=label, variable=self.option_vars[key])
            widget.grid(row=index // 2, column=index % 2, sticky="w", padx=(0, 16), pady=1)
            self.option_widgets.append(widget)
        options.columnconfigure(0, weight=1)
        options.columnconfigure(1, weight=1)

        # live watching
        watch = ttk.LabelFrame(frame, text="Optional: keep watching a folder (sorts new files as they arrive)",
                               padding=8)
        watch.pack(fill="x", pady=(0, 8))
        row = ttk.Frame(watch)
        row.pack(fill="x")
        ttk.Entry(row, textvariable=self.folder).pack(side="left", fill="x", expand=True)
        ttk.Button(row, text="Browse...", command=self.choose_folder).pack(side="left", padx=(8, 0))
        row = ttk.Frame(watch)
        row.pack(fill="x", pady=(6, 0))
        self.start_button = ttk.Button(row, text="Start watching", command=self.start)
        self.start_button.pack(side="left")
        self.stop_button = ttk.Button(row, text="Stop", command=self.stop, state="disabled")
        self.stop_button.pack(side="left", padx=6)
        ttk.Label(row, textvariable=self.watch_status).pack(side="left", padx=8)

        # activity log fills whatever space is left
        ttk.Label(frame, text="Activity log:").pack(anchor="w")
        log_frame = ttk.Frame(frame)
        log_frame.pack(fill="both", expand=True)
        self.output = tk.Text(log_frame, height=6, state="disabled", wrap="word")
        scroll = ttk.Scrollbar(log_frame, command=self.output.yview)
        self.output.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.output.pack(side="left", fill="both", expand=True)

        root.protocol("WM_DELETE_WINDOW", self.close)
        self._refresh_controls()
        self._drain()

    # ---- settings

    @staticmethod
    def _load_settings():
        try:
            return json.loads(SETTINGS_PATH.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return {}

    def _save_settings(self):
        data = {
            "folder": self.folder.get(),
            "output_folder": self.output_folder.get(),
            "last_roots": self.last_roots,
            "options": {key: var.get() for key, var in self.option_vars.items()},
        }
        try:
            SETTINGS_PATH.write_text(json.dumps(data, indent=2), encoding="utf-8")
        except OSError:
            pass

    def current_options(self):
        return Options(**{key: var.get() for key, var in self.option_vars.items()})

    # ---- thread-safe messages from workers

    def write(self, text):
        self.messages.put(("log", text))

    def _drain(self):
        logs, last_progress, done_message = [], None, None
        try:
            while True:
                item = self.messages.get_nowait()
                if item[0] == "log":
                    logs.append(item[1])
                elif item[0] == "progress":
                    last_progress = item  # only the newest progress update is drawn
                elif item[0] == "task_done":
                    done_message = item[1]
        except queue.Empty:
            pass
        if logs:
            self.output.configure(state="normal")
            self.output.insert("end", "\n".join(logs) + "\n")
            if int(self.output.index("end-1c").split(".")[0]) > 4000:
                self.output.delete("1.0", "1000.0")  # keep the log box light on huge runs
            self.output.see("end")
            self.output.configure(state="disabled")
        if last_progress:
            self._show_progress(*last_progress[1:])
        if done_message is not None:
            self._set_indeterminate(False)
            self.batch_running = False
            self.status.set(done_message)
            self._refresh_controls()
        self.root.after(100, self._drain)

    def _set_indeterminate(self, on):
        if on and not self._indeterminate:
            self.progress.configure(mode="indeterminate")
            self.progress.start(12)
        elif not on and self._indeterminate:
            self.progress.stop()
            self.progress.configure(mode="determinate")
        self._indeterminate = on

    def _show_progress(self, done, total, message, counts):
        if total == 0:
            self._set_indeterminate(True)
            self.status.set(message)
        else:
            self._set_indeterminate(False)
            if done == 0:
                self._job_started = time.monotonic()
            self.progress.configure(maximum=total, value=done)
            percent = int(done * 100 / total)
            eta = ""
            if done >= 5:
                elapsed = time.monotonic() - self._job_started
                eta = f", about {human_time(elapsed / done * (total - done))} left"
            self.status.set(f"{message}   [{done:,} of {total:,} - {percent}%{eta}]")
        self.counts_var.set(counts)

    def _refresh_controls(self):
        watching = self.observer is not None
        busy = watching or self.batch_running
        flag = "disabled" if busy else "normal"
        for widget in self.option_widgets:
            widget.configure(state=flag)
        for button in (self.start_button, self.sort_button, self.undo_button, self.export_button):
            button.configure(state=flag)
        self.stop_button.configure(state="normal" if watching else "disabled")
        self.cancel_button.configure(state="normal" if self.batch_running else "disabled")

    # ---- pickers

    def choose_folder(self):
        selected = self.filedialog.askdirectory(title="Choose incoming folder")
        if selected:
            self.folder.set(selected)

    def choose_output_folder(self):
        selected = self.filedialog.askdirectory(title="Choose output library folder")
        if selected:
            self.output_folder.set(selected)

    def _refresh_batch_list(self):
        self.batch_list.delete(0, "end")
        for path in self.batch_paths:
            self.batch_list.insert("end", path)

    def add_batch_folder(self):
        selected = self.filedialog.askdirectory(title="Choose a drive or folder to sort")
        if selected and selected not in self.batch_paths:
            self.batch_paths.append(selected)
            self._refresh_batch_list()
            self.write(f"Added: {selected}")

    def add_batch_files(self):
        for path in self.filedialog.askopenfilenames(title="Choose files to sort"):
            if path not in self.batch_paths:
                self.batch_paths.append(path)
                self.write(f"Added: {path}")
        self._refresh_batch_list()

    def remove_batch_item(self):
        for index in reversed(self.batch_list.curselection()):
            del self.batch_paths[index]
        self._refresh_batch_list()

    def clear_batch(self):
        self.batch_paths.clear()
        self._refresh_batch_list()
        self.status.set("Selection cleared.")

    def _watch_root(self):
        folder = self.folder.get().strip().strip('"')
        return Path(folder).expanduser().parent if folder else None

    def _library_roots(self):
        """Library folders this app has used: the chosen output, or the last in-place roots."""
        text = self.output_folder.get().strip().strip('"')
        if text:
            return [Path(text).expanduser()]
        if self.last_roots:
            return [Path(r) for r in self.last_roots]
        watch_root = self._watch_root()
        return [watch_root] if watch_root else []

    # ---- scan & sort

    def _build_jobs(self, sources, output):
        """[(library root, [sources])]. No output chosen -> each folder is sorted inside itself."""
        if output is not None:
            return [(output, sources)]
        jobs = {}
        for source in sources:
            root = source if source.is_dir() else source.parent
            jobs.setdefault(root, []).append(source)
        return list(jobs.items())

    def sort_selected(self):
        if not self.batch_paths:
            self.messagebox.showerror("Nothing selected", "Add at least one drive, folder or file to sort.")
            return
        resolved = []
        for item in self.batch_paths:
            try:
                resolved.append(Path(item).expanduser().resolve())
            except OSError as error:
                self.messagebox.showerror("Invalid path", f"{item}\n{error}")
                return
        # a path that lies inside another selected folder is covered by that folder already
        sources = [p for p in resolved
                   if not any(q != p and q.is_dir() and _inside(p, q) for q in resolved)]
        sources = list(dict.fromkeys(sources))

        output_text = self.output_folder.get().strip().strip('"')
        output = Path(output_text).expanduser().resolve() if output_text else None
        if output is not None:
            for source in sources:
                if source == output:
                    self.messagebox.showerror("Invalid output folder",
                                              "The output folder must not be one of the selected sources.")
                    return
                if source.is_dir() and _inside(output, source):
                    self.messagebox.showerror("Invalid output folder",
                                              "The output folder must not be inside a selected source folder.\n"
                                              "Leave it blank to sort inside the folder itself.")
                    return

        options = self.current_options()
        jobs = self._build_jobs(sources, output)
        whole_drive = any(p.is_dir() and p.parent == p for p in sources)
        if not options.dry_run:
            lines = []
            if whole_drive:
                lines.append("You selected a whole drive. Programs, Windows/system folders and files like "
                             ".exe/.dll are skipped, but everything else will be sorted.")
            if output is None:
                lines.append("Files will be sorted INSIDE the chosen folder(s): existing folders such as "
                             "Images/Pictures, Duplicates, Archives are reused; missing ones are created.")
            elif not options.copy_mode:
                lines.append(f"Files will be MOVED into: {output}")
            if options.copy_mode:
                lines.append("Copy mode is on: your originals stay where they are.")
            lines.append("Tip: tick 'PREVIEW ONLY' first to see what would happen.")
            if not self.messagebox.askyesno("Start sorting?", "\n\n".join(lines) + "\n\nContinue?"):
                return
        if output is not None and not options.dry_run:
            try:
                output.mkdir(parents=True, exist_ok=True)
            except OSError as error:
                self.messagebox.showerror("Invalid output folder", str(error))
                return

        self.last_roots = [str(root) for root, _ in jobs] if not options.dry_run else self.last_roots
        self._save_settings()
        self.batch_stop = threading.Event()
        stop_event = self.batch_stop
        self.batch_running = True
        self.progress.configure(value=0)
        self.counts_var.set("")
        self.status.set("Starting...")
        self._refresh_controls()
        self.write(f"Sorting {len(sources)} selected item(s)"
                   + (f" into {output}" if output else " in place (using the existing folders)"))

        def run():
            result = "Batch failed."
            summaries = []
            try:
                for number, (root, job_sources) in enumerate(jobs, 1):
                    if stop_event.is_set():
                        break
                    prefix = f"[{number}/{len(jobs)}] " if len(jobs) > 1 else ""
                    sorter = Sorter(root, self.write, stop_event, options)
                    try:
                        sorter.run_batch(
                            [str(s) for s in job_sources],
                            progress=lambda d, t, m, s=sorter, p=prefix:
                                self.messages.put(("progress", d, t, p + m, s.live_counts())),
                        )
                        summaries.append(sorter.summary())
                        self.write(f"{prefix}Finished {root}: {sorter.summary()}")
                    finally:
                        sorter.close()
                result = "Done. " + " | ".join(summaries) if summaries else "Nothing was sorted."
                if stop_event.is_set():
                    result = "Cancelled. " + " | ".join(summaries)
            except Exception as error:
                self.write(f"Batch failed: {error}")
                result = f"Batch failed: {error}"
            finally:
                self.messages.put(("task_done", result))

        threading.Thread(target=run, daemon=True).start()

    def cancel_batch(self):
        self.batch_stop.set()
        self.status.set("Cancelling after the current file...")

    # ---- undo / export

    def undo(self):
        roots = self._library_roots()
        if not roots:
            self.messagebox.showerror("No library", "Sort something first (or choose the output library).")
            return
        if not self.messagebox.askyesno("Undo last run",
                                        "Move the files from the most recent run back to where they came from?\n\n"
                                        "Files that were extracted from archives are removed again "
                                        "(the archive itself is put back)."):
            return
        self.batch_running = True
        self.status.set("Undoing...")
        self._set_indeterminate(True)
        self._refresh_controls()

        def run():
            try:
                for root in roots:
                    undo_last_run(root, self.write)
            except Exception as error:
                self.write(f"Undo failed: {error}")
            finally:
                self.messages.put(("task_done", "Undo finished."))

        threading.Thread(target=run, daemon=True).start()

    def export(self):
        roots = [r for r in self._library_roots() if (r / DB_NAME).exists()]
        if not roots:
            self.messagebox.showerror("No library", "No library database found yet.")
            return
        target = self.filedialog.asksaveasfilename(defaultextension=".csv", initialfile="library_report.csv",
                                                   filetypes=[("CSV file", "*.csv")])
        if not target:
            return
        try:
            count = export_report(roots, target)
            self.write(f"Report saved: {target} ({count} files)")
        except (OSError, sqlite3.Error) as error:
            self.messagebox.showerror("Export failed", str(error))

    # ---- live watching

    def start(self):
        folder = Path(self.folder.get().strip().strip('"')).expanduser()
        if not folder.is_dir():
            self.messagebox.showerror("Invalid folder", "Choose an existing folder to watch.")
            return
        output_text = self.output_folder.get().strip().strip('"')
        root = Path(output_text).expanduser() if output_text else folder.parent
        options = self.current_options()
        self._save_settings()
        self.stop_event = threading.Event()  # fresh event so an old worker can never be revived
        try:
            self.sorter = Sorter(root, self.write, self.stop_event, options, watch_folder=folder)
            self.handler = SortHandler(self.sorter)
            observer = Observer()
            observer.schedule(self.handler, str(folder), recursive=False)
            observer.start()
            self.observer = observer
        except Exception as error:
            self.stop_event.set()
            if self.sorter:
                self.sorter.close()
            self.sorter = self.handler = self.observer = None
            self.messagebox.showerror("Could not start", str(error))
            return
        self._refresh_controls()
        self.write(f"Started watching: {folder}  (library: {root})")

        existing = [p for p in sorted(folder.iterdir()) if p.is_file()]  # files already there
        for item in existing:
            self.handler.pending.put(str(item))
        if existing:
            self.write(f"Found {len(existing)} existing file(s) to organize.")
            self.watch_status.set(f"Watching; {len(existing)} existing file(s) queued.")
        else:
            self.watch_status.set("Watching; waiting for new files.")

    def stop(self):
        self.stop_event.set()
        if self.observer:
            self.observer.stop()
            self.observer.join(timeout=3)
            self.observer = None
        if self.handler and self.handler.worker.is_alive():
            self.handler.worker.join(timeout=3)
        if self.sorter:
            self.write("Stopped watching: " + self.sorter.summary())
            self.sorter.close()
            self.sorter = None
        self.handler = None
        self.watch_status.set("Not watching.")
        self._refresh_controls()

    def close(self):
        self._save_settings()
        self.batch_stop.set()
        self.stop()
        self.root.destroy()


def main():
    import tkinter as tk
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
