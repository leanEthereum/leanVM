"""Check the repository's license notices in the binding distributions passed on the command line."""

from pathlib import Path, PurePosixPath
import sys
import tarfile
import zipfile

root = Path(__file__).resolve().parents[2]
licenses = {name: (root / name).read_bytes() for name in ("LICENSE-MIT", "LICENSE-APACHE")}
names = {"LICENSE", *licenses}
for filename in sys.argv[1:]:
    if zipfile.is_zipfile(filename):
        with zipfile.ZipFile(filename) as archive:
            found = {(PurePosixPath(path).name, archive.read(path)) for path in archive.namelist()
                     if PurePosixPath(path).name in names}
    else:
        with tarfile.open(filename) as archive:
            found = {(PurePosixPath(entry.name).name, archive.extractfile(entry).read()) for entry in archive
                     if entry.isfile() and PurePosixPath(entry.name).name in names}
    if ("LICENSE", b"".join(licenses.values())) in found:
        continue
    for name, content in licenses.items():
        if (name, content) not in found:
            sys.exit(f"{filename}: missing or incorrect {name}")
