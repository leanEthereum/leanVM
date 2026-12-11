"""Test license notice checks in ZIP and tar distributions."""

import io
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = Path(__file__).with_name("check-package-licenses.py")
NOTICES = [(name, (ROOT / name).read_bytes()) for name in ("LICENSE-MIT", "LICENSE-APACHE")]


class PackageLicenseTests(unittest.TestCase):
    def check_notices(self, entries, expected):
        for suffix in (".zip", ".tar.gz"):
            with self.subTest(suffix=suffix), tempfile.TemporaryDirectory() as directory:
                filename = Path(directory) / ("package" + suffix)
                if suffix == ".zip":
                    with zipfile.ZipFile(filename, "w") as archive:
                        for name, content in entries:
                            archive.writestr(name, content)
                else:
                    with tarfile.open(filename, "w:gz") as archive:
                        for name, content in entries:
                            member = tarfile.TarInfo(name)
                            member.size = len(content)
                            archive.addfile(member, io.BytesIO(content))
                result = subprocess.run([sys.executable, SCRIPT, filename], capture_output=True, text=True)
                self.assertEqual(result.returncode, expected, result.stderr)

    def test_separate_notices(self):
        self.check_notices(NOTICES, 0)

    def test_combined_notice(self):
        self.check_notices([("package/LICENSE", b"".join(content for _, content in NOTICES))], 0)

    def test_nested_notices_do_not_replace_repository_notices(self):
        other = [("vendor/" + name, b"another project's license") for name, _ in NOTICES]
        self.check_notices(NOTICES + other, 0)
        self.check_notices(other + NOTICES, 0)

    def test_nested_notice_does_not_replace_combined_notice(self):
        combined = [("package/LICENSE", b"".join(content for _, content in NOTICES))]
        other = [("package/vendor/LICENSE", b"another project's license")]
        self.check_notices(combined + other, 0)
        self.check_notices(other + combined, 0)

    def test_missing_notice(self):
        for notice in NOTICES:
            self.check_notices([notice], 1)

    def test_incorrect_notices(self):
        self.check_notices([(name, b"another project's license") for name, _ in NOTICES], 1)


if __name__ == "__main__":
    unittest.main()
