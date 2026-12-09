import contextlib
import io
import os
import re
import subprocess
import tempfile
import unittest
import unittest.mock

import affected
from affected import ALL, LEAN, NONE, RUST, SCANS, STATEMENT_SCANS

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROJECTS = affected.lean_groups(os.path.join(ROOT, "formal"))
READERS = RUST | {"statement", "lean_vm"}
# The Lean jobs whose projects require the statement: all but `stack_offsets_x64`, which requires Kraken alone.
STATEMENT_USERS = LEAN - {"stack_offsets_x64"}


def select(*paths):
    with contextlib.redirect_stderr(io.StringIO()):
        return affected.select(paths, PROJECTS)


class LeanTests(unittest.TestCase):
    def test_a_project_selects_the_projects_that_require_it(self):
        cases = {
            "formal/Statement/Theorems.lean": STATEMENT_USERS,
            "formal/common/Common.lean": {"common", "lean_xmss", "lean_sphincs", "lean_da", "lean_vm"},
            "formal/lean_xmss/XmssSecurity.lean": {"lean_xmss", "lean_vm"},
            "formal/lean_sphincs/Sphincs.lean": {"lean_sphincs", "lean_vm"},
            "formal/lean_da/LeanDa.lean": {"lean_da", "lean_vm"},
            "formal/lean_vm/LeanVM/Cli/GuestCase.lean": {"lean_vm"},
            "formal/elf/Elf.lean": {"sig_asm"},
            "formal/lean_sig_asm/rustc/build.sh": {"sig_asm"},
            "formal/stack_offsets_x64/StackOffsetsX64/Body.lean": {"stack_offsets_x64"},
            "formal/stack_offsets_x64/replay/replay.sh": {"stack_offsets_x64"},
        }
        for path, groups in cases.items():
            self.assertEqual(select(path), groups, path)

    def test_a_shared_file_selects_every_lean_job(self):
        for path in ("formal/tools/escape-scan.py", "formal/check-all.sh", "formal/lake-build.py",
                     "formal/lakefile.lean", "formal/lake-manifest.json", "formal/lean-toolchain"):
            self.assertEqual(select(path), LEAN, path)

    def test_a_lakefile_or_a_statement_file_selects_the_scans(self):
        self.assertEqual(select("formal/lean_xmss/lakefile.toml"), {"lean_xmss", "lean_vm"} | SCANS)
        self.assertEqual(select("formal/lean_da/lake-manifest.json"), {"lean_da", "lean_vm"} | SCANS)
        self.assertEqual(select("formal/lean_vm/LeanVM/Arithmetization/Statement.lean"), {"lean_vm"} | STATEMENT_SCANS)
        self.assertEqual(select("formal/lean_vm/lakefile.lean"), {"lean_vm"} | SCANS)
        self.assertEqual(select(".github/CODEOWNERS"), STATEMENT_SCANS)

    def test_the_rust_reads_these_lean_files(self):
        self.assertEqual(select("formal/Statement/LeanVmVerifier.lean"), STATEMENT_USERS | RUST)
        self.assertEqual(select("formal/lean_vm/scripts/guest-export/src/main.rs"), {"lean_vm", "statement"})

    def test_every_lean_file_that_the_rust_names_selects_rust(self):
        lean = re.compile(r'"((?:formal/)?[\w./-]+\.lean)"')
        for directory in ("crates", "bench"):
            for dirpath, _, filenames in os.walk(os.path.join(ROOT, directory)):
                for name in filenames:
                    if name.endswith(".rs"):
                        with open(os.path.join(dirpath, name), encoding="utf-8") as f:
                            for path in lean.findall(f.read()):
                                path = path if path.startswith("formal/") else "formal/" + path
                                self.assertIn("rust", select(path), f"{path}, named in {name}")

    def test_a_project_without_a_group_selects_everything(self):
        with tempfile.TemporaryDirectory() as formal:
            for project, require in (("Statement", ""), ("new", '[[require]]\nname = "s"\npath = "../Statement"\n')):
                os.mkdir(os.path.join(formal, project))
                with open(os.path.join(formal, project, "lakefile.toml"), "w") as f:
                    f.write(require)
            projects = affected.lean_groups(formal)
        self.assertIsNone(affected.classify("formal/Statement/Theorems.lean", projects))
        self.assertIsNone(affected.classify("formal/new/New.lean", projects))


class RustTests(unittest.TestCase):
    def test_the_rust_selects_its_readers(self):
        for path in ("crates/aggregation/src/lib.rs", "crates/zkdsl_compiler/zkDSL.md", "guests/lean_ethereum.py",
                     "Cargo.toml", "Cargo.lock", ".cargo/config.toml"):
            self.assertEqual(select(path), READERS, path)
        self.assertEqual(select("crates/keccak256/src/lib.rs"), READERS | {"sig_asm"})
        self.assertEqual(select("bench/src/main.rs"), RUST)
        self.assertEqual(select("scripts/tier-rustc"), RUST)

    def test_the_assembly_check_selects_sig_asm(self):
        self.assertEqual(select(".github/actions/proved-assembly/action.yml"), {"sig_asm"})


class OtherTests(unittest.TestCase):
    def test_documentation_selects_nothing(self):
        self.assertEqual(select("README.md", "AGENTS.md", "doc/leanvm/main.tex", "formal/README.md",
                                "formal/lean_vm/README.md", "formal/notes/kernel-cost.md", "bindings/README.md",
                                ".agents/skills/review-pr/SKILL.md", ".github/workflows/doc.yml"), NONE)

    def test_an_empty_diff_selects_nothing(self):
        self.assertEqual(select(), NONE)

    def test_an_unknown_path_selects_everything(self):
        self.assertEqual(select("README.md", "newdir/file"), ALL)
        self.assertEqual(select("formal/newproject/New.lean"), ALL)

    def test_the_gate_selects_everything(self):
        for path in (".github/scripts/affected.py", ".github/scripts/test_affected.py",
                     ".github/workflows/changes.yml", ".github/workflows/lean.yml", ".github/workflows/rust.yml",
                     ".github/workflows/bench.yml", ".github/workflows/sig-asm-proofs.yml",
                     ".github/workflows/stack-offsets-x64-proofs.yml"):
            self.assertEqual(select(path), ALL, path)

    def test_no_diff_selects_everything(self):
        self.assertEqual(affected.select(None, PROJECTS), ALL)

    def test_only_a_pull_request_is_filtered(self):
        environ = dict(os.environ, GITHUB_EVENT_NAME="push")
        with unittest.mock.patch.dict(os.environ, environ), contextlib.redirect_stderr(io.StringIO()):
            self.assertIsNone(affected.changed([]))

    def test_every_tracked_file_has_a_rule(self):
        files = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True).stdout
        unknown = [path for path in files.decode().split("\0")
                   if path and affected.classify(path, PROJECTS) is None]
        self.assertEqual(unknown, [], "add a rule to .github/scripts/affected.py")


if __name__ == "__main__":
    unittest.main()
