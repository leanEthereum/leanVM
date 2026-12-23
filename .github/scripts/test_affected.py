import contextlib
import io
import os
import re
import subprocess
import tempfile
import unittest
import unittest.mock

import affected
from affected import ALL, LEAN, NONE, RUST, SCANS

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEPENDENTS = affected.dependents(ROOT)
READERS = RUST | {"statement", "lean_vm", "vm_asm"}


def select(*paths):
    with contextlib.redirect_stderr(io.StringIO()):
        return affected.select(paths, DEPENDENTS)


class LeanTests(unittest.TestCase):
    def test_a_project_selects_the_projects_that_require_it(self):
        cases = {
            "formal/Spec/LeanIsa.lean": LEAN | RUST,
            "formal/Security/Theorems.lean": LEAN - {"sig_asm"},
            "formal/Proofs/common/Common.lean": {"common", "lean_vm", "vm_asm"},
            "formal/Proofs/fast/Fast/Keccak.lean": LEAN | RUST,
            "formal/Proofs/lean_vm/LeanVM/Cli/GuestCase.lean": {"lean_vm", "vm_asm"},
            "formal/Proofs/elf/Elf.lean": {"sig_asm", "vm_asm"},
            "formal/Bridge/SphincsAsm/Statement/X64.lean": {"sig_asm", "vm_asm"} | SCANS,
            "formal/Bridge/rustc/build.sh": {"sig_asm", "vm_asm"},
            "formal/Proofs/lean_sig_asm/NativeRustcX64/Mem/Memcpy.lean": {"sig_asm", "vm_asm"},
            "formal/Proofs/lean_vm_asm/NativeVm/Equiv/Verify.lean": {"vm_asm"},
            "formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh": {"lean_vm", "vm_asm"},
        }
        for path, groups in cases.items():
            self.assertEqual(select(path), groups, path)

    def test_a_shared_file_selects_every_lean_job(self):
        for path in ("formal/tools/escape-scan.py", "formal/check-all.sh", "formal/lake-build.py",
                     "formal/lakefile.lean", "formal/lake-manifest.json", "formal/lean-toolchain"):
            self.assertEqual(select(path), LEAN, path)

    def test_a_lakefile_or_a_statement_file_selects_the_scans(self):
        self.assertEqual(select("formal/Proofs/common/lakefile.toml"), {"common", "lean_vm"} | SCANS)
        self.assertEqual(select("formal/Proofs/common/lake-manifest.json"), {"common", "lean_vm"} | SCANS)
        self.assertEqual(select("formal/Proofs/lean_vm/LeanVM/Arithmetization/Statement.lean"), {"lean_vm"} | SCANS)
        self.assertEqual(select("formal/Proofs/lean_vm/lakefile.lean"), READERS | SCANS)

    def test_the_rust_reads_these_lean_files(self):
        self.assertEqual(select("formal/Spec/Verifier/Parameters.lean"), LEAN | RUST)
        self.assertEqual(select("formal/Spec/Prover/Run.lean"), LEAN | RUST)
        self.assertEqual(select("formal/Proofs/lean_vm/scripts/guest-export/src/main.rs"), READERS)

    def test_what_the_compiled_guest_is_compiled_from_selects_its_readers(self):
        for path in ("formal/Proofs/lean_vm/LeanVM/Compiler/Text.lean", "formal/Proofs/lean_vm/LeanVM/Dsl/Builder.lean",
                     "formal/Proofs/lean_vm/LeanVM/Guest/Program/LeanXmss.lean",
                     "formal/Proofs/lean_vm/cli/GuestArtifact.lean", "formal/Proofs/lean_vm/scripts/guest-artifact",
                     "formal/Proofs/fast/Fast/Keccak.lean", "formal/Spec/Keccak.lean"):
            self.assertLessEqual(READERS, select(path), path)
        self.assertEqual(select("formal/Proofs/lean_vm/lakefile.toml"), READERS | SCANS)
        self.assertEqual(select("formal/Proofs/lean_vm/LeanVM/Guest/Memory.lean"), {"lean_vm", "vm_asm"})

    def test_every_input_of_the_compiled_guest_selects_its_readers(self):
        # `crates/aggregation/build.rs` rebuilds the compiled guest when one of these changes; CI compiles it in the
        # Rust jobs' `guest-artifact` job.
        with open(os.path.join(ROOT, "crates/aggregation/build.rs"), encoding="utf-8") as f:
            inputs = re.search(r"const INPUTS: &\[&str\] = &\[(.*?)\];", f.read(), re.S)[1]
        for path in re.findall(r'"([^"]+)"', inputs):
            if os.path.isdir(os.path.join(ROOT, path)):
                path = next(os.path.relpath(os.path.join(d, n), ROOT) for d, _, ns in os.walk(os.path.join(ROOT, path))
                            for n in ns)
            self.assertLessEqual(READERS, select(path), path)
        # and the Lean modules it is compiled by (`lean_sources`)
        todo, seen = ["formal/Proofs/lean_vm/cli/GuestArtifact.lean"], set()
        while todo:
            path = todo.pop()
            if path in seen or not os.path.isfile(os.path.join(ROOT, path)):
                continue
            seen.add(path)
            if "/Guest/Data/" not in path:  # written by `guest-artifact`, never committed
                self.assertLessEqual(READERS, select(path), path)
            with open(os.path.join(ROOT, path), encoding="utf-8") as f:
                for module in re.findall(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", f.read(), re.M):
                    todo += [f"formal/{package}{module.replace('.', '/')}.lean"
                             for package in ("", "Proofs/fast/", "Proofs/common/", "Proofs/lean_vm/")]
        self.assertGreater(len(seen), 50)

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
            for project, require in (("Spec", ""), ("Security", '[[require]]\nname = "spec"\npath = "../Spec"\n'),
                                     ("Proofs/new", '[[require]]\nname = "s"\npath = "../../Security"\n')):
                os.makedirs(os.path.join(formal, project))
                with open(os.path.join(formal, project, "lakefile.toml"), "w") as f:
                    f.write(require)
            maps = dict(DEPENDENTS, project=affected.lean_groups(formal))
        self.assertIsNone(affected.classify("formal/Spec/LeanIsa.lean", maps))
        self.assertIsNone(affected.classify("formal/Security/Theorems.lean", maps))
        self.assertIsNone(affected.classify("formal/Proofs/new/New.lean", maps))


class RustTests(unittest.TestCase):
    def test_the_rust_selects_its_readers(self):
        for path in ("crates/aggregation/src/lib.rs", "crates/zkdsl/zkDSL.md", "guests/lean_ethereum.digest"):
            self.assertEqual(select(path), READERS, path)
        self.assertEqual(select("crates/keccak256/src/lib.rs"), READERS | {"sig_asm"})
        self.assertEqual(select("crates/lean_sphincs/tests/lean_sphincs/known_answer.hex"), READERS | {"sig_asm"})
        self.assertEqual(
            select("crates/lean_sphincs/tests/lean_sphincs/known_answer_rejects.hex"), READERS | {"sig_asm"}
        )
        self.assertEqual(select("crates/lean_xmss/tests/lean_xmss/known_answer.hex"), READERS | {"sig_asm"})
        self.assertEqual(select("crates/lean_xmss/tests/lean_xmss/known_answer_rejects.hex"), READERS | {"sig_asm"})
        self.assertEqual(select("bench/src/main.rs"), RUST)
        self.assertEqual(select("scripts/tier-rustc"), RUST)


class WorkflowTests(unittest.TestCase):
    def test_a_workflow_selects_its_own_jobs(self):
        self.assertEqual(select(".github/workflows/rust.yml"), {"rust"})
        self.assertEqual(select(".github/workflows/lean.yml"), LEAN)
        self.assertEqual(select(".github/workflows/bench.yml"), {"bench"})

    def test_what_a_job_calls_selects_that_job(self):
        self.assertEqual(select(".github/workflows/sig-asm-proofs.yml"), {"sig_asm"})
        self.assertEqual(select(".github/workflows/vm-asm-proofs.yml"), {"vm_asm"})
        self.assertEqual(select(".github/actions/proved-assembly/action.yml"), {"sig_asm"})

    def test_the_selection_selects_everything(self):
        for path in (".github/scripts/affected.py", ".github/scripts/test_affected.py",
                     ".github/workflows/changes.yml"):
            self.assertEqual(select(path), ALL, path)

    def test_every_group_that_a_workflow_reads_exists(self):
        for path, groups in DEPENDENTS["github"].items():
            self.assertLessEqual(groups or NONE, ALL, path)

    def test_every_file_of_github_is_reached_or_selects_everything(self):
        # `test_affected.py` is reached by no workflow, but its own rule selects every group.
        for path, groups in DEPENDENTS["github"].items():
            if groups is None:
                self.assertEqual(select(".github/" + path), ALL, path)

    def test_a_reusable_workflow_takes_the_groups_of_its_callers_only(self):
        files = {
            "workflows/caller.yml": "on: push\njobs:\n  changes:\n    uses: ./.github/workflows/changes.yml\n"
                                    "  a:\n    if: needs.changes.outputs.rust != 'false'\n    runs-on: x\n"
                                    "    steps:\n      - uses: ./.github/actions/composite\n"
                                    "  b:\n    # needs.changes.outputs.bench\n"
                                    "    if: needs.changes.outputs.lean_vm != 'false'\n"
                                    "    uses: ./.github/workflows/called.yml\n"
                                    "  summary:\n    needs: a\n    runs-on: x\n"
                                    "    steps:\n      - run: sh .github/scripts/summary.sh\n",
            "workflows/called.yml": "on: workflow_call\njobs:\n  c:\n    uses: ./.github/workflows/nested.yml\n",
            "workflows/nested.yml": "on: workflow_call\njobs:\n  d:\n    steps:\n"
                                    "      - uses: ./.github/actions/check\n"
                                    "      - run: python3 .github/scripts/run.py\n",
            "workflows/other.yml": "on: push\njobs:\n  e:\n    runs-on: x\n"
                                   "    steps:\n      - run: sh .github/scripts/plain.sh\n",
            "actions/check/action.yml": "",
            # A composite action's helper, and the helper's own helper.
            "actions/composite/action.yml": "runs:\n  using: composite\n  steps:\n"
                                            "    - run: python3 .github/scripts/helper.py\n      shell: bash\n",
            "scripts/helper.py": "import subprocess\nsubprocess.run(['sh', '.github/scripts/deeper.sh'])\n",
            "scripts/deeper.sh": "",
            "scripts/run.py": "",
            "scripts/plain.sh": "",
            "scripts/summary.sh": "",
            # Named by no workflow, or only in a comment: no file reaches it.
            "scripts/orphan.py": "",
            "scripts/commented.py": "",
            "scripts/mentions.py": "# .github/scripts/commented.py\n",
        }
        with tempfile.TemporaryDirectory() as github:
            for name, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(github, name)), exist_ok=True)
                with open(os.path.join(github, name), "w") as f:
                    f.write(text)
            groups = affected.github_groups(github)
        self.assertEqual(groups, {
            "workflows/caller.yml": {"rust", "lean_vm"},
            "workflows/called.yml": {"lean_vm"},
            "workflows/nested.yml": {"lean_vm"},
            "workflows/other.yml": NONE,
            "actions/check": {"lean_vm"},
            "actions/composite": {"rust"},
            "scripts/helper.py": {"rust"},
            "scripts/deeper.sh": {"rust"},
            "scripts/run.py": {"lean_vm"},
            "scripts/plain.sh": NONE,
            "scripts/summary.sh": {"rust", "lean_vm"},
            "scripts/orphan.py": None,
            "scripts/commented.py": None,
            "scripts/mentions.py": None,
        })
        maps = dict(DEPENDENTS, github=groups)
        self.assertIsNone(affected.classify(".github/scripts/orphan.py", maps))


class OtherTests(unittest.TestCase):
    def test_documentation_selects_nothing(self):
        self.assertEqual(select("README.md", "AGENTS.md", "doc/leanvm/main.tex", "formal/README.md",
                                "formal/Proofs/lean_vm/README.md", "formal/LIMITATIONS.md", "bindings/RELEASING.md",
                                ".agents/skills/review-pr/SKILL.md", ".github/workflows/doc.yml"), NONE)

    def test_what_the_sig_asm_job_reads_selects_it(self):
        for path in ("formal/Proofs/lean_sig_asm/TCB.md", "bindings/go/sphincs.go", "bindings/zig/include/lean_pq_native.h"):
            self.assertEqual(select(path), {"sig_asm"}, path)
        self.assertEqual(select("bindings/python/src/lib.rs"), NONE)

    def test_what_the_vm_asm_job_reads_selects_it(self):
        self.assertEqual(select("formal/Proofs/lean_vm_asm/TCB.md"), {"vm_asm"})
        for path in ("bindings/README.md", "bindings/Cargo.lock", "bindings/.cargo/config.toml",
                     "bindings/native/src/lib.rs", "bindings/rust/src/aggregate.rs",
                     "bindings/proved_sphincs/build.rs", "bindings/proved_vm/build.rs",
                     "bindings/proved_build/src/lib.rs"):
            self.assertEqual(select(path), {"sig_asm", "vm_asm"}, path)

    def test_an_empty_diff_selects_nothing(self):
        self.assertEqual(select(), NONE)

    def test_an_unknown_path_selects_everything(self):
        self.assertEqual(select("README.md", "newdir/file"), ALL)
        self.assertEqual(select("formal/newproject/New.lean"), ALL)
        self.assertEqual(select("formal/Proofs/newproject/New.lean"), ALL)

    def test_no_diff_selects_everything(self):
        self.assertEqual(affected.select(None, DEPENDENTS), ALL)

    def test_only_a_pull_request_is_filtered(self):
        environ = dict(os.environ, GITHUB_EVENT_NAME="push")
        with unittest.mock.patch.dict(os.environ, environ), contextlib.redirect_stderr(io.StringIO()):
            self.assertIsNone(affected.changed([]))

    def test_every_tracked_file_has_a_rule(self):
        files = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True).stdout
        unknown = [path for path in files.decode().split("\0")
                   if path and affected.classify(path, DEPENDENTS) is None]
        self.assertEqual(unknown, [], "add a rule to .github/scripts/affected.py")


if __name__ == "__main__":
    unittest.main()
