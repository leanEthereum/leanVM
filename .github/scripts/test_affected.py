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
DEPENDENTS = affected.dependents(ROOT)
READERS = RUST | {"statement", "lean_vm"}
# The Lean jobs whose projects require the statement: all but `stack_offsets_x64`, which requires Kraken alone.
STATEMENT_USERS = LEAN - {"stack_offsets_x64"}


def select(*paths):
    with contextlib.redirect_stderr(io.StringIO()):
        return affected.select(paths, DEPENDENTS)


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

    def test_the_kraken_pin_selects_stack_offsets_x64_and_the_lakefile_scans(self):
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            path = "formal/stack_offsets_x64/" + name
            self.assertEqual(select(path), {"stack_offsets_x64"} | SCANS, path)
        # It runs no statement scan, so the statements and their owners do not select it, except the statement files
        # that its check of the copied specification of `stack_offsets` builds.
        for path in (".github/CODEOWNERS", "formal/lean_vm/LeanVM/Arithmetization/Statement.lean",
                     "formal/Statement/Theorems.lean"):
            self.assertNotIn("stack_offsets_x64", select(path), path)

    def test_the_statement_files_that_stack_offsets_x64_builds_select_it(self):
        # The modules that `Statement.Keccak` and `Statement.Verifier.Layout` import, read from their headers: a new
        # import that the rule does not list fails here.
        modules, todo = set(), ["Statement.Keccak", "Statement.Verifier.Layout"]
        while todo:
            module = todo.pop()
            if module in modules:
                continue
            modules.add(module)
            with open(os.path.join(ROOT, "formal", *module.split(".")) + ".lean", encoding="utf-8") as f:
                todo += re.findall(r"^(?:public )?import (Statement\.[\w.]+)", f.read(), re.M)
        for module in modules:
            path = "formal/" + module.replace(".", "/") + ".lean"
            self.assertIn("stack_offsets_x64", select(path), path)
        self.assertEqual(select("formal/Statement/Keccak.lean"), STATEMENT_USERS | {"stack_offsets_x64"})

    def test_the_scans_are_the_gated_jobs_that_run_them(self):
        # A job of a workflow that `lean.yml` calls takes its caller's groups; a job that reads no group runs on every
        # run and selects nothing.
        def readers(scanner):
            groups = set()
            for name, called in DEPENDENTS["github"].items():
                if not name.startswith("workflows/"):
                    continue
                with open(os.path.join(ROOT, ".github", name), encoding="utf-8") as f:
                    head, _, body = affected.uncommented(f.read()).partition("\njobs:\n")
                for job in affected.JOB.split(body)[1:]:
                    if scanner in job:
                        groups |= set(affected.OUTPUT.findall(job)) or (called if "workflow_call" in head else set())
            return groups
        self.assertEqual(readers("formal/tools/lakefile-scan.py"), SCANS)
        self.assertEqual(readers("formal/tools/statement-scan.py"), STATEMENT_SCANS)
        self.assertEqual(readers("formal/tools/spec-copy-scan.py"), {"stack_offsets_x64"})
        self.assertEqual(readers("formal/tools/spec-copy-check.sh"), {"stack_offsets_x64"})

    def test_the_rust_reads_these_lean_files(self):
        self.assertEqual(select("formal/Statement/LeanVmVerifier.lean"), STATEMENT_USERS | RUST | {"stack_offsets_x64"})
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
            maps = dict(DEPENDENTS, project=affected.lean_groups(formal))
        self.assertIsNone(affected.classify("formal/Statement/Theorems.lean", maps))
        self.assertIsNone(affected.classify("formal/new/New.lean", maps))


class RustTests(unittest.TestCase):
    def test_the_rust_selects_its_readers(self):
        for path in ("crates/aggregation/src/lib.rs", "crates/zkdsl_compiler/zkDSL.md", "guests/lean_ethereum.py"):
            self.assertEqual(select(path), READERS, path)
        self.assertEqual(select("crates/keccak256/src/lib.rs"), READERS | {"sig_asm"})
        self.assertEqual(
            select("crates/lean_sphincs/tests/lean_sphincs/known_answer.hex"), READERS | {"sig_asm", "lean_sphincs"}
        )
        self.assertEqual(
            select("crates/lean_sphincs/tests/lean_sphincs/known_answer_rejects.hex"), READERS | {"sig_asm"}
        )
        self.assertEqual(select("crates/lean_xmss/tests/lean_xmss/known_answer.hex"), READERS | {"lean_sphincs"})
        self.assertEqual(select("bench/src/main.rs"), RUST)
        self.assertEqual(select("scripts/tier-rustc"), RUST)


class WorkflowTests(unittest.TestCase):
    def test_a_workflow_selects_its_own_jobs(self):
        self.assertEqual(select(".github/workflows/rust.yml"), {"rust"})
        self.assertEqual(select(".github/workflows/lean.yml"), LEAN)
        self.assertEqual(select(".github/workflows/bench.yml"), {"bench"})

    def test_what_a_job_calls_selects_that_job(self):
        self.assertEqual(select(".github/workflows/sig-asm-proofs.yml"), {"sig_asm"})
        self.assertEqual(select(".github/workflows/stack-offsets-x64-proofs.yml"), {"stack_offsets_x64"})
        self.assertEqual(select(".github/actions/proved-assembly/action.yml"), {"sig_asm"})
        self.assertEqual(select(".github/scripts/sde-host.py"), {"rust"})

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
                                "formal/lean_vm/README.md", "formal/notes/kernel-cost.md", "bindings/RELEASING.md",
                                ".agents/skills/review-pr/SKILL.md", ".github/workflows/doc.yml"), NONE)

    def test_what_the_sig_asm_job_reads_selects_it(self):
        for path in ("formal/lean_sig_asm/TCB.md", "bindings/README.md", "bindings/Cargo.lock",
                     "bindings/.cargo/config.toml", "bindings/native/src/lib.rs", "bindings/proved_sphincs/build.rs",
                     "bindings/go/sphincs.go", "bindings/zig/include/lean_pq_native.h"):
            self.assertEqual(select(path), {"sig_asm"}, path)
        self.assertEqual(select("bindings/python/src/lib.rs"), NONE)

    def test_an_empty_diff_selects_nothing(self):
        self.assertEqual(select(), NONE)

    def test_an_unknown_path_selects_everything(self):
        self.assertEqual(select("README.md", "newdir/file"), ALL)
        self.assertEqual(select("formal/newproject/New.lean"), ALL)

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
