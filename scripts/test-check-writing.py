#!/usr/bin/env python3
"""Test leanVM's settings for PolyFun's writing checker.

  python3 -I scripts/test-check-writing.py

It plants one case for each suggestion the checker makes (`W1`, `W6`, `W7`, `S1`, `S5`, `C3`), in Markdown, in a Lean
comment and in a pull request description, and fails unless each is reported. It also checks that clear text gets no
suggestion, that `formal/notes/` gets no history suggestion, that the excluded and non-prose paths are skipped, that
`WRITING.md`'s vocabulary is read, and that the wrapper refuses a checker whose files differ from the pin. It fetches the checker as `scripts/check-writing.py` does.
"""
import importlib.util
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
WRAPPER = ROOT / "scripts" / "check-writing.py"
LONG = " ".join(["the prover reads one more row of the table"] * 4) + "."

PLANTED = {
    "plant.md": "\n\n".join([
        "We leverage the stable prover.",
        "Figure out the size of the stack first.",
        "Use a small field, e.g. the field K.",
        "The verifier doesn't read the hints.",
        f"Then {LONG}",
        "The prover no longer stores the trace.",
        "It returns a zero-knowledge proof of the execution.",
    ]) + "\n",
    "plant.lean": "-- The table previously held both lanes.\ndef x : Nat := 1\n",
    "clean.md": "The verifier rejects a proof that is shorter than its announced size.\n",
    "formal/notes/plan.md": "The proof no longer unfolds the definition.\n",
}
EXPECTED = {
    ("plant.md", "W1"), ("plant.md", "W6"), ("plant.md", "W7"), ("plant.md", "S5"), ("plant.md", "S1"),
    ("plant.md", "C3"), ("plant.lean", "C3"), ("description", "W7"),
}
FINDING = re.compile(r"^(\S+?):\d+: \[(\w+)\]", re.MULTILINE)


def run(args, cwd, stdin=None):
    result = subprocess.run([sys.executable, "-I", str(WRAPPER), *args], cwd=cwd, input=stdin,
                            capture_output=True, text=True)
    if result.returncode != 0:
        sys.exit(f"test-check-writing: {' '.join(args)} exited {result.returncode}: {result.stderr.strip()}")
    return result.stdout


def main():
    failures = []

    spec = importlib.util.spec_from_file_location("leanvm_check_writing", WRAPPER)
    wrapper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(wrapper)
    checker = wrapper.load()

    general, history = checker.avoid_words()
    for word in ("leverage", "zero-knowledge proof"):
        if word not in general:
            failures.append(f"WRITING.md's words to avoid lack {word!r}")
    if "no longer" not in history:
        failures.append("WRITING.md's history words lack 'no longer'")
    for path, checked in [("WRITING.md", True), ("formal/lean_vm/LeanVM/Foo.lean", True),
                          ("bindings/CHANGELOG.md", False), ("bindings/node/npm/linux-x64-gnu/README.md", False),
                          ("crates/lean_xmss/tests/lean_xmss/ethlib/sign/format.md", False),
                          ("crates/verifier/src/lib.rs", False), ("target/polyfun/README.md", False)]:
        if checker.checked_path(path) != checked:
            failures.append(f"{path} is {'skipped' if checked else 'checked'}")

    with tempfile.TemporaryDirectory() as tmp:
        for name, text in PLANTED.items():
            (Path(tmp) / name).parent.mkdir(parents=True, exist_ok=True)
            (Path(tmp) / name).write_text(text, encoding="utf-8")
        out = run(list(PLANTED), tmp)
        out += run(["--stdin", "description"], tmp, stdin="The prover, i.e. the experimental tree, runs.\n")
    found = set(FINDING.findall(out))
    for path, rule in sorted(EXPECTED - found):
        failures.append(f"{path}: no {rule} suggestion")
    for path, rule in sorted(found):
        if path in ("clean.md", "formal/notes/plan.md"):
            failures.append(f"{path}: unexpected {rule} suggestion")

    # A checker edited in place, at the pinned revision, is refused: the wrapper runs the files, not the commit.
    planted = wrapper.CHECKOUT / "scripts" / "check-writing.py"
    original = planted.read_bytes()
    try:
        planted.write_bytes(original + b"\n# planted\n")
        edited = subprocess.run([sys.executable, "-I", str(WRAPPER), "--fetch"], capture_output=True, text=True)
    finally:
        planted.write_bytes(original)
    if edited.returncode != 2 or "differs from the revision" not in edited.stderr:
        failures.append(f"an edited checker gives exit {edited.returncode}: {edited.stderr.strip()!r}")

    if failures:
        print(out, file=sys.stderr)
        sys.exit("test-check-writing: " + "; ".join(failures))
    print(f"test-check-writing: {len(EXPECTED)} planted suggestions found, clear text and skipped paths quiet, "
          "an edited checker refused")


if __name__ == "__main__":
    main()
