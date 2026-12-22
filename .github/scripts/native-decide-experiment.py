#!/usr/bin/env python3
"""Switch explicit kernel decisions in a disposable CI checkout, never in the proof gate's artifacts."""

import argparse
import re
import runpy
from pathlib import Path


FORMAL = Path(__file__).resolve().parents[2] / "formal"
DECIDE = re.compile(r"\bdecide[ \t]+\+kernel\b")
LITERAL = re.compile(r'r(#*)".*?"\1|"(?:\\.|[^"\\])*"|«[^»]*»', re.S)
AXIOM_GUARD = re.compile(
    r"^(?:/--(?:(?!-/)[\s\S])*-/[ \t]*\n)?"
    r"#guard_msgs\b[^\n]*\bin[ \t]*\n[ \t]*#print axioms\b[^\n]*",
    re.M,
)
TRY_NATIVE = '(first | decide +native; trace "nd-experiment: native {site}" | decide +kernel; trace "nd-experiment: kernel {site}")'
META = {
    "Proofs/elf/Elf/Arm/BinaryTest.lean": (
        "Bridge.Elf.Arm.BinaryBridge", "Bridge.Elf.Binary.DecodeArm", "Bridge.Elf.Binary.Elf64", "Kraken.AArch64.Syntax",
    ),
    "Proofs/elf/Elf/X64/BinaryTest.lean": (
        "Bridge.Elf.X64.BinaryBridge", "Bridge.Elf.Binary.DecodeX64", "Bridge.Elf.Binary.Elf64", "Kraken.X64.Syntax",
    ),
    "Proofs/lean_sig_asm/Native/Keccak/Kat.lean": ("Spec.Keccak",),
}


def rewrite(paths: list[str]) -> None:
    lexer = runpy.run_path(str(FORMAL / "tools/escape-scan.py"))
    strip_comments, blank = lexer["strip_comments"], lexer["blank"]
    sites = guards = files = 0
    for project in paths:
        for path in (FORMAL / project).rglob("*.lean"):
            rel = path.relative_to(FORMAL)
            if any(part in {".lake", "target"} for part in rel.parts):
                continue
            old = path.read_text()
            text = old
            if "+kernel" in text:
                code = LITERAL.sub(lambda m: blank(m[0]), strip_comments(text))
                for match in reversed(list(DECIDE.finditer(code))):
                    start, end = match.span()
                    line = old.count("\n", 0, start) + 1
                    column = start - old.rfind("\n", 0, start)
                    tactic = TRY_NATIVE.format(site=f"{rel}:{line}:{column}")
                    text = text[:start] + tactic + text[end:]
                    sites += 1
                if imports := META.get(rel.as_posix()):
                    text = re.sub(r"^public import [^\n]+", lambda m: m[0] + "".join(
                        "\npublic meta import " + name for name in imports), text, count=1, flags=re.M)
            if "#print axioms" in text:
                text, count = AXIOM_GUARD.subn(lambda m: blank(m[0]), text)
                guards += count
            if text != old:
                path.write_text(text)
                files += 1
    if not sites:
        raise SystemExit("No kernel decisions switched")
    print(f"Native experiment: {sites} sites in {files} files; omitted {guards} in-source axiom guards")


def patch_formalization_gate() -> None:
    path = FORMAL / "check-all.sh"
    text = path.read_text()
    # Scan pristine generated sources before changing them, and transform after the early build finishes.
    rescan = '  bg "Spec, Proofs/lean_vm: forbid proof escapes, the generated files included" rescan Spec Proofs/lean_vm'
    build = '  early_wait\n  # Fails on any warning and on an axiom footprint'
    axioms = '  axioms Proofs/lean_vm LeanVM $pins'
    for anchor, replacement in (
        (rescan, "  rescan Spec Proofs/lean_vm"),
        (build, '  early_wait\n  python3 -I ../.github/scripts/native-decide-experiment.py Proofs/lean_vm\n'
                + "  # Fails on any warning and on an axiom footprint"),
        (axioms, '  step "Native timing only: skip the standard-axiom footprint"'),
    ):
        if text.count(anchor) != 1:
            raise SystemExit(f"Formalization experiment lost its gate anchor: {anchor}")
        text = text.replace(anchor, replacement)
    path.write_text(text)
    # Lake's quiet mode hides successful tactic traces. Keep the scheduler unchanged.
    driver = FORMAL / "lake-build.py"
    source = driver.read_text()
    quiet = '"build", "-q", *opts.targets]'
    if source.count(quiet) != 1:
        raise SystemExit("Formalization experiment lost its Lake logging anchor")
    driver.write_text(source.replace(quiet, '"build", *opts.targets]'))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("projects", nargs="+", choices=["vm-gate", "Proofs/lean_vm", "Proofs/elf", "Proofs/lean_sig_asm", "Proofs/lean_vm_asm"])
    args = parser.parse_args()
    if args.projects == ["vm-gate"]:
        patch_formalization_gate()
    else:
        rewrite(args.projects)
