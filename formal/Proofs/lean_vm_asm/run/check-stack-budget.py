#!/usr/bin/env python3
"""Read VM ABI budgets from Lean and check the documented copies, by name."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

PROJECT = Path(__file__).resolve().parents[1]


def lean_budgets(archs=("x64", "arm")):
    names = {"ctx_words": "ctxWords", "work_words": "workWords"}
    if "x64" in archs:
        names["stack_x64"] = "leanvmStackSizeX64"
    if "arm" in archs:
        names["stack_arm"] = "Arm.stackSize"
    with tempfile.TemporaryDirectory() as tmp:
        lean = Path(tmp) / "Budget.lean"
        imports = "import Bridge.VmAsm.Statement.Sizes\n"
        if "arm" in archs:
            imports += "import Bridge.VmAsm.Statement.Arm\n"
        evals = "".join(f"#eval VmAsm.Statement.{name}\n" for name in names.values())
        lean.write_text(imports + evals)
        res = subprocess.run(
            ["lake", "env", "lean", "-j1", "-s", "32768", str(lean)], cwd=PROJECT, text=True, stdout=subprocess.PIPE)
        if res.returncode != 0:
            raise SystemExit(res.stdout)
    return dict(zip(names, map(int, res.stdout.split()), strict=True))


def check_docs(path, budgets):
    text = path.read_text().replace(",", "")
    for key, pattern in (
        ("stack_x64", r"\b(\d+) bytes on `x86_64`"),
        ("stack_arm", r"\b(\d+) bytes on `aarch64`"),
        ("work_words", r"\b(\d+) 64-bit words of working area"),
        ("work_bytes", r"64-bit words of working area \((\d+) bytes\)"),
    ):
        found = [int(x) for x in re.findall(pattern, text)]
        expected = budgets[key]
        if found != [expected]:
            raise SystemExit(f"{path}: {key} must appear once with Lean value {expected}; found {found}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bindings", type=Path, default=PROJECT.parents[2] / "bindings")
    parser.add_argument("--json", type=Path, help="also write evaluated budgets for the live snapshot")
    args = parser.parse_args()
    budgets = lean_budgets()
    budgets["work_bytes"] = budgets["work_words"] * 8
    check_docs(args.bindings / "README.md", budgets)
    if args.json:
        args.json.write_text(json.dumps(budgets))
    print(f"VM budgets: {budgets['stack_x64']} bytes x86-64, {budgets['stack_arm']} bytes AArch64, "
          f"{budgets['work_words']} working words ({budgets['work_bytes']} bytes)")


if __name__ == "__main__":
    main()
