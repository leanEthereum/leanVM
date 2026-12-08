#!/usr/bin/env python3
"""Prints the runner's CPU and whether it has each extension of the chip that SDE runs as, and writes
`missing=<the extensions it lacks>` for `$GITHUB_OUTPUT`.

  RUSTFLAGS='-C target-cpu=sapphirerapids' python3 -I .github/scripts/sde-host.py [CPUINFO]

`rust.yml`'s `test-x86-lanes` runs it before the tests. The extensions are those of the AVX-512, VPCLMULQDQ, GFNI and
VAES families that the chip of `RUSTFLAGS`' `target-cpu` has (`rustc --print cfg`) and that the workspace's code names,
in a `target_feature` or an `is_x86_feature_detected!`. The chip's count whether `RUSTFLAGS` enables them or not, as SDE
runs as the chip; one that the code never names, such as AVX512-FP16, does not slow it. CPUINFO, `/proc/cpuinfo` by
default, lets a test stand in another CPU.
"""

import os
import re
import subprocess
import sys

FAMILIES = re.compile(r"avx512\w+|vpclmulqdq|gfni|vaes")
# The code's names for the extensions it uses: `target_feature = "..."`, `enable = "..."`,
# `is_x86_feature_detected!("...")`.
NAMED = re.compile(r'(?:target_feature\s*=|enable\s*=|is_x86_feature_detected!\()\s*"([^"]+)"')
# Linux's flag in `/proc/cpuinfo` for each of rustc's names that it spells otherwise.
CPUINFO_FLAG = {
    "avx512bf16": "avx512_bf16",
    "avx512bitalg": "avx512_bitalg",
    "avx512fp16": "avx512_fp16",
    "avx512vbmi2": "avx512_vbmi2",
    "avx512vnni": "avx512_vnni",
    "avx512vp2intersect": "avx512_vp2intersect",
    "avx512vpopcntdq": "avx512_vpopcntdq",
}


def chip(rustflags):
    """The target features of the chip that `rustflags` names (`target-cpu`)."""
    cpu = re.findall(r"target-cpu=(\S+)", rustflags)
    if not cpu:
        sys.exit("RUSTFLAGS names no target-cpu")
    cfg = subprocess.run(["rustc", "--print", "cfg", "--target", "x86_64-unknown-linux-gnu", f"-Ctarget-cpu={cpu[-1]}"],
                         capture_output=True, text=True, check=True).stdout
    return set(re.findall(r'^target_feature="([^"]+)"$', cfg, re.M))


def named(root):
    """The target features that the Rust of `crates` and `guests` names."""
    names = set()
    for directory in ("crates", "guests"):
        for dirpath, _, filenames in os.walk(os.path.join(root, directory)):
            for filename in filenames:
                if filename.endswith(".rs"):
                    with open(os.path.join(dirpath, filename), encoding="utf-8") as f:
                        for match in NAMED.findall(f.read()):
                            names.update(name.strip().lstrip("+") for name in match.split(","))
    return names


def main(argv):
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    with open(argv[0] if argv else "/proc/cpuinfo", encoding="utf-8") as f:
        cpuinfo = f.read()
    model = re.search(r"^model name\s*:\s*(.*)$", cpuinfo, re.M)
    flags = re.search(r"^flags\s*:\s*(.*)$", cpuinfo, re.M)
    flags = set(flags[1].split()) if flags else set()
    print(f"CPU: {model[1] if model else 'unknown'}", file=sys.stderr)
    missing = []
    for feature in sorted(chip(os.environ.get("RUSTFLAGS", "")) & named(root)):
        if FAMILIES.fullmatch(feature):
            has = CPUINFO_FLAG.get(feature, feature) in flags
            print(f"{feature}: {'yes' if has else 'no'}", file=sys.stderr)
            if not has:
                missing.append(feature)
    print(f"missing={' '.join(missing)}")


if __name__ == "__main__":
    main(sys.argv[1:])
