#!/usr/bin/env python3
"""Lists the prover's panic sites and how often the coverage run reached each.

Usage: panic_sites.py <export.json>, the output of `llvm-cov export -format=text`. Writes panic-sites.tsv next to it.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CRATES = ["aggregation", "isa", "verifier", "claims", "lean_da", "lean_xmss", "lean_sphincs", "keccak256",
          "fiat_shamir_prover", "stable_prover", "experimental_prover"]
SITE = re.compile(r"panic!\(|\.unwrap\(\)|\.expect\(|assert(_eq|_ne)?!\(|unreachable!\(")


def sites():
    for crate in CRATES:
        for path in sorted((ROOT / "crates" / crate).glob("**/src/**/*.rs")):
            if "/target/" in str(path):
                continue
            for n, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
                if line.lstrip().startswith("#[cfg(test)]"):
                    break
                if SITE.search(line):
                    yield path.resolve(), n


def line_hits(export_path: str) -> dict[Path, dict[int, int]]:
    """Per file, the execution count at the start of each line that has a counted segment."""
    data = json.loads(Path(export_path).read_text())
    hits: dict[Path, dict[int, int]] = {}
    for unit in data["data"]:
        for f in unit["files"]:
            per = hits.setdefault(Path(f["filename"]).resolve(), {})
            # A segment is [line, col, count, has_count, is_region_entry, ...]; it holds until the next one.
            segs = f["segments"]
            for i, s in enumerate(segs):
                if not s[3]:
                    continue
                end = segs[i + 1][0] if i + 1 < len(segs) else s[0]
                for line in range(s[0], end + 1):
                    per[line] = max(per.get(line, 0), s[2])
    return hits


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    hits = line_hits(sys.argv[1])
    out = Path(sys.argv[1]).parent / "panic-sites.tsv"
    total = reached = 0
    with open(out, "w") as f:
        f.write("file\tline\thits\n")
        for path, n in sites():
            h = hits.get(path, {}).get(n, 0)
            total += 1
            reached += h > 0
            f.write(f"{path.relative_to(ROOT)}\t{n}\t{h}\n")
    print(f"{reached}/{total}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
