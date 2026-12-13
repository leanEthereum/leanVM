#!/usr/bin/env python3
"""Fail when a module the firewalls guard publicly reaches a forbidden module.

  python3 -I tools/public-closure.py [--formal DIR] --forbid PREFIX... (--firewalls FILE... | --bases MODULE...)

The bases are the modules given, or those each firewall file imports
(`apps/aggregation/Guest/BytecodeLevel/CertFirewall.lean` and the others). A firewall is no `module` file, so
it sees its bases' private imports too, and allows the fields' bridge (`Common.FieldBridgeK`), which
imports CompPoly privately. What a base reaches publicly, every module importing it loads and is
rebuilt by: this reads the bases' public closure by Lake's rule (`tools/deps.py`): a `module`
file's `public import`s, everything below a `public meta import`, and a file outside the module
system's every import, transitively, through the packages of the guest's workspace (`PROJECTS`) and
the packages in `apps/aggregation/.lake/packages`. Headers are read by `tools/import-scan.py`'s reader. A module of the
toolchain (`Init`, `Lean`, `Std`, `Lake`) ends a path. It fails, printing a path from a base, on a
module of the closure that starts with a `--forbid` prefix (an entry ending in `.` is a prefix, any
other is one module), on any other module with no file (run it after `regen-guest.sh`), and when
the packages are missing. `tools/test-public-closure.sh` checks it on planted violations.
"""
import argparse
import importlib.util
import os
import sys

# The guest's workspace's packages, by their directories; `leanvm`'s holds Theory's sources too.
PROJECTS = ["leanvm", "leanvm/Proofs/common", "leanvm/Proofs/cost", "leanvm/Proofs/iop", "leanvm/Proofs/pcs",
            "leanvm/Proofs/isa", "leanvm/Proofs/snark", "leanvm/Proofs/zkvm", "leanvm/Proofs/executable",
            "apps/hash_signatures", "apps/lean_xmss", "apps/lean_sphincs", "apps/lean_da", "apps/aggregation"]
# The hub, whose packages the others build from.
GUEST = "apps/aggregation"
TOOLCHAIN = {"Init", "Lean", "Std", "Lake"}
HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("import_scan", os.path.join(HERE, "import-scan.py"))
import_scan = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(import_scan)


def roots(formal):
    """The directories a module's name is a path under: the projects' (`Spec.X` is `Spec/X.lean` under
    `leanvm`), their tests' and executables', and each package's."""
    pkgs = os.path.join(formal, GUEST, ".lake", "packages")
    if not os.path.isdir(pkgs):
        sys.exit(f"public-closure: no {pkgs}: fetch the guest's packages first")
    out = [os.path.join(formal, p, d) for p in PROJECTS for d in ("", "tests", "cli")]
    return [d for d in out if os.path.isdir(d)] + [os.path.join(pkgs, p) for p in sorted(os.listdir(pkgs))]


def find(rts, mod):
    """The file of module `mod`, or `None`."""
    rel = mod.replace(".", os.sep) + ".lean"
    for r in rts:
        p = os.path.join(r, rel)
        if os.path.isfile(p):
            return p
    return None


def imports(path):
    """The header's imports of `path`, as (module, public, meta) triples; every import of a file
    outside the module system is public."""
    with open(path, encoding="utf-8") as f:
        tokens = import_scan.header_tokens(f.read())
    is_module = tokens[:1] == ["module"]
    out, k = [], 0
    while k < len(tokens) and tokens[k] in ("module", "prelude"):
        k += 1
    while k < len(tokens):
        public = meta = False
        while k < len(tokens) and tokens[k] in ("public", "meta"):
            public, meta = public or tokens[k] == "public", meta or tokens[k] == "meta"
            k += 1
        if k >= len(tokens) or tokens[k] != "import":
            break
        k += 1 + (k + 1 < len(tokens) and tokens[k + 1] == "all")
        if k < len(tokens):
            out.append((tokens[k].replace("«", "").replace("»", ""), public or not is_module, meta))
        k += 1
    return out


def matches(mod, forbid):
    return any(mod.startswith(f) if f.endswith(".") else mod == f for f in forbid)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--formal", default=os.path.dirname(HERE))
    ap.add_argument("--forbid", nargs="+", required=True)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--firewalls", nargs="+")
    group.add_argument("--bases", nargs="+")
    a = ap.parse_args()
    rts = roots(a.formal)
    bases = a.bases or [i for fw in a.firewalls for i, _, _ in imports(os.path.join(a.formal, fw))]
    # `parent` gives the path back to a base; `full` holds what lies below a `public meta import`,
    # where every import is followed.
    parent, full, queue = {}, set(), []
    for b in bases:
        if b not in parent:
            parent[b] = None
            queue.append(b)
    hits, missing = [], []
    while queue:
        m = queue.pop()
        if matches(m, a.forbid):
            hits.append(m)
            continue
        if m.split(".")[0] in TOOLCHAIN:
            continue
        p = find(rts, m)
        if p is None:
            missing.append(m)
            continue
        for i, public, meta in imports(p):
            below = m in full or (public and meta)
            if (public or below) and (i not in parent or (below and i not in full)):
                parent.setdefault(i, m)
                if below:
                    full.add(i)
                queue.append(i)

    def path(m):
        out = [m]
        while parent[out[-1]] is not None:
            out.append(parent[out[-1]])
        return " -> ".join(reversed(out))

    for h in sorted(hits):
        print(f"{path(h)}: public, reached by every importer of its base", file=sys.stderr)
    for m in sorted(missing):
        print(f"{path(m)}: no file for {m}", file=sys.stderr)
    if hits or missing:
        sys.exit(1)
    print(f"public closure of the bases: {len(parent)} modules, none forbidden")


if __name__ == "__main__":
    main()
