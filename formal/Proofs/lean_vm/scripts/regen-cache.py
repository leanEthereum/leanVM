#!/usr/bin/env python3
"""A cache of the files `regen-guest.sh` writes, keyed by its inputs.

  python3 -I regen-cache.py key               the inputs' key, 64 hex digits
  python3 -I regen-cache.py save DIR KEY      the regenerated files, as DIR/KEY.tar.gz
  python3 -I regen-cache.py restore DIR KEY   DIR/KEY.tar.gz, unpacked at the repository's root

Run from anywhere in the repository. The key is the sha256 of `regen-cache-v1`, of `git ls-files -s`
and `git diff` over `guests`, `formal/Spec`, `formal/Security`, `formal/Proofs/fast`, `formal/Proofs/common`,
`formal/Proofs/lean_vm`, `Cargo.toml` and the directories of the exporter's local crates
(`guest-export`'s path dependencies, and `crates/aggregation`, which its `build.rs` copies), and of
`rustc -V`. The hand-written `formal/Proofs/lean_vm` files are inputs: `scripts/val-names/gen.py` scans them.
`save` keeps the 3 most recently used entries in DIR. Each command exits 1 on a failure or a miss.
"""
import hashlib
import json
import os
import subprocess
import sys

KEEP = 3
INPUTS = [
    "guests",
    "formal/Spec",
    "formal/Security",
    "formal/Proofs/fast",
    "formal/Proofs/common",
    "formal/Proofs/lean_vm",
    "Cargo.toml",
]
# the compiled guest too (`scripts/guest-artifact`), which guest-export reads
OUTPUTS = ["formal/Spec/Data", "formal/Proofs/lean_vm", "guests/lean_ethereum.compiled"]
SKIPPED = {".lake", "target", "__pycache__"}


def run(args: list[str], cwd: str, data: bytes | None = None) -> bytes:
    """`args`' output; exits 1 with its stderr if it fails."""
    try:
        r = subprocess.run(args, cwd=cwd, input=data, capture_output=True)
    except OSError as e:
        raise SystemExit(f"regen cache: {args[0]}: {e}")
    if r.returncode != 0:
        sys.stderr.buffer.write(r.stderr)
        raise SystemExit(f"regen cache: {' '.join(args[:2])} failed")
    return r.stdout


def exporter_crates(root: str) -> list[str]:
    """The directories, from the root, of the local crates the exporter builds, those under `formal/` left out."""
    manifest = os.path.join(root, "formal/Proofs/lean_vm/scripts/guest-export/Cargo.toml")
    meta = json.loads(run(["cargo", "metadata", "--format-version", "1", "--locked", "--manifest-path", manifest],
                          root))
    packages = {p["id"]: p for p in meta["packages"]}
    deps = {n["id"]: [d["pkg"] for d in n["deps"]] for n in meta["resolve"]["nodes"]}
    todo = [p["id"] for p in meta["packages"] if p["name"] == "leanvm-guest-export"]
    if len(todo) != 1:
        raise SystemExit("regen cache: no package leanvm-guest-export in cargo metadata")
    seen = set(todo)
    while todo:
        for d in deps.get(todo.pop(), []):
            if d not in seen:
                seen.add(d)
                todo.append(d)
    dirs = {"crates/aggregation"}
    for i in seen:
        p = packages[i]
        if p["source"] is None:
            d = os.path.relpath(os.path.dirname(p["manifest_path"]), root).replace(os.sep, "/")
            if not (d + "/").startswith("formal/"):
                dirs.add(d)
    return sorted(dirs)


def key(root: str) -> str:
    paths = [*INPUTS, *exporter_crates(root)]
    h = hashlib.sha256(b"regen-cache-v1\n")
    h.update(run(["git", "ls-files", "-s", "-z", "--", *paths], root))
    # the index's blobs miss an edit not staged: the difference from them covers it
    h.update(run(["git", "diff", "--no-ext-diff", "--binary", "--", *paths], root))
    h.update(run(["rustc", "-V"], root))
    return h.hexdigest()


def save(root: str, dir: str, k: str) -> int:
    listed = run(["git", "ls-files", "-z", "--others", "--ignored", "--exclude-standard", "--", *OUTPUTS], root)
    files = [f for f in listed.decode("utf-8", "surrogateescape").split("\0") if f
             and not SKIPPED.intersection(f.split("/")) and not f.startswith("formal/Proofs/lean_vm/tests/fixtures/")]
    if not files:
        print("regen cache: nothing to save")
        return 1
    tmp = os.path.join(dir, f".{k}.tmp.{os.getpid()}")
    try:
        run(["tar", "-czf", tmp, "--null", "-T", "-"], root,
            "".join(f + "\0" for f in files).encode("utf-8", "surrogateescape"))
        os.replace(tmp, os.path.join(dir, f"{k}.tar.gz"))
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    entries = sorted((os.path.join(dir, e) for e in os.listdir(dir) if e.endswith(".tar.gz")),
                     key=os.path.getmtime, reverse=True)
    for e in entries[KEEP:]:
        os.remove(e)
    print(f"regen cache: saved {len(files)} files as {k}")
    return 0


def restore(root: str, dir: str, k: str) -> int:
    path = os.path.join(dir, f"{k}.tar.gz")
    if not os.path.isfile(path):
        print(f"regen cache: no entry for {k}")
        return 1
    if subprocess.run(["tar", "-xzf", path, "-C", root]).returncode != 0:
        print(f"regen cache: restore of {k} failed")
        return 1
    os.utime(path)
    print(f"regen cache: restored {k}")
    return 0


def main(args: list[str]) -> int:
    if args[:1] == ["key"] and len(args) == 1:
        root = run(["git", "rev-parse", "--show-toplevel"], ".").decode().strip()
        print(key(root))
        return 0
    if args[:1] in (["save"], ["restore"]) and len(args) == 3:
        root = run(["git", "rev-parse", "--show-toplevel"], ".").decode().strip()
        return (save if args[0] == "save" else restore)(root, os.path.abspath(args[1]), args[2])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
