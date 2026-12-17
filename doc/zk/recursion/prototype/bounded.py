"""Build the wrapper with a finite private nonce search in a generated prover copy."""

import json
import os
from pathlib import Path
import sys


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError("unexpected prover source: " + old)
    return text.replace(old, new)


def write(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


here = Path(__file__).resolve().parent
crates = here.parents[3] / "crates"
# Start the separate workspace with the dependency versions of leanVM.
lock = here / "Cargo.lock"
if not lock.exists():
    with lock.open("xb") as target:
        target.write((crates.parent / "Cargo.lock").read_bytes())
source = crates / "fiat_shamir_prover" / "src"
dest = Path(os.environ.get("CARGO_TARGET_DIR", here / "target")).resolve() / "bounded-grind"
(dest / "src").mkdir(parents=True, exist_ok=True)
write(dest / "Cargo.toml", f"""[package]
name = "fiat_shamir_prover"
version = "0.1.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
verifier = {{ path = {json.dumps(str(crates / "verifier"))} }}
keccak256 = {{ path = {json.dumps(str(crates / "keccak256"))} }}
""")
for name in ("merkle.rs", "transcript.rs"):
    write(dest / "src" / name, (source / name).read_text())

code = (source / "lib.rs").read_text()
code = replace(code, "pub mod merkle;", """pub mod merkle;

/// The private sampler discards a candidate with this nonce.
pub const NONCE_LIMIT: u64 = 1 << 25;""")
# All six searches are 17 bits. The number of full windows divides the limit.
code = replace(code, "(0..).find_map(batch)", "(0..NONCE_LIMIT/BATCH).find_map(batch)")
code = replace(code, "(0..).step_by(window as usize)", """assert_eq!(bits, 17);
            assert_eq!(NONCE_LIMIT % (BATCH * window), 0);
            (0..NONCE_LIMIT/BATCH).step_by(window as usize)""")
code = replace(code, 'nonce.expect("a nonce exists")', 'nonce.unwrap_or(NONCE_LIMIT)')
write(dest / "src" / "lib.rs", code)

# The feature references NONCE_LIMIT. If Cargo uses the ordinary prover by
# mistake the build fails. No file under crates is changed.
cmd = sys.argv[1] if len(sys.argv) > 1 else "build"
if cmd not in {"build", "run", "clippy"}:
    raise ValueError("expected build, run or clippy")
args = ["cargo", cmd, "--config", "paths=" + json.dumps([str(dest)]),
        "--manifest-path", str(here / "Cargo.toml"), "--features", "bounded",
        "--release", *sys.argv[2:]]
os.execvp(args[0], args)
