#!/usr/bin/env python3
"""Replays a campaign's crashes and hangs, groups them by signature and writes out/triage.

Usage: triage.py <campaign_dir>, where the directory is named <target>-<codec>. Exits with 1 if any signature is found.
"""

import hashlib
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

FUZZ = Path(__file__).resolve().parent.parent
REPLAY = FUZZ / "target" / "release" / "leanvm-fuzz-replay"
FUZZ_BIN = FUZZ / "target" / "release"
TRIAGE = FUZZ / "out" / "triage"


def normalize(message: str) -> str:
    return re.sub(r"[0-9a-fA-Fx]{5,}", "#", message)


def panic_message(stderr: str) -> str:
    lines = stderr.splitlines()
    for i, line in enumerate(lines):
        if "panicked at" in line:
            # The message follows the location line.
            return lines[i + 1].strip() if i + 1 < len(lines) else line
        if line.startswith("memory allocation of"):
            return line.strip()
    return lines[-1].strip() if lines else ""


def frames(stderr: str) -> list[str]:
    """The first five backtrace frames inside /crates/ or /fuzz/, as their function names."""
    out = []
    lines = stderr.splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"\s*\d+: (.+)", line)
        if not m or i + 1 >= len(lines):
            continue
        location = lines[i + 1]
        if "/crates/" in location or "/fuzz/" in location:
            out.append(re.sub(r"::h[0-9a-f]{16}$", "", m.group(1).strip()))
            if len(out) == 5:
                break
    return out


def instance_env(path: Path) -> dict:
    env = dict(os.environ, RUST_BACKTRACE="1")
    instance = path.parent.parent.name
    if instance.startswith("tier-") and "LEANVM_FUZZ_PROVERS" not in os.environ:
        env["LEANVM_FUZZ_PROVERS"] = instance[len("tier-") :]
    return env


def replay(target: str, codec: str, path: Path, env: dict) -> tuple[int, str]:
    """The replay's exit code (124 when it timed out) and its stderr."""
    cmd = ["timeout", "120", str(REPLAY), "--target", target, "--codec", codec, str(path)]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True, errors="replace")
    return p.returncode, p.stderr


def config(target: str, key: str) -> str:
    """`campaign.toml`'s value for the target, as the seed binary prints it."""
    cmd = [str(FUZZ_BIN / "leanvm-fuzz-seed"), "config", target, key]
    return subprocess.run(cmd, capture_output=True, text=True).stdout.strip()


def available_gib() -> int:
    with open("/proc/meminfo") as f:
        kib = next(int(line.split()[1]) for line in f if line.startswith("MemAvailable:"))
    return kib // 1048576


def minimise(target: str, codec: str, path: Path, dest: Path, env: dict) -> None:
    timeout_ms = config(target, "timeout_ms") or "10000"
    env = dict(env, LEANVM_FUZZ_TARGET=target, LEANVM_FUZZ_CODEC=codec)
    cmd = ["cargo", "afl", "tmin", "-m", "none", "-t", timeout_ms, "-i", str(path), "-o", str(dest), "--",
           str(FUZZ_BIN / f"fuzz_{target}")]
    if subprocess.run(cmd, env=env, cwd=FUZZ, capture_output=True).returncode != 0:
        shutil.copyfile(path, dest)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    camp = Path(sys.argv[1]).resolve()
    target, _, codec = camp.name.partition("-")
    # One directory per campaign: several campaigns triage at once.
    out = TRIAGE / camp.name
    files = sorted(camp.glob("*/crashes/id:*")) + sorted(camp.glob("*/hangs/id:*"))
    out.mkdir(parents=True, exist_ok=True)
    found: dict[str, tuple[str, str, Path, int]] = {}
    # One replay process per file, as many at once as the cores and the memory hold.
    mem_gb = int(config(target, "mem_gb") or "4")
    budget = int(os.environ.get("LEANVM_FUZZ_MEM_GB") or available_gib())
    workers = max(1, min(os.cpu_count() or 1, budget // mem_gb))
    with ThreadPoolExecutor(workers) as pool:
        replays = list(pool.map(lambda path: replay(target, codec, path, instance_env(path)), files))
    for path, (rc, stderr) in zip(files, replays):
        env = instance_env(path)
        # A file AFL++ saved whose replay ends cleanly is no finding: a hang that finishes within the replay's two
        # minutes ran past the campaign's timeout, and a crash that exits 0 does not reproduce.
        if rc == 124:
            cls = "HANG"
        elif rc == 0:
            cls = "SLOW" if path.parent.name == "hangs" else "NOREPRO"
        elif "memory allocation of" in stderr:
            cls = "OOM"
        else:
            cls = "PANIC"
        message = normalize(panic_message(stderr))
        key = "\n".join([cls, message, *frames(stderr)])
        sig = hashlib.sha256(key.encode()).hexdigest()[:12]
        if sig in found:
            c, m, first, n = found[sig]
            found[sig] = (c, m, first, n + 1)
            continue
        found[sig] = (cls, message, path, 1)
        d = out / sig
        d.mkdir(parents=True, exist_ok=True)
        if codec == "bin" and cls not in ("SLOW", "NOREPRO"):
            minimise(target, codec, path, d / "input", env)
        else:
            shutil.copyfile(path, d / "input")
        (d / "report.txt").write_text(f"class: {cls}\nmessage: {message}\nfirst: {path}\n\n{stderr}")
    with open(out / "summary.tsv", "w") as f:
        f.write("signature\tclass\tcount\tmessage\tfirst\n")
        for sig, (cls, message, path, n) in sorted(found.items()):
            f.write(f"{sig}\t{cls}\t{n}\t{message}\t{path}\n")
    print(f"triage: {len(files)} files, {len(found)} signatures")
    return 1 if any(cls not in ("SLOW", "NOREPRO") for cls, _, _, _ in found.values()) else 0


if __name__ == "__main__":
    sys.exit(main())
