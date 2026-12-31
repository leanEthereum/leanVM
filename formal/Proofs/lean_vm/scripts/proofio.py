"""What the differential drivers (fuzz-verifier.py, prover-diff.py) share: the running of their
child processes.

The scripts run under `python3 -I`, so they load this module by its path.
"""

import resource
import subprocess
from pathlib import Path


def limit(gigabytes: int, unlimited_stack: bool = False):
    """A `preexec_fn`: the address space capped at `gigabytes`, the stack unlimited if asked."""
    def apply():
        cap = gigabytes << 30
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        if unlimited_stack:
            resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    return apply


def batch(exe: Path, commands: list, memory_gb: int, strict: bool = False) -> list:
    """Run `exe --batch` on the commands, each a line of tab-separated words: one result line each.
    Lines a crash leaves out are `crash (exit <code>) <stderr>`; with `strict` a crash raises."""
    text = "".join("\t".join(map(str, c)) + "\n" for c in commands)
    done = subprocess.run([str(exe), "--batch"], input=text, capture_output=True, text=True,
                          preexec_fn=limit(memory_gb), check=strict)
    lines = done.stdout.splitlines()
    if strict:
        assert len(lines) == len(commands), done.stderr
    elif done.returncode != 0 or len(lines) != len(commands):
        lines += [f"crash (exit {done.returncode}) {done.stderr.strip()[:200]}"] * (len(commands) - len(lines))
    return lines
