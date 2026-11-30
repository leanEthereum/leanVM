#!/usr/bin/env python3
"""Report optional wording suggestions for leanVM's prose, with PolyFun's writing checker.

  python3 -I scripts/check-writing.py --base origin/main               # the prose that a branch changes
  python3 -I scripts/check-writing.py FILE...                          # all the prose in these files
  python3 -I scripts/check-writing.py --stdin description < body.md    # a pull request description
  python3 -I scripts/check-writing.py --fetch                          # fetch the checker, check nothing

The checker is `scripts/check-writing.py` of PolyFun (https://github.com/Verified-zkEVM/PolyFun), at
the revision that `scripts/polyfun-rev` pins. It runs from `target/polyfun/`, a sparse checkout of
PolyFun's `scripts/` that this script makes with git when it is missing or at another revision. CI
checks it out there instead (`.github/workflows/writing.yml`). Its settings are
`scripts/check-writing.toml`, and its vocabulary is the "Words to avoid" table of `WRITING.md`.

It reads Markdown and the comments of Lean files, not Rust or LaTeX. A suggestion never fails it. A
checker that cannot be fetched, a bad setting or a git error exits with 2.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
REPOSITORY = "https://github.com/Verified-zkEVM/PolyFun"
CHECKOUT = ROOT / "target" / "polyfun"


def pinned():
    return (ROOT / "scripts" / "polyfun-rev").read_text(encoding="utf-8").strip()


def git(*args):
    return subprocess.run(["git", "-C", str(CHECKOUT), *args], capture_output=True, text=True, check=True).stdout


def head():
    if not (CHECKOUT / ".git").exists():
        return None
    try:
        return git("rev-parse", "HEAD").strip()
    except subprocess.CalledProcessError:
        return None


def fetch(rev):
    """Check out PolyFun's `scripts/` at `rev` in `target/polyfun/`, without the rest of its tree."""
    print(f"check-writing.py: fetching PolyFun's scripts at {rev[:12]} into target/polyfun/", file=sys.stderr)
    if not (CHECKOUT / ".git").exists():
        CHECKOUT.mkdir(parents=True, exist_ok=True)
        git("init", "-q")
        git("remote", "add", "origin", REPOSITORY)
        git("config", "remote.origin.promisor", "true")
        git("config", "remote.origin.partialclonefilter", "blob:none")
        git("sparse-checkout", "set", "--no-cone", "/scripts/")
    git("fetch", "-q", "--depth", "1", "--no-tags", "--filter=blob:none", "origin", rev)
    git("checkout", "-q", "--detach", "FETCH_HEAD")


def changed():
    """The files under `target/polyfun/scripts/` that differ from its checked-out revision, untracked ones included."""
    return git("status", "--porcelain", "--untracked-files=all", "--", "scripts",
               ":(exclude,glob)**/__pycache__/**").strip()


def load():
    """PolyFun's checker at the pinned revision, configured for this repository."""
    rev = pinned()
    if head() != rev:
        fetch(rev)
    if head() != rev:
        raise ValueError(f"target/polyfun is at {head()}, not at {rev}, which scripts/polyfun-rev pins")
    if changed():
        raise ValueError("target/polyfun/scripts differs from the revision that scripts/polyfun-rev pins. "
                         "Delete target/polyfun to fetch it again.")
    scripts = CHECKOUT / "scripts"
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(scripts))
    spec = importlib.util.spec_from_file_location("check_writing", scripts / "check-writing.py")
    checker = importlib.util.module_from_spec(spec)
    sys.modules["check_writing"] = checker
    spec.loader.exec_module(checker)
    checker.configure(ROOT)
    return checker


def main(argv):
    try:
        checker = load()
    except subprocess.CalledProcessError as error:
        print(f"check-writing.py: git {' '.join(error.cmd[3:])}: {error.stderr.strip()}", file=sys.stderr)
        return 2
    except (OSError, ValueError, ImportError, SyntaxError, AttributeError) as error:
        print(f"check-writing.py: cannot load PolyFun's checker: {error}", file=sys.stderr)
        return 2
    if argv[1:] == ["--fetch"]:
        return 0
    return checker.main(argv)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
