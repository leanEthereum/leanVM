#!/usr/bin/env python3
"""Replay every module of a built Lake project through Lean's kernel.

  python3 -I tools/kernel-replay.py PROJECT_DIR [--exes] [--workspace DIR] [--jobs N] [--run-size N]
                                    [--run-seconds S] [--mem-cap GB] [--trace]

The modules are the import closure of what the project builds, read from its `lakefile.toml` as
TOML, as Lake reads it: each `lean_lib`'s globs (its roots by default, and its name by default), a
glob `M.+` the modules below `M` among the source files under its `srcDir` and `M.*` those and `M`,
every default target that names a module rather than a library, and with `--exes` each
`lean_exe`'s root (only where the executables are built). Of the closure, the modules checked are
those whose `.olean` lies in the `.lake/build/lib/lean` of the project or of one of its path
dependencies (`[[require]]` with `path`, recursively), as this workspace built them; the others, the
toolchain's and the git packages', are trusted.

Each run of the CI replays what its own build produced, path dependencies included: a module can
elaborate differently from one job to the next, so another job's replay of it proves nothing here.

`KernelReplay.lean` orders the modules, each with its depth, deeper than every module it reaches;
the modules of each depth, which never reach one another, are cut into runs of at most `--run-size`
(default 32) and `--run-seconds` of the modules' CPU time in the last build (`lake-build.py`'s records;
default: the total over 8 runs per job, at least 60 s, as each run imports its dependencies once), and
`--jobs` processes (default: the cores, at most one per 6 GB of memory) each replay one run at a time,
the longest first, each stopped past `--mem-cap` (default: half the memory; Linux, `/proc`): every
constant of the run's modules is sent to the kernel over what the run imports, as each module's build
saw it. A run that fails is replayed again one module at a time, each over exactly its own imports, and
a module that fails alone fails the replay. Every module passing means every constant of every module
passed the kernel (`KernelReplay.lean` says why). It fails if a module's `.olean` is missing, so build
the project first. `--workspace` reads the search path from another Lake workspace that built the
project (`check-all.sh`'s build from lean_vm).

This catches what the build, `#print axioms`, `axiom-footprint.sh` and `escape-scan.py` all pass: a
constant added without kernel checking, such as with `debug.skipKernelTC` set at run time.
`bash tools/test-kernel-replay.sh` tests it. The CI (`.github/workflows/lean.yml`) and
`check-all.sh` both run it.
"""
import argparse
import concurrent.futures
import os
import subprocess
import sys
import tempfile
import time
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "KernelReplay.lean")


def modules_in(src: str, module: str) -> list[str]:
    """The modules strictly below `module`, from the `.lean` files under its directory."""
    base = os.path.join(src, *module.split("."))
    found = []
    for root, dirs, files in os.walk(base):
        dirs.sort()
        for f in sorted(files):
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, f[:-5]), src)
                found.append(".".join(rel.split(os.sep)))
    return found


def roots(project: str, config: dict, exes: bool) -> list[str]:
    out: list[str] = []
    libs = config.get("lean_lib", [])
    for lib in libs:
        src = os.path.join(project, lib.get("srcDir", "."))
        # As in Lake: a library builds its globs, which are its roots unless given.
        for glob in lib.get("globs", lib.get("roots", [lib["name"]])):
            if glob.endswith(".+") or glob.endswith(".*"):
                if glob.endswith(".*"):
                    out.append(glob[:-2])
                out += modules_in(src, glob[:-2])
            else:
                out.append(glob)
    if exes:
        out += [exe.get("root", exe["name"]) for exe in config.get("lean_exe", [])]
    names = {lib["name"] for lib in libs}
    out += [t for t in config.get("defaultTargets", []) if t not in names]
    return list(dict.fromkeys(out))


def build_seconds(dirs: list[str]) -> dict[str, float]:
    """Each module's CPU seconds in the last build, from `lake-build.py`'s records (the committed heavy modules',
    then the build's own), to balance the runs: it decides only how the order is cut, never what is checked."""
    seconds: dict[str, float] = {}
    for d in dirs:
        for f in (os.path.join(d, "lake-build.tsv"), os.path.join(d, ".lake", "lake-build.tsv")):
            try:
                with open(f) as rows:
                    for row in rows:
                        cols = row.rstrip("\n").split("\t")
                        if not row.startswith("#") and len(cols) > 2:
                            seconds[cols[0]] = float(cols[2])
            except (OSError, ValueError):
                pass
    return seconds


def cut(modules: list[str], seconds: dict[str, float], size: int, target: float) -> list[list[str]]:
    """Runs of at most `size` modules and, past their first, `target` seconds."""
    runs: list[list[str]] = [[]]
    load = 0.0
    for m in modules:
        w = seconds.get(m, 2.0)
        if runs[-1] and (len(runs[-1]) >= size or load + w > target):
            runs.append([])
            load = 0.0
        runs[-1].append(m)
        load += w
    return runs


def mem_gb() -> float:
    return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30


def rss(pid: int) -> int:
    """A process's resident memory in bytes, 0 once it is gone."""
    try:
        with open(f"/proc/{pid}/statm") as f:
            return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    except (OSError, ValueError, IndexError):
        return 0


def default_jobs() -> int:
    return max(1, min(os.cpu_count() or 1, int(mem_gb() // 6)))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("project")
    ap.add_argument("--exes", action="store_true")
    ap.add_argument("--workspace")
    ap.add_argument("--jobs", type=int, default=default_jobs())
    ap.add_argument("--run-size", type=int, default=32)
    ap.add_argument("--run-seconds", type=float, help="default: the build total over 8 runs per job, at least 60")
    ap.add_argument("--mem-cap", type=float, default=mem_gb() / 2, help="GB a run may use (default: half the memory)")
    ap.add_argument("--trace", action="store_true")
    a = ap.parse_args()
    project = os.path.abspath(a.project)
    # The project and its path dependencies, recursively: each built in this workspace, so each replayed here.
    projects: dict[str, dict] = {}
    todo = [project]
    while todo:
        p = todo.pop()
        if p in projects:
            continue
        with open(os.path.join(p, "lakefile.toml"), "rb") as f:
            projects[p] = tomllib.load(f)
        if "buildDir" in projects[p]:
            print(f"error: {p}: a project with its own buildDir is not supported", file=sys.stderr)
            return 2
        todo += [os.path.realpath(os.path.join(p, r["path"])) for r in projects[p].get("require", []) if "path" in r]
    name = projects[project]["name"]
    modules = roots(project, projects[project], a.exes)
    if not modules:
        print(f"error: {name}: no module to replay", file=sys.stderr)
        return 2
    # The project's search path, then cleared so that Lean loads the checker from the toolchain alone.
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=a.workspace or project, check=True,
                          capture_output=True, text=True).stdout.strip()
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}

    def lean(*args: str) -> subprocess.CompletedProcess:
        # Watched: a run over its memory cap is stopped and fails, before the machine's OOM killer stops them all.
        with tempfile.TemporaryFile("w+") as out, tempfile.TemporaryFile("w+") as err:
            proc = subprocess.Popen(["lean", "--run", CHECKER, path, *args], cwd=project, env=env, stdout=out,
                                    stderr=err, text=True)
            over = False
            while proc.poll() is None:
                if rss(proc.pid) > a.mem_cap * 2**30:
                    proc.kill()
                    over = True
                time.sleep(1)
            out.seek(0)
            err.seek(0)
            stderr = err.read() + (f"error: {name}: stopped past {a.mem_cap:.0f} GB (--mem-cap)\n" if over else "")
            return subprocess.CompletedProcess(proc.args, proc.returncode, out.read(), stderr)

    start = time.monotonic()
    ordered = lean("order", ":".join(os.path.join(p, ".lake", "build", "lib", "lean") for p in projects), *modules)
    if ordered.returncode != 0:
        sys.stderr.write(ordered.stdout + ordered.stderr)
        print(f"error: {name}: cannot read the modules' imports (is the project built?)", file=sys.stderr)
        return 1
    depths = [(int(d), m) for d, m in (line.split() for line in ordered.stdout.splitlines())]
    order = [m for _, m in depths]
    if not order:
        print(f"error: {name}: no module of the closure is in the project's build", file=sys.stderr)
        return 1
    seconds = build_seconds(list(projects))
    target = a.run_seconds or max(sum(seconds.get(m, 2.0) for m in order) / (8 * a.jobs), 60.0)
    # Runs of one depth: no module of a run reaches another, so each is checked over what its build saw.
    levels: dict[int, list[str]] = {}
    for d, m in depths:
        levels.setdefault(d, []).append(m)
    runs = [run for d in sorted(levels) for run in cut(levels[d], seconds, a.run_size, target)]
    # the longest runs first
    runs.sort(key=lambda run: -sum(seconds.get(m, 2.0) for m in run))
    trace = ["--trace"] if a.trace else []
    failed: list[str] = []
    constants = 0

    def replay(run: list[str]) -> tuple[list[str], subprocess.CompletedProcess]:
        return run, lean("replay", *trace, name, *run)

    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        pending = {pool.submit(replay, run) for run in runs}
        while pending:
            done, pending = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                run, r = future.result()
                sys.stdout.write("".join(l + "\n" for l in r.stdout.splitlines() if not l.endswith(" modules")))
                if r.returncode == 0:
                    constants += int(r.stdout.splitlines()[-1].split()[0])
                elif len(run) > 1:
                    # A run's environment holds its modules' siblings too, which can clash (two siblings
                    # declaring one name) or be named where Lean's import of a module would not have them:
                    # each module again on its own, over exactly its imports.
                    first = (r.stderr.strip().splitlines() or [f"exit {r.returncode}"])[0]
                    print(f"{name}: the run from {run[0]} failed ({first}); each of its {len(run)} modules again "
                          "on its own", file=sys.stderr)
                    pending |= {pool.submit(replay, [m]) for m in run}
                else:
                    sys.stderr.write(r.stderr or f"error: {name}: {run[0]} exited {r.returncode}\n")
                    failed.append(run[0])
    if failed:
        print(f"error: {name}: kernel replay failed in {len(failed)} modules: {' '.join(failed)}", file=sys.stderr)
        return 1
    print(f"{name}: {constants} constants of {len(order)} modules replayed through the kernel, "
          f"{len(runs)} runs in {time.monotonic() - start:.0f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
