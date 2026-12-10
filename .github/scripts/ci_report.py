#!/usr/bin/env python3
"""Reports how long pull requests wait for CI, which job finishes last, and how the caches behave, from the GitHub
API through `gh`. It only reads: it changes nothing on GitHub or in the repository.

  python3 -I .github/scripts/ci_report.py --since 2026-12-08T23:51:02Z [--until ISO] [--logs] [--job NAME]...

It prints Markdown tables, all in minutes but the storage:

- Push to last check, per head commit of a pull request: from its first run's creation to its last run's last update.
  A commit's runs are the first run of each workflow on it: an edit of the title or the description starts
  `pr-title.yml` again, and a reopening starts every workflow again, on the same commit. A commit is left out if one
  of its runs is not completed, was cancelled (a later push replaced it), waits for approval (`action_required`) or
  was re-run. All commits; those whose runs all passed; and by kind: `rust` (job `Test` ran), `lean-only`
  (`statement` or `lean-vm-formalization` ran, `Test` did not), `other`.
- The job that finished last, per commit.
- Each job's start, counted from the push in a run's first attempt, and its duration.
- `--job NAME`: the median and 90th percentile of each step of that job.
- `--logs`: for each job of `CACHED`, whether its Lake cache (`actions/cache`) or else its cargo cache
  (`Swatinem/rust-cache`) was restored whole (`hit`), from an older key (`partial`) or not at all (`miss`), read from
  the job's log, and the duration of the step that the cache shortens. Then, from `main`'s runs, each key that
  `actions/cache/save` wrote more than once: a save step runs only after a miss, so the second save of a key means
  GitHub had evicted it. A log that GitHub does not return counts as `log unavailable`.
- The repository's cache entries now, by ref (`main` or a pull request) and key prefix, against the 10 GB limit.
"""

import argparse
import concurrent.futures as cf
import datetime as dt
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict

REPO = "leanEthereum/leanVM"

# Each cached job, and the step that its cache shortens.
CACHED = {
    "statement": "Build",
    "common": "Run leanprover/lean-action@v1",
    "lean-xmss-formalization": "Run leanprover/lean-action@v1",
    "lean-sphincs-formalization": "Build",
    "lean-da-formalization": "Run leanprover/lean-action@v1",
    "lean-sig-asm-formalization / proofs": "Build the ELF package and the signature assembly proofs",
    "Build Lean ELF verifiers": "Build pure Lean linked-ELF verifiers",
    "Build Lean ELF verifiers for AArch64 hosts / build": "Build pure Lean linked-ELF verifiers",
    "Test": "Test",
    "Test (neoverse-n2)": "Test",
    "Clippy": "Clippy",
    "Clippy (znver4)": "Clippy",
    "Rust": "Test Rust bindings",
}


def gh(path):
    return json.loads(subprocess.run(["gh", "api", path], stdout=subprocess.PIPE, text=True, check=True).stdout)


def gh_log(job_id):
    """A job's log, or None if GitHub does not return it (it keeps logs for a limited time)."""
    p = subprocess.run(["gh", "api", f"repos/{REPO}/actions/jobs/{job_id}/logs"], capture_output=True, text=True)
    return p.stdout if p.returncode == 0 else None


def ts(s):
    """A time in ISO 8601, in UTC if it gives no offset."""
    d = dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
    return d if d.tzinfo else d.replace(tzinfo=dt.timezone.utc)


def minutes(start, end):
    return (ts(end) - ts(start)).total_seconds() / 60


def pct(xs, q):
    xs = sorted(xs)
    if not xs:
        return float("nan")
    k = (len(xs) - 1) * q
    lo = int(k)
    hi = min(lo + 1, len(xs) - 1)
    return xs[lo] + (xs[hi] - xs[lo]) * (k - lo)


def fetch_runs(since, until):
    """Every workflow run created in [since, until). One query per day: the API returns 1,000 runs at most."""
    runs = {}
    day = since.date()
    while day <= until.date():
        page = 1
        while True:
            d = gh(f"repos/{REPO}/actions/runs?per_page=100&page={page}&created={day}..{day}")
            runs.update((r["id"], r) for r in d["workflow_runs"] if since <= ts(r["created_at"]) < until)
            if len(d["workflow_runs"]) < 100:
                break
            page += 1
        if page > 10:
            print(f"warning: GitHub returned only 1,000 of the runs of {day}", file=sys.stderr)
        day += dt.timedelta(days=1)
    return list(runs.values())


def fetch_jobs(run):
    jobs, page = [], 1
    while True:
        d = gh(f"repos/{REPO}/actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100&page={page}")
        jobs += d["jobs"]
        if len(d["jobs"]) < 100:
            return jobs
        page += 1


def restored(log):
    """The cache a job restores and how: (`lake` or `cargo`, `hit`, `partial` or `miss`), or None."""
    if "Cache not found for input keys: lake-" in log:
        return "lake", "miss"
    if "Cache hit for restore-key: lake-" in log:
        return "lake", "partial"
    if "Cache restored from key: lake-" in log:
        return "lake", "hit"
    if "full match: true" in log:
        return "cargo", "hit"
    if "full match: false" in log:
        return "cargo", "partial"
    if "No cache found." in log:
        return "cargo", "miss"
    return None


def ran(job):
    return job["conclusion"] in ("success", "failure") and job["started_at"] and job["completed_at"]


def table(header, rows):
    print("| " + " | ".join(header) + " |")
    print("|" + "---|" * len(header))
    for row in rows:
        print("| " + " | ".join(f"{x:.1f}" if isinstance(x, float) else str(x) for x in row) + " |")
    print()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--since", required=True, help="ISO 8601 time, e.g. 2026-12-08T23:51:02Z")
    ap.add_argument("--until", default=dt.datetime.now(dt.timezone.utc).isoformat())
    ap.add_argument("--logs", action="store_true", help="read the job logs: cache restores and evictions")
    ap.add_argument("--job", action="append", default=[], help="a job whose steps to time; repeatable")
    args = ap.parse_args()
    since, until = ts(args.since), ts(args.until)

    all_runs = fetch_runs(since, until)
    first = {}
    for r in sorted((r for r in all_runs if r["event"] == "pull_request"), key=lambda r: r["created_at"]):
        first.setdefault((r["head_sha"], r["workflow_id"]), r)
    runs = list(first.values())
    main_runs = [r for r in all_runs if r["head_branch"] == "main" and r["event"] != "pull_request"]
    with cf.ThreadPoolExecutor(16) as ex:
        jobs = dict(zip([r["id"] for r in runs], ex.map(fetch_jobs, runs)))
        main_jobs = dict(zip([r["id"] for r in main_runs], ex.map(fetch_jobs, main_runs))) if args.logs else {}

    by_sha = defaultdict(list)
    for r in runs:
        by_sha[r["head_sha"]].append(r)
    pushed = {sha: min(r["created_at"] for r in rs) for sha, rs in by_sha.items()}

    print(f"# CI from {since:%Y-%m-%d %H:%M} to {until:%Y-%m-%d %H:%M} UTC\n")

    commits, last = [], Counter()
    for sha, rs in by_sha.items():
        if any(r["status"] != "completed" or r["conclusion"] in ("cancelled", "action_required") or r["run_attempt"] > 1
               for r in rs):
            continue
        names = {j["name"] for r in rs for j in jobs[r["id"]] if j["conclusion"] not in ("skipped", None)}
        kind = "rust" if "Test" in names else "lean-only" if names & {"statement", "lean-vm-formalization"} else "other"
        done = [(j["completed_at"], j["name"]) for r in rs for j in jobs[r["id"]]
                if j["completed_at"] and j["conclusion"] not in ("skipped", None)]
        if done:
            last[max(done)[1]] += 1
        commits.append((minutes(pushed[sha], max(r["updated_at"] for r in rs)), kind,
                        all(r["conclusion"] == "success" for r in rs)))
    print("## Push to last check\n")
    table(["commits", "n", "median", "p90"],
          [(label, len(xs), pct(xs, .5), pct(xs, .9)) for label, xs in [
              ("all", [c[0] for c in commits]),
              ("all checks passed", [c[0] for c in commits if c[2]]),
              ("rust", [c[0] for c in commits if c[1] == "rust"]),
              ("lean-only", [c[0] for c in commits if c[1] == "lean-only"]),
              ("other", [c[0] for c in commits if c[1] == "other"])]])
    print("## Last job to finish\n")
    table(["job", "commits"], last.most_common(12))

    per_job = defaultdict(lambda: ([], []))
    steps = defaultdict(list)
    for r in runs:
        for j in jobs[r["id"]]:
            if not ran(j):
                continue
            if r["run_attempt"] == 1:
                per_job[j["name"]][0].append(minutes(pushed[r["head_sha"]], j["started_at"]))
            per_job[j["name"]][1].append(minutes(j["started_at"], j["completed_at"]))
            if j["name"] in args.job:
                for s in j["steps"]:
                    if s["started_at"] and s["completed_at"]:
                        steps[(j["name"], s["number"], s["name"])].append(minutes(s["started_at"], s["completed_at"]))
    print("## Jobs, latest median end first\n")
    ranked = sorted(per_job.items(), key=lambda kv: -(pct(kv[1][0], .5) + pct(kv[1][1], .5)))
    table(["job", "n", "start median", "duration median", "duration p90"],
          [(name, len(d), pct(s, .5), pct(d, .5), pct(d, .9)) for name, (s, d) in ranked[:25]])
    if steps:
        print("## Steps\n")
        table(["job", "step", "n", "median", "p90"],
              [(job, name, len(xs), pct(xs, .5), pct(xs, .9)) for (job, _, name), xs in sorted(steps.items())])

    if args.logs:
        picked = []
        for r in runs:
            for j in jobs[r["id"]]:
                step = [s for s in j["steps"] if s["name"] == CACHED.get(j["name"]) and s["started_at"]
                        and s["completed_at"]]
                if j["conclusion"] == "success" and step:
                    picked.append((j, minutes(step[0]["started_at"], step[0]["completed_at"])))
        with cf.ThreadPoolExecutor(12) as ex:
            results = list(ex.map(lambda p: (p, gh_log(p[0]["id"])), picked))
        by_result = defaultdict(lambda: ([], []))
        for (j, step), log in results:
            cache, how = ("log unavailable", "-") if log is None else restored(log) or ("none", "-")
            by_result[(j["name"], cache, how)][0].append(step)
            by_result[(j["name"], cache, how)][1].append(minutes(j["started_at"], j["completed_at"]))
        print("## Cache restores\n")
        table(["job", "cache", "restore", "n", "cached step median", "job median"],
              [(*key, len(s), pct(s, .5), pct(d, .5)) for key, (s, d) in sorted(by_result.items())])

        mains = [j for js in main_jobs.values() for j in js if ran(j)]
        with cf.ThreadPoolExecutor(12) as ex:
            logs = list(ex.map(lambda j: gh_log(j["id"]), mains))
        saved = Counter(key for log in logs if log for key in re.findall(r"Cache saved with key: (\S+)", log))
        print("## Saves on main of a key already saved (evicted in between)\n")
        table(["key", "saves"], [(key[:90], n) for key, n in saved.most_common() if n > 1] or [("none", 0)])
        if None in logs:
            print(f"{logs.count(None)} of the {len(logs)} logs of main's jobs were unavailable.\n")

    entries, page = [], 1
    while True:
        d = gh(f"repos/{REPO}/actions/caches?per_page=100&page={page}")
        entries += d["actions_caches"]
        if len(d["actions_caches"]) < 100:
            break
        page += 1
    usage = defaultdict(lambda: [0, 0])
    for e in entries:
        ref = "main" if e["ref"] == "refs/heads/main" else "pull request"
        prefix = re.match(r"[A-Za-z0-9]+(?:-[A-Za-z]+(?=-|$))*", e["key"]).group(0)
        usage[(ref, prefix)][0] += 1
        usage[(ref, prefix)][1] += e["size_in_bytes"]
    print("## Cache entries now\n")
    ranked = sorted(usage.items(), key=lambda kv: -kv[1][1])
    table(["ref", "key prefix", "entries", "MB"], [(ref, p, n, round(b / 1e6)) for (ref, p), (n, b) in ranked])
    print(f"Total: {sum(b for _, b in usage.values()) / 1e9:.2f} GB of 10 GB.")


if __name__ == "__main__":
    main()
