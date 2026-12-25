"""`pmap(f, xs)`: `[f(x) for x in xs]` in forked worker processes, in order.

Each worker is a fork of the caller, so `f` may be any function (a closure over the caller's state) and reads the
caller's state as it was at the call; what `f` changes in a worker's state is lost, only its result comes back.
So `f` must be a function of its argument and of state the loop does not change: the per-function loops of the core
route's generators, whose iterations are independent. An exception in `f` is raised again in the caller.
`CORE_MODE_JOBS` caps the workers (default: half the CPUs this process may run on, its affinity);
`CORE_MODE_JOBS=1` runs in this process, as does a call from a worker (whose pool's workers may not have children).
A worker that dies before it returns (killed by the kernel when memory runs out, say) makes the call raise
`BrokenProcessPool`, as `pool.py` does when a job dies, instead of waiting forever for the result it lost.
"""
import os
import sys

_F = None
_WORKER = False  # set in the workers, whose own calls run in turn


def jobs():
    n = os.environ.get('CORE_MODE_JOBS')
    if n:
        return max(1, int(n))
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count() or 2
    return max(1, cpus // 2)


def _in_worker():
    global _WORKER
    _WORKER = True


def _call(x):
    try:
        return True, _F(x)
    except BaseException as e:  # carried back to the caller
        return False, e


def pmap(f, xs):
    global _F
    xs = list(xs)
    n = min(jobs(), len(xs))
    import multiprocessing as mp
    if n <= 1 or sys.platform == 'win32' or _WORKER or mp.current_process().daemon:
        return [f(x) for x in xs]
    from concurrent.futures import ProcessPoolExecutor
    _F = f
    try:
        # forks all n workers at the first task (the fork context), so they see `_F`
        with ProcessPoolExecutor(n, mp_context=mp.get_context('fork'), initializer=_in_worker) as pool:
            out = list(pool.map(_call, xs, chunksize=1))
    finally:
        _F = None
    res = []
    for ok, v in out:
        if not ok:
            raise v
        res.append(v)
    return res
