"""Work in forked processes, capped by a job server's tokens (`pmap.jobs()` of them, `CORE_MODE_JOBS`).

Each job is a fork of the process that starts it, so it reads that process's state as it was then and may be any
function (a closure); only its result comes back, pickled, and is unpickled afresh at each read, as `pmap`'s are.

Each helper returns what running its thunks in turn in this process would, whatever the forks' timing: a thunk must
be a function of the state the process had when it was made and of nothing a thunk before it changes.

* `first_ok(fs, No)`: the result of the first of the thunks `fs` that does not raise `No`, else the first `No`, as if
  tried in turn: once those run here took `SLOW` seconds, the others are forked at once as tokens are spare, and the
  forks no longer needed are killed.
* `each(fs, No)`: every thunk's result or `No`; `ahead(xs, f, moved, No)`: a loop's steps `f(x)` computed at once, each
  as if the steps before it changed nothing, up to the first that did (`moved`), the caller taking them in turn.
* `Pool`: the jobs of one process, by key: `want(items)` waits for the results of `(key, thunk)`s, starting the ones
  not yet started; `offer(key, thunk)` starts one when a token is spare and nothing wanted waits (a speculative job,
  never killed); `on_done(key)` is told each job's end. A key names its result: a job whose key was seen is not run
  again, nor one whose `name(key)` an earlier run kept (`saved`; `kept`, this run's, to keep).

Forks of `first_ok`, `each` and `ahead` do not fork again; a job's do.

`CORE_MODE_JOBS=1`, or a platform without `fork`, runs everything in this process, in turn.
"""
import os
import sys
import pickle
import hashlib
import select
import signal
import time
import collections
from pmap import jobs

# the job server's pipe, `(read end, write end)`, made by the first process that needs it, inherited by its forks
_TOKENS = []
# whether this process is a fork of `first_ok`, which does not fork again
_LEAF = [False]


def serial():
    return jobs() <= 1 or not hasattr(os, 'fork') or _LEAF[0]


def _server():
    if not _TOKENS:
        r, w = os.pipe()
        os.set_blocking(r, False)
        os.write(w, b'+' * jobs())
        _TOKENS.extend((r, w))
    return _TOKENS


def take():
    """A token, if one is spare."""
    try:
        return os.read(_server()[0], 1) == b'+'
    except BlockingIOError:
        return False


def give():
    os.write(_server()[1], b'+')


class Job:
    """`fn()` in a fork; `fd` readable until its pickled result is read whole."""

    def __init__(self, fn, leaf=False):
        r, w = os.pipe()
        sys.stdout.flush()
        sys.stderr.flush()
        pid = os.fork()
        if pid == 0:
            code = 0
            try:
                os.close(r)
                _LEAF[0] = leaf
                try:
                    out = (True, fn())
                except BaseException as e:
                    out = (False, e)
                try:
                    data = pickle.dumps(out, pickle.HIGHEST_PROTOCOL)
                except Exception as e:
                    data = pickle.dumps((False, RuntimeError('sched: unpicklable result: %r' % e)))
                view = memoryview(data)
                while view:
                    view = view[os.write(w, view):]
                sys.stdout.flush()
                sys.stderr.flush()
            except BaseException:
                code = 1
            finally:
                os._exit(code)
        os.close(w)
        self.pid, self.fd, self.chunks, self.data = pid, r, [], None

    def read(self):
        """Read what is there; the result's bytes once whole (the fork reaped), else None."""
        b = os.read(self.fd, 1 << 20)
        if b:
            self.chunks.append(b)
            return None
        os.close(self.fd)
        _, status = os.waitpid(self.pid, 0)
        if status != 0 or not self.chunks:
            raise RuntimeError('sched: a job died (status %d)' % status)
        self.data = b''.join(self.chunks)
        self.chunks = None
        return self.data

    def wait(self):
        while self.data is None:
            self.read()
        return self.data

    def kill(self):
        try:
            os.kill(self.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        os.close(self.fd)
        os.waitpid(self.pid, 0)


def result(data):
    """A job's result from its bytes: its value, or its exception raised."""
    ok, v = pickle.loads(data)
    if not ok:
        raise v
    return v


def spare(n):
    """Up to `n` tokens taken, as many as are spare: how many."""
    if serial():
        return 0
    got = 0
    while got < n and take():
        got += 1
    return got


# the seconds a call's thunks run in this process before the next ones are forked: a fork costs a few hundredths
SLOW = 0.3


def each(fs, No, held=0):
    """Each thunk's `(True, value)` or `(False, the No it raised)`, in order, any other exception raised. The first
    ones run in this process; once they took `SLOW` seconds, or at once with `held` tokens taken already (spent first),
    the last ones are forked while tokens are spare, the rest running here in turn."""
    if serial():
        out = []
        for f in fs:
            try:
                out.append((True, f()))
            except No as e:
                out.append((False, e))
        return out
    forks, t0, out, lo = {}, time.monotonic(), [], len(fs)
    try:
        for i, f in enumerate(fs):
            if held or time.monotonic() - t0 >= SLOW:
                # the last ones not yet forked, while tokens are spare
                while lo - 1 > i:
                    if held:
                        held -= 1
                    elif not take():
                        break
                    lo -= 1
                    forks[lo] = Job(fs[lo], leaf=True)
            try:
                j = forks.pop(i, None)
                if j is None:
                    out.append((True, f()))
                else:
                    try:
                        out.append((True, result(j.wait())))
                    finally:
                        give()
            except No as e:
                out.append((False, e))
        return out
    finally:
        for _ in range(held):
            give()
        for j in forks.values():
            j.kill()
            give()


def ahead(xs, f, moved, No, pace):
    """`[(x, f(x))]` for `xs` in turn up to the first `x` whose result `moved` (it included, the state `f` reads then
    changed), all if none does: a loop's next steps computed at once, each as if no step before it moved. `pace`, a
    list of one item kept between a loop's calls, is the seconds a step takes: measured on the first step, run here,
    if `None`. Steps of a hundredth of a second or more are split among this process and forks while tokens are
    spare, in chunks of about `SLOW` seconds each."""
    out, rest = [], xs
    if pace[0] is None:
        t0 = time.monotonic()
        y = f(xs[0])
        pace[0] = time.monotonic() - t0
        out, rest = [(xs[0], y)], xs[1:]
        if moved(y) or not rest:
            return out
    dt = pace[0]
    held = spare(len(rest) - 1) if dt >= 0.01 else 0
    size = max(1, min(-(-len(rest) // (held + 1)), int(SLOW / max(dt, 1e-3)) + 1))
    chunks = [rest[j:j + size] for j in range(0, len(rest), size)][:held + 1]
    for _ in range(held - (len(chunks) - 1)):
        give()

    def run(ch):
        got = []
        for x in ch:
            got.append((x, f(x)))
            if moved(got[-1][1]):
                break
        return got
    for _, got in each([lambda ch=ch: run(ch) for ch in chunks], No, held=len(chunks) - 1):
        out += got
        if moved(got[-1][1]):
            break
    return out


def first_ok(fs, No):
    """The first of the thunks `fs` not raising `No`, its value; else the first `No` raised (module docstring). They
    run in this process in turn until they took `SLOW` seconds; then the others are all forked (`_first_forked`)."""
    err, t0 = None, time.monotonic()
    for i, f in enumerate(fs):
        if i and not serial() and time.monotonic() - t0 >= SLOW:
            try:
                return _first_forked(fs[i:], No)
            except No as e:
                raise err or e
        try:
            return f()
        except No as e:
            err = err or e
    raise err


def _first_forked(fs, No):
    """`first_ok` with every thunk forked, in order, the first on this process's own token, the others as tokens are
    spare; this process waits."""
    forks, got, nxt, own = {}, {}, 1, False

    def start(m, taken):
        j = Job(fs[m], leaf=True)
        forks[j.fd] = (m, j, taken)
    try:
        start(0, False)
        err, i = None, 0
        while True:
            # the results in order: the first success, else on to the next
            while i in got:
                ok, v = got.pop(i)
                if ok:
                    return v
                if not isinstance(v, No):
                    raise v
                err = err or v
                i += 1
                if i == len(fs):
                    raise err
            while nxt < len(fs):
                if own:
                    own = False
                    start(nxt, False)
                elif take():
                    start(nxt, True)
                else:
                    break
                nxt += 1
            fds = list(forks) + ([_server()[0]] if nxt < len(fs) else [])
            for fd in select.select(fds, [], [])[0]:
                if fd in forks:
                    m, j, taken = forks[fd]
                    data = j.read()
                    if data is not None:
                        del forks[fd]
                        if taken:
                            give()
                        else:
                            own = True
                        try:
                            got[m] = (True, result(data))
                        except BaseException as e:
                            got[m] = (False, e)
    finally:
        for m, j, taken in forks.values():
            j.kill()
            if taken:
                give()


class Pool:
    """The jobs of this process by key (module docstring)."""

    def __init__(self, saved=None, name=None):
        self.done = {}                      # key -> the result's bytes
        self.running = {}                   # fd -> (key, Job)
        self.keys = set()                   # keys running
        self.spec = collections.OrderedDict()   # key -> thunk, offered, not started
        self.on_done = None
        self.inline = serial()
        # results kept from an earlier run, by `name(key)`; and this run's, by the same
        self.saved, self.name, self.kept = saved or {}, name, {}

    def _reuse(self, key):
        """Whether `key`'s result was kept from an earlier run (then done)."""
        if self.name is not None and key not in self.done:
            data = self.saved.get(self.name(key))
            if data is not None:
                self._finish(key, data)
        return key in self.done

    def offer(self, key, fn):
        if not self._reuse(key) and not self.inline and key not in self.keys and key not in self.spec:
            self.spec[key] = fn

    def get(self, items, first=None):
        """`[(key, thunk)]`: the results, in order, each unpickled afresh (`want`, `result`)."""
        return [result(d) for d in self.want(items, first)]

    def want(self, items, first=None):
        """`[(key, thunk)]`: the results' bytes, in order (`result` reads one); those not started are started in
        order, or by `first(key)` from the least (the longest first, say)."""
        items = list(items)
        for key, _ in items:
            self._reuse(key)
        if self.inline:
            for key, fn in items:
                if key not in self.done:
                    self._finish(key, Job.inline(fn))
            return [self.done[key] for key, _ in items]
        todo = collections.OrderedDict((k, f) for k, f in (sorted(items, key=lambda kf: first(kf[0])) if first else items)
                                       if k not in self.done and k not in self.keys)
        need = {k for k, _ in items}
        while not need <= self.done.keys():
            while todo and take():
                k, f = todo.popitem(last=False)
                self.spec.pop(k, None)
                self._start(k, f)
            if not todo:
                while self.spec and take():
                    k, f = self.spec.popitem(last=False)
                    if k in self.done or k in self.keys:
                        give()
                        continue
                    self._start(k, f)
            fds = list(self.running)
            if todo or self.spec:
                fds.append(_server()[0])
            for fd in select.select(fds, [], [])[0]:
                if fd in self.running:
                    key, j = self.running[fd]
                    data = j.read()
                    if data is not None:
                        del self.running[fd]
                        self.keys.discard(key)
                        give()
                        self._finish(key, data)
        return [self.done[k] for k, _ in items]

    def _start(self, key, fn):
        j = Job(fn)
        self.running[j.fd] = (key, j)
        self.keys.add(key)

    def _finish(self, key, data):
        self.done[key] = data
        if self.name is not None:
            self.kept[self.name(key)] = data
        if self.on_done is not None:
            self.on_done(key)


def _inline(fn):
    try:
        out = (True, fn())
    except BaseException as e:
        out = (False, e)
    return pickle.dumps(out, pickle.HIGHEST_PROTOCOL)


Job.inline = staticmethod(_inline)


def canon(x):
    """`x` as nested tuples of its atoms, in an order of its own (sets and dicts sorted, objects by their fields)."""
    if x is None or isinstance(x, (bool, int, float, str, bytes)):
        return x
    if isinstance(x, (list, tuple)):
        return (type(x).__name__,) + tuple(canon(y) for y in x)
    if isinstance(x, dict):
        return ('dict',) + tuple(sorted(((canon(a), canon(b)) for a, b in x.items()), key=repr))
    if isinstance(x, (set, frozenset)):
        return ('set',) + tuple(sorted((canon(y) for y in x), key=repr))
    return (type(x).__name__, canon(vars(x)))


def digest(x):
    """A key of `x`'s value (`canon`)."""
    return hashlib.sha256(repr(canon(x)).encode()).hexdigest()
