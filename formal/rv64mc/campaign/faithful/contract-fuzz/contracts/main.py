# `main` (`MainStopC`): the stop's positive control, and `MainNoStopProbe`, the review's negative control (a
# `Stop := False` contract on a function that halts on a truncated input).
from contracts.common import Contract, BOT, TOP, MIN_SIZE, INPUT, stop_exact


def decodes(words):
    """`decodeInput` (`EndStatement.lean`): the input's counts consume exactly its words."""
    i = 0

    def take(n):
        nonlocal i
        if n > len(words) - i:
            raise ValueError
        i += n
        return words[i - n:i]
    try:
        n, = take(1)
        take(n)
        take(4)
        n, = take(1)
        take(2 * n)
        phases, = take(1)
        for _ in range(phases):
            paths, = take(1)
            for _ in range(paths):
                take(1)
                n, = take(1)
                take(n)
                h, = take(1)
                take(4 * h)
    except ValueError:
        return False
    return i == len(words)


class MainStopC(Contract):
    """`main(len)`: scoped (every block freed on return); the stop exact, `a0 = 2 ∧ (¬ Room τ P ∨ Fail)` with
    `Fail` the input not decoding and `P` the whole heap, so `Room` holds at entry and only `Fail` justifies a stop."""
    name = 'MainStopC'
    modules = ('Main',)
    shape = 'scoped'
    stops = True

    def P(self, c):
        return TOP - BOT - MIN_SIZE

    def stop(self, c, x, mem):
        n = c.regs[10]
        words = [mem.peek(INPUT + 8 * k) for k in range(n)]
        return stop_exact(c, x, self.P(c), not decodes(words))


class MainNoStopProbe(MainStopC):
    """The negative control: as `MainStopC` but `Stop := False`; must fail on a truncated input."""
    name = 'MainNoStopProbe'
    stops = False


# ---- `MainC` (`Rv64mcFaithful/ProofF/Main/Defs.lean`) ----
# `MainPostC`: `a0 ∈ {0, 1}` and `a0 = 0 ↔ MainAcc words` (the input decodes, `Bytecode::new` accepts its bytecode,
# `verify_execution` returns `Ok`). `verifyExecutionRust`'s side is `walk`'s twin's (`contracts/walk.py`, run in the
# same capture: `--contracts walk,mainc`), and, where `WALK_ORACLE` names a JSON file (`sha1` of the input's bytes to
# `mainVerdictRust`, written by `lake exe rv64mc-model`, `run_we0.sh oracle`), also the Lean Model's own verdict.
# `MainStopC`: `MainStopH` (`HeapStop` at `decodeP` from the heap's bottom, or `InputStop`: the input does not
# decode) or `WalkStopAt` (`a0 = 2`, the input decodes, `Bytecode::new` accepts, and `walkFail` or
# `verifyBound < walkP`, from the twin). The frame is `HeapW env [] []`: no heap shape (`shape = 'heapw'`).
# `MUT`: `main-flip` (the verdict read flipped on every return: the iff), `main-iff-oneway` (only `a0 = 0 → MainAcc`
# checked), `main-stop-nobound` (`WalkStopAt` without `verifyBound < walkP`), `main-stop-nofail` (without `walkFail`).
import hashlib, json, os
from llff import align_size
import bcmodel
from contracts.common import MUT, room, stop_abort

VERIFY_BOUND = 64 * 2 ** 20
MAX_DECODE_WORDS, INPUT_CAPACITY = 2 ** 24, 2 ** 25
_ORACLE = []


def oracle():
    if not _ORACLE:
        p = os.environ.get('WALK_ORACLE')
        _ORACLE.append(json.load(open(p)) if p and os.path.exists(p) else {})
    return _ORACLE[0]


def vec_bytes(n, size):
    return 0 if n == 0 else align_size(size * n)


def decode_p(dec):
    """`decodeP`: `mainPeak` of the decoded counts (`Main/DecodeStmt.lean`)."""
    bc, _, stream, phases = dec
    nb = len(bc)
    k = (nb // 16).bit_length() - 1 if nb >= 16 else 0
    if nb != 16 * 2 ** k:
        return 0
    share = bcmodel.outer_bound(k) + bcmodel.new_bound(k) + 16 * bcmodel.block_len(k) + 2144
    allocs = vec_bytes(len(stream), 16) + vec_bytes(len(phases), 24) + sum(
        vec_bytes(len(ph), 56) + sum(vec_bytes(len(leaf), 8) + vec_bytes(len(sib) // 4, 32) for _, leaf, sib in ph)
        for ph in phases)
    return share + allocs + VERIFY_BOUND


def main_facts(cap, n):
    """The input, its decoding, `Bytecode::new`'s acceptance and `walk`'s twin (None where `walk` never ran)."""
    from contracts.walk import decode
    words = [cap.peek(INPUT + 8 * k) for k in range(n)]
    dec = decode(words)
    new = bcmodel.new_rust(dec[0]) if dec is not None else None
    w = getattr(cap, 'walk_call', None)
    R = w.con.result(w) if w is not None and w.data is not None else None
    return words, dec, new, R


def post_c(a0, acc):
    """`MainPostC`'s check: None or the failure. `acc` is `MainAcc words`."""
    if a0 not in (0, 1):
        return 'a0 = %d, not 0 or 1' % a0
    if 'main-flip' in MUT:
        a0 ^= 1
    if 'main-iff-oneway' in MUT:
        return None if a0 != 0 or acc else 'a0 = 0 without MainAcc'
    return None if (a0 == 0) == acc else 'a0 = %d but MainAcc is %s' % (a0, acc)


def stop_c(a0, decodes_, room_, new_, fail, walk_p):
    """`MainStopC`'s check on a halt with `a0`: which disjunct holds, or None. `fail` and `walk_p` are `walkFail` and
    `walkP` at the decoded input (None where `walk` never ran)."""
    if a0 != 2:
        return None
    if not decodes_:
        return 'InputStop'
    if not room_:
        return 'HeapStop at decodeP'
    if new_ and fail is not None:
        if fail and 'main-stop-nofail' not in MUT:
            return 'WalkStopAt (walkFail)'
        if VERIFY_BOUND < walk_p and 'main-stop-nobound' not in MUT:
            return 'WalkStopAt (verifyBound < walkP)'
    return None


class MainCC(Contract):
    name = 'MainC'
    modules = ('Main',)
    shape = 'heapw'
    stops = True

    def pre(self, c):
        n = c.regs[10]
        if not n <= INPUT_CAPACITY:
            return 'MainPreH: more words than inputCapacity'
        if not n < MAX_DECODE_WORDS:
            return 'words.length < maxDecodeWords'
        return None

    def snap(self, c):
        return dict(n=c.regs[10])

    def acc(self, c):
        words, dec, new, R = main_facts(c.cap, c.data['n'])
        if dec is None or new is None:
            return False, None
        if R is None or R['outcome'] == 'incomplete':
            return None, 'Bytecode::new accepts but walk\'s twin has no verdict'
        v = R['outcome'] == 'ok'
        o = oracle()
        if o:
            key = hashlib.sha1(b''.join(x.to_bytes(8, 'little') for x in words)).hexdigest()
            if key in o:
                from contracts.walk import STATS
                STATS['oracle %s' % ('agrees' if o[key] == v else 'DISAGREES')] += 1
                if o[key] != v:
                    return None, 'mainVerdictRust (Lean) %s, walk twin %s' % (o[key], v)
        return v, None

    def post(self, c, r):
        if r[10] not in (0, 1):
            return 'a0 = %d, not 0 or 1' % r[10]
        acc, err = self.acc(c)
        if err:
            return err
        from contracts.walk import STATS
        STATS['main returns %d, MainAcc %s' % (r[10], acc)] += 1
        return post_c(r[10], acc)

    def stop(self, c, x, mem):
        r = stop_abort(c, x)
        if r is not None:
            return r
        words, dec, new, R = main_facts(c.cap, c.data['n'])
        ok = R is not None and R['outcome'] != 'incomplete'
        why = stop_c(x[10], dec is not None, dec is None or room(BOT, decode_p(dec)), new is not None,
                     R['fail'] if ok else None, R['P'] if ok else None)
        from contracts.walk import STATS
        STATS['main stop: %s' % why] += 1
        return None if why else 'stops on a decodable input with room for decodeP, and no WalkStopAt'

    def out(self, c, a):
        return False

    def P(self, c):
        return 1 << 62


CONTRACTS = {'mainc': [MainCC()]}
