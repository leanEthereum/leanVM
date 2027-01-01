"""`verify_keccak`'s rules: its contracts (`CONTRACTS`), its loop's included; its family (`CoreMode.vkQC`): its
layers' returned cursors (step `s`'s, `CoreMode.vkCurs`) and its opening's last cursor (`CoreMode.vkOpen`), the stream
parameter, and the values whose exponents its `tau_g = g^τ`, `9 <= τ <= 28`, fixes (`CoreMode.vkE`); its loop's reads of
the stream (`ST_LOOPS`); its counts."""

# its layers' runs at their records' words (`postQ`), loads naming stored words (`hv`), runs made up for its reads and
# its callees' runs (`der`)
FEATURES = {'verify_keccak': [{'postQ', 'hv', 'der'}]}

from sigseed import sig, cell, num, ex, run, prun, stream, caller_stream
import fnrules
from fnrules import val, lean_def, lean_def_at

# the output and input words' weights `verify_shift` writes, a round record's words
WEIGHTS = fnrules.guest_const('KECCAK_OUT_WORDS') + fnrules.guest_const('KECCAK_IN_WORDS')
SLOTS = fnrules.guest_const('OPEN_SLOTS')
# a round record's sponge slot (a pointer to the sponge), and the sponge's cells past it (`sigc.SPONGE_CELLS`)
RFS, _SP = fnrules.guest_const('ROUND_FS'), range(8, fnrules.guest_const('KECCAK_STATE'))
_FS = run(cell(RFS, [(3, SLOTS), (5, 1)]), num(0), num(1), 1, 0)
# the pack coordinates of `rho` it reads, the slot coordinates it writes past `z_vals·tau_g`, the slices
PACK_LOG = fnrules.guest_const('KECCAK_PACK_LOG')
SLOT_LOG = fnrules.guest_const('QKECCAK_SLOT_LOG')
SLICES = fnrules.guest_const('BASE_FIELD_BITS')
# the words read at its cursor before its loop: the committed outputs' value, then its first layer's (`vkRd`)
VK_RD = lean_def('verify_keccak', 'Fam', 'vkRd')
VK_STREAM = val('verify_keccak', 'stream')

# `tau_g`'s exponent at most `28` (`Res.expFacts`, `EndExec.VkQ`), as its Lean data says
EXP_FACTS = lean_def('verify_keccak', 'Data', 'expFacts')

# its loop reads the proof stream past its record's cursor (`CoreMode.stLoops`), as its Lean data says
ST_LOOPS = {e[0]: e[1:] for e in lean_def('verify_keccak', 'Data', 'stLoops')}

# `verify_keccak(fs0, cursor, tau_g, rho, weights, in_value, out_value, z_vals, slices, stream)`, `tau_g = g^τ`:
# the cursor's first words, `rho`'s pack coordinates and run `[0, τ)`, the weights; it writes the point `z_vals`, its
# run `[0, τ + SLOT_LOG)`, the slot coordinates at `z_vals·tau_g`, and the slices; it returns the sponge, the cursor
# and the ring map's first challenge
CONTRACTS = {
    'verify_keccak': sig(
        10, 3,
        pre=[cell(k, [(4, 1)]) for k in range(1 + VK_RD)] + [cell(k, [(6, 1)]) for k in range(PACK_LOG)] +
        [cell(k, [(7, 1)]) for k in range(WEIGHTS)],
        preR=[run(cell(0, [(6, 1)]), num(0), ex(5), 1, 0), stream(12)],
        post=[cell(k, [(5, 1), (10, 1)]) for k in range(SLOT_LOG)] + [cell(k, [(10, 1)]) for k in range(PACK_LOG)] +
        [cell(k, [(11, 1)]) for k in range(SLICES)],
        postR=[run(cell(0, [(10, 1)]), num(0), ex(5, SLOT_LOG), 1, 0), run(cell(0, [(11, 1)]), num(0), num(SLICES), 1, 0)]),
    # its loop `(x, N, rounds, z_pack, last_point, point)` over the pack coordinates past the first `PACK_LOG`: the
    # round at `x` from the record `rounds·x^SLOTS`, up to `N = pack_g`, two words past the record's cursor (its caller's
    # stream, `ST_LOOPS`); it writes `z_pack·x` and the next record; each record's sponge slot has the sponge's cells past it
    'verify_keccak_loop0': sig(
        6, 0,
        pre=[cell(k, [(3, SLOTS), (5, 1)]) for k in range(SLOTS)],
        preR=[run(cell(0, [(7, 1)]), ex(3), ex(4), 1, 0), run(cell(0, [(8, 1)]), ex(3), ex(4), 1, 0),
              caller_stream(VK_STREAM), _FS],
        term=['(%s, %s)' % (ex(3), ex(4))],
        postL=[run(cell(0, [(6, 1)]), ex(3), ex(4), 1, 0)] +
        [run(cell(0, [(5, 1)]), ex(3), ex(4), SLOTS, SLOTS + f) for f in range(SLOTS)],
        preP=[prun(_FS, _SP)], postLP=[prun(run(cell(0, [(5, 1)]), ex(3), ex(4), SLOTS, SLOTS + RFS), _SP)]),
}

CAPE = 2 ** 62
# its layers' returned cursors and its opening's last cursor, the words read past it, as its Lean data says
VK_CURS = lean_def('verify_keccak', 'Fam', 'vkCurs')
VK_OPEN = lean_def('verify_keccak', 'Fam', 'vkOpen')
VK_TAIL = lean_def('verify_keccak', 'Fam', 'vkTail')
# the order of `g`, and the exponents at `τ` (`CoreMode.vkTab`), as its Lean data says
VK_ORD = lean_def('verify_keccak', 'Fam', 'gOrd')


_VK_E = {}


def vk_e(t):
    """`CoreMode.vkTab`: the exponents at `τ = t` (`pack_g~0` is `g^-4`, modulo the order `2^64 - 1`)."""
    if t not in _VK_E:
        _VK_E[t] = dict(lean_def('verify_keccak', 'Fam', 'vkTab', t))
    return _VK_E[t]


def vk_ev(E, c):
    """`CoreMode.vkEv`: a cell over known values' exponent, modulo the order (`None`: an unknown base)."""
    t = c[1]
    for x, e in c[0]:
        if x not in E:
            return None
        t += E[x] * e
    return t % VK_ORD


def vk_idx(E, i):
    if i[0] == 'num':
        return vk_ev(E, ((), i[1]))
    if i[0] == 'val':
        return vk_ev(E, (((i[1], 1),), 0))
    return vk_ev(E, i[1])


def vk_split(E, c):
    """`CoreMode.vkSplit`: a cell's unknown bases (in order) and its known part's exponent."""
    u = tuple(b for b in c[0] if b[0] not in E)
    return u, vk_ev(E, (tuple(b for b in c[0] if b[0] in E), c[1]))


def vk_at(t, r):
    """`CoreMode.vkAt`: the residual decided at `τ = t`."""
    E = vk_e(t)
    if r[0] == 'under':
        return vk_at(t, r[2])
    if r[0] == 'lt':
        a, b = vk_idx(E, r[1]), vk_idx(E, r[2])
        return a is not None and b is not None and a < CAPE and b < CAPE and a < b
    if r[0] == 'subR':
        (qb, qS, ql, qh), (rb, rS, rl, rh) = r[1], r[2]
        uq, kq = vk_split(E, qb)
        ur, kr = vk_split(E, rb)
        lq, hq, lr, hr = vk_idx(E, ql), vk_idx(E, qh), vk_idx(E, rl), vk_idx(E, rh)
        if uq != ur or None in (kq, kr, lq, hq, lr, hr) or not 0 < rS or not hq - lq <= 64:
            return False
        if not all(v < CAPE for v in (kq, kr, lq, hq, lr, hr)) or not kq + qS * hq < CAPE:
            return False
        for j in range(lq, hq):
            x = kq + qS * j
            if x < kr or (x - kr) % rS or not lr <= (x - kr) // rS < hr:
                return False
        return True
    return False


def sub(k, c):
    """A read `c < VK_RD` words past a layer's returned cursor, or `c < VK_TAIL` past its opening's last cursor, one of
    the stream's `[stream]·[0, 4096)` (`fam`'s first arm)."""
    if k != 'verify_keccak' or len(c[0]) != 1 or c[0][0][1] != 1:
        return None
    x = c[0][0][0]
    if (x in VK_CURS and c[1] < VK_RD) or (x == VK_OPEN and c[1] < VK_TAIL):
        return ('sub', c, ((((VK_STREAM, 1),), 0), 1, ('num', 0), ('num', 4096)))
    return None


def fam(k, r):
    """`CoreMode.vkQC`: a read `c < VK_RD` words past step `s`'s returned cursor, or `c < VK_TAIL` past its opening's
    last cursor, one of the stream's `[stream]·[0, 4096)`; else a residual true at every `τ` (`vk_at`)."""
    if k != 'verify_keccak':
        return False
    rr = r[2] if r[0] == 'under' else r
    if rr[0] == 'sub':
        c, q = rr[1], rr[2]
        if q != ((((VK_STREAM, 1),), 0), 1, ('num', 0), ('num', 4096)) or len(c[0]) != 1 or c[0][0][1] != 1:
            return False
        x = c[0][0][0]
        return (x in VK_CURS and c[1] < VK_RD) or (x == VK_OPEN and c[1] < VK_TAIL)
    return all(vk_at(t, r) for t in range(9, 29))


def arg_bound(k, x):
    """Its exponent bound of `x` (`vkQC`), plus one."""
    if k != 'verify_keccak':
        return None
    es = [vk_e(t).get(x) for t in range(9, 29)]
    return None if None in es or max(es) >= CAPE else max(es) + 1


# ---- its counts (`scripts/count`)

# counted within a ratio of its subtree's words (`verify_sub`'s `vsCountT`) and its ratios checked (`Count/RatioV`):
# order, Lean name
def _rest_words(C):
    """`vkRestBound` (`B1/KeccakGkr/VkCW.lean`): the most words, over `9 <= τ <= 28`, of its buffers, its loop's frames
    and its callees, their loops' iterations by their words certificates (`Memory/GuestWords`)."""
    from core import L
    cert = C.g.words_certs()
    fs = lambda n: C.fs(L(n))
    it = lambda k: max(max(cert[L(n)][3][0], fs(n)) for n in ('keccak_layer__L0_loop%d' % k, 'keccak_layer__L1_loop%d' % k))
    layer = lambda y: y + 504 + it(0) * (y // 8 + 1) + it(1) * (y % 8 + 1)
    return max(286 + 30 + 5 * y + y * fs('verify_keccak_loop0') + fs('keccak_plain_rounds__L4') +
               fs('keccak_plain_rounds__L6') + fs('keccak_layer__L1') + 11 * fs('keccak_layer__L0') + 12 * layer(y)
               for y in range(6, 26))


RATIO_WORDS = {'verify_keccak': lambda C, n: C.fs(n) + _rest_words(C)}
RATIOV = {'verify_keccak': (1, 'Vk')}

# a pointer to the sponge at entry (parameter 0), one to the next sponge returned (return 0) (`sigc.SPONGE`)
SPONGE = {k: (0, 0) for k in fnrules.names('verify_keccak')}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
