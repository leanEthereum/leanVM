"""`verify_keccak`'s rules: its family (`CoreMode.vkQC`): its layers' returned cursors (step `s`'s, `CoreMode.vkCurs`),
the stream parameter, and the values whose exponents its `tau_g = g^τ`, `9 <= τ <= 28`, fixes (`CoreMode.vkE`)."""

# its layers' runs at their records' words (`postQ`), loads naming stored words (`hv`), runs made up for its reads and
# its callees' runs (`der`)
FEATURES = {'verify_keccak': [{'postQ', 'hv', 'der'}]}

from fnrules import val, lean_def
from sigseed import sig, cell, num, ex, run, stream

CAPE = 2 ** 62
# its layers' returned cursors, as its Lean data says, and its stream
VK_CURS = lean_def('verify_keccak', 'Fam', 'vkCurs')
VK_STREAM = val('verify_keccak', 'stream')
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


def fam(k, r):
    """`CoreMode.vkQC`: a read `c < (23 - s)·96 + 97` words past step `s`'s returned cursor, one of the stream's
    `[stream]·[0, 8192)`; else a residual true at every `τ` (`vk_at`)."""
    if k != 'verify_keccak':
        return False
    rr = r[2] if r[0] == 'under' else r
    if rr[0] == 'sub':
        c, q = rr[1], rr[2]
        return q == ((((VK_STREAM, 1),), 0), 1, ('num', 0), ('num', 8192)) and len(c[0]) == 1 and \
            c[0][0][1] == 1 and c[0][0][0] in VK_CURS and c[1] < (23 - VK_CURS.index(c[0][0][0])) * 96 + 97
    return all(vk_at(t, r) for t in range(9, 29))


def arg_bound(k, x):
    """Its exponent bound of `x` (`vkQC`), plus one."""
    if k != 'verify_keccak':
        return None
    es = [vk_e(t).get(x) for t in range(9, 29)]
    return None if None in es or max(es) >= CAPE else max(es) + 1


# ---- its counts (`scripts/count`)

# counted within a ratio of these words (`verify_sub`'s `vsCountT`) and its ratios checked (`Count/RatioV`): order,
# Lean name
RATIO_WORDS = {'verify_keccak': 56404}
RATIOV = {'verify_keccak': (1, 'Vk')}

# ---- its contract (`sigc.py`), given by hand

# `verify_keccak(fs0..fs4, cursor, tau_g, chi, output_words, in_point, slices, tabs, stream)`: parameter `i` is frame
# cell `2 + i`. It reads the first layer's `48` stream words at the cursor, the table sumcheck's point `chi` (its pack
# coordinates directly, the rest through the first claim's point, `[0, τ)`, `τ` the exponent of `tau_g`) and the
# `34` output words; it writes the input opening's point at `in_point` (the pack coordinates, the instance coordinates
# `[4, τ)` and the slot from `τ`) and the `64` slices.
VK_CUR, VK_TG, VK_CHI, VK_OW, VK_IP, VK_SL, VK_TABS = 7, 8, 9, 10, 11, 12, 13
# its `stream` parameter's cell
VK_C_STREAM = 2 + VK_STREAM


def _vk():
    pre, post = [], []
    for k in range(48):
        pre.append(cell(k, [(VK_CUR, 1)]))
        if k < 4:
            pre.append(cell(k, [(VK_CHI, 1)]))
        if k < 34:
            pre.append(cell(k, [(VK_OW, 1)]))
    for k in range(5):
        post.append(cell(k, [(VK_TG, 1), (VK_IP, 1)]))
        if k < 4:
            post.append(cell(k, [(VK_CHI, 1)]))
            post.append(cell(k, [(VK_IP, 1)]))
    tabs = [run(cell(0, [(VK_TABS, 1)]), num(0), num(64), 1, 0), run(cell(0, [(VK_TABS, 1)]), num(0), num(2048), 1, 0),
            stream(VK_C_STREAM)]
    chi = run(cell(0, [(VK_CHI, 1)]), num(0), ex(VK_TG), 1, 0)
    postR = [run(cell(0, [(VK_CUR, 1)]), num(0), num(48), 1, 0), chi,
             run(cell(0, [(VK_OW, 1)]), num(0), num(34), 1, 0), run(cell(0, [(VK_SL, 1)]), num(0), num(64), 1, 0)] + \
        tabs + [run(cell(0, [(VK_IP, 1)]), num(4), ex(VK_TG), 1, 0)]
    return sig(range(15), None, range(15, 21), pre=pre, preR=[chi] + tabs, post=post, postR=postR)


CONTRACTS = {'verify_keccak': _vk()}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
