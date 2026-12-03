# Track T's cut predicates of `Transcript::merkle` (`ProofF/Transcript/Merkle/Defs.lean`), the Python twin of each:
# `mk-path` (`PathAt k`, label 98), `mk-sib` (`SibAt k j`, 174), `mk-chk1` (`Chk' k`, 83), `mk-chk2` (`Chk k`, 306),
# `mk-coll` (`Coll`, 348), `mk-ret` (`Ret`, 325). They read the snapshot of `MerkleMkC` (key `merkle-mk`: `MerkleC`
# of `t2b.py`, whose `snap` also keeps what the cuts name), so run them with `--contracts merkle-mk`. Each checks every
# conjunct of its Lean predicate:
#   `Fr`: the `Pre` at entry (the snapshot exists only where it held), `X.regs .x2 = X.top` (the frame's entry `sp`),
#     `r .x2 = X.sp`, the thirteen saves, `FrameW` (no write outside `HeapW` so far: the call's `bad` list, which
#     capture fills on every write and the unit driver fills before each check), `Static` (the de Bruijn multiplier and
#     table words; capture faults on a store into code: `M.code = X.m.code`);
#   `Hp`: the blocks in use exactly the entry's, the top at most `tau`;
#   `Tr`: the transcript at `t1` (proof pointer, stream and opening offsets, `checked`, sponge), its proof where it
#     was, the `Proof` and every proof block byte for byte as at entry (`ProofAtH` at the same `t.proof`);
#   `Ph`: `block_length` a power of two (`log2StrictRust = some height`), the phase present, every path's leaf length
#     `w` and sibling count `height`, the positions the queries;
#   `Fx`: the words at `0x0`, `0x8`, `0x10`, `0x18`, `0x28`;  `Ck k`: checked, `k < n`, the first `k` roots the root;
#   `Loop`'s root: the 32 bytes at `a2` in the cut's memory the entry's root;
#   the cut's own registers and slots, the node words (`Digest::words` of `climbTo (P k) j`, `P k`'s root), the node's
#   bytes at `0x30` (`Chk`), `n = |qs|` and the Model's `Ok` with the leaves (`Coll`), `MerkleC`'s post (its `Err` arm
#   the niche and `ErrWordOk`, `t2b.err_slot`) with its heap post (`RetS`) and the exact error (`ErrSlot`: the niche at
#   `sret`, `errCode` at `sret + 8`) (`Ret`).
# A cut's indices are checked against the order of visits in the call (`PathAt k` is the `k`-th visit; `SibAt k j`
# follows `SibAt k (j - 1)` or `PathAt k`). `MUT`: `mk-fx-end` (`Fx`: the paths' end one path short), `mk-sib-node`
# (`SibAt`'s node `climbTo (P k) (j + 1)`), `mk-ret-err` (`ErrSlot`: the code plus one), `mk-hp-top` (`Hp`: the top at
# most `tau - 8`), `mk-ck-next` (`Ck`: the first `k + 1` roots), `mk-tr-t0` (`Tr`: the opening offset of `t`, not
# `t1`), `mk-chk-node` (`Chk`: the node at `0x30` with one bit flipped), `mk-coll-n` (`Coll`: `a5 = n + 1`),
# `mk-loop-root` (`Loop`: the root with one bit flipped). Standard library only.
import copy
import bcmodel
from llff import align_size
from contracts.common import MUT
from contracts import t2b
from contracts.t2 import read_transcript, sponge_eq, proof_blocks, M64

BASE = 0x80010aa4
FRAME = 0x180
MOD = 'Verifier.Transcript.Transcript.Merkle'
STATIC = {0xa00003d0: 0x0218a392cd3d5dbf}
STATIC.update({0xa0000600 + 8 * k: w for k, w in enumerate([
    0x0307020100726f72, 0x091c0e190413080d, 0x0f261a1105281422, 0x1536231f0a301d2e, 0x18120c063f392932,
    0x1e2f2d251027211b, 0x2420170b3e383135, 0x3c332b163d37342c, 0x03070201003a3b2a])})
SAVES = [(0x178, 1), (0x170, 8), (0x168, 9)] + [(0x160 - 8 * k, 18 + k) for k in range(10)]
PAD = 1 << 63


def L(n):
    return BASE + 4 * n


def words(d):
    """`Model.digestWordsRust`: four little-endian doublewords."""
    return [int.from_bytes(d[8 * i:8 * i + 8], 'little') for i in range(4)]


def climb(idx, leaf, sibs):
    """`climbTo P j` for `j = 0 .. |sibs|`."""
    node = bcmodel.keccak256(bytes(b for w in leaf for b in t2b.le_bytes(w)))
    out = [node]
    for j, s in enumerate(sibs):
        node = bcmodel.keccak256(node + s if (idx >> (j % 64)) & 1 == 0 else s + node)
        out.append(node)
    return out


class Snap(tuple):
    """`t2b.MerkleC`'s snapshot `(kind, rows, t)`, with the cuts' context in `x`."""


class MerkleMkC(t2b.MerkleC):
    def snap(self, c):
        s = Snap(super().snap(c))
        e, R = c.emu, list(c.regs)
        a = R[11]
        t0 = copy.deepcopy(read_transcript(e, a))
        off = t0['opening']
        q = t0['proof']
        ocnt = e.peek(q + 40)
        hdr = (e.peek(q + 32) + 24 * off) & M64
        present = off < ocnt
        pp = e.peek(hdr + 8)
        n = e.peek(hdr + 16) if present else 0
        paths = []
        for k in range(min(n, 1 << 12)):
            p = (pp + 56 * k) & M64
            lp, ll, sp_, sl, idx = e.peek(p + 8), e.peek(p + 16), e.peek(p + 32), e.peek(p + 40), e.peek(p + 48)
            leaf = [e.peek(lp + 8 * j) for j in range(min(ll, 1 << 12))]
            sibs = [e.get_bytes(sp_ + 32 * j, 32) for j in range(min(sl, 64))]
            paths.append(dict(addr=p, lp=lp, ll=ll, sp=sp_, sl=sl, idx=idx, leaf=leaf, climb=climb(idx, leaf, sibs)))
        bl, w = R[13], R[16]
        pow2 = bl != 0 and bl & (bl - 1) == 0
        height = t2b.ctz(bl) if pow2 else 0
        qs = [e.peek(R[14] + 8 * k) for k in range(min(R[15], 1 << 16))]
        root = e.get_bytes(R[12], 32)
        shape = all(p['ll'] == w and p['sl'] == height for p in paths)
        pos = [p['idx'] for p in paths] == qs
        checked = t0['checked'] != 0
        roots = [p['climb'][-1] == root for p in paths]
        code = 1 if not pow2 else 4 if not present else 5 if not shape else 6 if not pos else 7
        t1 = copy.deepcopy(t0)
        t1['opening'] = off + 1
        pbytes = [(q, e.get_bytes(q, 48))] + [(b, e.get_bytes(b, z)) for b, z in proof_blocks(e, q)]
        s.x = dict(R=R, sp=c.sp, tau=c.tau, live0={b: v[0] for b, v in c.cap.live.items()}, t1=t1, q=q, hdr=hdr,
                   pp=pp, n=n, paths=paths, height=height, w=w, pow2=pow2, present=present, shape=shape, pos=pos,
                   checked=checked, roots=roots, root=root, code=code, pbytes=pbytes, v={})
        return s

    def stop(self, c, x, mem):
        return t2b.MerkleC.stop(self, c, x, mem)


# ---- the cuts ----

def ctx(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'MerkleC' and isinstance(cc.data, Snap):
            return f, cc, cc.data.x
    return f, None, None


def fr(cap, f, cc, d):
    x, sp, R = cap.x, cap.x[2], d['R']
    if f.sp != d['sp'] or f.regs[2] != d['sp']:
        return 'Fr: the entry sp'
    if sp != (d['sp'] - FRAME) & M64:
        return 'Fr: sp'
    for o, r in SAVES:
        if cap.peek(sp + o) != R[r]:
            return 'Fr: saved x%d' % r
    if cc.bad:
        return 'Fr: FrameW (a write at %x)' % cc.bad[0]
    if any(cap.peek(a) != v for a, v in STATIC.items()):
        return 'Fr: Static'
    return None


def hp(cap, d):
    now = {b: v[0] for b, v in cap.live.items()}
    if now != d['live0']:
        return 'Hp: the blocks in use are not the entry\'s'
    tau = d['tau'] - (8 if 'mk-hp-top' in MUT else 0)
    return None if cap.hi <= tau else 'Hp: the top above tau'


def tr(cap, d):
    R, t1 = d['R'], d['t1']
    a = R[11]
    got = read_transcript(cap, a)
    for k in ('proof', 'off', 'opening', 'checked'):
        want = t1[k] - (1 if k == 'opening' and 'mk-tr-t0' in MUT else 0)
        if got[k] != want:
            return 'Tr: %s' % k
    if not sponge_eq(cap, a, t1['sponge']):
        return 'Tr: sponge'
    if any(cap.get_bytes(b, len(z)) != z for b, z in d['pbytes']):
        return 'Tr: the proof changed'
    return None


def ph(d):
    if not d['pow2']:
        return 'Ph: log2StrictRust'
    if not d['present']:
        return 'Ph: no phase'
    if not d['shape']:
        return 'Ph: shape'
    return None if d['pos'] else 'Ph: positions'


def fx(cap, d):
    sp, R = cap.x[2], d['R']
    n = d['n'] - (1 if 'mk-fx-end' in MUT else 0)
    want = {0x0: d['hdr'], 0x8: R[10], 0x10: (d['pp'] + 56 * n) & M64, 0x18: R[12], 0x28: PAD}
    for o, v in want.items():
        if cap.peek(sp + o) != v:
            return 'Fx: slot 0x%x' % o
    return None


def ck(d, k):
    if not d['checked']:
        return 'Ck: unchecked'
    if not 0 <= k < d['n']:
        return 'Ck: k %d not below n %d' % (k, d['n'])
    kk = k + 1 if 'mk-ck-next' in MUT else k
    return None if all(d['roots'][:kk]) else 'Ck: an earlier root differs'


def flip(b, i=17, bit=4):
    b = bytearray(b)
    b[i] ^= bit
    return bytes(b)


def root_at(cap, d):
    want = flip(d['root']) if 'mk-loop-root' in MUT else bytes(d['root'])
    return None if bytes(cap.get_bytes(d['R'][12], 32)) == want else 'Loop: the root at M differs'


def loop(cap, f, cc, d, k):
    return (fr(cap, f, cc, d) or hp(cap, d) or tr(cap, d) or ph(d) or fx(cap, d) or ck(d, k) or root_at(cap, d))


def node_r(x, d_):
    ws = words(d_)
    return None if (x[26], x[27], x[8], x[18]) == tuple(ws) else 'NodeR'


def path_k(d, a):
    off = (a - d['pp']) & M64
    return off // 56 if off % 56 == 0 else -1


def visit(d, name):
    v = d['v'].get(name, 0)
    d['v'][name] = v + 1
    return v


def cut_path(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no MerkleMkC snapshot'
    k = visit(d, 'path')
    d['v']['cur'], d['v']['lastj'] = k, -1
    r = loop(cap, f, cc, d, k)
    if r:
        return 'PathAt %d: %s' % (k, r)
    return None if cap.x[18] == (d['pp'] + 56 * k) & M64 else 'PathAt %d: s2' % k


def cut_sib(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no MerkleMkC snapshot'
    x, sp = cap.x, cap.x[2]
    k = path_k(d, cap.peek(sp + 0x20))
    j = x[21]
    if k != d['v'].get('cur') or j != d['v'].get('lastj', -1) + 1:
        return 'SibAt: out of order (k %d j %d)' % (k, j)
    d['v']['lastj'] = j
    r = loop(cap, f, cc, d, k)
    if r:
        return 'SibAt %d %d: %s' % (k, j, r)
    p = d['paths'][k]
    if not j < d['height']:
        return 'SibAt: j not below height'
    if x[22] != (p['sp'] + 32 * j) & M64 or x[24] != (p['sp'] + 32 * d['height']) & M64 or x[23] != p['idx']:
        return 'SibAt %d %d: s6, s8 or s7' % (k, j)
    jj = j + 1 if 'mk-sib-node' in MUT else j
    if jj >= len(p['climb']):
        return 'SibAt %d %d: no node %d' % (k, j, jj)
    r = node_r(x, p['climb'][jj])
    return None if r is None else 'SibAt %d %d: %s' % (k, j, r)


def cut_chk(regs):
    def pred(cap):
        f, cc, d = ctx(cap)
        if d is None:
            return 'no MerkleMkC snapshot'
        x, sp = cap.x, cap.x[2]
        k = path_k(d, cap.peek(sp + 0x20) if regs else x[18])
        name = 'Chk\'' if regs else 'Chk'
        if k != d['v'].get('cur'):
            return '%s: path %d, current %s' % (name, k, d['v'].get('cur'))
        r = loop(cap, f, cc, d, k)
        if r:
            return '%s %d: %s' % (name, k, r)
        root = d['paths'][k]['climb'][-1]
        if regs:
            r = node_r(x, root)
            return None if r is None else '%s %d: %s' % (name, k, r)
        root = flip(root) if 'mk-chk-node' in MUT else bytes(root)
        return None if bytes(cap.get_bytes(sp + 0x30, 32)) == root else '%s %d: the node at 0x30' % (name, k)
    return pred


def cut_coll(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no MerkleMkC snapshot'
    x, sp = cap.x, cap.x[2]
    if visit(d, 'coll'):
        return 'Coll visited twice'
    r = fr(cap, f, cc, d) or hp(cap, d) or tr(cap, d)
    if r:
        return 'Coll: ' + r
    if cap.peek(sp + 0x8) != d['R'][10] or x[18] != d['pp'] or x[15] != d['n'] + (1 if 'mk-coll-n' in MUT else 0):
        return 'Coll: 0x8, s2 or a5'
    if d['n'] != d['R'][15]:
        return 'Coll: n is not |qs|'
    kind, rows, t = cc.data[:3]
    if kind != 'ok' or t['opening'] != d['t1']['opening']:
        return 'Coll: the Model fails'
    return None if [w for _, w in rows] == [p['leaf'] for p in d['paths']] else 'Coll: the Model\'s leaves'


def cut_ret(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no MerkleMkC snapshot'
    if visit(d, 'ret'):
        return 'Ret visited twice'
    r = fr(cap, f, cc, d)
    if r:
        return 'Ret: ' + r
    kind = cc.data[0]
    r = cc.con.post(cc, None)
    if r:
        return 'Ret: Spec: ' + r
    slot = d['R'][10]
    now = {b: v[0] for b, v in cap.live.items()}
    if any(now.get(b) != z for b, z in d['live0'].items()):
        return 'Ret: PostRel: an entry block was freed'
    new = {b: z for b, z in now.items() if b not in d['live0']}
    want = cc.con.bufs(cc, None)
    if sorted(new.items()) != sorted(want):
        return 'Ret: the new blocks are not the result\'s buffer'
    D = t2b.alloc_p(16 * d['R'][15])
    if any(b + z > d['tau'] + D for b, z in new.items()):
        return 'Ret: PostRel: a new block ends above tau + D'
    if kind == 'ok':
        return None
    code = d['code'] + (1 if 'mk-ret-err' in MUT else 0)
    if cap.peek(slot) != M64 or cap.peek(slot + 8) != code:
        return 'Ret: ErrSlot: niche %x code %d, want code %d' % (cap.peek(slot), cap.peek(slot + 8), code)
    return None


CUTS = {'mk-path': (MOD, L(98), cut_path), 'mk-sib': (MOD, L(174), cut_sib), 'mk-chk1': (MOD, L(83), cut_chk(True)),
        'mk-chk2': (MOD, L(306), cut_chk(False)), 'mk-coll': (MOD, L(348), cut_coll), 'mk-ret': (MOD, L(325), cut_ret)}
