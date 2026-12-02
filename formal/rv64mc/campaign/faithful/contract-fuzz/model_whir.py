# The Python references of `contracts/whir.py` against the Lean Model (`model_route.py`): random arguments for each
# of `lanesOfRust`, `subspaceRootsRust`, `deriveConfigRust`, `SubspaceRust.at`, `foldRowRust`,
# `sampleQueriesRust` (run on a transcript state with an empty proof: it reads only the sponge) and
# `SpongeRust.duplex`, evaluated by both, in one Lean program. Standard library only.
#
#   python3 -I model_whir.py N SEED     (N cases per function; run from formal/rv64mc's contract-fuzz directory)
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import model_route, capture
from contracts import whir

M64 = (1 << 64) - 1

SRC = '''open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier Rv64mc.Model

def bv (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
def kk (n : Nat) : K := BF64.ofBitVec (bv n)
def kn (k : K) : String := toString k.toBitVec.toNat
def en (e : E) : String := s!"{(limbs e).1.toNat} {(limbs e).2.toNat}"
def ee : List Nat → List E
  | a :: b :: r => ofLimbsW (bv a, bv b) :: ee r
  | _ => []
def rounds : List Nat → List FoldRound
  | a :: b :: c :: d :: r => ⟨ofLimbsW (bv a, bv b), ofLimbsW (bv c, bv d)⟩ :: rounds r
  | _ => []
def pend : List Nat → List (E × BitVec 64)
  | a :: b :: c :: r => (ofLimbsW (bv a, bv b), bv c) :: pend r
  | _ => []
def sponge (l : List Nat) : SpongeRust :=
  let g := if l.getD 0 0 = 1 then some (ofLimbsW (bv (l.getD 1 0), bv (l.getD 2 0))) else none
  let st := ((l.drop 3).take 25).map bv
  let n := l.getD 28 0
  let ps := pend ((l.drop 29).take (3 * n))
  ⟨st, ps ++ List.replicate (4 - n) (0, 0#64), n, g⟩
def ws (l : List String) : String := " ".intercalate l
def sp (r : SpongeRust) : String :=
  let g := match r.ground with | some e => s!"1 {en e}" | none => "0"
  s!"{ws (r.state.map fun w => toString w.toNat)} | {r.nPending} | {g}"

def f : List Nat → String
  | 0 :: level :: n :: row => ws ((lanesOfRust level ((row.take n).map bv)).map en)
  | [1, n] => match subspaceRootsRust n with | some r => ws (r.map kn) | none => "none"
  | [2, logN, rate] => match deriveConfigRust logN rate with
    | some c => s!"{ws (c.logInvRates.map toString)} | {ws (c.folds.map toString)} | {ws (c.queries.map toString)}"
    | none => "none"
  | 3 :: x :: nr :: rest =>
    let roots := (rest.take nr).map kk
    let ni := rest.getD nr 0
    let invs := ((rest.drop (nr + 1)).take ni).map kk
    ws ((SubspaceRust.at ⟨roots, invs⟩ (kk x)).map kn)
  | 4 :: x :: nv :: rest =>
    let vs := ee (rest.take (2 * nv))
    let nr := rest.getD (2 * nv) 0
    let rs := rounds ((rest.drop (2 * nv + 1)).take (4 * nr))
    match foldRowRust vs (kk x) rs with | some v => en v | none => "none"
  | 5 :: bl :: count :: rest =>
    let t : TState := ⟨⟨[], []⟩, sponge rest, 0, 0, true, []⟩
    match (sampleQueriesRust (bv bl) count).run t with
    | some (qs, t') => s!"{ws (qs.map fun q => toString q.toNat)} | {sp t'.sponge}"
    | none => "none"
  | 6 :: rest => sp (sponge rest).duplex
  | _ => "bad"'''


def py_sponge(l):
    ground = (l[1], l[2]) if l[0] == 1 else None
    n = l[28]
    pend = [tuple(l[29 + 3 * k:32 + 3 * k]) for k in range(n)]
    return whir.SpongeR(l[3:28], pend, n, ground)


def sp(r):
    g = '1 %d %d' % r.ground if r.ground is not None else '0'
    return '%s | %d | %s' % (' '.join(map(str, r.state)), r.n, g)


def ws(xs):
    return ' '.join(map(str, xs))


def en(e):
    return '%d %d' % e


def rand_sponge(rng):
    n = rng.randrange(0, 5)
    return [rng.randrange(0, 2), rng.getrandbits(64), rng.getrandbits(64)] + [rng.getrandbits(64) for _ in range(25)] + \
        [n] + [rng.getrandbits(64) for _ in range(3 * n)]


def word(rng):
    return rng.choice([0, 1, 2, M64, rng.getrandbits(64), rng.getrandbits(64)])


def items(N, rng):
    out = []
    for _ in range(N):
        level = rng.choice([0, 0, 1, 2, rng.getrandbits(64)])
        n = rng.choice([0, 1, 2, 3, 7, 8, rng.randrange(0, 70)])
        row = [rng.getrandbits(64) for _ in range(n)]
        out.append(([0, level, n] + row, ws(en(e) for e in whir.lanes_of_rust(level, row))))
    for n in list(range(0, 41)) + [rng.randrange(41, 70) for _ in range(max(0, N // 10))]:
        r = whir.subspace_roots_rust(n)
        out.append(([1, n], 'none' if r is None else ws(r)))
    for _ in range(N):
        a = [rng.randrange(0, 40), rng.randrange(0, 7)] if rng.random() < 0.8 else [word(rng), word(rng)]
        c = whir.derive_config_rust(*a)
        out.append(([2] + a, 'none' if c is None else '%s | %s | %s' % (ws(c[0]), ws(c[1]), ws(c[2]))))
    for _ in range(N):
        nr = rng.randrange(0, 40)
        ni = nr if rng.random() < 0.7 else rng.randrange(0, 40)
        roots = [word(rng) for _ in range(nr)]
        invs = [word(rng) for _ in range(ni)]
        x = word(rng)
        out.append(([3, x, nr] + roots + [ni] + invs, ws(whir.subspace_at(roots, invs, x))))
    for _ in range(N):
        nr = rng.randrange(0, 7)
        nv = 1 << nr if rng.random() < 0.7 else rng.choice([0, 1, 3, 5, 6, rng.randrange(0, 70)])
        vals = [word(rng) for _ in range(2 * nv)]
        rs = [word(rng) for _ in range(4 * nr)]
        x = word(rng)
        v = whir.fold_row_rust([tuple(vals[2 * k:2 * k + 2]) for k in range(nv)], x,
                               [((rs[4 * k], rs[4 * k + 1]), (rs[4 * k + 2], rs[4 * k + 3])) for k in range(nr)])
        out.append(([4, x, nv] + vals + [nr] + rs, 'none' if v is None else en(v)))
    for _ in range(N):
        bl = 1 << rng.randrange(0, 64) if rng.random() < 0.8 else rng.choice([0, 3, 6, M64, rng.getrandbits(64)])
        count = rng.choice([0, 1, 2, 5, rng.randrange(0, 240)])
        s = rand_sponge(rng)
        r = whir.sample_queries_rust(py_sponge(s), bl, count)
        out.append(([5, bl, count] + s, 'none' if r is None else '%s | %s' % (ws(r[0]), sp(r[1]))))
    for _ in range(N):
        s = rand_sponge(rng)
        out.append(([6] + s, sp(py_sponge(s).duplex())))
    return out


def main():
    N, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    its = items(N, rng)
    print('model_whir.py %d %d: %d cases' % (N, seed, len(its)), flush=True)
    k, bad, e = model_route.run_batch(capture.ROOT, os.environ.get('CAPTURE_LEAN_DIR', '/tmp/capture-lean'),
                                      'whir_%d' % seed, ('Rv64mc.Model.Whir', 'Rv64mc.Model.Sponge'), SRC, its)
    if e:
        print('ERROR ' + e)
    kinds = ['lanesOfRust', 'subspaceRootsRust', 'deriveConfigRust', 'SubspaceRust.at', 'foldRowRust',
             'sampleQueriesRust', 'SpongeRust.duplex']
    per = {}
    for args, _ in its:
        per[kinds[args[0]]] = per.get(kinds[args[0]], 0) + 1
    for a, w, g in bad[:10]:
        print('  differs: %s: args %s\n    python %s\n    lean   %s' % (kinds[a[0]], a[:8], w[:200], g[:200]))
    print('summary: %d cases evaluated by Lean, %d differ from the Python references (%s)%s' % (
        k, len(bad), ', '.join('%s %d' % kv for kv in per.items()), '; ERROR' if e else ''))


if __name__ == '__main__':
    main()
