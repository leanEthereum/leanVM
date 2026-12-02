module

public import X86.Pilot.FieldPowers
public import X86.Pilot.SampleVecModel
public import X86.Pilot.GrindNDefs
public import X86.Pilot.WdcModel
public import X86.Pilot.ReduceMap
public import X86.Pilot.VecLanes
public import X86.Model.KeccakGkr.GrindSample

/-!
# `stack_open::open`: the Rust as a Lean program of transcript moves

`open(ps, committed, stack, point_claims, ring)` (`crates/stable_prover/pcs/src/stack_open.rs`) with everything the
binary inlines into it: `ring_switch::coordinate_weights`, `basis::initial_basis`, `LaneRounds::new`, `table`, `fold`
and `finish` (`whir_lanes.rs`), and `whir::open` (`whir.rs`: `fold_rounds`, `Dense`, `commit_ext`, `sample_queries`,
`ProverData::open` with `MerkleTree::open` and `fiat_shamir::merkle::open`, `induce_basis`).

The model is a program of the transcript's moves (`Mv`: send a scalar, sample a challenge, grind, grind for a usable
challenge, hint Merkle paths), in the style of `formal/`'s `LeanVM.Prover.Script`, run against the prover state (`PS`,
`Runs`: the Fiat-Shamir lanes and count of `ProverTr`, the held challenge, the stream, the Merkle hints). An `E`
value (`F128`) is `V`, high limb then low limb (`pair c1 c0`, the value `u128::from` gives).

`open`'s own control flow and arithmetic are written out; the out-of-line callees whose value-level meaning is not yet
stated anywhere enter through `Callees` (`Terms::project`, `Terms::lift`'s pass, `Lanes::fold`, `commit_words`,
`Dense::table`'s pass, `induce_basis`'s two passes, `product_sumcheck`): each callee's contract is to state its result
as that field. Inlined helpers and callees with a closed meaning (`field::mul` by `G_SPILL`, `powers`, `eq_table`,
`eq_part`, `multilinear::fold`, `dot`, `axpy`, `F128::square`, `ring_switch::apply`) are written here.
-/

namespace X86.Pilot.StackOpenModel

open X86.Model X86.Model.Keccak X86.Pilot.ProverTr

@[expose] public section

/-! ## `E` -/

/-- `G_SPILL`, `field::mul`'s table. -/
def gS : V := BitVec.ofNat 64 VecLanes.G1 ++ BitVec.ofNat 64 VecLanes.G0

/-- `field::mul(a, b)`. -/
def mulE (a b : V) : V := mulF128 gS a b

def oneE : V := pair 0 1
/-- `F128::Y`. -/
def yE : V := pair 1 0

/-- `F128::square`: each limb's carry-less square, `[s0 ^ s1, s1 << 1]` reduced limb by limb (`try_map(reduce)`). -/
def sqE (x : V) : V :=
  let s0 := BitVec.clmul (FieldPowers.lo x) (FieldPowers.lo x)
  let s1 := BitVec.clmul (FieldPowers.hi x) (FieldPowers.hi x)
  let u0 := s0 ^^^ s1
  let u1 := s1 <<< 1
  pair (ReduceMap.red64 (u1.extractLsb' 0 64) (u1.extractLsb' 64 64))
    (ReduceMap.red64 (u0.extractLsb' 0 64) (u0.extractLsb' 64 64))

/-- `powers(x, n)`. -/
def powersE (x : V) (n : Nat) : List V := (List.range n).map (FieldPowers.powF gS x)

/-- The sum of a list. -/
def sumE (xs : List V) : V := xs.foldl (· ^^^ ·) 0

/-- `field::dot(a, b)`: the sum of the products over the shorter length. -/
def dotE (a b : List V) : V := sumE (List.zipWith mulE a b)

/-- `field::axpy(out, a, x)`: `out[i] += a * x[i]` over the shorter length, `out`'s tail kept. -/
def axpyE (out : List V) (a : V) (x : List V) : List V :=
  (List.range out.length).map fun i => out.getD i 0 ^^^ (if i < x.length then mulE a (x.getD i 0) else 0)

/-- `interp(lo, hi, t) = lo + t (lo + hi)`. -/
def interpE (lo hi t : V) : V := lo ^^^ mulE t (lo ^^^ hi)

/-- `multilinear::fold(table, width, ch)`: per chunk of `2 width`, its halves interpolated. -/
def mlFold (table : List V) (width : Nat) (ch : V) : List V :=
  (List.range (table.length / (2 * width) * width)).map fun j =>
    let c := j / width
    let i := j % width
    interpE (table.getD (2 * width * c + i) 0) (table.getD (2 * width * c + width + i) 0) ch

/-- The rows of `n` values of a table, row `l` (`whir_lanes::row`): empty past the table. -/
def rowE {α : Type} (v : List α) (n l : Nat) : List α :=
  if (l + 1) * n ≤ v.length then (v.drop (l * n)).take n else []

/-! ## `eq` tables -/

/-- One level of `eq_table_serial`: the high half `l * rk`, the low half `l + l * rk`. -/
def eqStep (t : List V) (rk : V) : List V := t.map (fun l => l ^^^ mulE l rk) ++ t.map (fun l => mulE l rk)

/-- `eq_table_serial(r)`. -/
def eqSerial (r : List V) : List V := r.foldl eqStep [oneE]

/-- `eq_table(r)`: serial below 16 variables, else `high[i >> 10] * low[i % 1024]`, `low` serial over `r[..10]`,
`high` `eq_table(r[10..])`. -/
def eqTable (r : List V) : List V :=
  if h : r.length < 16 then eqSerial r else
    let low := eqSerial (r.take 10)
    let high := eqTable (r.drop 10)
    (List.range (2 ^ r.length)).map fun i => mulE (high.getD (i / 1024) 0) (low.getD (i % 1024) 0)
termination_by r.length
decreasing_by simp only [List.length_drop]; omega

/-- `basis::eq_part(point, offset, bs..be)`: the point's coordinates `bs..mid` as an `eq` table placed at the
offset's bits `mid..be`, zero elsewhere (`mid` the point's length clamped to `bs..be`). -/
def eqPart (point : List V) (offset bs be : Nat) : List V :=
  let mid := min (max point.length bs) be
  let eq := eqSerial ((point.drop bs).take (mid - bs))
  let pos := offset / 2 ^ mid % 2 ^ (be - mid)
  (List.range (2 ^ (be - bs))).map fun i => if i / 2 ^ (mid - bs) = pos then eq.getD (i % 2 ^ (mid - bs)) 0 else 0

/-! ## The ring switch's map -/

/-- One stage of `apply_map`: `acc += c * base`, then `base` squared `sq` times, over the coefficients. -/
def stage (sq : Nat) (cs : List V) (base : V) : V :=
  (cs.foldl (fun (p : V × V) c => (p.1 ^^^ mulE c p.2, Nat.repeat sqE sq p.2)) (0, base)).1

/-- `apply_map(value, challenges)`: `Psi` from `g` (challenges 8 to 15), then `Phi` from `f` (0 to 7). -/
def applyMap (ch : List V) (v : V) : V := stage 8 (ch.take 8) (stage 1 (ch.drop 8) v)

/-- `coordinate_weights(challenges)`: `Phi(b_w)` for the 128 basis elements `b_w = 1 << w`. -/
def coordWeights (ch : List V) : List V := (List.range 128).map fun w => applyMap ch (BitVec.ofNat 128 (2 ^ w))

/-- `ring_switch::apply(phi, v)`: the sum of `phi[i]` over the set bits `i` of `v`. -/
def applyPhi (phi : List V) (v : V) : V := sumE ((List.range 128).map fun i => if v.getLsbD i then phi.getD i 0 else 0)

/-! ## The claims -/

/-- `StackClaim`. -/
structure Claim where
  offset : Nat
  point : List V

/-- `RingSwitchOpen`. -/
structure RingOpen where
  offset : Nat
  points : List (List V)

/-- `qkeccak_vars`: the first point's length, zero without points. -/
def RingOpen.qVars (r : RingOpen) : Nat := (r.points.head?.map List.length).getD 0

/-- **`open`'s assertions** on its arguments (each a `panic`, which the contract excludes): `q_keccak` aligned and
inside the stack, every ring point of its length, every claim inside `2^log_n` words, at most `MAX_STACKED_CLAIMS`
claims. `claims` includes the OOD claim, last. -/
structure Checks (logN stackLen : Nat) (claims : List Claim) (ring : RingOpen) : Prop where
  al : ring.offset % 2 ^ ring.qVars = 0
  ins : ring.offset + 2 ^ ring.qVars ≤ stackLen
  pts : ∀ p ∈ ring.points, p.length = ring.qVars
  cl : ∀ c ∈ claims, c.offset + 2 ^ c.point.length ≤ 2 ^ logN
  max : ring.points.length + claims.length ≤ 512

/-! ## The weight's terms (`initial_basis`) -/

/-- `ClaimBlocks`: `gamma` over the blocks, nonzero on `rs..re`. -/
structure ClaimBlocks where
  gamma : List V
  rs : Nat
  re : Nat

/-- `Pattern`: a shared `pi` and its claims. -/
structure Pattern where
  pi : List V
  claims : List Nat

/-- `Ring`: `fold`'s table built (`BitFold::new`) from `eLo`, `e_hi`, the point, `x_offset`, its first term. -/
structure RingT where
  eLo : List V
  eHi : List V
  point : List V
  xOff : Nat
  first : Nat

/-- `Terms`. -/
structure Terms where
  laneVars : Nat
  claims : List ClaimBlocks
  patterns : List Pattern
  rings : List RingT

def Terms.nTerms (t : Terms) : Nat := t.claims.length + 128 * t.rings.length

/-- The first index of a nonzero entry, or `0` (`position`); one past the last, or `0` (`rposition`). -/
def firstNz (g : List V) : Nat := (g.findIdx? (· ≠ 0)).getD 0
def endNz (g : List V) : Nat := ((g.reverse.findIdx? (· ≠ 0)).map (g.length - ·)).getD 0

/-- The pool task of `initial_basis` (`map_collect` over the claims): claim `c`'s blocks. -/
def claimBlocks (laneVars : Nat) (c : Claim) : ClaimBlocks :=
  let g := eqPart c.point c.offset 6 laneVars
  ⟨g, firstNz g, endNz g⟩

/-- Claim `c` joins the pattern of its `pi`, or opens one. -/
def addPattern (ps : List Pattern) (c : Nat) (pi : List V) : List Pattern :=
  match ps.findIdx? (·.pi = pi) with
  | some i => ps.mapIdx fun j p => if j = i then { p with claims := p.claims ++ [c] } else p
  | none => ps ++ [⟨pi, [c]⟩]

/-- The patterns, claim by claim. -/
def patterns (claims : List Claim) : List Pattern :=
  (List.range claims.length).foldl (fun ps c =>
    let cl := claims.getD c ⟨0, []⟩
    addPattern ps c (eqPart cl.point cl.offset 0 6)) []

/-- **`initial_basis`**: the terms and the table `A`, a row of `n_terms` per lane: `A(l, c) = lambda_c L_c(l)` and a
ring's `A(l, w) = lambda Phi(b_w s(l))` where `s(l)` is nonzero. `lams` are the ring claims' scalars, then the point
claims'. -/
def initialBasis (logN laneVars : Nat) (claims : List Claim) (lams : List V) (ring : RingOpen) (phi : List V) :
    Terms × List V :=
  let nc := claims.length
  let nr := ring.points.length
  let nt := nc + 128 * nr
  let terms : Terms := {
    laneVars
    claims := claims.map (claimBlocks laneVars)
    patterns := patterns claims
    rings := (List.range nr).map fun i =>
      let p := ring.points.getD i []
      ⟨eqPart p ring.offset 0 6, eqPart p ring.offset 6 laneVars, p, ring.offset % 2 ^ laneVars, nc + 128 * i⟩ }
  let a := (List.range (nt * 2 ^ (logN - laneVars))).map fun j =>
    let l := j / nt
    let t := j % nt
    if t < nc then
      let c := claims.getD t ⟨0, []⟩
      mulE (lams.getD (nr + t) 0) ((eqPart c.point c.offset laneVars logN).getD l 0)
    else
      let i := (t - nc) / 128
      let w := (t - nc) % 128
      let lane := (eqPart (ring.points.getD i []) ring.offset laneVars logN).getD l 0
      if lane = 0 then 0 else mulE (lams.getD i 0) (applyPhi phi (mulE (BitVec.ofNat 128 (2 ^ w)) lane))
  (terms, a)

/-! ## Lanes -/

/-- `Folded`: lanes of `len` coefficients, `stride` apart. -/
structure Folded where
  coefs : List V
  len : Nat
  stride : Nat

/-- `Lanes`. -/
inductive Lanes where
  | stack (words : List (BitVec 64)) (len : Nat)
  | folded (f : Folded)

/-- `Sequences`. -/
inductive Seqs where
  | lanes (words : List (BitVec 64)) (len : Nat)
  | stackXf (words : List (BitVec 64)) (len : Nat)
  | foldedXf (f : Folded)

def Folded.count (f : Folded) : Nat := f.coefs.length / f.stride

def Lanes.count : Lanes → Nat
  | .stack w len => w.length / len
  | .folded f => f.count

/-- `Folded::transpose(v, n_lanes)`: coefficient `c` of lane `l` from `v[c * n_lanes + l]`, `stride` the length
rounded up to eight, zeros between. -/
def transposeE (v : List V) (n : Nat) : Folded :=
  let len := v.length / n
  let stride := (len + 7) / 8 * 8
  ⟨(List.range (n * stride)).map fun k => let l := k / stride; let c := k % stride;
    if c < len then v.getD (c * n + l) 0 else 0, len, stride⟩

/-! ## Merkle oracles -/

/-- A digest as its four little-endian words. -/
abbrev Hash := List (BitVec 64)

/-- A Merkle path (`MerklePath`): the leaf's index, its words, the siblings bottom first. -/
structure Path where
  index : Nat
  leaf : List (BitVec 64)
  siblings : List Hash

/-- A committed oracle (`ProverData`): its rows (`row`), the tree's nodes (`node level i`), its height, the row and
leaf widths, the rows' count (`block_len`). -/
structure Oracle where
  row : Nat → List (BitVec 64)
  node : Nat → Nat → Hash
  height : Nat
  rowWords : Nat
  leafWords : Nat
  blockLen : Nat

def Oracle.root (o : Oracle) : Hash := o.node o.height 0

/-- `fiat_shamir::merkle::open`'s path at `q`: the leaf's zero prefix then the row, a sibling per level. -/
def Oracle.path (o : Oracle) (q : Nat) : Path :=
  ⟨q, List.replicate (o.leafWords - o.rowWords) 0 ++ o.row q,
    (List.range o.height).map fun l => o.node l (q / 2 ^ l ^^^ 1)⟩

/-- `hash_to_scalars(root)`: the words `(w0, w1)`, `(w2, w3)` as two scalars. -/
def hashToScalars (h : Hash) : List V := [pair (h.getD 1 0) (h.getD 0 0), pair (h.getD 3 0) (h.getD 2 0)]

/-! ## Transcript moves -/

/-- The prover's moves. -/
inductive Mv (α : Type) : Type where
  | ret (a : α)
  | send (x : V) (k : Mv α)
  | sample (k : V → Mv α)
  | grind (bits : Nat) (k : Mv α)
  /-- `grind_sample(bits, usable)`: the least passing nonce whose challenge is usable, the challenge held. -/
  | grindS (bits : Nat) (k : Mv α)
  | hint (ps : List Path) (k : Mv α)

namespace Mv

variable {α β : Type}

def bind : Mv α → (α → Mv β) → Mv β
  | ret a, f => f a
  | send x k, f => send x (k.bind f)
  | sample k, f => sample fun c => (k c).bind f
  | grind b k, f => grind b (k.bind f)
  | grindS b k, f => grindS b (k.bind f)
  | hint ps k, f => hint ps (k.bind f)

instance : Monad Mv where
  pure := ret
  bind := bind

def sendE (x : V) : Mv Unit := send x (ret ())
def sendAll : List V → Mv Unit
  | [] => ret ()
  | x :: xs => send x (sendAll xs)
def sampleE : Mv V := sample ret
def sampleN : Nat → Mv (List V)
  | 0 => ret []
  | n + 1 => sample fun x => (sampleN n).bind fun xs => ret (x :: xs)
def grindE (bits : Nat) : Mv Unit := grind bits (ret ())
def hintE (ps : List Path) : Mv Unit := hint ps (ret ())

end Mv

/-! ## The prover state and a run -/

/-- `ProverState`: the Fiat-Shamir lanes and count (`T`), the held challenge, the stream (each element its two limbs),
the Merkle hints. -/
structure PS where
  t : T
  ground : Option (BitVec 64 × BitVec 64)
  stream : List (List (BitVec 64))
  merkle : List (List Path)

/-- `FiatShamirState::sample` with nothing held: the permutation's first two lanes, the rate zeroed, nothing pending. -/
def sampleT (t : T) : T × V :=
  let K := keccakF1600 (stT t)
  (⟨fun j => if j < 16 then 0 else (lane K j).toBitVec, 0⟩, pair (lane K 1).toBitVec (lane K 0).toBitVec)

/-- A send: the scalar absorbed with tag one and pushed. -/
def PS.send (s : PS) (x : V) : PS :=
  { s with t := absorb s.t (FieldPowers.lo x) (FieldPowers.hi x) 1
           stream := s.stream ++ [[FieldPowers.lo x, FieldPowers.hi x]] }

/-- A grind of nonce `n`: the nonce's permutation, its challenge held, the nonce pushed. -/
def PS.grind (s : PS) (n : Nat) : PS :=
  { s with t := GrindN.grindT s.t n
           ground := some ((lane (GrindN.permN s.t n) 0).toBitVec, (lane (GrindN.permN s.t n) 1).toBitVec)
           stream := s.stream ++ [[BitVec.ofNat 64 n, 0]] }

/-- **A run of a program of moves** from `s` with result `a` to `s'`: a send absorbs the scalar and pushes it, nothing
held; a sample returns the held challenge or permutes; a grind of `0 < bits < 64` takes the least passing nonce
(`GrindN.IsNonce`), pushes it and holds its challenge, a `grindS` the least with a usable challenge
(`GrindSample.IsNonceS`); a hint pushes the paths. -/
inductive Runs {α : Type} : Mv α → PS → α → PS → Prop where
  | ret {a : α} {s : PS} : Runs (.ret a) s a s
  | send {x : V} {k : Mv α} {s s' : PS} {a : α} (hg : s.ground = none) (h : Runs k (s.send x) a s') :
      Runs (.send x k) s a s'
  | sampleHeld {k : V → Mv α} {s s' : PS} {a : α} {c0 c1 : BitVec 64} (hg : s.ground = some (c0, c1))
      (h : Runs (k (pair c1 c0)) { s with ground := none } a s') : Runs (.sample k) s a s'
  | sampleNew {k : V → Mv α} {s s' : PS} {a : α} (hg : s.ground = none)
      (h : Runs (k (sampleT s.t).2) { s with t := (sampleT s.t).1 } a s') : Runs (.sample k) s a s'
  | grind0 {k : Mv α} {s s' : PS} {a : α} (h : Runs k s a s') : Runs (.grind 0 k) s a s'
  | grindN {bits n : Nat} {k : Mv α} {s s' : PS} {a : α} (hb : 0 < bits) (hb64 : bits < 64) (hg : s.ground = none)
      (hn : GrindN.IsNonce s.t bits 0 n) (h : Runs k (s.grind n) a s') : Runs (.grind bits k) s a s'
  | grindS {bits n : Nat} {k : Mv α} {s s' : PS} {a : α} (hb : 0 < bits) (hb64 : bits < 64) (hg : s.ground = none)
      (hn : X86.Model.KeccakGkr.GrindSample.IsNonceS s.t bits n) (h : Runs k (s.grind n) a s') :
      Runs (.grindS bits k) s a s'
  | hint {ps : List Path} {k : Mv α} {s s' : PS} {a : α} (h : Runs k { s with merkle := s.merkle ++ [ps] } a s') :
      Runs (.hint ps k) s a s'

/-! ## The callees given by their contracts -/

/-- The value-level meaning of `open`'s out-of-line callees that no contract states yet; each is to be fixed by its
callee's contract. -/
structure Callees where
  /-- `Terms::project(n, s, sequences)`. -/
  project : Terms → Nat → Nat → Seqs → List V
  /-- `LaneRounds::finish`'s `terms.lift(a)` (`RingFold::new` per ring, then the pool's pass). -/
  lift : Terms → List V → List V
  /-- `Lanes::fold(ch)`. -/
  lanesFold : Lanes → V → V → Folded
  /-- `Dense::table()` (the pool's `map_reduce`, then its sum). -/
  denseTable : Folded → List V → Nat → Nat → List V
  /-- `commit_words(message, row_words, leaf_words, log_domain, log_inv_rate, false)`, `commit_ext`'s oracle. -/
  commitExt : List V → Nat → Nat → Nat → Oracle
  /-- `induce_basis(w, lambda, eq, log_msg_cols, queries, weights)`'s new `w` (its two pool passes). -/
  induce : List V → V → List V → Nat → List Nat → List V → List V
  /-- `product_sumcheck(ps, p, w, 1, ONE)`'s moves. -/
  productSumcheck : List V → List V → Mv Unit

variable (C : Callees)

/-! ## Level 0's rounds (`LaneRounds`) -/

/-- `LaneRounds`. -/
structure LR where
  terms : Terms
  a : List V
  lanes : Lanes
  p : List V
  pxf : List V

/-- `LaneRounds::new(stack, terms, a)`. -/
def LR.new (stack : List (BitVec 64)) (terms : Terms) (a : List V) : LR :=
  ⟨terms, a, .stack stack (2 ^ terms.laneVars), [], []⟩

/-- A folded `X F` row's two limb rows `lo + Y hi`. -/
def xfRow (rows : List V) (nt m : Nat) : List V :=
  axpyE ((rows.drop (2 * nt * m)).take nt) yE ((rows.drop (2 * nt * m + nt)).take nt)

/-- **`LaneRounds::table`**: the projections (the stack's lanes and `X F`, or a folded `X F`), then the four sums over
the pairs. -/
def LR.table (s : LR) : LR × List V :=
  let nt := s.terms.nTerms
  let np := (s.lanes.count + 1) / 2
  let s := match s.lanes with
    | .stack w len =>
      { s with p := C.project s.terms np 2 (.lanes w len), pxf := C.project s.terms np 1 (.stackXf w len) }
    | .folded f =>
      let rows := C.project s.terms np 2 (.foldedXf f)
      { s with pxf := (List.range np).flatMap fun m => xfRow rows nt m }
  let row := fun (v : List V) (l : Nat) => rowE v nt l
  let terms := fun (m : Nat) => [dotE (row s.a (2 * m)) (row s.p (2 * m + 1)),
    dotE (row s.a (2 * m)) (row s.p (2 * m)) ^^^ dotE (row s.a (2 * m + 1)) (row s.p (2 * m)),
    dotE (row s.a (2 * m)) (row s.pxf m), dotE (row s.a (2 * m + 1)) (row s.pxf m)]
  (s, (List.range np).foldl (fun t m => List.zipWith (· ^^^ ·) t (terms m)) [0, 0, 0, 0])

/-- **`LaneRounds::fold(alpha, beta)`**: `A`'s rows at `alpha`, the projections `G + alpha F + beta X F`, the lanes
folded. -/
def LR.fold (s : LR) (alpha beta : V) : LR :=
  let nt := s.terms.nTerms
  let np := (s.lanes.count + 1) / 2
  let p := (List.range np).flatMap fun m =>
    let g := rowE s.p nt (2 * m + 1)
    let out := g ++ List.replicate (nt - g.length) 0
    axpyE (axpyE out alpha (rowE s.p nt (2 * m))) beta (rowE s.pxf nt m)
  { s with a := mlFold s.a nt alpha, p, lanes := .folded (C.lanesFold s.lanes alpha beta) }

/-- `Folded::into_lane`. -/
def Folded.intoLane (f : Folded) : List V := f.coefs.take f.len

/-- **`LaneRounds::finish`**: the one lane, and the weight lifted. -/
def LR.finish (s : LR) : List V × List V :=
  match s.lanes with
  | .folded f => (f.intoLane, C.lift s.terms s.a)
  | .stack _ _ => ([], [])

/-! ## A deeper level's rounds (`Dense`) -/

/-- `Dense`. -/
structure Dense where
  f : Folded
  w : List V
  low : Nat
  lowStride : Nat

def Dense.new (p w : List V) (n : Nat) : Dense :=
  let wt := transposeE w n
  ⟨transposeE p n, wt.coefs, wt.len, wt.stride⟩

def Dense.table (d : Dense) : Dense × List V := (d, C.denseTable d.f d.w d.low d.lowStride)

def Dense.fold (d : Dense) (alpha beta : V) : Dense :=
  { d with f := C.lanesFold (.folded d.f) alpha beta, w := mlFold d.w d.lowStride alpha }

def Dense.finish (d : Dense) : List V × List V := (d.f.intoLane, d.w.take d.low)

/-! ## `whir::open` -/

/-- **`fold_rounds`**: `k` rounds, each its table sent, a grind of 7 bits, `alpha` and `beta`, the fold. -/
def foldRounds {σ : Type} (table : σ → σ × List V) (fold : σ → V → V → σ) : Nat → σ → Mv σ
  | 0, s => .ret s
  | k + 1, s => do
    let (s, t) := table s
    Mv.sendAll t
    Mv.grindE 7
    let alpha ← Mv.sampleE
    let beta ← Mv.sampleE
    foldRounds table fold k (fold s alpha beta)

/-- `sample_queries`' pushes from one challenge: up to `128 / d` runs of `d` bits from the low end, at most `left`. -/
def queriesOf (word : V) (bl d left : Nat) : List Nat :=
  (List.range (min (128 / d) left)).map fun j => word.toNat / 2 ^ (j * d) % bl

/-- **`sample_queries(block_len, count)`**: challenges until `count` positions, `d = log2 block_len`; `fuel` bounds the
loop (`count` suffices for `d ≤ 128`). -/
def sampleQueries (bl d : Nat) : Nat → List Nat → Nat → Mv (List Nat)
  | 0, out, _ => .ret out
  | fuel + 1, out, count =>
    if out.length < count then do
      let word ← Mv.sampleE
      sampleQueries bl d fuel (out ++ queriesOf word bl d (count - out.length)) count
    else .ret out

/-- The configuration `derive_config` returns (`WdcModel`): `folds[i]`, `log_inv_rates[i]`, the query counts, the
number of levels. -/
structure Cfg where
  levels : Nat
  fold : Nat → Nat
  rate : Nat → Nat
  queries : Nat → Nat

/-- `ilog2`. -/
def log2 (n : Nat) : Nat := Nat.log2 n

/-- **`whir::open`'s levels from `level`**, the folded lane `p`, the weight `w`, the oracle; `fuel` bounds the levels
left. -/
def levels (cfg : Cfg) : Nat → Nat → List V → List V → Oracle → Mv Unit
  | 0, _, _, _, _ => .ret ()
  | fuel + 1, level, p0, w0, oracle => do
    let (p, w) ← if level > 0 then do
        let d ← foldRounds (Dense.table C) (Dense.fold C) (cfg.fold level) (Dense.new p0 w0 (2 ^ cfg.fold level))
        pure d.finish
      else pure (p0, w0)
    let mu := log2 w.length
    let last := level = cfg.levels - 1
    let next ← if last then do
        Mv.sendAll p
        pure none
      else do
        let low := p.take (2 ^ mu)
        let k := cfg.fold (level + 1)
        let nxt := C.commitExt low (mu - k) k (cfg.rate (level + 1))
        Mv.sendAll (hashToScalars nxt.root)
        Mv.sendAll (p.drop (2 ^ mu))
        Mv.grindE 15
        let z ← Mv.sampleN mu
        let eq := eqTable z
        Mv.sendE (dotE low eq)
        pure (some (nxt, eq))
    Mv.grindE 17
    let qs ← sampleQueries oracle.blockLen (log2 oracle.blockLen) (cfg.queries level) [] (cfg.queries level)
    Mv.hintE (qs.map oracle.path)
    let p := p.take (2 ^ mu)
    match next with
    | none => C.productSumcheck p w
    | some (nxt, eq) => do
      let lam ← Mv.sampleE
      levels cfg fuel (level + 1) p (C.induce w lam eq mu qs ((powersE lam (qs.length + 2)).drop 2)) nxt

/-- **`whir::open(ps, config, level0, committed)`**: level 0's rounds on the terms, its finish, then the levels. -/
def whirOpen (cfg : Cfg) (l0 : LR) (oracle : Oracle) : Mv Unit := do
  let l0 ← foldRounds (LR.table C) (LR.fold C) (cfg.fold 0) l0
  let (p, w) := l0.finish C
  levels C cfg cfg.levels 0 p w oracle

/-- **`stack_open::open`**: one grind of 13 bits, the sixteen map challenges, `lambda` and its powers, the terms, then
WHIR. `claims` are the point claims then the OOD claim; `stack` the committed lanes' words. -/
def openM (cfg : Cfg) (oracle : Oracle) (logN : Nat) (stack : List (BitVec 64)) (claims : List Claim)
    (ring : RingOpen) : Mv Unit := do
  Mv.grindE 13
  let ch ← Mv.sampleN 16
  let phi := coordWeights ch
  let lam ← Mv.sampleE
  let lams := powersE lam (ring.points.length + claims.length)
  let (terms, a) := initialBasis logN (logN - 6) claims lams ring phi
  whirOpen C cfg (LR.new stack terms a) oracle

end

end X86.Pilot.StackOpenModel
