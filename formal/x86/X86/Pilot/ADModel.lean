module

public import X86.Pilot.SampleVecModel
public import X86.Pilot.FieldPowers
public import X86.Pilot.ReduceMap

/-!
# `aggregate_deferred_claims`: the model the binary's result is stated over

`aggregate_deferred_claims` (`crates/aggregation/src/deferred.rs`) as the binary runs it, over 128-bit elements (`V`,
the low limb first in memory) multiplied by `mulF128 g` (`g` the `G_SPILL` table) and the prover's Fiat-Shamir state
`SampleVecModel.Fs`. The shape follows `formal/`'s `FvEntry.Batch.aggregateDeferredClaims` step for step, so the bridge
relates them by rewriting:

- `fsNew`: `FiatShamirState::from_label`, seeded with the label's Keccak-256 lanes (`h`) and a zero public input;
- `cells`: the count's cells and each child's, padded with zeros to whole rates (`pad`), observed in order (`obsAll`);
- `IsNonce`, `grindS`: the least nonce whose permutation passes `bits`, and the challenge `lam` its permutation draws;
- `eqT`: `eq_table_serial`, level by level, each product `l * r_k`;
- `roundsM`: `count` rounds of the product sumcheck (`round`): observe `(g1, g_inf)`, sample, fold both tables;
- `dotV`: `dot_rows`' dot product of a row of words with the low `eq` table, each limb's sum reduced (`red64`);
- `run`: the whole batching: the messages (the nonce, then every round's two words), the challenges, the value.
-/

namespace X86.Pilot.ADModel

open X86 X86.Model X86.Model.Keccak X86.Pilot.SampleVecModel
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- The limbs of an element. -/
def lo (x : V) : BitVec 64 := x.extractLsb' 0 64
def hi (x : V) : BitVec 64 := x.extractLsb' 64 64

/-- The element `F128::new(c0, 0)` of a word. -/
def ofW (c0 : BitVec 64) : V := pair 0 c0

/-! ## The transcript -/

/-- A scalar's four lanes, `[c0, c1, 0, tag]`. -/
def entryL (c0 c1 tag : BitVec 64) (t : Nat) : BitVec 64 := [c0, c1, 0, tag].getD t 0

/-- `FiatShamirState::absorb((c0, c1), tag)`: a full rate permuted first (rate zeroed, the entry first), else the
entry's four lanes at four times the count. -/
def fsAbsorb (f : Fs) (c0 c1 tag : BitVec 64) : Fs :=
  if f.pend.toNat = 4 then
    ⟨Vector.ofFn fun j => UInt64.ofBitVec (if j.val < 4 then entryL c0 c1 tag j.val else if j.val < 16 then 0
      else (lane (keccakF1600 f.state) j.val).toBitVec), f.ground, 1⟩
  else
    ⟨Vector.ofFn fun j => UInt64.ofBitVec (if 4 * f.pend.toNat ≤ j.val ∧ j.val < 4 * f.pend.toNat + 4 then
      entryL c0 c1 tag (j.val - 4 * f.pend.toNat) else (lane f.state j.val).toBitVec), f.ground,
      BitVec.ofNat 64 (f.pend.toNat + 1)⟩

/-- `observe(x)`: tag `DS_OBSERVE = 1`. -/
def obs (f : Fs) (x : V) : Fs := fsAbsorb f (lo x) (hi x) 1

/-- The elements observed in order. -/
def obsAll (f : Fs) (xs : List V) : Fs := xs.foldl obs f

/-- The seed of `FiatShamirState::new(iv, pu)`: the words in lanes `0..8`. -/
def seedW (iv pu : Nat → BitVec 64) : KeccakState :=
  Vector.ofFn fun j => UInt64.ofBitVec (if j.val < 4 then iv j.val else if j.val < 8 then pu (j.val - 4) else 0)

/-- `FiatShamirState::new(iv, pu)`: the seed permuted, the rate zeroed, nothing waiting. -/
def fsNew (iv pu : Nat → BitVec 64) : Fs := ⟨zeroRate (keccakF1600 (seedW iv pu)), none, 0⟩

/-- `sample()` with the challenge as an element. -/
def sampleV (f : Fs) : Fs × V := ((sample f).1, pair (sample f).2.2 (sample f).2.1)

/-- The permutation of nonce `n`'s input: `f` with `(n, 0)` absorbed, tag `DS_POW_NONCE = 4`. -/
def permN (f : Fs) (n : Nat) : KeccakState := keccakF1600 (fsAbsorb f (BitVec.ofNat 64 n) 0 4).state

/-- Nonce `n` passes a `bits` grind from `f`: its permutation's third lane has `bits` low zero bits. -/
def passes (f : Fs) (bits n : Nat) : Prop := (lane (permN f n) 2).toNat % 2 ^ bits = 0

/-- `n` is the least passing `u64` nonce. -/
def IsNonce (f : Fs) (bits n : Nat) : Prop := n < 2 ^ 64 ∧ passes f bits n ∧ ∀ j < n, ¬passes f bits j

/-- `grind(bits)` with nonce `n`, then `sample()`: the nonce's permutation, the rate zeroed, nothing pending, and its
first two lanes the challenge. -/
def grindS (f : Fs) (n : Nat) : Fs × V :=
  (⟨zeroRate (permN f n), none, 0⟩, pair (lane (permN f n) 1).toBitVec (lane (permN f n) 0).toBitVec)

/-! ## Tables and the sumcheck -/

section
variable (g : V)

/-- **`eq_table_serial(r)`**: `[1]`, then per coordinate `r_k` each entry `l` to `l + l r_k` (low half) and `l r_k`
(high half). -/
def eqT (r : List V) : List V :=
  r.foldl (fun t rk => t.map (fun l => l ^^^ mulF128 g l rk) ++ t.map (fun l => mulF128 g l rk)) [pair 0 1]

/-- A round's message `(g1, g_inf)`: `Σ u1 m1` and `Σ (u0 + u1)(m0 + m1)` over the pairs of `u`. -/
def roundMsg (u m : List V) : V × V :=
  (List.range (u.length / 2)).foldl (fun (acc : V × V) i =>
    let (u0, u1) := (u.getD (2 * i) 0, u.getD (2 * i + 1) 0)
    let (m0, m1) := (m.getD (2 * i) 0, m.getD (2 * i + 1) 0)
    (acc.1 ^^^ mulF128 g u1 m1, acc.2 ^^^ mulF128 g (u0 ^^^ u1) (m0 ^^^ m1))) (0, 0)

/-- `fold(t, 1, c)`: each pair `(lo, hi)` to `lo + c (lo + hi)` (`interp`). -/
def foldT (t : List V) (c : V) : List V :=
  (List.range (t.length / 2)).map fun i =>
    let l := t.getD (2 * i) 0
    l ^^^ mulF128 g c (l ^^^ t.getD (2 * i + 1) 0)

/-- **`count` rounds** (`round`): each observes `g1` then `g_inf`, samples the challenge (its grind is zero bits),
records both words and the challenge, folds both tables. The messages, the challenges, the state, the tables. -/
def roundsM : Nat → Fs → List V → List V → List V × List V × Fs × List V × List V
  | 0, f, u, m => ([], [], f, u, m)
  | k + 1, f, u, m =>
    let gm := roundMsg g u m
    let s := sampleV (obs (obs f gm.1) gm.2)
    let r := roundsM k s.1 (foldT g u s.2) (foldT g m s.2)
    (gm.1 :: gm.2 :: r.1, s.2 :: r.2.1, r.2.2)

end

/-- Limb `c` of an element. -/
def limb (x : V) (c : Nat) : BitVec 64 := if c = 0 then lo x else hi x

/-- Limb `c` of the dot product of the words `row` with the elements `w`, over `n` terms: the XOR of the carry-less
products' halves, reduced (`dot_rows`' `mul_base_unreduced` sum, then `gf2_64::reduce`). -/
def dotC (w : Nat → V) (row : Nat → BitVec 64) (c : Nat) : Nat → BitVec 64 × BitVec 64
  | 0 => (0, 0)
  | k + 1 => let a := dotC w row c k; let p := BitVec.clmul (limb (w k) c) (row k)
    (a.1 ^^^ p.extractLsb' 0 64, a.2 ^^^ p.extractLsb' 64 64)

/-- `dot_rows`' entry for a row of `n` words. -/
def dotV (w : Nat → V) (row : Nat → BitVec 64) (n : Nat) : V :=
  pair (red64 (dotC w row 1 n).1 (dotC w row 1 n).2) (red64 (dotC w row 0 n).1 (dotC w row 0 n).2)

/-! ## The batching -/

/-- What the function reads: the table (`nW` words), the public inputs (`npi`, two elements each), the claims (`nc`,
each a point and a value), the claims' sums, the count's element `count(npi)`, the label's hash lanes. -/
structure In where
  nW : Nat
  tw : Nat → BitVec 64
  npi : Nat
  pi : Nat → Nat → V
  nc : Nat
  pt : Nat → List V
  val : Nat → V
  sums : List V
  cnt : V
  h : Nat → BitVec 64

/-- `n` words, padded with zeros to a whole rate of four. -/
def pad (xs : List V) : List V := xs ++ List.replicate ((4 - xs.length % 4) % 4) 0

/-- **The cells before the challenge**: the count, padded; then each child's public input and its two claims (point,
value), padded. -/
def cells (I : In) : List V :=
  pad [I.cnt] ++ (List.range I.npi).flatMap fun i =>
    pad ([I.pi i 0, I.pi i 1] ++ I.pt (2 * i) ++ [I.val (2 * i)] ++ I.pt (2 * i + 1) ++ [I.val (2 * i + 1)])

/-- The state the grind starts from. -/
def f1 (I : In) : Fs := obsAll (fsNew I.h fun _ => 0) (cells I)

/-- `BATCH_LAM_GRIND_BITS`: `grinding_bits(2 * MAX_RECURSIONS - 1)`, `2`. -/
def lamBits : Nat := 2

/-- `BLOCK`. -/
def blk : Nat := 1024

/-- `bytecode_rows()`: rows `3 per` to `16 per`, `per = nW / 2^14`. -/
def rowsLo (I : In) : Nat := 3 * (I.nW / 2 ^ 14)
def rowsHi (I : In) : Nat := 16 * (I.nW / 2 ^ 14)

/-- The result. -/
structure Out where
  msgs : List V
  chs : List V
  value : V

section
variable (g : V)

/-- The low weights: claim `i`'s `eq` table on its low `10` coordinates scaled by `lam^i`, into its block of `1024`
(`axpy` on zeros). -/
def lowW (I : In) (lam : V) : List V :=
  (List.range I.sums.length).map fun j =>
    if j / blk < I.nc then
      0 ^^^ mulF128 g (FieldPowers.powF g lam (j / blk)) ((eqT g ((I.pt (j / blk)).take 10)).getD (j % blk) 0)
    else 0

/-- The rows: a populated row's dot product with the low challenges' `eq` table, zero elsewhere. -/
def rowsV (I : In) (lowEq : List V) : List V :=
  (List.range (I.nW / blk)).map fun r =>
    if rowsLo I ≤ r ∧ r < rowsHi I then dotV (fun j => lowEq.getD j 0) (fun j => I.tw (blk * r + j)) blk else 0

/-- The weights: each claim's `eq` table on its high coordinates, scaled by what its low rounds left (`axpy`). -/
def weights (I : In) (lw : List V) : List V :=
  (List.range I.nc).foldl (fun w i => (List.range w.length).map fun r =>
    w.getD r 0 ^^^ mulF128 g (lw.getD i 0) ((eqT g ((I.pt i).drop 10)).getD r 0))
    (List.replicate (I.nW / blk) 0)

/-- **`aggregate_deferred_claims`** with the batching nonce `n`: the challenge `lam`, the low rounds on the sums and
the low weights, the high rounds (`vars - 10`, `vars = log2 nW`) on the rows and the weights; the messages (the
nonce first), the challenges, the value `rows[0]`. -/
def run (I : In) (n : Nat) : Out :=
  let gl := grindS (f1 I) n
  let rl := roundsM g 10 gl.1 I.sums (lowW g I gl.2)
  let rows := rowsV I (eqT g rl.2.1)
  let rh := roundsM g (Nat.log2 I.nW - 10) rl.2.2.1 rows (weights g I rl.2.2.2.2)
  ⟨ofW (BitVec.ofNat 64 n) :: rl.1 ++ rh.1, rl.2.1 ++ rh.2.1, rh.2.2.2.1.getD 0 0⟩

end

end

end X86.Pilot.ADModel
