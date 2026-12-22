module

public import ProverAsm.Model.KeccakGkr.Clmul.LayerLink
public import ProverAsm.Model.KeccakGkr.Clmul.PowerBasis
public import ProverAsm.Model.KeccakGkr.Power.Barrett
public import ProverAsm.Model.KeccakGkr.Power.Round
public import ProverAsm.Model.KeccakGkr.Power.RowMapsValue

/-!
# The layer prover's kernels are the layer model's callees

The layer model (`Layer.Model`) computes over `E`: a block's χ products (`Layer.productOf`, in
`Layer.blockProductSums`), the mixed points' sums (`Layer.mixedSums`), a group's table row
(`Layer.groupRow`) and a quad's sums (`Layer.quadSums`). `prove_layer` calls kernels on words
instead, the field elements in the power basis of the layer point `s` (`power.rs`). This module
proves each kernel, on the arguments `prove_layer` builds for it, equal to the model's callee:

* `fieldOf`, `valid_fieldOf`: `PowerField::new(s)` (`prover.rs:778`), from `PowerBasis::new(s)`'s
  tables `tb`, is a valid field at `s` (`PowerField.valid_ofModulus`); `toPolyWords`,
  `wordsAt_toPolyWords`: its `to_poly` is read back at `s` (`toPoly_eval`);
* `blockProductSums_eq_products`: `pack_products`' `products` (`prover.rs:313`) on `embed`'s packs;
* `mixedSums_eq_skip`: `skip_sums`' loop (`prover.rs:361`) over `SkipBlock::run`, at the claim's
  weights and the groups' equality weights in the power basis;
* `groupRow_eq_mapRow`: `RowMaps::rows` (`prover.rs:439`) at the fold weights in the power basis;
* `quadSums_eq_round`: `Round::add`'s `quad_sums` (`prover.rs:550`) at `Round::new`'s weights and
  constants, on word rows whose entries are the model's rows.

The one hypothesis is the Rust's `expect` (`prover.rs:778`): `PowerBasis::new(s)` succeeds.
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open Polynomial BinaryField ProverAsm.Field LeanVM.Parameters LeanVM.Protocol.Verifier
  LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.FieldE (F192 F192.toE)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Power

@[expose] public section

/-! ## Elements in the power basis of `s` -/

/-- An element of `E` as the Rust's `F192`, limb for limb. -/
def toF (a : E) : F192 := ⟨a.c0.lane.toBitVec, a.c1.lane.toBitVec, a.c2.lane.toBitVec⟩

theorem toE_toF (a : E) : (toF a).toE = a := rfl

/-- `PowerField::to_poly(a)`: `a`'s three words in the power basis, `PowerBasis::to_poly` on its
limbs. -/
def toPolyWords (tb : ℕ → ℕ → Limbs) (a : E) : ℕ → ℕ :=
  fun k ↦ (PowerBasis.toPoly tb (toF a) k).toNat

/-- Words read at `s` (`power.rs`'s `wordsAt`) are their polynomial at `s` (`Clmul`'s). -/
theorem wordsAt_toNat (n : ℕ) (f : ℕ → BitVec 64) (s : E) :
    wordsAt n (fun k ↦ (f k).toNat) s = evalE s (wordsPoly n f) := by
  rw [wordsAt, wordsPoly, evalE_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalE_mul, evalE_toPoly, ← polyAt_eq_bitsAt, Eval.polyAt_eq_sum]
  simp only [evalE, eval₂_X_pow, BitVec.testBit_toNat]

theorem words_toPolyWords (tb : ℕ → ℕ → Limbs) (a : E) : Words 3 (toPolyWords tb a) :=
  fun _ _ ↦ BitVec.isLt _

/-- `PowerBasis::to_poly` at `s`, on elements of `E`. -/
theorem toPoly_evalE {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (a : E) : evalE s (wordsPoly 3 (PowerBasis.toPoly tb (toF a))) = a :=
  toPoly_eval h (toF a)

/-- **`to_poly` read back at `s` is the element**, once `PowerBasis::new(s)` gives `tb`. -/
theorem wordsAt_toPolyWords {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (a : E) : wordsAt 3 (toPolyWords tb a) s = a :=
  (wordsAt_toNat 3 _ s).trans (toPoly_evalE h a)

/-- **`PowerField::new(s)`**: the modulus `to_poly(s^192)`, Barrett's constant from it. -/
def fieldOf (tb : ℕ → ℕ → Limbs) (s : E) : PowerField :=
  PowerField.ofModulus (toPolyWords tb (s ^ 192))

/-- **`PowerField::new(s)` is a valid field at `s`.** -/
theorem valid_fieldOf {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb) :
    (fieldOf tb s).Valid s :=
  PowerField.valid_ofModulus (words_toPolyWords tb _) (wordsAt_toPolyWords h _)

/-! ## The packs' products -/

/-- **A block's χ-product sums are `pack_products`' `products`** on `embed`'s packs of the block's
words. -/
theorem blockProductSums_eq_products (w : Array E) (B : ℕ → BitVec 64) {q : ℕ} (hq : q < 32)
    (c : ℕ) :
    Layer.blockProductSums w (blockNat B) q c =
      sumRange keccakBits fun j ↦
        if (products (embedR (words B j)) (embedR (words B (keccakAlong j 1)))
            (embedR (words B (keccakAlong j 2))) q).toNat.testBit c then w.getD j 0 else 0 := by
  simp only [Layer.blockProductSums, productOf_eq_products B _ hq]

/-! ## The mixed points -/

/-- `prove_layer`'s `polys`: the claim's weights in the power basis. -/
def weightPolys (tb : ℕ → ℕ → Limbs) (claim : KeccakClaim) : Array (ℕ → BitVec 64) :=
  claim.weights.toArray.map fun w ↦ PowerBasis.toPoly tb (toF w)

/-- `skip_sums`' `groups`: the equality weights of the claim's point after the bit-level
variables, in the power basis. -/
def groupPolys (tb : ℕ → ℕ → Limbs) (claim : KeccakClaim) : ℕ → ℕ → BitVec 64 :=
  fun n ↦ PowerBasis.toPoly tb (toF ((eqTable (claim.point.drop Layer.skipVars)).getD n 0))

/-- **The mixed points' sums are `skip_sums`' loop**, from the claim's weights and the groups'
weights in the power basis, the layer's blocks the words `blocks`. -/
theorem mixedSums_eq_skip {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (W : Layer.LayerWitness) (step : ℕ) (claim : KeccakClaim)
    (hlen : 1600 ≤ claim.weights.length) (blocks : ℕ → ℕ → ℕ → BitVec 64)
    (hW : ∀ r g, W.layer r g = blockNat (blocks r g)) {i : ℕ} (hi : i < 65) :
    (Layer.mixedSums W step claim s).getD i 0 =
      PolyEval.eval (PolyEval.new s (8 * 7)) (8 * 7)
        (mixedTotals W step blocks (weightPolys tb claim) (groupPolys tb claim) i) := by
  refine mixedSums_eq W step claim s blocks hW _ (by simpa [weightPolys] using hlen)
    (fun j hj ↦ ?_) _ (fun n ↦ toPoly_evalE h _) hi
  have hj' : j < claim.weights.toArray.size := by simp; omega
  rw [weightPolys, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hj', Option.map_some, Option.getD_some, toPoly_evalE h,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]

/-! ## The table's rows -/

/-- `Layer::table`'s `fold`: the equality weights of the bit-level challenges in the power basis,
word `k` of pack `q`'s weight. -/
def foldWords (tb : ℕ → ℕ → Limbs) (cs : List E) : ℕ → ℕ → ℕ :=
  fun k q ↦ toPolyWords tb ((eqTable cs).getD q 0) k

/-- **A group's table row is `RowMaps::rows`'**, at the fold weights in the power basis. -/
theorem groupRow_eq_mapRow {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (cs : List E) (block : ℕ → ℕ) (half : ℕ) {j : ℕ} (hj : j < keccakBits) :
    (Layer.groupRow s (eqTable cs) block half).getD j 0 =
      entryAt (mapRow (fieldOf tb s) (foldWords tb cs) block half) keccakBits j s :=
  (entryAt_mapRow (valid_fieldOf h) (fun _ _ _ _ ↦ BitVec.isLt _)
    (fun _ _ ↦ (wordsAt_toPolyWords h _).symm) block half hj).symm

/-! ## A quad's sums -/

/-- A row of entries in the power basis, written by `set` at each position. -/
def rowWords (tb : ℕ → ℕ → Limbs) (f : ℕ → E) : ℕ → ℕ :=
  setRow (fun _ ↦ 0) keccakBits fun j ↦ toPolyWords tb (f j)

theorem words_rowWords (tb : ℕ → ℕ → Limbs) (f : ℕ → E) :
    Words (3 * keccakBits) (rowWords tb f) :=
  PowerField.words_setRow fun j _ ↦ words_toPolyWords tb (f j)

theorem entryAt_rowWords {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (f : ℕ → E) {j : ℕ} (hj : j < keccakBits) : entryAt (rowWords tb f) keccakBits j s = f j := by
  rw [rowWords, PowerField.entryAt_setRow hj, wordsAt_toPolyWords h]

/-- **A quad's sums are `Round::add`'s `quad_sums`**, at `Round::new`'s weights (split) and
constants in the power basis, on word rows `t` whose entries are the rows `T`. -/
theorem quadSums_eq_round {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : Layer.RoundData) {t : Fin 4 → ℕ → ℕ} (ht : ∀ i, Words (3 * keccakBits) (t i))
    (T : Fin 4 → Layer.Row) (hT : ∀ i, ∀ j < keccakBits, (T i).getD j 0 = entryAt (t i) keccakBits j s)
    (m : Fin 8) :
    wordsAt 6 ((fieldOf tb s).quadSumsPortable
        ((fieldOf tb s).splitRow (rowWords tb fun j ↦ rd.weights.getD j 0) keccakBits)
        (rowWords tb rd.constant) t keccakBits 64 roundSources m) s =
      Layer.quadSums rd T m :=
  (fieldOf tb s).quadSumsPortable_eq_quadSums (valid_fieldOf h) (words_rowWords tb _)
    (words_rowWords tb _) ht rd T (fun j hj ↦ by rw [entryAt_rowWords h _ hj])
    (fun j hj ↦ by rw [entryAt_rowWords h _ hj]) hT m

end

end ProverAsm.Model.KeccakGkr.Callees
