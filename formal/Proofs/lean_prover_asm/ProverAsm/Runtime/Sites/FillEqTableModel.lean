module

public import ProverAsm.Runtime.Sites.FillEqTableSite
public import ProverAsm.Mle.Eq

/-!
# `fill_eq_table`'s dispatch against its model

The dispatch's postcondition (`FillPost`, `fill_site`) gives each output entry as `mul` of the two
192-bit words it reads, `high[j / L]` and `low[j % L]`. Here `mul` is `F192 * F192`, the field
library's `FieldE.mul` on the words' three limbs (`fieldMul`), and an element of `E` is stored as
its three limbs, little-endian (`encE`). With `low` and `high` holding the model's two tables of a
large `fill_eq_table` (`fillEqTable`'s recursive calls on `r`'s first ten coordinates and on the
others), entry `j` of the output holds the model's entry `j` (`fill_site_model`), which is
`seed·eq(r, j)` (`fill_site_eq`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Mle LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## Elements as 192-bit words -/

/-- An `F192` as a 192-bit word: limb `k` in bits `64k` to `64k + 63`. -/
def F192.toBV (x : FieldE.F192) : BitVec 192 := x.c2 ++ x.c1 ++ x.c0

/-- A 192-bit word's three limbs. -/
def F192.ofBV (w : BitVec 192) : FieldE.F192 :=
  ⟨w.extractLsb' 0 64, w.extractLsb' 64 64, w.extractLsb' 128 64⟩

theorem F192.ofBV_toBV (x : FieldE.F192) : F192.ofBV (F192.toBV x) = x := by
  obtain ⟨c0, c1, c2⟩ := x
  simp only [F192.ofBV, F192.toBV, FieldE.F192.mk.injEq]
  refine ⟨BitVec.extractLsb'_append_eq_right, ?_, ?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_left

/-- An element of `E` as stored: its three limbs as a 192-bit word. -/
def encE (x : E) : BitVec 192 := F192.toBV (Mle.F192.ofE x)

/-- The element a 192-bit word stores. -/
def decE (w : BitVec 192) : E := (F192.ofBV w).toE

@[simp] theorem decE_encE (x : E) : decE (encE x) = x := by
  rw [decE, encE, F192.ofBV_toBV, F192.toE_ofE]

theorem toE_ofBV_encE (x : E) : (F192.ofBV (encE x)).toE = x := decE_encE x

theorem ofE_toE (x : FieldE.F192) : Mle.F192.ofE x.toE = x := rfl

/-- `F192 * F192` on 192-bit words: `FieldE.mul` of their limbs. -/
def fieldMul (a b : BitVec 192) : BitVec 192 :=
  F192.toBV (FieldE.mul (F192.ofBV a) (F192.ofBV b))

/-- **`fieldMul` is `E`'s product** on stored elements. -/
theorem fieldMul_encE (a b : E) : fieldMul (encE a) (encE b) = encE (a * b) := by
  rw [fieldMul, encE, encE, F192.ofBV_toBV, F192.ofBV_toBV, encE, ← mulE_eq, mulE, ofE_toE]

/-! ## The model -/

/-- **The output is the model's**: with `low` and `high` the model's two tables of a large table
(at least `2^16` entries) at `lp` and `hp`, entry `j` of the output after the dispatch stores entry
`j` of `fill_eq_table`'s model, for any chunk width and any buffer `out`. -/
theorem fill_site_model {threads : Nat} {r : List E} {seed : E} (out : Buf E) {y : FillLayout}
    {S : Nat} {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hok : FillOk y) (h : FillPost fieldMul y S σ T lines m m')
    (hr : ¬ 2 ^ r.length < eqParLen) (hL : y.L = 2 ^ eqLowVars)
    (hH : y.H = 2 ^ (r.length - eqLowVars))
    (hlow : ∀ l < y.L, word192 m.dmem (y.lp + BitVec.ofNat 64 (24 * l)) =
      encE (fillEqTable threads (r.take eqLowVars) 1 uninit l))
    (hhigh : ∀ k < y.H, word192 m.dmem (y.hp + BitVec.ofNat 64 (24 * k)) =
      encE (fillEqTable threads (r.drop eqLowVars) seed uninit k))
    {j : Nat} (hj : j < y.n)
    (hf : ∀ i < 24, ¬ DrainFrame S σ T lines m (y.base + BitVec.ofNat 64 (24 * j + i))) :
    WordAt m'.dmem (y.base + BitVec.ofNat 64 (24 * j)) 24
      (encE (fillEqTable threads r seed out j)).toNat := by
  have hw := FillPost.entry hok h hj hf
  have h16 : 16 ≤ r.length := by
    by_contra hn
    exact hr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlo : (r.take eqLowVars).length = eqLowVars := by simp [eqLowVars]; omega
  have hhi : (r.drop eqLowVars).length = r.length - eqLowVars := by simp
  have hLpos : 0 < y.L := hok.L_pos
  have hjH : j / y.L < y.H := by
    rw [Nat.div_lt_iff_lt_mul hLpos, ← hok.n_eq]; exact hj
  have hn : y.n = 2 ^ r.length := by
    rw [hok.n_eq, hH, hL, ← pow_add]; congr 1; simp only [eqLowVars]; omega
  rw [fillEntry, hhigh _ hjH, hlow _ (Nat.mod_lt _ hLpos), fieldMul_encE] at hw
  rw [fillEqTable]
  simp only [hr, ↓reduceDIte]
  have hsL : 2 ^ (r.take eqLowVars).length = y.L := by rw [hlo, hL]
  have hsH : 2 ^ (r.drop eqLowVars).length = y.H := by rw [hhi, hH]
  rw [tensorFill_value _ _ _ _ _ (recommendedChunkSize_pos _ _) (by simp)
    (by rw [Array.size_ofFn, hsL]; exact Nat.dvd_of_mod_eq_zero hok.L_four)
    (by rw [Array.size_ofFn, Array.size_ofFn, hsL, hsH, ← hok.n_eq, hn])
    (by rw [← hn]; exact hj)]
  rw [Array.size_ofFn, hsL, getD_ofFn _ _ (by rw [hsH]; exact hjH),
    getD_ofFn _ _ (Nat.mod_lt _ hLpos)]
  exact hw

/-- **The output is `seed·eq(r, ·)`**: entry `j` stores `seed·eqWeight r j`, the specification's
`eqTable r` scaled by `seed` (`fillEqTable_eq`). -/
theorem fill_site_eq {threads : Nat} {r : List E} {seed : E} {y : FillLayout}
    {S : Nat} {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hok : FillOk y) (h : FillPost fieldMul y S σ T lines m m')
    (hr : ¬ 2 ^ r.length < eqParLen) (hL : y.L = 2 ^ eqLowVars)
    (hH : y.H = 2 ^ (r.length - eqLowVars))
    (hlow : ∀ l < y.L, word192 m.dmem (y.lp + BitVec.ofNat 64 (24 * l)) =
      encE (fillEqTable threads (r.take eqLowVars) 1 uninit l))
    (hhigh : ∀ k < y.H, word192 m.dmem (y.hp + BitVec.ofNat 64 (24 * k)) =
      encE (fillEqTable threads (r.drop eqLowVars) seed uninit k))
    {j : Nat} (hj : j < y.n)
    (hf : ∀ i < 24, ¬ DrainFrame S σ T lines m (y.base + BitVec.ofNat 64 (24 * j + i))) :
    WordAt m'.dmem (y.base + BitVec.ofNat 64 (24 * j)) 24 (encE (seed * eqWeight r j)).toNat := by
  have hw := fill_site_model uninit hok h hr hL hH hlow hhigh hj hf
  have hn : y.n = 2 ^ r.length := by
    rw [hok.n_eq, hH, hL, ← pow_add]; congr 1
    have h16 : 16 ≤ r.length := by
      by_contra hn
      exact hr (Nat.pow_lt_pow_right (by decide) (by omega))
    simp only [eqLowVars]; omega
  rwa [fillEqTable_eq threads r seed uninit j (by rw [← hn]; exact hj)] at hw

end

end ProverAsm.Runtime
