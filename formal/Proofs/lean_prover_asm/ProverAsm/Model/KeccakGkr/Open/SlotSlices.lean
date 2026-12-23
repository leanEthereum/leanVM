module

public import ProverAsm.Model.KeccakGkr.Open.StepSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# `slot_slices` is the statement's `sliceTable`

`slotSlices_getD`: entry `64·slot + z` of `slot_slices` at the step point `a` is
`Σ_x eq(a, x)·[bit z of committed[slot·n + x]]`: a chunk's fold by the low table weighs each of
its `256` steps by the low table's entry, through the bit transposes (`bitTranspose_leBytes`), and
the high table's entry completes the equality table (`eqTable_append_getD`). Hence
`slotSlices_eq_spec`: it is the statement's `sliceTable`.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Bits -/

theorem testBit_packBits (f : ℕ → Bool) : ∀ (n i : ℕ),
    (packBits f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [packBits]
  | n + 1, i => by
    rw [packBits, Nat.testBit_or, testBit_packBits f n i]
    by_cases hf : f n = true
    · rw [if_pos' hf, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : i < n
      · have h2 : ¬ n = i := by omega
        have h3 : i < n + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : n = i
        · subst h2; simp [hf]
        · have h3 : ¬ i < n + 1 := by omega
          simp [h1, h2, h3]
    · rw [if_neg' hf, Nat.zero_testBit, Bool.or_false]
      by_cases h1 : i < n
      · have h3 : i < n + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : i = n
        · subst h2; simp [hf]
        · have h3 : ¬ i < n + 1 := by omega
          simp [h1, h3]

theorem packBits_lt (f : ℕ → Bool) : ∀ n, packBits f n < 2 ^ n
  | 0 => by simp [packBits]
  | n + 1 => by
    rw [packBits]
    refine Nat.or_lt_two_pow ((packBits_lt f n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    by_cases hf : f n = true
    · rw [if_pos' hf, Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rw [if_neg' hf]; exact Nat.two_pow_pos _

theorem testBit_mod_256 (m : ℕ) {t : ℕ} (ht : t < 8) : (m % 256).testBit t = m.testBit t := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [ht]

/-- Bit `x` of output byte `o` of the bit transpose of a word's bytes: bit `o` of word `x`. -/
theorem bitTranspose_leBytes (words : ℕ → UInt64) {o x : ℕ} (ho : o < 64) (hx : x < 8) :
    ((bitTranspose64Bytes (leBytes words)).getD o 0).toNat.testBit x = (words x).toNat.testBit o := by
  rw [bitTranspose64Bytes, getD_ofFn_lt _ ho]
  simp only
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (packBits_lt _ 8), testBit_packBits]
  simp only [hx, decide_true, Bool.true_and]
  rw [leBytes, getD_ofFn_lt _ (by omega)]
  simp only
  rw [toNat_byte _ (by omega), testBit_mod_256 _ (by omega), Nat.testBit_shiftRight,
    show (8 * x + o / 8) / 8 = x by omega, show (8 * x + o / 8) % 8 = o / 8 by omega,
    show 8 * (o / 8) + o % 8 = o by omega]

/-! ## `addBits` -/

theorem adds_addBits (x : E) (g : ℕ) :
    ∀ n, Adds (addBits x g n) (fun c ↦ if c < n ∧ g.testBit c = true then x else 0)
  | 0 => fun out ↦ ⟨rfl, fun c _ ↦ by simp [addBits]⟩
  | n + 1 => fun out ↦ by
    let out' := if g.testBit n then out.modify n (· + x) else out
    have hsz : out'.size = out.size := by simp only [out']; split <;> simp
    have hget : ∀ c < out.size, out'.getD c 0 =
        out.getD c 0 + if c = n ∧ g.testBit c = true then x else 0 := by
      intro c hc
      simp only [out']
      by_cases hb : g.testBit n = true
      · rw [if_pos' hb, getD_modify_add _ _ _ _ hc]
        by_cases hcn : c = n
        · rw [if_pos' hcn, if_pos' ⟨hcn, hcn ▸ hb⟩]
        · rw [if_neg' hcn, if_neg' fun h ↦ hcn h.1]
      · rw [if_neg' hb, if_neg' (fun (h : c = n ∧ g.testBit c = true) ↦ hb (h.1 ▸ h.2)), add_zero]
    obtain ⟨h1, h2⟩ := adds_addBits x g n out'
    refine ⟨h1.trans hsz, fun c hc ↦ ?_⟩
    show (addBits x g n out').getD c 0 = _
    rw [h2 c (by rw [hsz]; exact hc), hget c hc, add_assoc]
    dsimp only
    congr 1
    by_cases hcn : c = n
    · subst hcn
      by_cases hb : g.testBit c = true
      · rw [if_pos' ⟨rfl, hb⟩, if_neg' (by omega), if_pos' ⟨by omega, hb⟩, add_zero]
      · rw [if_neg' fun h ↦ hb h.2, if_neg' fun h ↦ hb h.2, if_neg' fun h ↦ hb h.2, add_zero]
    · rw [if_neg' fun h ↦ hcn h.1, zero_add]
      by_cases h : c < n ∧ g.testBit c = true
      · rw [if_pos' h, if_pos' ⟨by omega, h.2⟩]
      · rw [if_neg' h, if_neg' fun h' ↦ h ⟨by omega, h'.2⟩]

/-- The statement's `sliceTable` at slot `o`, slice `z`. -/
theorem sliceTable_getD (col : ℕ → K) (h : ℕ) (a : List E) {o z : ℕ} (ho : o < 64) (hz : z < 64) :
    ((sliceTable col h a).getD o #[]).getD z 0 =
      ∑ x ∈ range (2 ^ h), if (col (x + 2 ^ h * o)).lane.toNat.testBit z then (eqTable a).getD x 0
        else 0 := by
  rw [sliceTable, getD_ofFn_lt _ ho]
  simp only
  rw [adds_foldl_getD (fun x ↦ adds_addBits _ _ 64) (by simp; exact hz), getD_replicate_zero,
    zero_add, sum_range_list]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [hz]

/-! ## The slices -/

/-- A chunk's fold by the low table at row `z`: its `256` steps' bit `z` weighed by the low
table. -/
theorem foldColumns_chunk (committed : Array K) (low : List E) (hlow : low.length = 8) (base : ℕ)
    {z : ℕ} (hz : z < 64) :
    ((BitFold.new (eqTable low)).foldColumns (Array.ofFn (n := 32) fun g ↦
      bitTranspose64Bytes (leBytes fun x ↦ (committed.getD (base + 8 * g.val + x) 0).lane))).getD z 0 =
      ∑ s ∈ range 256, if (committed.getD (base + s) 0).lane.toNat.testBit z then
        (eqTable low).getD s 0 else 0 := by
  have hsize : (eqTable low).size = 256 := by rw [size_eqTable, hlow]; rfl
  rw [foldColumns_getD _ _ hz, Array.size_ofFn, show (256 : ℕ) = 32 * 8 from rfl,
    sum_range_blocks _ 8 32]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg := Finset.mem_range.mp hg
  rw [tables_new_getD, hsize, if_pos' (by omega), getD_ofFn_lt _ hg,
    byteSums_getD _ (by exact UInt8.toNat_lt _)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht := Finset.mem_range.mp ht
  rw [bitTranspose_leBytes _ hz ht, Nat.add_assoc]

/-- **`slot_slices`, entry `64·slot + z`**: `Σ_x eq(point, x)·[bit z of committed[slot·n + x]]`. -/
theorem slotSlices_getD (sh : Shape) (committed : Array K) (point : List E)
    (hpt : point.length = sh.nLog) (hn : 8 ≤ sh.nLog) {slot z : ℕ} (hslot : slot < 2 ^ sh.slotLog)
    (hz : z < 64) :
    (slotSlices sh committed point).getD (64 * slot + z) 0 =
      ∑ x ∈ range sh.n, if (committed.getD (slot * sh.n + x) 0).lane.toNat.testBit z then
        (eqTable point).getD x 0 else 0 := by
  set n := sh.n with hn_def
  set S := 2 ^ sh.slotLog with hS
  have hSpos : 0 < S := Nat.two_pow_pos _
  have hC : n = n / 256 * 256 := by
    have : 256 ∣ n := by
      rw [hn_def, Shape.n]
      exact (Nat.pow_dvd_pow 2 hn : 2 ^ 8 ∣ 2 ^ sh.nLog)
    exact (Nat.div_mul_cancel this).symm
  have hX : 64 * slot + z < (Array.replicate (S * 64) (0 : E)).size := by
    rw [Array.size_replicate]; omega
  have hlow : (point.take 8).length = 8 := by rw [List.length_take, hpt]; omega
  unfold slotSlices
  dsimp only
  rw [adds_foldl_getD (fun task ↦ adds_foldl fun z ↦ adds_modify _ _) hX, getD_replicate_zero,
    zero_add, sum_range_list, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 8 = 256 from rfl,
    sum_range_blocks _ S]
  -- the task of chunk `c` and slot `slot` alone writes entry `64·slot + z`
  have hslot : ∀ c, ∑ t ∈ range S, ((List.range 64).map fun z' ↦
      if 64 * slot + z = 64 * ((S * c + t) % S) + z' then
        (eqTable (point.drop 8)).getD ((S * c + t) / S) 0 *
          ((BitFold.new (eqTable (point.take 8))).foldColumns (Array.ofFn (n := 32) fun g ↦
            bitTranspose64Bytes (leBytes fun x ↦
              (committed.getD ((S * c + t) % S * n + (S * c + t) / S * 256 + 8 * g.val + x) 0).lane))).getD z' 0
      else 0).sum =
      (eqTable (point.drop 8)).getD c 0 *
        ∑ s ∈ range 256, if (committed.getD (slot * n + c * 256 + s) 0).lane.toNat.testBit z then
          (eqTable (point.take 8)).getD s 0 else 0 := by
    intro c
    rw [Finset.sum_eq_single slot]
    · rw [sum_range_list, Finset.sum_eq_single z]
      · have e1 : (S * c + slot) % S = slot := by
          rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hslot
        have e2 : (S * c + slot) / S = c := by
          rw [Nat.mul_add_div hSpos, Nat.div_eq_of_lt hslot, add_zero]
        rw [e1, e2, if_pos' rfl, foldColumns_chunk _ _ hlow _ hz]
      · intro z' hz' hne
        have e1 : (S * c + slot) % S = slot := by
          rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hslot
        rw [e1]
        exact if_neg' fun h ↦ hne (by have := Finset.mem_range.mp hz'; omega)
      · intro h; exact absurd (Finset.mem_range.mpr hz) h
    · intro t ht hne
      have ht := Finset.mem_range.mp ht
      have e1 : (S * c + t) % S = t := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ht
      rw [e1]
      exact sum_map_eq_zero fun z' hz' ↦ if_neg' fun h ↦ hne (by
        have := List.mem_range.mp hz'; omega)
    · intro h; exact absurd (Finset.mem_range.mpr hslot) h
  rw [Finset.sum_congr rfl fun c _ ↦ hslot c]
  conv_rhs => rw [hC, sum_range_blocks _ 256]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc := Finset.mem_range.mp hc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs := Finset.mem_range.mp hs
  have hlt : 256 * c + s < 2 ^ ((point.take 8).length + (point.drop 8).length) := by
    rw [← List.length_append, List.take_append_drop, hpt, ← Shape.n]
    omega
  rw [← List.take_append_drop 8 point, eqTable_append_getD _ _ hlt, List.take_append_drop, hlow,
    show (2 : ℕ) ^ 8 = 256 from rfl, show (256 * c + s) % 256 = s by omega,
    show (256 * c + s) / 256 = c by omega, show slot * n + c * 256 + s = slot * n + (256 * c + s) by ring]
  rw [← hC]
  by_cases hb : (committed.getD (slot * n + (256 * c + s)) 0).lane.toNat.testBit z = true
  · rw [if_pos' hb, if_pos' hb, mul_comm]
  · rw [if_neg' hb, if_neg' hb, mul_zero]

/-- The size of `slot_slices`. -/
theorem size_slotSlices (sh : Shape) (committed : Array K) (point : List E) :
    (slotSlices sh committed point).size = 2 ^ sh.slotLog * 64 := by
  unfold slotSlices
  dsimp only
  rw [size_adds_foldl (fun task ↦ adds_foldl fun z ↦ adds_modify _ _), Array.size_replicate]

end

end ProverAsm.Model.KeccakGkr
