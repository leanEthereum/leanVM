module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Halves
public import ProverAsm.FieldE.Equiv
public import ProverAsm.Model.KeccakGkr.Clmul.Basis

/-!
# `byte_sums` on limbs

`F192`'s sum is its limbs' xor (`F192.add`), so `byte_sums` (`basis.rs:72`) works limb by limb:
entry `b` of the table on the weights `w 0 .. w 7` has as limb `j` the xor of the weights' limbs `j`
that the bits of `b` pick, `bsum`. The machine code computes that xor in its own order, entry
`2^k + m` as entry `m` xor `w k` (`bsum_two_pow_add`).

- `xorH_leaves`: the leaves a check of a table entry expects (`leaves`) have `bsum`'s halves.
- `toE_entry`: the entry, as an `F192`, is the model's `byteSumsR` entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters

@[expose] public section

/-- Limb `x i` if bit `i` of `b` is set, else `0`. -/
def sel (x : Nat → BitVec 64) (b i : Nat) : BitVec 64 := if b.testBit i then x i else 0

/-- **`byte_sums`' entry `b` on one limb**: the xor of the limbs `x 0 .. x 7` that `b`'s bits pick. -/
def bsum (x : Nat → BitVec 64) (b : Nat) : BitVec 64 :=
  (List.range 8).foldr (fun i acc ↦ sel x b i ^^^ acc) 0

/-- The leaves a check expects of half `h` of entry `b`: half `h` of the leaf `leaf i` for each bit
`i` of `b`. -/
def leaves (leaf : Nat → Sym) (b : Nat) (h : Bool) : List (Sym × Bool) :=
  ((List.range 8).filter (b.testBit ·)).map fun i ↦ (leaf i, h)

theorem half_zero (h : Bool) : half 0#64 h = 0#32 := by
  cases h <;> rfl

theorem xorH_leaves [Kraken.Labels] (env : Env) (leaf : Nat → Sym) (b : Nat) (h : Bool) :
    xorH env (leaves leaf b h) = half (bsum (fun i ↦ (leaf i).eval env) b) h := by
  unfold leaves bsum
  generalize List.range 8 = l
  induction l with
  | nil => exact (half_zero h).symm
  | cons i l ih =>
    rw [List.foldr_cons, half_xor, ← ih, sel]
    by_cases hb : b.testBit i
    · simp only [List.filter_cons_of_pos hb, List.map_cons, xorH_cons, hb, ↓reduceIte]
    · simp only [List.filter_cons_of_neg hb, hb, Bool.false_eq_true, ↓reduceIte]
      rw [show half 0 h = 0#32 from half_zero h, BitVec.zero_xor]

theorem foldr_xor_distrib (l : List Nat) (f g : Nat → BitVec 64) :
    l.foldr (fun i acc ↦ (f i ^^^ g i) ^^^ acc) 0 =
      l.foldr (fun i acc ↦ f i ^^^ acc) 0 ^^^ l.foldr (fun i acc ↦ g i ^^^ acc) 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, ih]
    ac_rfl

theorem foldr_single {k : Nat} (hk : k < 8) (v : BitVec 64) :
    (List.range 8).foldr (fun i acc ↦ (if i = k then v else 0) ^^^ acc) 0 = v := by
  interval_cases k <;> simp [List.range_succ]

/-- **Entry `2^k + m`** is entry `m` xor the weight `x k`. -/
theorem bsum_two_pow_add (x : Nat → BitVec 64) {k m : Nat} (hk : k < 8) (hm : m < 2 ^ k) :
    bsum x (2 ^ k + m) = bsum x m ^^^ x k := by
  have hs : ∀ i, sel x (2 ^ k + m) i = sel x m i ^^^ (if i = k then x k else 0) := by
    intro i
    unfold sel
    rcases Nat.lt_trichotomy i k with h | h | h
    · simp [Nat.testBit_two_pow_add_gt h, show i ≠ k by omega]
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hm]
      simp
    · rw [Nat.testBit_eq_false_of_lt (by
        calc 2 ^ k + m < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) h.le))]
      simp [show i ≠ k by omega]
  unfold bsum
  simp only [hs]
  rw [foldr_xor_distrib, foldr_single hk]

/-! ## The entry in `E` -/

/-- The `F192` whose limbs are `bsum`'s on the weights' limbs. -/
def entry (w : Nat → F192) (b : Nat) : F192 :=
  ⟨bsum (fun i ↦ (w i).c0) b, bsum (fun i ↦ (w i).c1) b, bsum (fun i ↦ (w i).c2) b⟩

theorem toE_zero192 : (⟨0, 0, 0⟩ : F192).toE = 0 := by
  have h := toE_add ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  have h0 : F192.add ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := rfl
  rw [h0] at h
  exact left_eq_add.mp h

theorem toE_foldr (l : List Nat) (s0 s1 s2 : Nat → BitVec 64) :
    (⟨l.foldr (fun i acc ↦ s0 i ^^^ acc) 0, l.foldr (fun i acc ↦ s1 i ^^^ acc) 0,
      l.foldr (fun i acc ↦ s2 i ^^^ acc) 0⟩ : F192).toE =
      (l.map fun i ↦ (⟨s0 i, s1 i, s2 i⟩ : F192).toE).sum := by
  induction l with
  | nil => exact toE_zero192
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← toE_add]
    rfl

/-- **The entry is `byte_sums`'**: in `E`, entry `b < 256` is the model's `byteSumsR` on the
weights. -/
theorem toE_entry (w : Nat → F192) {b : Nat} (hb : b < 256) :
    (entry w b).toE = ProverAsm.Model.KeccakGkr.Clmul.byteSumsR (fun i ↦ (w i).toE) b := by
  rw [ProverAsm.Model.KeccakGkr.Clmul.byteSumsR_apply _ hb, ProverAsm.Model.KeccakGkr.Clmul.subsetSum, entry, bsum, bsum, bsum, toE_foldr,
    Finset.sum_range, ← List.sum_ofFn]
  rw [List.ofFn_eq_map, List.finRange_eq_pmap_range]
  simp only [List.map_pmap]
  rw [List.pmap_eq_map]
  refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
  unfold sel
  split
  · rfl
  · exact toE_zero192

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
