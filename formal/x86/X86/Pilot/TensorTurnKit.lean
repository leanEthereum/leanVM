module

public import X86.Pilot.TensorCopy

/-!
# `whir_induce::tensor`: the multiply loop's tests and its store

The loop's exit test (`j + 1 = len`), the outer loop's (`i + 1 = n`), and one word of the vector replaced
(`vals_set`).
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

/-- The multiply loop's test: `rcx = 8 + rax`, `rcx = 16 len`, `rax = 8 (len + j)`. -/
theorem inner_test [Labels] {E : Env} {b : Bool} {L j : Nat} (hL : 16 * L < 2 ^ 64) (hj : j < L)
    (hcx : E.regs .rcx = BitVec.ofNat 64 (16 * L)) (hax : E.regs .rax = BitVec.ofNat 64 (8 * (L + j)))
    (h : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 8) (.reg .rax)))).eval E = b) :
    b = true ↔ j + 1 < L := by
  simp only [SBool.eval, Sym.eval, hcx, hax, GrowAmortized.eq_eq, BinOp.apply, low_W64, ext_W64] at h
  rw [← h]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The outer loop's test: `r14 + 8 = end`. -/
theorem outer_test [Labels] {E : Env} {b : Bool} {s : BitVec 64} {i n : Nat} (hs : s.toNat + 8 * n ≤ 2 ^ 64)
    (hi : i < n) (h14 : E.regs .r14 = s + BitVec.ofNat 64 (8 * i))
    (hld : E.load 0 40 8 = s + BitVec.ofNat 64 (8 * n))
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .r14)) (.load 0 40 8))).eval E = b) :
    b = true ↔ i + 1 < n := by
  simp only [SBool.eval, Sym.eval, h14, GrowAmortized.eq_eq, BinOp.apply, low_W64, ext_W64] at h
  rw [hld] at h
  rw [← h]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- **One word replaced**: through a frame of word `j`'s bytes, word `j` the new value. -/
theorem vals_set {d d' : DataMem} {p : BitVec 64} {n j : Nat} {v : BitVec 64} (hj : j < n) (hnw : NoWrap p (8 * n))
    (hf : SameOutside d d' (InRange (p + BitVec.ofNat 64 (8 * j)) 8))
    (hv : word d' (p + BitVec.ofNat 64 (8 * j)) = v) : vals d' p n = (vals d p n).set j v := by
  unfold NoWrap at hnw
  apply List.ext_getElem (by rw [List.length_set, length_vals, length_vals])
  intro q h1 h2
  rw [length_vals] at h1
  rw [List.getElem_set, vals_get _ _ h1]
  split
  · next he => subst he; exact hv
  · next hne =>
    rw [vals_get _ _ h1]
    refine hf.word fun t ht hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- `vals_set` through a frame that also holds `Y`, which misses the words. -/
theorem vals_set2 {d d' : DataMem} {p : BitVec 64} {n j : Nat} {v : BitVec 64} {Y : BitVec 64 → Prop} (hj : j < n)
    (hnw : NoWrap p (8 * n)) (hf : SameOutside d d' (fun q => InRange (p + BitVec.ofNat 64 (8 * j)) 8 q ∨ Y q))
    (hY : ∀ t < 8 * n, ¬Y (p + BitVec.ofNat 64 t))
    (hv : word d' (p + BitVec.ofNat 64 (8 * j)) = v) : vals d' p n = (vals d p n).set j v := by
  unfold NoWrap at hnw
  apply List.ext_getElem (by rw [List.length_set, length_vals, length_vals])
  intro q h1 h2
  rw [length_vals] at h1
  rw [List.getElem_set, vals_get _ _ h1]
  split
  · next he => subst he; exact hv
  · next hne =>
    rw [vals_get _ _ h1]
    refine hf.word fun t ht hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · exact hY _ (by omega) hx

end

end X86.Pilot.Tensor
