module

public import X86.Pilot.NewCall0XKit15

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's codeword segments joined

`cw_join`: two adjacent segments of a codeword's digits are one; `hs0_len`: two streams after the index pushes.
-/

namespace X86.Pilot.NewCall0XKit18

open X86 X86.Sym X86.Model X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts

@[expose] public section

/-- **Two adjacent segments are one.** -/
theorem cw_join {d : DataMem} {a : BitVec 64} {x : BitVec 128} {s n1 n2 : Nat} (h1 : CwSeg d a x s n1)
    (h2 : CwSeg d (a + BitVec.ofNat 64 n1) x (s + n1) n2) : CwSeg d a x s (n1 + n2) := fun j hj => by
  by_cases hj1 : j < n1
  · exact h1 j hj1
  · have := h2 (j - n1) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show n1 + (j - n1) = j by omega,
      show s + n1 + (j - n1) = s + j by omega] at this
    exact this

/-- The low byte of a merge of a byte. -/
theorem low_merge8 (x y : BitVec 64) : low .W8 (x.replaceLow (low .W8 y)) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 8 := hj
  show (BitVec.setWidth Width.W8.bits (x.replaceLow (low .W8 y))).getLsbD j =
    (BitVec.setWidth Width.W8.bits y).getLsbD j
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, replaceLow_bit _ _ _ (by omega)]
  simp only [show j < Width.W8.bits from hj, ↓reduceIte]

/-- A `test al, al` of a byte merged into RAX: the byte's. -/
theorem tag_cond (a v : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 a (UnOp.apply .trunc .W8 v))
      (BinOp.apply .merge .W8 a (UnOp.apply .trunc .W8 v))) (BitVec.ofNat 64 0) =
      (low .W8 v == low .W8 (BitVec.ofNat 64 0)) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low_ext, BitVec.and_self, low_merge8]

/-- **Equal byte ranges, as 16-byte values.** -/
theorem ds_of_bytes {d d' : DataMem} {a b : BitVec 64} {n : Nat} (h : bytesOf d a (16 * n) = bytesOf d' b (16 * n))
    {c : Nat} (hc : c < n) :
    bytesOf d (a + BitVec.ofNat 64 (16 * c)) 16 = bytesOf d' (b + BitVec.ofNat 64 (16 * c)) 16 := by
  unfold bytesOf at h ⊢
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have := congrArg (fun l => l[16 * c + j]?) h
  simp only [List.getElem?_map, List.getElem?_range (show 16 * c + j < 16 * n by omega), Option.map_some,
    Option.some.injEq] at this
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem hs0_len [XHostV] (d : DataMem) (T : BitVec 64) : (hs0 d T).length = 2 := by
  have hne : (nm "lx_index" == nm "lx_windows") = false := by decide +kernel
  simp [hs0, ADCallees.hPush, hne]

end

end X86.Pilot.NewCall0XKit18
