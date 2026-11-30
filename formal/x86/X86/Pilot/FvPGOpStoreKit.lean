module

public import X86.Pilot.FvPGOpGrow6

/-!
# `leanvm_fv_prove`'s guest: an instruction's store decodes to its words

`opM_dec`: 40 bytes whose fields (the tag and enum bytes, the `u32` offsets, the immediate's words) are the record's
words, as far as the tag reads them, decode (`IsaFrom.opAt`) to `opOfW` of the kept words and are a valid `Op`.
`opOfW_take`: the kept words decode as all twelve. `ev_rax`, `ev_bytes`: the store's values.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Pilot.FvPModel X86.Pilot.IsaFrom

@[expose] public section

theorem getD_take {w : List Nat} {n j : Nat} : (w.take n).getD j 0 = if j < n then w.getD j 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> simp

/-- The kept words decode as the twelve. -/
theorem opOfW_take {w : List Nat} (h : w.getD 0 0 < 6) : opOfW (w.take (opLen w)) = opOfW w := by
  have g : ∀ j, j < opLen w → (w.take (opLen w)).getD j 0 = w.getD j 0 := fun j hj => by
    rw [getD_take, iteT hj]
  have h4 : 4 ≤ opLen w := by unfold opLen; split <;> omega
  unfold opOfW
  dsimp only
  rw [g 0 (by omega)]
  obtain h0 | h0 | h0 | h0 | h0 | h0 : w.getD 0 0 = 0 ∨ w.getD 0 0 = 1 ∨ w.getD 0 0 = 2 ∨ w.getD 0 0 = 3 ∨
    w.getD 0 0 = 4 ∨ w.getD 0 0 = 5 := by omega
  · simp only [h0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  · simp only [h0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  · have hl : opLen w = 6 := by unfold opLen; rw [h0]; rfl
    simp only [h0, g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega)]
  · have hl : opLen w = 5 := by unfold opLen; rw [h0]; rfl
    simp only [h0, g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega)]
  · simp only [h0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  · have hl : opLen w = 12 := by unfold opLen; rw [h0]; rfl
    simp only [h0, g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega),
      g 6 (by omega), g 7 (by omega), g 8 (by omega), g 9 (by omega), g 10 (by omega), g 11 (by omega)]

/-- **An instruction's 40 bytes decode** to the record's kept words. -/
theorem opM_dec {d : DataMem} {a : BitVec 64} {w : List Nat} (hw : ∀ j, w.getD j 0 < 2 ^ 32)
    (hok : opOk w = true) (b0 : byteAt d a 0 = w.getD 0 0) (b1 : w.getD 0 0 = 3 → byteAt d a 1 = w.getD 4 0)
    (k5 : w.getD 0 0 = 5 → byteAt d a 1 = w.getD 11 0 ∧ byteAt d a 2 = (if w.getD 9 0 = 1 then 1 else 0) ∧
      byteAt d a 3 = (if w.getD 10 0 = 1 then 1 else 0) ∧ u32At d a 20 = w.getD 5 0 ∧
      u32At d a 24 = w.getD 6 0 ∧ u32At d a 28 = w.getD 7 0 ∧ u32At d a 32 = w.getD 8 0)
    (u4 : u32At d a 4 = w.getD 1 0) (u8 : u32At d a 8 = w.getD 2 0) (u12 : u32At d a 12 = w.getD 3 0)
    (u16 : u32At d a 16 = w.getD 4 0)
    (q8 : word d (a + BitVec.ofNat 64 8) = BitVec.ofNat 64 (w.getD 2 0 + 2 ^ 32 * w.getD 3 0))
    (q16 : w.getD 0 0 = 2 → word d (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 (w.getD 4 0 + 2 ^ 32 * w.getD 5 0)) :
    FvPCuts.OpM d a (w.take (opLen w)) := by
  obtain ⟨ht, h3, h5⟩ := (opOk_iff w).mp hok
  refine ⟨?_, ⟨by rw [b0]; exact ht, fun e => ?_, fun e => ?_⟩, fun j => ?_⟩
  · rw [opOfW_take ht]
    unfold IsaFrom.opAt opOfW
    dsimp only
    rw [b0]
    obtain h0 | h0 | h0 | h0 | h0 | h0 : w.getD 0 0 = 0 ∨ w.getD 0 0 = 1 ∨ w.getD 0 0 = 2 ∨ w.getD 0 0 = 3 ∨
      w.getD 0 0 = 4 ∨ w.getD 0 0 = 5 := by omega
    · simp only [h0, u4, u8, u12]
    · simp only [h0, u4, u8, u12]
    · simp only [h0, u4, q8, q16 h0]
    · simp only [h0, u4, u8, u12, b1 h0]
      obtain h4 | h4 | h4 : w.getD 4 0 = 0 ∨ w.getD 4 0 = 1 ∨ w.getD 4 0 = 2 := by have := h3 h0; omega
      all_goals (rw [h4]; rfl)
    · simp only [h0, u4, u8, u12]
    · obtain ⟨c1, c2, c3, c20, c24, c28, c32⟩ := k5 h0
      simp only [h0, u4, u8, u12, u16, c1, c2, c3, c20, c24, c28, c32]
      congr 1 <;> simp
  · rw [b0] at e; rw [b1 e]; exact h3 e
  · rw [b0] at e
    obtain ⟨c1, c2, c3, -⟩ := k5 e
    obtain ⟨a9, a10, a11⟩ := h5 e
    rw [c1, c2, c3]
    exact ⟨a11, by split <;> omega, by split <;> omega⟩
  · rw [getD_take]; split
    · exact hw j
    · exact Nat.two_pow_pos 32

/-! ## The store's values -/

theorem ev_rax [Labels] (env : Sym.Env) :
    ((Sym.bin .or .W64 (FvPGOpWalks.tr .W32 .rdi) (.bin .shl .W64 (.reg .r8) (.lit 32))).eval env).toNat =
      (env.regs .rdi).toNat % 2 ^ 32 + 2 ^ 32 * ((env.regs .r8).toNat % 2 ^ 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  show (ext .W64 (low .W64 (ext .W32 (low .W32 (env.regs .rdi))) |||
    low .W64 (ext .W64 (low .W64 (env.regs .r8) <<< shiftCount .W64 (BitVec.ofNat 64 32))))).toNat = _
  simp only [low_W64, ext_W64, hs]
  have hy : (ext .W32 (low .W32 (env.regs .rdi))).toNat = (env.regs .rdi).toNat % 2 ^ 32 := by
    rw [toNat_ext, toNat_low]
  have hlt : (ext .W32 (low .W32 (env.regs .rdi))).toNat < 2 ^ 32 := by have := hy; omega
  have hand : ext .W32 (low .W32 (env.regs .rdi)) &&& env.regs .r8 <<< 32 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h : b < 32
    · simp [h]
    · have : (ext .W32 (low .W32 (env.regs .rdi))).getLsbD b = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega)
          (by omega)))]
      simp [this]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft, hy, Nat.shiftLeft_eq]
  omega

theorem ev_bytes [Labels] (env : Sym.Env) (x : Sym) (t : Nat) :
    ((Sym.un (.bytes t 4) .W64 x).eval env).toNat = (x.eval env).toNat / 2 ^ (8 * t) % 2 ^ 32 := by
  show (Sym.bytesOf (x.eval env) t 4).toNat = _
  unfold Sym.bytesOf
  rw [BitVec.toNat_ofNat]
  have : (x.eval env).toNat / 2 ^ (8 * t) % 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by decide))
  exact Nat.mod_eq_of_lt this

end

end X86.Pilot.FvPG
