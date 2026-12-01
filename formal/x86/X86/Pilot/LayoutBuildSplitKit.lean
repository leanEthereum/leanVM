module

public import X86.Pilot.LayoutBuildSplitEnv
public import X86.Code.F.From_elem_3d89b9f5

/-!
# `cpu::layout::build`: the split's turn, shared facts

The words carved past column `c` (`pSno`, `pSyes`), the bound the carving check needs (`carveB`); the windows after a
column not of the current size (`winNo`) or of it (`winYes`); the call to `from_elem` (`AtFE`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem pSno {nv : Nat → Nat} {d c n : Nat} (hne : nv c ≠ d) : pS nv d (c + 1) n = pS nv d c n := by
  rw [pS_c, ite_eq_right_of_eq_false _ _ (eq_false fun h' => hne h'.2.2), Nat.add_zero]

theorem pSyes {nv : Nat → Nat} {d c n : Nat} (heq : nv c = d) (hd : d ≤ maxStackedLog) (hc : c < n) :
    pS nv d (c + 1) n = pS nv d c n + 2 ^ d := by
  rw [pS_c, ite_eq_left_of_eq_true _ _ (eq_true ⟨hc, heq ▸ hd, heq⟩)]

/-- `and $63` of 32 bits. -/
theorem andW32 (x : BitVec 64) : BinOp.apply .and .W32 x (BitVec.ofNat 64 63) = BitVec.ofNat 64 (x.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 63 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `c << s` without overflow. -/
theorem shlN {c s : Nat} (hs : s < 64) (h : c * 2 ^ s < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (c * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  have e : shiftCount .W64 (BitVec.ofNat 64 s) = s := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hc : c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right c (Nat.two_pow_pos s)) h
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt h]

section
variable [AllocModel]

/-- The carving check passes for a column of the current size. -/
theorem carveB {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d c : Nat}
    (hd : d ≤ maxStackedLog) (hc : c < ncol m) :
    nv m c = d → pS (nv m) d c (ncol m) + 2 ^ d ≤ qn m := fun heq => by
  have h1 := pSyes (n := ncol m) heq hd hc
  have h2 := pS_le (nv := nv m) (d := d) (c := c + 1) (ncol m)
  have h3 := h.ck.carve
  omega

variable [XHostV]

omit [AllocModel] [XHostV] in
/-- **The windows after a column not of the current size**: as they were. -/
theorem winNo {m : MachineData} {Q Wp : BitVec 64} {d c : Nat} {d0 d1 : DataMem}
    (hw : WinsW d0 Wp (winS m Q d c) (ncol m)) (hf : SameOutside d0 d1 fun _ => False) (hne : nv m c ≠ d) :
    WinsW d1 Wp (winS m Q d (c + 1)) (ncol m) := fun c' hc' => by
  rw [winS_c, ite_eq_right_of_eq_false _ _ (eq_false fun h' => hne h'.2.2)]
  exact ⟨(hf.word fun _ _ h => h).trans (hw c' hc').1, (hf.word fun _ _ h => h).trans (hw c' hc').2⟩

omit [AllocModel] [XHostV] in
/-- The windows after a column not of the current size, through writes off the windows' vector. -/
theorem winNoX {m : MachineData} {Q Wp : BitVec 64} {d c : Nat} {d0 d1 : DataMem}
    (hw : WinsW d0 Wp (winS m Q d c) (ncol m)) {X : BitVec 64 → Prop} (hf : SameOutside d0 d1 X)
    (hX : ∀ a, X a → InRange Wp (16 * ncol m) a → False) (hnw : NoWrap Wp (16 * ncol m)) (hne : nv m c ≠ d) :
    WinsW d1 Wp (winS m Q d (c + 1)) (ncol m) := fun c' hc' => by
  rw [winS_c, ite_eq_right_of_eq_false _ _ (eq_false fun h' => hne h'.2.2)]
  have hnw' := hnw
  unfold NoWrap at hnw'
  have ap : ∀ o, o < 16 → ¬X (Wp + BitVec.ofNat 64 (16 * c' + o)) := fun o ho hx => hX _ hx (by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega)
  refine ⟨?_, ?_⟩
  · rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ap _ (by omega)]
    exact (hw c' hc').1
  · rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]; exact ap _ (by omega)]
    exact (hw c' hc').2

omit [AllocModel] [XHostV] in
/-- **The windows after a column of the current size**: its entry its window. -/
theorem winYes {m : MachineData} {Q Wp : BitVec 64} {d c : Nat} {d0 d1 : DataMem}
    (hw : WinsW d0 Wp (winS m Q d c) (ncol m)) {X : BitVec 64 → Prop} (hf : SameOutside d0 d1 X)
    (hX : ∀ a, X a → InRange Wp (16 * ncol m) a → InRange (Wp + BitVec.ofNat 64 (16 * c)) 16 a)
    (hnw : NoWrap Wp (16 * ncol m)) (hc : c < ncol m) (heq : nv m c = d) (hd : d ≤ maxStackedLog)
    (w0 : word d1 (Wp + BitVec.ofNat 64 (16 * c)) = Q + BitVec.ofNat 64 (8 * pS (nv m) d c (ncol m)))
    (w8 : word d1 (Wp + BitVec.ofNat 64 (16 * c + 8)) = BitVec.ofNat 64 (2 ^ d)) :
    WinsW d1 Wp (winS m Q d (c + 1)) (ncol m) := fun c' hc' => by
  rw [winS_c]
  by_cases he : c' = c
  · subst he
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, heq ▸ hd, heq⟩)]
    refine ⟨?_, w8⟩
    rw [w0, ← heq, pS_wpos]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => he h'.1)]
    exact winsW_keep hw hf hX hnw (Nat.le_refl _) hc c' hc' he

/-- **At the call to `from_elem`** (`vec![0; 25 steps]`): its arguments, the frame's words, the windows split. -/
structure AtFE (D k : Nat) (m : MachineData) (G Q Wp : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Labels.label X86.Code.F.From_elem_3d89b9f5.sym
  ret : retOf st.data = Host.addrOf (k + 159)
  rsp : rspOf st.data = B0 m
  rdi : reg st.data .rdi = F m + 600#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 (lanes * steps m)
  rbx : reg st.data .rbx = F m + 600#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (steps m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tau m 5 % 64)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (ncol m)
  r15 : reg st.data .r15 = outOf m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m ++ LSw m Q Wp)
  win : WinsW st.data.dmem Wp (winS m Q 0 (ncol m)) (ncol m)
  kk : MK D m G Q (bs3 m G Q Wp) st.data

end

end

end X86.Pilot.LayoutBuild
