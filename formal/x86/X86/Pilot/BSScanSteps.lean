module

public import X86.Pilot.BSScan

/-!
# `deferred::bytecode_sums`: the entry's and the scan's steps

`entry` (`EntryOk`), `scan` (`ScanOk`), `read` (`ReadOk`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.BSWalks

@[expose] public section

variable [XHostV] [AllocModel]

/-- A frame address as a number. -/
theorem fa0 {D : Nat} {m : MachineData} (hpre : Pre D m) {o : Nat} (h : o < 240) :
    (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 232 + o := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk : 232 ≤ Kw D + 224 := by unfold Kw; omega
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, h, hk]), hB]

theorem fa {D : Nat} {m : MachineData} (hpre : Pre D m) {o j : Nat} (h : o + j < 240) :
    (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 232 + o + j := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk : 232 ≤ Kw D + 224 := by unfold Kw; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, h, hk]), hB,
    Nat.add_assoc]

omit [XHostV] [AllocModel] in
theorem b232 (m : MachineData) : B m + BitVec.ofNat 64 232 = rspOf m := below_add _ _

omit [XHostV] [AllocModel] in
/-- The scan's test: an OR of two words against zero. -/
theorem orZ {a b : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 a b) (BitVec.ofNat 64 0) = true) :
    a = 0 ∧ b = 0 := by
  rw [eqN] at h
  have h' : (a ||| b) = 0#64 := BitVec.eq_of_toNat_eq (by simpa [BinOp.apply, low_W64, ext_W64] using h)
  exact BitVec.or_eq_zero_iff.mp h'

omit [XHostV] [AllocModel] in
theorem orNZ {a b : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 a b) (BitVec.ofNat 64 0) = false) :
    ¬(a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ => by
  subst ha hb
  exact absurd h (by decide)

/-- A point word read through `Fix`'s frame. -/
theorem pw_eq {D : Nat} {m d : MachineData} (hpre : Pre D m) (h : Fix m d) {i j : Nat} (hi : i < pN m) (hj : j < 2) :
    word d.dmem (pP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 (8 * j)) = pw m i j := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hp16 := p16 hpre
  have pn := hpre.pNw
  have pa := hpre.pW
  unfold NoWrap at pn
  unfold Apart at pa
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha : (pP m + BitVec.ofNat 64 (16 * i + 8 * j)).toNat = (pP m).toNat + (16 * i + 8 * j) :=
    toNat_add_ofNat _ _ (by omega_only [pn, hi, hj, hp16])
  refine keepW h.fr (by omega_only [ha, pn, hi, hj]) fun p hp => ?_
  rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB] at hp
  rw [ha]
  omega_only [hp, pa, hW, h0, h1, hk0, hi, hj]

/-- **The scan's read**: coordinate `i` zero, to the next head; else to the nonzero point's branch. -/
theorem read {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {i : Nat} (st : MachineState)
    (h : C17 k m i st) : Eventually stepX (fun st' => C14 k m (i + 1) st' ∨ N22 k m st') st := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.fx.cf.kept
  have hp16 := p16 hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hlt := h.lt
  have pn := hpre.pNw
  have pa := hpre.pW
  unfold NoWrap at pn
  unfold Apart at pa
  have hpa : (pP m + BitVec.ofNat 64 (16 * i)).toNat = (pP m).toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega_only [pn, hlt, hp16])
  obtain ⟨hPm, hPn⟩ := part_ok hpre.pMap hpre.pNw hk (b := pP m + BitVec.ofNat 64 (16 * i)) (n := 16)
    (by omega_only [hpa]) (by omega_only [hpa, hlt])
  have hap : Apart (B m) 240 (pP m + BitVec.ofNat 64 (16 * i)) 16 := by
    unfold Apart; rw [hpa, hB]; omega_only [pa, hW, h0, h1, hk0, hlt]
  let E := Env.ofMachine st.data [(B m, 240), (pP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨hPm, hPn⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.fx.rsp
  have hrdx := h.rdx
  have hm : Match E S17 st.data := by match_with using [S17] [hrsp, hrdx] [hal]
  ok_split w17_ok with b0cs b0kp b0ax b0dx b0si b0sp b0mem b0rg
  have l0 : E.load 1 0 8 = pw m i 0 := by
    rw [load_eq (r := 1) (off := 0) rfl hPm (by decide)]
    exact pw_eq hpre h.fx hlt (j := 0) (by decide)
  have l8 : E.load 1 8 8 = pw m i 1 := by
    rw [load_eq (r := 1) (off := 8) rfl hPm (by decide)]
    exact pw_eq hpre h.fx hlt (j := 1) (by decide)
  walk_open hp w17 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) = true :=
      hc1.1
    rw [l0, l8] at hc
    obtain ⟨hz1, hz0⟩ := orZ hc
    refine .done _ (.inl ⟨hpc1, Fix.walk0 h.fx hm1 hwf rfl b0mem b0cs b0kp (by simp) (by simp) b0sp, hlt, ?_, ?_, ?_⟩)
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h.z j hj
      · exact ⟨hz0, hz1⟩
    · rw [reg_of hm1 b0dx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 16) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrdx, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    · rw [reg_of hm1 b0ax]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (st.data.regs.get64 .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h.rax]
      apply BitVec.eq_of_toNat_eq
      have e : (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 64 - 16 := rfl
      rw [BitVec.toNat_add, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega_only [hlt, hp16]
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) = false :=
      hc1.1
    rw [l0, l8] at hc
    have hnz := orNZ hc
    exact .done _ (.inr ⟨hpc1, Fix.walk0 h.fx hm1 hwf rfl b0mem b0cs b0kp (by simp) (by simp) b0sp,
      fun hz => hnz ⟨(hz i hlt).2, (hz i hlt).1⟩⟩)

end

end X86.Pilot.BS
