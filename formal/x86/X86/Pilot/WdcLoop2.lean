module

public import X86.Pilot.WdcLoop

/-!
# `derive_config`'s loop: the rates' push to the folds' (`grow_one` when `folds` is full)
-/

namespace X86.Pilot.WdcLoop2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcWalks2 X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit
open X86.Pilot.WdcKit2 X86.Pilot.WdcLoopKit X86.Pilot.WdcGrow X86.Pilot.WdcLoop

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The folds' push (directive 91): `rates[L]` pushed, room for `folds[L]`, the rates' header in RBP and R12. -/
structure AtQ2 (k : Nat) (m : MachineData) (L : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 91)
  L1 : 1 ≤ L
  Lc : L ≤ rounds (nOf m)
  body : ∃ cF pF cL pL, Body m cF pF L cL pL (L + 1) st.data ∧ L < cF ∧ reg st.data .rbp = BitVec.ofNat 64 cL ∧
    reg st.data .r12 = pL
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  r13 : reg st.data .r13 = BitVec.ofNat 64 (L + 1)

/-- **The rates' push to the folds'**: `rates[L]` written, then `grow_one` first when `folds` is full. -/
theorem stepP {k : Nat} (hp : Placed code k) (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    {m : MachineData} (hpre : Pre m) {L : Nat} {st : MachineState} (hP : AtP k m L 84 st) :
    Eventually (stepX) (AtQ2 k m L) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  obtain ⟨cF, pF, cL, pL, hb, hlt, h84, hr15⟩ := hP.body
  obtain ⟨hrbp, hr12⟩ := h84 rfl
  have hk := hb.cf.kept
  have hL1 := hP.L1
  obtain ⟨hL5, -, -, -⟩ := small hb.sh hP.Lc
  obtain ⟨mL, nL, eL⟩ := blkPart hb.bL hlt
  have aLB := blk_out hb.bL fm fn (by decide) (by omega)
  have agL := hb.bL.ag
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at aLB agL
  unfold NoWrap at nL b0
  have bnL := hb.bL.nw
  unfold NoWrap at bnL
  let E := Env.ofMachine st.data [(B m, 208), (pL + BitVec.ofNat 64 (8 * L), 8)] (fun _ => 0)
    (Host.addrOf (k + 91)).toBitVec
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩, ⟨mL, nL⟩] [hB, h0, h8, eL, aLB, bnL, hlt]
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hP.rsp
  have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (L + 1) := hP.r13
  have h12 : st.data.regs.get64 .r12 = pL := hr12
  have hm : Match E SP st.data := by
    match_with using [SP] [hrs] [hB, hal]
    all_goals
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
        (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := pL + BitVec.ofNat 64 (8 * L)) (n := 8) rfl, h12, h13, ofInt_natLit]
      exact aliasv pL (L + 1) _ 8 (by omega)
  ok_split wP_ok with sp0 sp1 di1 k0 k1 sy0 sy1 lv0 lv1 w0 w1 ra1 g0 g1
  obtain ⟨h16, -, -, -, -, -⟩ := hdr_at hb.hd
  have l16 : (Sym.load 0 16 8).eval E = BitVec.ofNat 64 cF := (load_eq rfl (fm.of_kept hk) (by decide)).trans h16
  have h14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 L := hP.r14
  have hc : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.reg .r14) (.load 0 16 8))).eval E = b → (b = true ↔ L ≠ cF) := by
    intro b h
    simp only [SBool.eval] at h
    rw [h14, l16, eqv _ _ (by omega) (by have := hb.cF16; omega)] at h
    subst h
    simp
  have hrbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 (rateAt (rOf m) L) := hP.rbx
  have hagp : Apart (pL + BitVec.ofNat 64 (8 * L)) 8 base size := by unfold Apart; omega
  walk_keep hp wP2 hwf hP.pc hm as st1 hm1 hc1 hpc1
  · have hne : L ≠ cF := (hc _ hc1.1).mp rfl
    have hfw : SameOutside st.data.dmem st1.data.dmem (PushX m 64 pL L) := by
      refine walkFr hm1 hwf w0 fun q hq b sz hb' a h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb' <;> simp -failIfUnchanged only at h1 h2
      · exact Or.inr (Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
      · exact Or.inr (Or.inr ((inRange_iff nL).mpr ⟨by omega, by omega⟩))
    have h64 := words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [g0]; rfl) rfl sy0 (64, _) (List.mem_singleton_self _)
    have hv := hm1.word hwf (r := 1) (o := 0) (by rw [g0]; rfl) rfl (by decide)
    rw [lv0, add_ofNat_zero] at hv
    have hb1 := bodyP hpre hb hlt hfw hm1.df (hm1.kept hwf)
      (live_walk hm1 hwf w0 (allOf2 (fg.mono (by decide) (Nat.le_refl _)) hagp)) (h64.trans h13) (hv.trans hrbx)
    exact .done _ ⟨hpc1, hL1, hP.Lc, ⟨cF, pF, cL, pL, hb1, by have := hb.hlF; omega,
      (reg_all hm1 k0 (by simp [kpP])).trans hrbp, (reg_all hm1 k0 (by simp [kpP])).trans hr12⟩, by reg_fast [] [],
      (reg_all hm1 k0 (by simp [kpP])).trans hP.r13⟩
  · have heq : L = cF := by
      have := hc _ hc1.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hfw : SameOutside st.data.dmem st1.data.dmem (PushX m 64 pL L) := by
      refine walkFr hm1 hwf w1 fun q hq b sz hb' a h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> cases hb' <;> simp -failIfUnchanged only at h1 h2
      · exact Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · exact Or.inr (Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
      · exact Or.inr (Or.inr ((inRange_iff nL).mpr ⟨by omega, by omega⟩))
    have h64 := words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [g1]; rfl) rfl sy1 (64, _) (List.mem_singleton_self _)
    have hv := hm1.word hwf (r := 1) (o := 0) (by rw [g1]; rfl) rfl (by decide)
    rw [lv1, add_ofNat_zero] at hv
    have hb1 := bodyP hpre hb hlt hfw hm1.df (hm1.kept hwf)
      (live_walk hm1 hwf w1 (allOf3 (fg.mono (by decide) (Nat.le_refl _)) (fg.mono (by decide) (Nat.le_refl _))
        hagp)) (h64.trans h13) (hv.trans hrbx)
    have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
    have hdi1 : st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 16 := by reg_fast [] []
    subst heq
    refine growF hpre hgrow hpc1 hsp1 hdi1 hb1 (by omega) hL1 (by omega)
      fun st2 hpc2 hsp2 hcs ⟨pF', hb2⟩ => .done _ ⟨hpc2, hL1, hP.Lc, ⟨_, pF', cL, pL, hb2, ncap_gt L,
        (hcs .rbp rfl).trans ((reg_all hm1 k1 (by simp [kpP])).trans hrbp),
        (hcs .r12 rfl).trans ((reg_all hm1 k1 (by simp [kpP])).trans hr12)⟩, hsp2,
        (hcs .r13 rfl).trans ((reg_all hm1 k1 (by simp [kpP])).trans hP.r13)⟩

end

end

end X86.Pilot.WdcLoop2
