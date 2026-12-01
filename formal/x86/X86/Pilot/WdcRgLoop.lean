module

public import X86.Pilot.WdcRgGrow

/-!
# `derive_config` with the invariant kept: the loop's head, the rates' push, the push to the folds'
-/

namespace X86.Pilot.WdcRg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcWalks2 X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit
open X86.Pilot.WdcKit2 X86.Pilot.WdcLoopKit X86.Pilot.WdcGrow X86.Pilot.WdcLoop X86.Pilot.WdcLoop2
open X86.Pilot.WdcLv

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Back from the rates' `grow_one`**: the header reloaded, the invariant kept. -/
theorem stepGRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {L : Nat} {st : MachineState}
    (hP : AtP k m L 82 st) (hinv : RgI m st.data.dmem) :
    Eventually (stepX) (fun s => AtP k m L 84 s ∧ RgI m s.data.dmem) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  obtain ⟨cF, pF, cL, pL, hb, hlt, -, h15⟩ := hP.body
  have hk := hb.cf.kept
  let E := Env.ofMachine st.data [(B m, 208)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩] []
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hP.rsp
  have hm : Match E SG st.data := by match_with using [SG] [hrs] [hB, hal]
  walk_keep hp wG2 hwf hP.pc hm as st1 hm1 hc1 hpc1
  ok_split wG_ok with gbp g12 gsp gkp gww grg
  have hS : SameOutside st.data.dmem st1.data.dmem fun _ => False :=
    (hm1.sameOutside_within hwf gww).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hb1 := body_same hb hS hm1.df
  obtain ⟨-, -, -, w48, w56, -⟩ := hdr_at hb.hd
  have l48 : (Sym.load 0 48 8).eval E = BitVec.ofNat 64 cL := (load_eq rfl (fm.of_kept hk) (by decide)).trans w48
  have l56 : (Sym.load 0 56 8).eval E = pL := (load_eq rfl (fm.of_kept hk) (by decide)).trans w56
  exact .done _ ⟨⟨hpc1, hP.L1, hP.Lc, ⟨cF, pF, cL, pL, hb1, hlt,
    fun _ => ⟨(reg_of hm1 gbp).trans l48, (reg_of hm1 g12).trans l56⟩, (reg_all hm1 gkp (by simp)).trans h15⟩,
    by reg_fast [] [], (reg_all hm1 gkp (by simp)).trans hP.r13, (reg_all hm1 gkp (by simp)).trans hP.r14,
    (reg_all hm1 gkp (by simp)).trans hP.rbx⟩, hinv.same (live_eq hS fun _ _ h => h) (hm1.kept hwf)⟩

/-- **The head to the rates' push**: `grow_one` first when `log_inv_rates` is full, the
invariant kept. -/
theorem stepHRg {k : Nat} (hp : Placed code k) (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    {m : MachineData} (hpre : Pre m) {L : Nat} {st : MachineState} (hH : AtH k m L st) (hinv : RgI m st.data.dmem) :
    Eventually (stepX) (fun s => (AtP k m L 82 s ∨ AtP k m L 84 s) ∧ RgI m s.data.dmem) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  obtain ⟨cF, pF, cL, pL, hb, hrbp, hr12, hr15⟩ := hH.body
  have hk := hb.cf.kept
  have hL1 := hH.L1
  obtain ⟨hL5, -, -, -⟩ := small hb.sh hH.Lc
  have hlL := hb.hlL
  have hlF := hb.hlF
  obtain ⟨mL, nL, eL⟩ := blkPart hb.bL (i := L - 1) (by omega)
  obtain ⟨mF, nF, eF⟩ := blkPart hb.bF (i := L - 1) (by omega)
  have aLB := blk_out hb.bL fm fn (by decide) (by omega)
  have aFB := blk_out hb.bF fm fn (by decide) (by omega)
  have aFL := hb.ap
  unfold Apart at aLB aFB aFL
  have bnL := hb.bL.nw
  have bnF := hb.bF.nw
  unfold NoWrap at bnL bnF
  let E := Env.ofMachine st.data [(B m, 208), (pL + BitVec.ofNat 64 (8 * (L - 1)), 8),
    (pF + BitVec.ofNat 64 (8 * (L - 1)), 8)] (fun _ => 0) (Host.addrOf (k + 82)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨mL, nL⟩, ⟨mF, nF⟩] [hB, h0, h8, eL, eF, aLB, aFB, aFL, bnL, bnF, hlL, hlF, hL1]
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hH.rsp
  have hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (L + 1) := hH.rax
  have h12 : st.data.regs.get64 .r12 = pL := hr12
  have h15 : st.data.regs.get64 .r15 = pF := hr15
  have hm : Match E SH st.data := by
    match_with using [SH] [hrs] [hB, hal]
    all_goals first
      | (show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
          (BitVec.ofNat 64 8)) = _
         rw [Env.base_eq (b := pL + BitVec.ofNat 64 (8 * (L - 1))) (n := 8) rfl, h12, hax, ofInt_natLit]
         exact aliasv pL (L + 1) _ 16 (by omega))
      | (show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
          (BitVec.ofNat 64 8)) = _
         rw [Env.base_eq (b := pF + BitVec.ofNat 64 (8 * (L - 1))) (n := 8) rfl, h15, hax, ofInt_natLit]
         exact aliasv pF (L + 1) _ 16 (by omega))
  ok_split wH_ok with b0 b1 r0 r1 f0 f1 p0 p1 d1 k0 k1 w0 w1 ra1 g0 g1
  have hl1 : E.load 1 0 8 = BitVec.ofNat 64 (rateAt (rOf m) (L - 1)) :=
    (load_eq rfl mL (by decide)).trans (by rw [add_ofNat_zero]; exact hb.vL _ (by omega))
  have hl2 : E.load 2 0 8 = BitVec.ofNat 64 (foldAt (L - 1)) :=
    (load_eq rfl mF (by decide)).trans (by rw [add_ofNat_zero]; exact hb.vF _ (by omega))
  have hbx : rbxS.eval E = BitVec.ofNat 64 (rateAt (rOf m) L) := by
    have e : rbxS.eval E = BinOp.apply .add .W64 (E.load 2 0 8) (BinOp.apply .add .W64 (E.load 1 0 8)
        (if E.regs .rax = BitVec.ofNat 64 2 then BitVec.ofNat 64 18446744073709551613 else
          BitVec.ofNat 64 18446744073709551615)) := by
      simp only [rbxS, Sym.eval, SBool.eval]
      congr 2
      exact flagv _
    rw [e, show E.regs .rax = BitVec.ofNat 64 (L + 1) from hax, hl1, hl2]
    exact rateV hL1 hL5
  have hdec : (decS .rax).eval E = BitVec.ofNat 64 L := by
    show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 18446744073709551615) = _
    rw [show E.regs .rax = BitVec.ofNat 64 (L + 1) from hax, decv]
  have hc : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (decS .rax) (.reg .rbp))).eval E = b → (b = true ↔ L ≠ cL) := by
    intro b h
    simp only [SBool.eval] at h
    rw [show (Sym.eval E (decS .rax)) = _ from hdec, show Sym.eval E (.reg .rbp) = BitVec.ofNat 64 cL from hrbp,
      eqv _ _ (by omega) (by have := hb.cL16; omega)] at h
    subst h
    simp
  walk_keep hp wH2 hwf hH.pc hm as st1 hm1 hc1 hpc1
  · have hne : L ≠ cL := (hc _ hc1.1).mp rfl
    have hS : SameOutside st.data.dmem st1.data.dmem fun _ => False :=
      (hm1.sameOutside_within hwf w0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hb1 := body_same hb hS hm1.df
    exact .done _ ⟨.inr ⟨hpc1, hL1, hH.Lc, ⟨cF, pF, cL, pL, hb1, by omega,
      fun _ => ⟨(reg_all hm1 k0 (by simp)).trans hrbp, (reg_all hm1 k0 (by simp)).trans hr12⟩,
      (reg_all hm1 k0 (by simp)).trans hr15⟩, by reg_fast [] [], (reg_of hm1 r0).trans hax,
      (reg_of hm1 f0).trans hdec, (reg_of hm1 b0).trans hbx⟩, hinv.same (live_eq hS fun _ _ h => h) (hm1.kept hwf)⟩
  · have heq : L = cL := by
      have := hc _ hc1.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
    have hdi1 : st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 48 := by reg_fast [] []
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (B m + BitVec.ofNat 64 8) 8 q) := by
      refine walkFr hm1 hwf w1 fun q hq b sz hb a h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      cases hb
      simp -failIfUnchanged only at h1 h2
      exact (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    have hb1 := body_frame hpre hb hfw hm1.df (hm1.kept hwf)
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
      live_eq hfw fun i hi => reg_nfrA hpre (a := 8) (n := 8) (by decide) hi
    subst heq
    refine growLRg hpre hgrow hpc1 hsp1 hdi1 hb1 (by omega) hL1 (by omega)
      fun st2 hpc2 hsp2 hcs ⟨pL', hb2⟩ hl2 hr2 => .done _ ⟨.inl ⟨hpc2, hL1, hH.Lc, ⟨cF, pF, _, pL', hb2, ncap_gt L,
        fun h => absurd h (by decide), (hcs .r15 rfl).trans ((reg_all hm1 k1 (by simp)).trans hr15)⟩, hsp2,
        (hcs .r13 rfl).trans ((reg_of hm1 r1).trans hax), (hcs .r14 rfl).trans ((reg_of hm1 f1).trans hdec),
        (hcs .rbx rfl).trans ((reg_of hm1 b1).trans hbx)⟩,
        (hinv.same hl1 (hm1.kept hwf)).call hl2 hr2⟩

/-- **The rates' push to the folds'**: `rates[L]` written, then `grow_one` first when `folds` is full, the invariant
kept. -/
theorem stepPRg {k : Nat} (hp : Placed code k) (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    {m : MachineData} (hpre : Pre m) {L : Nat} {st : MachineState} (hP : AtP k m L 84 st) (hinv : RgI m st.data.dmem) :
    Eventually (stepX) (fun s => AtQ2 k m L s ∧ RgI m s.data.dmem) st := by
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
    have hl0 := live_walk hm1 hwf w0 (allOf2 (fg.mono (by decide) (Nat.le_refl _)) hagp)
    have hb1 := bodyP hpre hb hlt hfw hm1.df (hm1.kept hwf) hl0 (h64.trans h13) (hv.trans hrbx)
    exact .done _ ⟨⟨hpc1, hL1, hP.Lc, ⟨cF, pF, cL, pL, hb1, by have := hb.hlF; omega,
      (reg_all hm1 k0 (by simp [kpP])).trans hrbp, (reg_all hm1 k0 (by simp [kpP])).trans hr12⟩, by reg_fast [] [],
      (reg_all hm1 k0 (by simp [kpP])).trans hP.r13⟩, hinv.same hl0 (hm1.kept hwf)⟩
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
    have hl1 := live_walk hm1 hwf w1 (allOf3 (fg.mono (by decide) (Nat.le_refl _))
      (fg.mono (by decide) (Nat.le_refl _)) hagp)
    have hb1 := bodyP hpre hb hlt hfw hm1.df (hm1.kept hwf) hl1 (h64.trans h13) (hv.trans hrbx)
    have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
    have hdi1 : st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 16 := by reg_fast [] []
    subst heq
    refine growFRg hpre hgrow hpc1 hsp1 hdi1 hb1 (by omega) hL1 (by omega)
      fun st2 hpc2 hsp2 hcs ⟨pF', hb2⟩ hl2 hr2 => .done _ ⟨⟨hpc2, hL1, hP.Lc, ⟨_, pF', cL, pL, hb2, ncap_gt L,
        (hcs .rbp rfl).trans ((reg_all hm1 k1 (by simp [kpP])).trans hrbp),
        (hcs .r12 rfl).trans ((reg_all hm1 k1 (by simp [kpP])).trans hr12)⟩, hsp2,
        (hcs .r13 rfl).trans ((reg_all hm1 k1 (by simp [kpP])).trans hP.r13)⟩,
        (hinv.same hl1 (hm1.kept hwf)).call hl2 hr2⟩

end

end

end X86.Pilot.WdcRg
