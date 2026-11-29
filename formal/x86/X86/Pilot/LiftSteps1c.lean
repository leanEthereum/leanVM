module

public import X86.Pilot.LiftSteps1b

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a claim

Claim `r` of pattern `p` (`cStep`: `wC` from directive 52): the walk's environment holds the claim's index (in the
pattern's claims), its `ClaimBlocks`, `a[c]` and `gamma_c[h]` (`envC`), each a part of an object the precondition maps
(`ldPart` reads one); the index's, `a`'s and `gamma`'s bounds traps are refuted by `Pre.cIx`, `Pre.cA`, `Pre.gam`; a
range missing `h` goes to the next claim or the `g` test, a range holding it calls `field::mul`, whose contract
(`CallFrame.step`) gives `AtF`.
-/

namespace X86.Pilot.LiftSteps1c

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

section
variable [Host]

/-- A word of a part of an input object, read through a walk's environment. -/
theorem ldPart [Labels] {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Fr m h)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {A : BitVec 64} {N o n off : Nat}
    (hr : R[r]? = some (A + BitVec.ofNat 64 o, n)) (hmap : Mapped m.dmem A N) (hn : NoWrap A N)
    (hT : Apart A N (T m) 2920) (hO : Apart A N (outV m (sOf m)) (1024 * (eOf m - sOf m))) (hon : o + n ≤ N)
    (hoff : off + 8 ≤ n) :
    (Sym.load r off 8).eval (Env.ofMachine d R vars ret) = word m.dmem (A + BitVec.ofNat 64 (o + off)) := by
  rw [show (Sym.load r off 8).eval (Env.ofMachine d R vars ret) = word d.dmem (A + BitVec.ofNat 64 o +
    BitVec.ofNat 64 off) from load_eq hr ((hmap.shift hon).of_kept hk) hoff, offA]
  exact keepIn hpre hh hf hn hT hO (by omega)

omit [Host] in
/-- A part of a range, as a number. -/
theorem part_nat {A : BitVec 64} {N o n : Nat} (hn : NoWrap A N) (h : o + n ≤ N) (hp : 0 < n) :
    (A + BitVec.ofNat 64 o).toNat = A.toNat + o := by
  unfold NoWrap at hn
  exact toNat_add_ofNat _ _ (by omega)

/-- The parts of objects claim `r`'s walk reads, pairwise apart and apart from the frame. -/
theorem wfC {m : MachineData} (hpre : Pre m) {p r h : Nat} (hp : p < patsN m) (hr : r < pcN m p) (hh : h < eOf m)
    {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(G m, 2816), (termsP m, 72), (pcP m p + BitVec.ofNat 64 (8 * r), 8),
      (claimsP m + BitVec.ofNat 64 (40 * cIdx m p r), 40), (aP m + BitVec.ofNat 64 (16 * cIdx m p r), 16),
      (gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h), 16)] (fun _ => 0) ret).WF := by
  have hs := sep hpre
  have hc := hpre.cIx p hp r hr
  have hcA := hpre.cA
  have hgN := hpre.gam _ hc
  have hP := vPc hpre hp
  have hG := vGam hpre hc
  have hL := fxL hpre
  have hA := fxA hpre
  have hR := fxR hpre
  have hK := fxK hpre
  have pcT : Apart (pcP m p) (8 * pcN m p) (T m) 2920 := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have pcR : Apart (pcP m p) (8 * pcN m p) (termsP m) 72 := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have pcL : Apart (pcP m p) (8 * pcN m p) (claimsP m) (40 * claimsN m) := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have pcA : Apart (pcP m p) (8 * pcN m p) (aP m) (16 * aN m) := vSep hpre (pcMem hp) (by simp [fixedObjs])
  have gT : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (T m) 2920 :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gR : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (termsP m) 72 :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gL : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (claimsP m) (40 * claimsN m) :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gA : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (aP m) (16 * aN m) :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have pg := hpre.pcGam p hp _ hc
  have o2 : 8 * r + 8 ≤ 8 * pcN m p := by omega
  have o3 : 40 * cIdx m p r + 40 ≤ 40 * claimsN m := by omega
  have o4 : 16 * cIdx m p r + 16 ≤ 16 * aN m := by omega
  have o5 : 16 * h + 16 ≤ 16 * gamN m (cIdx m p r) := by omega
  have m2 := part_ok hP.1 hP.2 hk (b := pcP m p + BitVec.ofNat 64 (8 * r)) (n := 8)
    (by rw [part_nat hP.2 o2 (by decide)]; omega) (by rw [part_nat hP.2 o2 (by decide)]; omega)
  have m3 := part_ok hL.1 hL.2 hk (b := claimsP m + BitVec.ofNat 64 (40 * cIdx m p r)) (n := 40)
    (by rw [part_nat hL.2 o3 (by decide)]; omega) (by rw [part_nat hL.2 o3 (by decide)]; omega)
  have m4 := part_ok hA.1 hA.2 hk (b := aP m + BitVec.ofNat 64 (16 * cIdx m p r)) (n := 16)
    (by rw [part_nat hA.2 o4 (by decide)]; omega) (by rw [part_nat hA.2 o4 (by decide)]; omega)
  have m5 := part_ok hG.1 hG.2 hk (b := gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h)) (n := 16)
    (by rw [part_nat hG.2 o5 (by decide)]; omega) (by rw [part_nat hG.2 o5 (by decide)]; omega)
  have a01 := g_apart hpre hs.kR.symm
  have a02 := Apart.part (g_apart hpre pcT) (mapG0 hpre hk).2 hP.2 o2 (by decide) (by decide)
  have a03 := Apart.part (g_apart hpre hs.kL.symm) (mapG0 hpre hk).2 hL.2 o3 (by decide) (by decide)
  have a04 := Apart.part (g_apart hpre hs.kA.symm) (mapG0 hpre hk).2 hA.2 o4 (by decide) (by decide)
  have a05 := Apart.part (g_apart hpre gT) (mapG0 hpre hk).2 hG.2 o5 (by decide) (by decide)
  have a12 := Apart.part pcR.symm hR.2 hP.2 o2 (by decide) (by decide)
  have a13 := Apart.part hs.rL hR.2 hL.2 o3 (by decide) (by decide)
  have a14 := Apart.part hs.rA hR.2 hA.2 o4 (by decide) (by decide)
  have a15 := Apart.part gR.symm hR.2 hG.2 o5 (by decide) (by decide)
  have a23 := Apart.shift pcL hP.2 hL.2 o2 o3 (by decide) (by decide)
  have a24 := Apart.shift pcA hP.2 hA.2 o2 o4 (by decide) (by decide)
  have a25 := Apart.shift pg hP.2 hG.2 o2 o5 (by decide) (by decide)
  have a34 := Apart.shift hs.lA hL.2 hA.2 o3 o4 (by decide) (by decide)
  have a35 := Apart.shift gL.symm hL.2 hG.2 o3 o5 (by decide) (by decide)
  have a45 := Apart.shift gA.symm hA.2 hG.2 o4 o5 (by decide) (by decide)
  refine Env.wf_of ⟨mapG0 hpre hk, ⟨hR.1.of_kept hk, hR.2⟩, m2, m3, m4, m5, trivial⟩ ?_
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨a01, a02, a03, a04, a05⟩, ⟨a12, a13, a14, a15⟩, ⟨a23, a24, a25⟩, ⟨a34, a35⟩, a45⟩


/-- **Claim `r` of pattern `p`**: its range missing `h`, the next claim or the `g` test; holding it, `field::mul` of
`a[c]` and `gamma_c[h]`. -/
theorem cStep {k : Nat} (hp : Placed code k) (hfm : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h p r : Nat} (st : MachineState) (hC : AtC k m h p r st) :
    Eventually (step1 Host.exe) (fun st' => AtC k m h p (r + 1) st' ∨ AtG k m h p st' ∨ AtF k m h p r st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hC.base
  have hb := hC.blk
  have hk := hB.cf.kept
  have hs := sep hpre
  have hlt := hC.lt
  have hrl := hC.rl
  have hhe := hb.lt
  have hhE : h ≤ eOf m := Nat.le_of_lt hhe
  have hc := hpre.cIx p hlt r hrl
  have hgN := hpre.gam _ hc
  have hcA := hpre.cA
  let E := Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (pcP m p + BitVec.ofNat 64 (8 * r), 8),
      (claimsP m + BitVec.ofNat 64 (40 * cIdx m p r), 40), (aP m + BitVec.ofNat 64 (16 * cIdx m p r), 16),
      (gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h), 16)] (fun _ => 0) (Host.addrOf (k + 81)).toBitVec
  have hwf : E.WF := wfC hpre hlt hrl hhe hk _
  have hmG := (mapG0 hpre hk).1
  have pcT : Apart (pcP m p) (8 * pcN m p) (T m) 2920 := vSep hpre (pcMem hlt) (by simp [fixedObjs])
  have pcO : Apart (pcP m p) (8 * pcN m p) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre (pcMem hlt) (by simp [fixedObjs])
  have gT : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (T m) 2920 :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have gO : Apart (gamP m (cIdx m p r)) (16 * gamN m (cIdx m p r)) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre (gamMem hc) (by simp [fixedObjs])
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = tw m o := fun o ho =>
    loadIn hpre hhE hb.frame hk (r := 1) rfl (fxR hpre).1 (fxR hpre).2 hs.kR.symm hs.oR.symm ho
  have hL2 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (cIdx m p r) := by
    rw [ldPart hpre hhE hb.frame hk (r := 2) rfl (vPc hpre hlt).1 (vPc hpre hlt).2 pcT pcO (by omega) (by decide),
      Nat.add_zero]
    exact toN _
  have hL3 : ∀ o, o + 8 ≤ 40 → (Sym.load 3 o 8).eval E = clW m (cIdx m p r) o := fun o ho =>
    ldPart hpre hhE hb.frame hk (r := 3) rfl (fxL hpre).1 (fxL hpre).2 hs.kL.symm hs.oL.symm (by omega) ho
  have hL4 : ∀ o, o + 8 ≤ 16 → (Sym.load 4 o 8).eval E =
      word m.dmem (aP m + BitVec.ofNat 64 (16 * cIdx m p r + o)) := fun o ho =>
    ldPart hpre hhE hb.frame hk (r := 4) rfl (fxA hpre).1 (fxA hpre).2 hs.kA.symm hs.oA.symm (by omega) ho
  have hL5 : ∀ o, o + 8 ≤ 16 → (Sym.load 5 o 8).eval E =
      word m.dmem (gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h + o)) := fun o ho =>
    ldPart hpre hhE hb.frame hk (r := 5) rfl (vGam hpre hc).1 (vGam hpre hc).2 gT gO (by omega) ho
  have hm : Match E SC st.data := by
    have h0 : Match E (init [2816, 72, 8, 40, 16, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial
        trivial trivial
    refine (((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    · rw [hL0 48 (by decide), hB.cst.c48, Env.base_eq (b := termsP m) (n := 72) rfl, ofInt0]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 8)) = _
      rw [hC.rdi, hC.r14, mulN, Env.base_eq (b := pcP m p + BitVec.ofNat 64 (8 * r)) (n := 8) rfl, ofInt0,
        Nat.mul_comm r 8]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        ((Sym.load 2 0 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval E) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hL1 8 (by decide), hL2, mulN, addN, mulN,
        Env.base_eq (b := claimsP m + BitVec.ofNat 64 (40 * cIdx m p r)) (n := 40) rfl, ofInt0,
        show (cIdx m p r + cIdx m p r * 4) * 8 = 40 * cIdx m p r by omega]
      simp only [BinOp.apply, low_W64, ext_W64] <;> rfl
    · show BinOp.apply .add .W64 ((Sym.load 0 128 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 2 0 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hL0 128 (by decide), hB.cst.c128, hL2, shl4N,
        Env.base_eq (b := aP m + BitVec.ofNat 64 (16 * cIdx m p r)) (n := 16) rfl, ofInt0]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((Sym.load 3 8 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 0 40 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hL3 8 (by decide), hL0 40 (by decide), hC.pw.w40, shl4N,
        Env.base_eq (b := gamP m (cIdx m p r) + BitVec.ofNat 64 (16 * h)) (n := 16) rfl, ofInt0]
      simp only [BinOp.apply, low_W64, ext_W64] <;> rfl
  -- The conditions.
  have hh64 : h < 2 ^ 64 := by have := hpre.eB; omega
  have hc64 : cIdx m p r < 2 ^ 64 := (word m.dmem (pcP m p + BitVec.ofNat 64 (8 * r))).isLt
  have hsi : E.regs .rsi = BitVec.ofNat 64 h := hC.rsi
  have e15 : E.regs .r15 = BitVec.ofNat 64 (claimsN m) := hC.cw.r15.trans (toN _)
  have e136 : E.load 0 136 8 = BitVec.ofNat 64 (aN m) := (hL0 136 (by decide)).trans (hB.cst.c136.trans (toN _))
  have e24 : E.load 3 24 8 = BitVec.ofNat 64 (rLo m (cIdx m p r)) := (hL3 24 (by decide)).trans (toN _)
  have e32 : E.load 3 32 8 = BitVec.ofNat 64 (rHi m (cIdx m p r)) := (hL3 32 (by decide)).trans (toN _)
  have e16 : E.load 3 16 8 = BitVec.ofNat 64 (gamN m (cIdx m p r)) := (hL3 16 (by decide)).trans (toN _)
  have e20 : E.load 2 0 8 = BitVec.ofNat 64 (cIdx m p r) := hL2
  have l15 : claimsN m < 2 ^ 64 := (tw m 16).isLt
  have l136 : aN m < 2 ^ 64 := (cw m 16).isLt
  have l24 : rLo m (cIdx m p r) < 2 ^ 64 := (clW m (cIdx m p r) 24).isLt
  have l32 : rHi m (cIdx m p r) < 2 ^ 64 := (clW m (cIdx m p r) 32).isLt
  have l16 : gamN m (cIdx m p r) < 2 ^ 64 := (clW m (cIdx m p r) 16).isLt
  have cI : (SBool.not (SBool.cmp .ult .W64 (.load 2 0 8) (.reg .r15))).eval E = false := by
    simp only [SBool.eval, Sym.eval, e20, e15, ultN hc64 l15]
    simp [hc]
  have cA : (SBool.not (SBool.cmp .ult .W64 (.load 2 0 8) (.load 0 136 8))).eval E = false := by
    simp only [SBool.eval, Sym.eval, e20, e136, ultN hc64 l136]
    simp [show cIdx m p r < aN m by omega]
  have cG : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.load 3 16 8))).eval E = false := by
    simp only [SBool.eval, Sym.eval, hsi, e16, ultN hh64 l16]
    simp [show h < gamN m (cIdx m p r) by omega]
  have cLo : (SBool.and (SBool.not (SBool.cmp .ult .W64 (.load 3 24 8) (.reg .rsi)))
      (SBool.not (SBool.cmp .eq .W64 (.load 3 24 8) (.reg .rsi)))).eval E = decide (h < rLo m (cIdx m p r)) := by
    simp only [SBool.eval, Sym.eval, e24, hsi, ultN l24 hh64, eqN l24 hh64]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have cHi : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.load 3 32 8))).eval E =
      !decide (h < rHi m (cIdx m p r)) := by
    simp only [SBool.eval, Sym.eval, hsi, e32, ultN hh64 l32]
  have hcond := cond_next (E := E) hC.cw.r12 hC.r14 hrl
  ok_split wC_1 with s1sp s114 s1kp s1mem s1rg
  ok_split wC_4 with s4sp s4di s4si s4dx s4cx s4bx s413 s4kp s4ret s4ww s4rg
  have r14n : ∀ st' : MachineState, Match E wC.S1 st'.data → st'.data.regs.get64 .r14 = BitVec.ofNat 64 (r + 1) :=
    fun st' hm' => by
      rw [hm'.regs .r14 _ s114]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
      rw [hC.r14, ofNat_succ]
  have next : ∀ st' : MachineState, Match E wC.S1 st'.data → st'.pc = Host.addrOf (k + 52) →
      ¬(rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r)) → r + 1 < pcN m p → AtC k m h p (r + 1) st' := by
    intro st' hm' hpc' hmiss hn
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s1mem
    have hg : gAcc m p h (r + 1) = gAcc m p h r := by rw [gAcc_succ, gStep_out _ hmiss]
    refine ⟨hpc', hlt, hn, (kp_reg hm' s1kp .rbx (by simp)).trans hC.rbx, (kp_reg hm' s1kp .rdi (by simp)).trans hC.rdi,
      (kp_reg hm' s1kp .rsi (by simp)).trans hC.rsi, r14n st' hm', ?_, ?_,
      ⟨(fwd_dmem hd 64).trans hC.cw.w64, (fwd_dmem hd 192).trans hC.cw.w192,
        (kp_reg hm' s1kp .r12 (by simp)).trans hC.cw.r12, (kp_reg hm' s1kp .r15 (by simp)).trans hC.cw.r15⟩,
      ⟨(fwd_dmem hd 40).trans hC.pw.w40, (fwd_dmem hd 56).trans hC.pw.w56⟩, outw_dmem hd hC.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32)) (kp_reg hm' s1kp .rbp (by simp)) hm'.df⟩
    · rw [hg]; exact (kp_reg hm' s1kp .r8 (by simp)).trans hC.r8
    · rw [hg]; exact (kp_reg hm' s1kp .r10 (by simp)).trans hC.r10
  have tog : ∀ st' : MachineState, Match E wC.S1 st'.data → st'.pc = Host.addrOf (k + 96) →
      ¬(rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r)) → r + 1 = pcN m p → AtG k m h p st' := by
    intro st' hm' hpc' hmiss hn
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s1mem
    have hg : gP m p h = gAcc m p h r := by unfold gP; rw [← hn, gAcc_succ, gStep_out _ hmiss]
    refine ⟨hpc', hlt, (kp_reg hm' s1kp .rbx (by simp)).trans hC.rbx, ?_, ?_,
      ⟨(fwd_dmem hd 40).trans hC.pw.w40, (fwd_dmem hd 56).trans hC.pw.w56⟩, outw_dmem hd hC.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32)) (kp_reg hm' s1kp .rbp (by simp)) hm'.df⟩
    · unfold gHi; rw [hg]; exact (kp_reg hm' s1kp .r8 (by simp)).trans hC.r8
    · unfold gLo; rw [hg]; exact (kp_reg hm' s1kp .r10 (by simp)).trans hC.r10
  have notn : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r14) (.lit 1)))).eval E = b →
      b = false → r + 1 = pcN m p := fun b hb hf => by
    have := hcond b hb
    rw [hf] at this
    simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
    omega
  refine walk_then hp wC hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨_, hc', _⟩ => absurd (cI.symm.trans hc'.1) (by decide),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl (next st' hm' hpc' ?_ ((hcond _ hc'.1).mp rfl))),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inl (tog st' hm' hpc' ?_ (notn _ hc'.1 rfl)))),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl (next st' hm' hpc' ?_ ((hcond _ hc'.1).mp rfl))),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inl (tog st' hm' hpc' ?_ (notn _ hc'.1 rfl)))),
    fun st' ⟨_, hc', _⟩ => absurd (cA.symm.trans hc'.1) (by decide),
    fun st' ⟨_, hc', _⟩ => absurd (cG.symm.trans hc'.1) (by decide),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have := cLo.symm.trans hc'.2.1
    simp only [decide_eq_true_eq] at this
    omega
  · have := cLo.symm.trans hc'.2.1
    simp only [decide_eq_true_eq] at this
    omega
  · have := cHi.symm.trans hc'.2.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  · have := cHi.symm.trans hc'.2.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  -- The call of `field::mul`.
  have hhold : rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r) := by
    have h1 := cHi.symm.trans hc1.2.2.1
    have h2 := cLo.symm.trans hc1.2.2.2.1
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    omega
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s4ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s4sp).trans (eval_ptr rfl 24)
  have hPre : FieldMul.Pre st1.data := by
    have kF := hs.kF
    have e24 := g_add hpre (o := 24) (by decide)
    unfold Apart at kF
    refine ⟨(fxF hpre).1.of_kept (hk.trans hk1), (fxF hpre).2, hpre.tAl, ?_, ?_, ?_⟩
    · rw [hsp1]; exact (mapG hpre (hk.trans hk1) (o := 24) (n := 8) (by decide)).1
    · rw [hsp1]; exact (mapG hpre (hk.trans hk1) (o := 24) (n := 8) (by decide)).2
    · rw [hsp1]; unfold Apart; rw [e24]; omega
  refine CallFrame.step hcf1 hpc1 hfm hPre (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr (.inr ?_))
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hprod : FieldMul.prod st1.data = mulF128 (tbl m) (aV m (cIdx m p r)) (gamV m (cIdx m p r) h) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [tbl_keep hpre hhE hb1.frame]
    simp only [reg]
    rw [hm1.regs .rsi _ s4si, hm1.regs .rdi _ s4di, hm1.regs .rcx _ s4cx, hm1.regs .rdx _ s4dx, hL4 8 (by decide),
      hL4 0 (by decide), Nat.add_zero, hL5 8 (by decide), hL5 0 (by decide), Nat.add_zero]
    rfl
  have av : ∀ o, 64 ≤ o → o + 8 ≤ 2816 → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o h1 h2 =>
    (fwd_dmem hd2 o).trans (walk_avoid hm1 hwf s4ww rfl (lo := 32) (hi := 2816) (by decide) (by omega) h2 (by decide))
  refine ⟨hpc2, hlt, hrl, hhold, hax.trans (by rw [hprod]), hdx2.trans (by rw [hprod]),
    (hcs2 .r14 rfl).trans ((kp_reg hm1 s4kp .r14 (by simp)).trans hC.r14),
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ s413).trans hC.r8),
    (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ s4bx).trans hC.r10),
    ⟨(av 64 (by decide) (by decide)).trans hC.cw.w64, (av 192 (by decide) (by decide)).trans hC.cw.w192,
      (hcs2 .r12 rfl).trans ((kp_reg hm1 s4kp .r12 (by simp)).trans hC.cw.r12),
      (hcs2 .r15 rfl).trans ((kp_reg hm1 s4kp .r15 (by simp)).trans hC.cw.r15)⟩,
    ⟨(fwd_dmem hd2 40).trans ((walk_avoid hm1 hwf s4ww rfl (lo := 32) (hi := 2816) (by decide) (by decide)
      (by decide) (by decide)).trans hC.pw.w40), (fwd_dmem hd2 56).trans ((walk_avoid hm1 hwf s4ww rfl (lo := 32)
      (hi := 2816) (by decide) (by decide) (by decide) (by decide)).trans hC.pw.w56)⟩,
    outw_dmem hd2 (walk_out hm1 hwf s4ww rfl (by decide) hC.out), blk_dmem hb1 hd2,
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s4kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_dmem hd2 (cst_keep hpre hB.cst hf1 fun p h => h)⟩⟩

end

end

end X86.Pilot.LiftSteps1c
