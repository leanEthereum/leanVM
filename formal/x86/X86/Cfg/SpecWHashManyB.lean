module

public import X86.Cfg.SpecWHashManyA

/-!
# `hash_many_from_state_uninit`, every step's writes confined: the tail and the padding

The pilot's `tstart`, `wturn`, `twords`, `bstep`, `tstep` (`memcpy`), `ustep`, `ustep3`, `parts`, `tail`,
`vstep` (`permute::<Avx2>`) over `wstep (Wt m)`.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **Past the blocks**: the tail's first word, or past the tail's words when `w = 0`. -/
theorem tstartW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hC : C107 k m g st) : Eventually (wstep (Wt m)) (fun st' => W117 k m g 0 st' ∨ B147 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hC.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG ho).trans (hgc.cc.word_at h)
  have hw : E.load 0 1176 8 = BitVec.ofNat 64 (32 * wOf m) := hcs _ _ (by simp [cs, gw]) (by decide)
  have h88 : (Sym.load 0 1088 8).eval E = F m + BitVec.ofNat 64 (1088 + 32 * wOf m) :=
    hcs _ _ (by simp [cs, gw]) (by decide)
  have hwl : wOf m < 17 := by unfold wOf; omega
  refine walk_thenW hp wC hwf (by walk_ret)
    (allWithin_cov wC wC_w (fun _ h => by simp at h)) hC.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wC_0 with hmem hsp h14 hkp hv1
    have hw0 : wOf m = 0 := by leaf_nat hc [hw]
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hC.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hC.r15,
      (hm'.regs .r14 _ h14).trans h88, (hm'.vregs _ _ hv1).trans eval_zeroLanes, ?_⟩
    rw [hd, hw0]
    intro j hj s hs
    rw [hC.st j hj s hs]
    simp [stK]
  · ok_split wC_1 with hmem hsp h14 hax hcx hdx hdi hkp hv1
    have hw0 : 0 < wOf m := by leaf_nat hc [hw]
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hC.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hC.r15, hw0,
      (hm'.regs .rax _ hax).trans ?_, (hm'.regs .rcx _ hcx).trans ?_, (hm'.regs .rdx _ hdx).trans ?_,
      (hm'.regs .rdi _ hdi).trans ?_, (hm'.regs .r14 _ h14).trans h88, (hm'.vregs _ _ hv1).trans eval_zeroLanes, ?_⟩
    · exact hcs _ _ (by simp [cs, gw]) (by decide)
    · exact hcs _ _ (by simp [cs, gw]) (by decide)
    · exact hcs _ _ (by simp [cs, gw]) (by decide)
    · exact (eval_ptr rfl 2112).trans (by rw [fo])
    · rw [hd]
      intro j hj s hs
      rw [hC.st j hj s hs]
      simp [stK]

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **A tail word**: word `i` of block `nb` of the four inputs into lane `i`; to the next word, or past the tail's
words. -/
theorem wturnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g i : Nat} (st : MachineState)
    (hW : W117 k m g i st) :
    Eventually (wstep (Wt m)) (fun st' => W117 k m g (i + 1) st' ∨ B147 k m g st') st := by
  obtain ⟨hb17, hil⟩ := wlim hW
  obtain ⟨hgl, h4L, he, hmL⟩ := xplaces hpre hW.gc hb17
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hiw := hW.il
  let E := EK k m st.data g (nbOf m) i
  have hax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (136 * nbOf m + 8 * i) := hW.rax
  have h12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (lenOf m) := hW.gc.r12.trans (toN _)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (4 * lenOf m) := hW.gc.r13
  have hcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i) := hW.rcx
  have h14 : (Sym.reg .r14).eval E = F m + BitVec.ofNat 64 (1088 + 32 * wOf m) := hW.r14
  have hX1 : (Sym.bin .add .W64 (.reg .rax) (.reg .r12)).eval E =
      BitVec.ofNat 64 (136 * nbOf m + 8 * i + lenOf m) := by
    show BinOp.apply .add .W64 _ _ = _; rw [hax, h12, bvAdd]
  have hX2 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.reg .r12))).eval E =
      BitVec.ofNat 64 (136 * nbOf m + 8 * i + (lenOf m + lenOf m)) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _) = _; rw [hax, h12, bvAdd, bvAdd]
  have hX3 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.bin .add .W64 (.reg .r12) (.reg .r12)))).eval
      E = BitVec.ofNat 64 (136 * nbOf m + 8 * i + (lenOf m + (lenOf m + lenOf m))) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _)) = _
    rw [hax, h12, bvAdd, bvAdd, bvAdd]
  have hZ1 : (Sym.bin .sub .W64 (.reg .rcx) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m) := by
    show BinOp.apply .sub .W64 _ _ = _; rw [hcx, h12, bvSub (by omega)]
  have hZ2 : (Sym.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _ = _; rw [hcx, h12, bvSub (by omega), bvSub (by omega)]
  have hZ3 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)) (.reg .r12)).eval
      E = BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  have hZ4 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12))
      (.reg .r12)) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  have hex : (SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval E = decide (i + 1 = wOf m) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr 2 32).eval E) ((Sym.reg .r14).eval E) = _
    rw [wpt, h14, fcmp _ (by omega) (by omega)]
    simp only [Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff (show 0 < 32 by decide)]
  refine walk_thenW hp wW (xwf k hpre hW.gc hil hb17) (by walk_ret)
    (NC15Model.cov2 wW wW_w rfl rfl (covG hpre) (covLane hpre (by omega))) hW.pc (ew_match hpre hW)
    ⟨fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hax h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ1 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX1 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ2 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX2 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ3 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX3 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ4 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (wloop (wout hpre hW hm') ?_ hpc')),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (wtail (wout hpre hW hm') ?_ hpc')), trivial⟩
  · have hc1 : (!((SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval E)) = true := hc.1
    rw [hex] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · have hc1 : (!((SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval E)) = false := hc.1
    rw [hex] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    exact hc1

/-- **The tail's whole words**: from word 0, past them. -/
theorem twordsW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hW : W117 k m g 0 st) : Eventually (wstep (Wt m)) (B147 k m g) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := B147 k m g) (fun j st => ∃ i, j = wOf m - i ∧ W117 k m g i st)
    (fun _ st ⟨i, hj, hW⟩ => Eventually.monoW (wturnW hp hpre st hW) fun st' h =>
      h.elim (fun hW' => .inr ⟨wOf m - (i + 1), by have := hW.il; omega, i + 1, rfl, hW'⟩) .inl)
    ⟨0, rfl, hW⟩

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **Past the tail's whole words**: lane `w` saved; to the first partial word, or to the padding. -/
theorem bstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hB : B147 k m g st) : Eventually (wstep (Wt m)) (fun st' => T160 k m g 0 st' ∨ V251 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hB.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hmI : Mapped st.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * wOf m)) 32 := hmG.shift (by omega)
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * wOf m)).toNat = (G m).toNat + (2112 + 32 * wOf m) :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56), (G m + BitVec.ofNat 64 (2112 + 32 * wOf m), 32)]
    (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hz0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hal : AllOf (fun p : Sym × Nat × Int => p.1.eval E = E.base p.2.1 + BitVec.ofInt 64 p.2.2)
      [(.reg .r14, 2, 0)] := by
    refine ⟨?_, trivial⟩
    show st.data.regs.get64 .r14 = E.base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := G m + BitVec.ofNat 64 (2112 + 32 * wOf m)) (n := 32) rfl, hz0, BitVec.add_zero, hB.r14, fo,
      show 1024 + (1088 + 32 * wOf m) = 2112 + 32 * wOf m by omega]
  have hm0 : Match E (init [2112, 56, 32] [(.rsp, .ptr 0 1024)] [] [] [(.reg .r14, 2, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial hal
  have hm : Match E SB st.data := ((hm0.withAlign (r := 0) (k := 5) (by align_omega)).withAlign (r := 2) (k := 5)
    (by align_omega)).withVReg .mm1 (by rw [hB.z1]; exact eval_zeroLanes.symm)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG2 ho).trans (hgc.cc.word_at h)
  have hpt : E.load 0 1048 8 = BitVec.ofNat 64 (ptOf m) := hcs _ _ (by simp [cs, gw]) (by decide)
  have hptl : ptOf m < 8 := by unfold ptOf; omega
  have hl2 : ∀ s < 4, E.load 2 (8 * s) 8 = (lane (Ab m (4 * g + s) (nbOf m)) (wOf m)).toBitVec := by
    intro s hs
    rw [load_eq (r := 2) rfl hmI (by omega)]
    have h := hB.st (wOf m) (by omega) s hs
    rw [fo, show 1024 + (1088 + 32 * wOf m + 8 * s) = 2112 + 32 * wOf m + 8 * s by omega, add_ofNat_add] at h
    rw [h]
    simp [stK]
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hB.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wB_0 with hsp hkp hv0 hld hww hr
    have hp0 : ptOf m = 0 := by
      have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1048 8) (.load 0 1048 8)) (.lit 0)).eval E = true :=
        hc.1
      simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hpt] at hc1
      rw [eqN (by omega) (by decide)] at hc1
      simpa using hc1
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hB.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hB.r15,
      (hkq .r14 (by simp)).trans hB.r14, (hm'.vregs _ _ hv0).trans ?_,
      stAtK hB.st hf (fun j hj s hs t ht => stLo hpre hj hs ht)⟩
    have h0 : E.load 2 0 8 = (lane (Ab m (4 * g + 0) (nbOf m)) (wOf m)).toBitVec := hl2 0 (by decide)
    have h1 : E.load 2 8 8 = (lane (Ab m (4 * g + 1) (nbOf m)) (wOf m)).toBitVec := hl2 1 (by decide)
    have h2 : E.load 2 16 8 = (lane (Ab m (4 * g + 2) (nbOf m)) (wOf m)).toBitVec := hl2 2 (by decide)
    have h3 : E.load 2 24 8 = (lane (Ab m (4 * g + 3) (nbOf m)) (wOf m)).toBitVec := hl2 3 (by decide)
    show L4 (E.load 2 0 8) (E.load 2 8 8) (E.load 2 16 8) (E.load 2 24 8) = _
    rw [h0, h1, h2, h3]
    simp [vw, pw0 hp0]
  · ok_split wB_1 with hsp hkp hax hcx h14 h15 h56 hld hww hr
    have hp0 : 0 < ptOf m := by
      have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1048 8) (.load 0 1048 8)) (.lit 0)).eval E = false :=
        hc.1
      simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hpt] at hc1
      rw [eqN (by omega) (by decide)] at hc1
      simp only [decide_eq_false_iff_not] at hc1
      omega
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hB.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), by decide, hp0,
      (hm'.regs .rax _ hax).trans rfl, (hm'.regs .rcx _ hcx).trans hpt, (hm'.regs .r15 _ h15).trans ?_,
      (hm'.regs .r14 _ h14).trans ?_,
      ⟨?_, fun s hs => ?_, stAtK hB.st hf (fun j hj s hs t ht => stLo hpre hj hs ht)⟩,
      fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    · exact (hcs 1152 (BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m)) (by simp [cs, gw]) (by decide)).trans (by simp)
    · exact (hcs 1144 (BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m)) (by simp [cs, gw])
        (by decide)).trans (by simp)
    · rw [hW 1056 (by decide), h56]
      exact hB.r15
    · rw [hW (1216 + 8 * s) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hld s (List.mem_range.mpr hs))]
      exact hl2 s hs

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **A partial word's copy**: input `4 g + l`'s partial word into the zeroed slot at 112. -/
theorem tstepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g l : Nat} (st : MachineState) (hT : T160 k m g l st) :
    Eventually (wstep (Wt m)) (U177 k m g l) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hT.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  have hlt := hgc.lt
  have hl := hT.ll
  have hpp := hT.pp
  have d1 := P.d1
  have dT := P.dT
  have hgl : (4 * g + 4) * lenOf m ≤ dlenOf m := by rw [P.dl]; exact Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.mul_assoc] at hgl
  have hll : (l + 1) * lenOf m ≤ 4 * lenOf m := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hll
  have hlen : lenOf m = 136 * nbOf m + 8 * wOf m + ptOf m := by unfold nbOf wOf ptOf; omega
  have hptl : ptOf m < 8 := by unfold ptOf; omega
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 177)).toBitVec
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG2 ho).trans (hgc.cc.word_at h)
  have hr15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + l * lenOf m) := hT.r15
  have hr13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (4 * lenOf m) := hgc.r13
  have hr12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (lenOf m) := hgc.r12.trans (toN _)
  have hr14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m - l * lenOf m) :=
    hT.r14
  have hrcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (ptOf m) := hT.rcx
  have hZ : (Sym.bin .sub .W64 (.reg .r14) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m - l * lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 _ _ = _; rw [hr14, hr12, bvSub (by omega)]
  refine walk_thenW hp wT hwf (by walk_ret)
    (allWithin_box wT wT_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hT.pc hm
    ⟨fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hr15 hr13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hrcx hZ (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split wT_2 with hdi hsi hdx hsp h14 h15 hkp h48 h16 h136 hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2112) := frameW hm1 hwf hww (by decide)
  have hfr := X86.Cfg.frR hm1 hwf hww (r := 0) (m := st1.data) rfl (by decide)
  have hW1 : ∀ o, o + 8 ≤ 2112 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wT.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
  have hcf1 := hgc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 := hgc.cc.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc21 := hT.c2.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1136 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1136)
  have h64 : E.load 0 1064 8 = inp m (4 * g) := hcs _ _ (by simp [cs, gw]) (by decide)
  have hs : Memcpy.src st1.data = inp m (4 * g + l) + BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m) := by
    refine (hm1.regs .rsi _ hsi).trans ?_
    show BinOp.apply .add .W64 (E.load 0 1064 8) ((Sym.reg .r15).eval E) = _
    rw [h64, hr15]
    exact src_eq hpre hlt hl
  have hn : Memcpy.len st1.data = ptOf m := by
    unfold Memcpy.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]
    show (E.load 0 1048 8).toNat = _
    rw [hcs 1048 (BitVec.ofNat 64 (ptOf m)) (by simp [cs, gw]) (by decide), BitVec.toNat_ofNat]
    omega
  have hz : Memcpy.zone st1.data = G m + BitVec.ofNat 64 976 := zoneG hsp1
  have hw8 : 136 * nbOf m + 8 * wOf m + ptOf m ≤ lenOf m := by omega
  have eS := inpo_nat hpre (i := 4 * g + l) (o := 136 * nbOf m + 8 * wOf m) (by omega) (by omega)
  rw [Nat.add_mul, Nat.mul_assoc] at eS
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd, hs, hn, hz]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact (mapIn hpre (hk.trans hk1) (i := 4 * g + l) (by omega) hw8).1
    · exact (mapIn hpre (hk.trans hk1) (i := 4 * g + l) (by omega) hw8).2
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), eS]; omega
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    · unfold Apart; rw [eS, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hm1.df]; exact hgc.cf.df.trans hpre.df
  refine CallFrame.stepW hcf1 hpc1 hmc hP
    (fun p h => by simp only [Memcpy.Wt, hd, hn, hz] at h; exact gWin2 hpre (by unfold ptOf; omega) (by decide) p h)
    (X := fun p => InRange (G m + BitVec.ofNat 64 1136) (ptOf m) p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p)
    (fun d' hq => by obtain ⟨-, -, hf, hsv⟩ := hq; rw [hd, hn, hz] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hb, -, hf2, hsv2⟩ := hq
  rw [hd, hs, hn] at hb
  rw [hd, hn, hz] at hf2
  have hf2' : SameOutside st1.data.dmem st2.data.dmem
      (fun p => InRange (G m + BitVec.ofNat 64 1136) 8 p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p) :=
    hf2.mono fun p h => h.elim (fun h => .inl (by
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h ⊢
      omega)) .inr
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st1.data.regs.get64 q :=
    fun q hq => hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hgk : (G m).toNat + 2944 ≤ 2 ^ 64 := by omega
  have hww' : ∀ o, o + 8 ≤ 2944 → (o + 8 ≤ 976 ∨ 1016 ≤ o) → (o + 8 ≤ 1136 ∨ 1144 ≤ o) →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 => keepC hf2' hgk ho h1 h2
  have hfrG : ∀ p, (fun p => InRange (G m) 2112 p ∨ InRange (G m + BitVec.ofNat 64 1136) 8 p ∨
      InRange (G m + BitVec.ofNat 64 976) 40 p) p → InRange (T m) 3024 p := by
    rintro p (h | h | h)
    · exact gT0 hpre (by decide) h
    · exact gT hpre (by decide) h
    · exact gT hpre (by decide) h
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2' (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) ((hreg .rbp (by simp)).trans (hkq .rbp (by simp)))
    ((hreg .r12 (by simp)).trans (hkq .r12 (by simp))) ((hreg .r13 (by simp)).trans (hkq .r13 (by simp)))
    ((hreg .rbx (by simp)).trans (hkq .rbx (by simp))) (hf1.trans hf2') hfrG,
    hc21.call hsv2 hf2' (words_off2 hnG (by omega) (by omega) rfl rfl), hl, hpp,
    (hreg .r15 (by simp)).trans ((hm1.regs .r15 _ h15).trans ?_),
    (hreg .r14 (by simp)).trans ((hm1.regs .r14 _ h14).trans ?_), ?_,
    (hww' 1072 (by decide) (by decide) (by decide)).trans ((hW1 1072 (by decide)).trans ?_),
    (hww' 1040 (by decide) (by decide) (by decide)).trans ((hW1 1040 (by decide)).trans ?_),
    ⟨?_, fun s hs => ?_, ?_⟩, fun s hs => ?_⟩
  · show BinOp.apply .add .W64 ((Sym.reg .r12).eval E) ((Sym.reg .r15).eval E) = _
    rw [hr12, hr15, bvAdd, Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  · show BinOp.apply .sub .W64 ((Sym.reg .r14).eval E) ((Sym.reg .r12).eval E) = _
    rw [hr14, hr12, bvSub (by omega), Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  · have hm2 : Mapped st2.data.dmem (G m + BitVec.ofNat 64 1136) 8 := (hmG.shift (by omega)).of_kept (hk1.trans hk2)
    have hm1' : Mapped st1.data.dmem (G m + BitVec.ofNat 64 1136) 8 := (hmG.shift (by omega)).of_kept hk1
    have h0 : word st1.data.dmem (G m + BitVec.ofNat 64 1136) = 0 := by
      rw [hW1 1136 (by decide), h136]
      rfl
    refine pw_of_copy (fun t ht => ?_) hb (fun t ht1 ht2 => ?_) hm2
    · rw [hf1 _ fun h => ?_]
      · exact datB hpre hgc.frame (by omega) (by omega) (by omega)
      · have e := inpo_nat hpre (i := 4 * g + l) (o := 136 * nbOf m + 8 * wOf m + t) (by omega) (by omega)
        rw [Nat.add_mul, Nat.mul_assoc] at e
        rw [inRange_iff (by omega), e] at h
        omega
    · rw [hf2 _ fun h => ?_]
      · rw [byteOf_word hm1' h0 ht2]
        simp
      · rw [← add_ofNat_add] at h
        rcases h with h | h <;>
          (rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            toNat_add_ofNat _ _ (by omega)] at h; omega)
  · rw [h48]; exact hT.rax
  · rw [h16]
    show BinOp.apply .add .W64 ((Sym.reg .rax).eval E) (BitVec.ofNat 64 8) = _
    rw [show (Sym.reg .rax).eval E = _ from hT.rax, bvAdd]
  · rw [hww' 1056 (by decide) (by decide) (by decide), keepG hfr (by omega) (by decide)]
    exact hT.pk.w32
  · rw [hww' (1216 + 8 * s) (by omega) (by omega) (by omega)]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 0 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 1 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 2 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 3 hs
  · exact stAtK hT.pk.st (hf1.trans hf2') fun j hj s hs t ht hin => hin.elim (stLo hpre hj hs ht) fun h => by
      have := stLo hpre hj hs ht
      rw [fo, ← add_ofNat_add] at h this
      rcases h with h | h <;>
        (rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h; omega)
  · rw [hww' (1312 + 8 * s) (by omega) (by omega) (by omega)]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pws 0 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pws 1 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pws 2 hs

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **Partial word `l < 3` stored**: to the next input's. -/
theorem ustepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g l : Nat} (hl3 : l < 3)
    (st : MachineState) (hU : U177 k m g l st) : Eventually (wstep (Wt m)) (T160 k m g (l + 1)) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hU.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  obtain ⟨lf, hfe, hE⟩ := wU_some hl3
  simp only [uLeaf, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hreg⟩, hsp⟩, hrax⟩, hrcx⟩, hkp⟩, hld⟩, hww⟩ := hE
  refine walk_thenW hp hfe hwf ⟨by show Stop.RetOk E k lf.stop; rw [hstop]; exact trivial, trivial⟩
    (allWithin_box hfe (wU_w l hl3) (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hU.pc
    (su_match hpre hU)
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  rw [hstop] at hpc'
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hfr := X86.Cfg.frR hm' hwf hww (r := 0) (m := st'.data) rfl rfl
  simp only [List.mem_singleton, exists_eq_left] at hfr
  have hcf' : CallFrame m (SA m) (ws m) st'.data := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
      exact hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc' : CallFrame m (G m) (cs m ++ gw m g) st'.data := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
      exact hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc2' : CallFrame m (G m) (gw2 m g) st'.data := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
      exact hU.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hkw : ∀ o, o + 8 ≤ 2112 → (o + 8 ≤ 1312 + 8 * l ∨ 1320 + 8 * l ≤ o) →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho h => X86.Cfg.keepW hfr (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hX : ∀ p, (fun q => (G m).toNat + (1312 + 8 * l) ≤ q.toNat ∧ q.toNat < (G m).toNat + (1320 + 8 * l)) p →
      InRange (T m) 3024 p := fun p hp => by
    have := P.t1
    rw [inRange_iff (by omega)]; dsimp only at hp; omega
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG ho).trans (hgc.cc.word_at h)
  refine ⟨hpc', GC.step hpre hgc hcf' hcc' ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024))
    (hkq .rbp (by simp)) (hkq .r12 (by simp)) (hkq .r13 (by simp)) (hkq .rbx (by simp)) hfr hX, hc2', by omega,
    hU.pp, (hm'.regs .rax _ hrax).trans (by rw [Nat.mul_succ]; rfl),
    (hm'.regs .rcx _ hrcx).trans (hcs 1048 (BitVec.ofNat 64 (ptOf m)) (by simp [cs, gw]) (by decide)),
    (hkq .r15 (by simp)).trans hU.r15, (hkq .r14 (by simp)).trans hU.r14,
    ⟨(hkw 1056 (by decide) (by omega)).trans hU.pk.w32, fun s hs => (hkw (1216 + 8 * s) (by omega) (by omega)).trans
      (hU.pk.sw s hs), stAtK hU.pk.st hfr fun j hj s hs t ht hin => by
        have := stLo hpre hj hs ht
        rw [fo, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at hin
        rw [fo, ← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega⟩, fun s hs => ?_⟩
  by_cases hsl : s < l
  · exact (hkw (1312 + 8 * s) (by omega) (by omega)).trans (hU.pws s hsl)
  · have hsl' : s = l := by omega
    subst hsl'
    rw [hm'.word hwf (r := 0) (sz := 2112) (by rw [hreg]; rfl) rfl (by omega), hld]
    exact (load_eq (r := 0) rfl hmG (by decide)).trans hU.w112

/-- **The fourth partial word stored**: the partial words XORed into lane `w`, in YMM0. -/
theorem ustep3W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hU : U177 k m g 3 st) : Eventually (wstep (Wt m)) (V251 k m g) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hU.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hld : ∀ o, o + 8 ≤ 2112 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wU3_ok with hsp h14 h15 hkp hv0 h336 hww hr
  refine walk_thenW hp wU3 hwf (by walk_ret)
    (allWithin_box wU3 wU3_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hU.pc (su_match hpre hU)
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
  have hxor : ∀ a b : BitVec 64, BinOp.apply .xor .W64 a b = a ^^^ b := fun a b => by
    simp only [BinOp.apply, low_W64, ext_W64]
  refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
    (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
    ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
    (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
    hU.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap),
    (hm'.regs .r15 _ h15).trans ((hld 1056 (by decide)).trans hU.pk.w32),
    (hm'.regs .r14 _ h14).trans ((hld 1088 (by decide)).trans (hgc.cc.word_at (by simp [cs, gw]))),
    (hm'.vregs _ _ hv0).trans ?_, stAtK hU.pk.st hf (fun j hj s hs t ht => stLo hpre hj hs ht)⟩
  show L4 (BinOp.apply .xor .W64 (E.load 0 1216 8) (E.load 0 1312 8))
    (BinOp.apply .xor .W64 (E.load 0 1224 8) (E.load 0 1320 8))
    (BinOp.apply .xor .W64 (E.load 0 1232 8) (E.load 0 1328 8))
    (BinOp.apply .xor .W64 (E.load 0 1240 8) (E.load 0 1136 8)) = _
  rw [hld 1216 (by decide), hld 1312 (by decide), hld 1224 (by decide), hld 1320 (by decide), hld 1232 (by decide),
    hld 1328 (by decide), hld 1240 (by decide), hld 1136 (by decide), hU.w112, hxor, hxor, hxor, hxor,
    hU.pk.sw 0 (by decide), hU.pk.sw 1 (by decide), hU.pk.sw 2 (by decide), hU.pk.sw 3 (by decide),
    hU.pws 0 (by decide), hU.pws 1 (by decide), hU.pws 2 (by decide)]
  rfl

/-- **The partial words**: from input `4 g`'s, to the padding. -/
theorem partsW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hT : T160 k m g 0 st) :
    Eventually (wstep (Wt m)) (V251 k m g) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := V251 k m g) (fun j st => ∃ l, j = 4 - l ∧ T160 k m g l st)
    (fun _ st ⟨l, hj, hT⟩ => Eventually.bindW (tstepW hp hmc hpre st hT) fun st1 hU => by
      by_cases hl : l < 3
      · exact Eventually.monoW (ustepW hp hpre hl st1 hU) fun st' h => .inr ⟨4 - (l + 1), by omega, l + 1, rfl, h⟩
      · have hl3 : l = 3 := by have := hT.ll; omega
        subst hl3
        exact Eventually.monoW (ustep3W hp hpre st1 hU) fun _ h => .inl h)
    ⟨0, rfl, hT⟩

/-- **The tail**: past the blocks, its whole words and its partial words, to the padding. -/
theorem tailW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hC : C107 k m g st) :
    Eventually (wstep (Wt m)) (V251 k m g) st := by
  have hB : Eventually (wstep (Wt m)) (B147 k m g) st := Eventually.bindW (tstartW hp hpre st hC) fun st1 h =>
    h.elim (fun hW => twordsW hp hpre st1 hW) fun hB => .done _ hB
  exact Eventually.bindW hB fun st2 hB => Eventually.bindW (bstepW hp hpre st2 hB) fun st3 h =>
    h.elim (fun hT => partsW hp hmc hpre st3 hT) fun hV => .done _ hV

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

section
variable [XHostV]

/-- **The padding and the last permutation**: back from `permute::<Avx2>`, the four digests' states. -/
theorem vstepW {k : Nat} (hp : Placed code k)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hV : V251 k m g st) :
    Eventually (wstep (Wt m)) (A260 k m g) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hV.gc
  have hk := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hwf := ev_wf hpre hV
  obtain ⟨lf, hfe, hE⟩ := wV_some hwl
  have hE' := hE
  unfold vLeaf at hE'
  ok_split hE' with hcd hstop hreg hdi hsp hkp hall hww
  refine walk_thenW hp hfe hwf ⟨by show Stop.RetOk (EV k m st.data g) k lf.stop; rw [hstop]; rfl, trivial⟩
    (allWithin_box hfe (wV_w _ hwl) (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hV.pc
    (ev_match hpre hV) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hlan := vlanes hpre hV hE hm1
  have hww' : writesWithin lf.S [(0, 1016, 1024), (0, 2112, 2656)] = true := writesWithin_mono hww fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(0, 1016, 1024), by simp, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(0, 2112, 2656), by simp, rfl, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0, 2112, 2656), by simp, rfl, by decide, Nat.le_refl _⟩
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2944) := frameW hm1 hwf hww' (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 := hgc.cf.walk hm1 hwf hww' (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 := hgc.cc.walk hm1 hwf hww' (r := 0) (sz := 2944) rfl rfl (by cf_hap)
  have hc21 := hV.c2.walk hm1 hwf hww' (r := 0) (sz := 2944) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have ha : X86.Pilot.KeccakF.a st1.data = G m + BitVec.ofNat 64 2112 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2112)
  have hG1 : PermuteAvx2.G st1.data = G m + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m (4 * g)) := wrK hgc.frame hf1 (fun p h => gT0 hpre (by decide) h)
  have hc4 : 4 * g ≤ nOf m := by have := hgc.lt; omega
  have rN := hpre.rcNw
  have m0N := hpre.m0Nw
  have m1N := hpre.m1Nw
  have rK := hpre.rcK
  have m0K := hpre.m0K
  have m1K := hpre.m1K
  unfold NoWrap at rN m0N m1N
  unfold Apart at rK m0K m1K
  have hP : PermuteAvx2.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, hpre.m0Nw, hpre.m0Al, ?_, hpre.m1Nw, hpre.m1Al, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hpre.rcM0, hpre.rcM1, hpre.m0M1⟩ <;> try simp only [ha, hG1]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact tblK hpre hfr1 hc4 hpre.rcAt (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcNw)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcK)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcO)
    · exact tblK hpre hfr1 hc4 hpre.m0At (by rw [mask_len]; exact hpre.m0Nw) (by rw [mask_len]; exact hpre.m0K)
        (by rw [mask_len]; exact hpre.m0O)
    · exact tblK hpre hfr1 hc4 hpre.m1At (by rw [mask_len]; exact hpre.m1Nw) (by rw [mask_len]; exact hpre.m1K)
        (by rw [mask_len]; exact hpre.m1O)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    all_goals (unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine CallFrame.stepW hcf1 hpc1 hpm hP
    (fun p h => by simp only [PermuteAvx2.Wt, ha, hG1] at h; exact gWin2 hpre (by decide) (by decide) p h)
    (X := fun p => InRange (G m + BitVec.ofNat 64 2112) 800 p ∨ InRange (G m + BitVec.ofNat 64 176) 840 p)
    (fun d' hq => by obtain ⟨-, hf, hsv⟩ := hq; rw [ha, hG1] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hlanes, hf2, hsv2⟩ := hq
  rw [ha, hG1] at hf2
  have hreg2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkq q hq)
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) (hreg2 .rbp (by simp)) (hreg2 .r12 (by simp)) (hreg2 .r13 (by simp))
    (hreg2 .rbx (by simp)) (hf1.trans hf2) ?_, hc21.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl),
    (hreg2 .r15 (by simp)).trans hV.r15, fun j hj s hs => ?_⟩
  · rintro p (h | h | h)
    · exact gT0 hpre (by decide) h
    · exact gT hpre (by omega) h
    · exact gT hpre (by omega) h
  · rw [show F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s) = G m + BitVec.ofNat 64 2112 +
      BitVec.ofNat 64 (32 * j + 8 * s) by
        rw [fo, ← add_ofNat_add, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + (32 * j + 8 * s) by omega],
      ← ha, hlanes s hs j hj, at_fin (m := m) (i := 4 * g + s) (s := s) fun j' hj' => ?_]
    · rfl
    · rw [ha, ← add_ofNat_add, show 2112 + (32 * j' + 8 * s) = 2112 + 32 * j' + 8 * s by omega]
      exact hlan j' hj' s hs

end

end

end X86.Pilot.HashMany
