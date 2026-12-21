module

public import NativeRustcVmArm.Whir.WhirLevels.Steps

/-! Execute the common stages of each rung against their kernel-checked block summaries. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder
open NativeRustcVmArm.Vm.WhirLevels

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

abbrev foldEnv (m0 st : MachineData) (n : Nat) : Env := Env.ofMachine st [(lvA m0, n), (pA m0, 32)]

omit [Host] in
theorem fold_wf [Kraken.Labels] (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData}
    (hf : WFr m0 st) {n : Nat} (hn : n ≤ levelBytes * levels.length) : (foldEnv m0 st n).WF := by
  refine Env.wf_of ⟨map_levels c hf hn, map_state c hf, trivial⟩ (pairwise_two ?_)
  change Apart (lvA m0) n (pA m0) 32
  exact NativeRustcVm.Apart.mono c.lp le_rfl (Nat.add_le_add_left hn _) le_rfl
    (by unfold whirBytes; omega)

theorem fold_match {st : MachineData} {n : Nat} {lv w : XReg}
    (hp : (st.regs.getXReg lv).toBitVec = lvA m0) (hw : (st.regs.getXReg w).toBitVec = pA m0) :
    Match (foldEnv m0 st n) (foldS n lv w) st := by
  refine match_ofMachine ⟨rfl, fun h ↦ Bool.noConfusion h, rfl, fun h ↦ Bool.noConfusion h, trivial⟩
    rfl ⟨?_, ?_, trivial⟩ trivial trivial trivial
  · exact hp.trans (((eval_ptr (r := 0) (m := st) (rs := [(lvA m0, n), (pA m0, 32)]) rfl 0).trans
      (off_zero _)).symm)
  · exact hw.trans (((eval_ptr (r := 1) (m := st) (rs := [(lvA m0, n), (pA m0, 32)]) rfl 0).trans
      (off_zero _)).symm)

omit [Host] in
theorem Mid.keep {k : Nat} {s : TState} {w : WhirStateW} {st st' : MachineData}
    (hm : Mid a s0 levels b claim m0 rate k s w st) (hf : WFr m0 st')
    (hr : Regs m0 levels.length st') (h26 : st'.regs.getXReg .X26 = st.regs.getXReg .X26)
    (h27 : st'.regs.getXReg .X27 = st.regs.getXReg .X27)
    (ht : TStateAt st'.dmem (tA m0) a s) (hw : WhirAt st'.dmem (pA m0) w) :
    Mid a s0 levels b claim m0 rate k s w st' :=
  ⟨hf, hr, by rw [h26]; exact hm.x26, by unfold X27Ok; rw [h27]; exact hm.x27,
    ht, hw, hm.lt, hm.alphas, hm.glued, hm.starts, hm.roots, hm.openOk, hm.fin, hm.nxt⟩

theorem fold_cbz (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate) {j k : Nat}
    (hcz : b2.IsInfixAt code j) {st : MachineState} (hf : WFr m0 st.data)
    (hpc : st.pc = Host.addrOf (k0 + j)) (hres : FoldResult a s0 levels b claim m0 rate k st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k0 + (j + 1)) → ∀ s w,
      Mid a s0 levels b claim m0 rate k s w st'.data →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hx01 : st.data.regs.X0 = 0 ∨ st.data.regs.X0 = 1 := hres.imp And.left And.left
  refine cbz_step hp hcz hf hpc hx01 (fun h0 st' hpc' hf' _ _ ↦ ?_)
    fun h1 st' hpc' hf' hd' he' ↦ ?_
  · rcases hres with ⟨-, hnone⟩ | ⟨h, -⟩
    · exact exit_none hp c hf' hpc' hnone
    · rw [h0] at h; cases h
  · rcases hres with ⟨h, -⟩ | ⟨-, s, w, hm⟩
    · rw [h1] at h; cases h
    · exact cont st' hpc' s w (hm.keep hf' (hm.regs.congr he') (he' .X26) (he' .X27)
        (hd'.symm ▸ hm.ts) (hd'.symm ▸ hm.wa))

/-- The non-initial fold call loads its rung and records the old alpha count before the call. -/
theorem fold_stage (hp : Placed code k0)
    (hfr : ∀ a s w, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w)
      (FoldRoundsPost a s w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k j n : Nat} {ds : List Directive}
    (hds : ds.IsInfixAt code j) (hne : ds ≠ []) (hcz : b2.IsInfixAt code (j + ds.length))
    {S' : SState} (hx : exec ds (foldS n .X23 .X19) =
      some (S', .call NativeRustcVmArm.Vm.FoldRounds.entryLabel))
    (hok : FoldOk k n S' = true) (hn : n ≤ 24 * (k + 1)) {s : TState} {w : WhirStateW}
    {st : MachineState} (hh : Head a s0 levels b claim m0 k s w st.data)
    (hcount : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + j))
    (cont : ∀ st', st'.pc = Host.addrOf (k0 + (j + ds.length + 1)) → ∀ s' w',
      Mid a s0 levels b claim m0 rate k s' w' st'.data →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hk := hh.lt
  have hwf := fold_wf c hh.fr (n := n) (by unfold levelBytes; omega)
  have hm0 := fold_match (n := n) (congrArg UInt64.toBitVec hh.regs.x23)
    (congrArg UInt64.toBitVec hh.regs.x19)
  simp only [FoldOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hsp⟩, hkr⟩, h27⟩, h26⟩, h0⟩, h1⟩, h2⟩ := hok
  refine exec_at (inf hp hds hne) hx hwf hpc hm0 fun st1 hm1 hpc1 ↦ ?_
  have hf1 := Fr.ofBlock hh.fr hm0 hm1 hwf rfl hm hsp fun r hr ↦ by
    simp only [keep, List.mem_singleton] at hr
    subst r
    exact ⟨_, rfl, keepR_x29 hkr rfl⟩
  have hd := hm1.dmem_eq hwf hm
  have hr1 := hh.regs.ofKeep hm0 hm1 hkr
  have e0 : st1.data.regs.X0 = m0.regs.X0 := (reg_of hm1 h0 rfl).trans hh.regs.x20
  have e1 : st1.data.regs.X1.toNat = foldAt k :=
    (congrArg BitVec.toNat (reg_val hm1 h1)).trans (load_level c hh.fr rfl hk).1
  have e2 : st1.data.regs.X2 = m0.regs.X6 := UInt64.toBitVec_inj.mp
    ((reg_val hm1 h2).trans ((eval_ptr rfl 0).trans (off_zero _)))
  have e26 : (st1.data.regs.getXReg .X26).toNat = alphasAt k :=
    (congrArg BitVec.toNat (reg_val hm1 h26)).trans ((load_alphas hh.ws rfl).trans hh.alphas)
  have e27 : X27Ok m0 levels.length k st1.data := by
    unfold X27Ok
    split
    · rename_i h
      simp only [h, ↓reduceIte] at h27
      rw [Match.reg_eq hm0 hm1 rfl h27]
      exact hcount
    · rename_i h
      simp only [h, ↓reduceIte] at h27
      exact (reg_val hm1 h27).trans (eval_ptr rfl 120)
  have hh1 : Head a s0 levels b claim m0 k s w st1.data :=
    ⟨hf1, hr1, hd.symm ▸ hh.ts, hd.symm ▸ hh.ws, hk, hh.alphas, hh.glued, hh.starts,
      hh.roots, hh.openOk, hh.run⟩
  refine fold_call hfr c hh1 hpc1 e0 e1 e2 e26 e27 fun m2 hf2 hres ↦ ?_
  exact fold_cbz hp c hcz (st := ⟨m2, Host.addrOf (k0 + j + ds.length)⟩) hf2
    (by rw [Nat.add_assoc]) hres cont

/-- Compute the residual size in X7 and run the actual rung comparison. -/
theorem w_stage (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate) {k j : Nat}
    {ds : List Directive} (hds : ds.IsInfixAt code j) (hne : ds ≠ []) {S' : SState} {x : Exit}
    (hx : exec ds wS = some (S', x)) (hok : WOk S' = true) {s : TState} {w : WhirStateW}
    {st : MachineState} (hm : Mid a s0 levels b claim m0 rate k s w st.data)
    (hpc : st.pc = Host.addrOf (k0 + j))
    (cont : ∀ st', Mid a s0 levels b claim m0 rate k s w st'.data →
      st'.data.regs.X7.toNat = logN m0 - w.alphas.size →
      PcOk (Env.ofMachine st.data [(pA m0, 32)]) x (Host.addrOf (k0 + j + ds.length)) st' →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  simp only [WOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨hmem, hsp⟩, hkr⟩, h26⟩, h27⟩, h7⟩ := hok
  obtain ⟨hmap, hnw⟩ := map_state c hm.fr
  refine readBlock hm.fr (inf hp hds hne) hx hpc (by rw [hm.regs.x19]) hmap hnw hmem hsp
    ⟨rfl, keepR_x29 hkr rfl⟩ fun st1 hf1 hd1 hm0 hm1 hpc1 ↦ ?_
  refine cont st1 (hm.keep hf1 (hm.regs.ofKeep hm0 hm1 hkr) (Match.reg_eq hm0 hm1 rfl h26)
    (Match.reg_eq hm0 hm1 rfl h27) (hd1.symm ▸ hm.ts) (hd1.symm ▸ hm.wa)) ?_ hpc1
  have hcount := load_alphas hm.wa (n := 32) (regions := [(pA m0, 32)]) (r := 0) rfl
  have hle := c.consumed_le hm.lt
  rw [← hm.alphas] at hle
  change (st1.data.regs.getXReg .X7).toBitVec.toNat = _
  rw [reg_val hm1 h7, muSym]
  sym_simp
  simp only [Env.ofMachine_regs, hm.regs.x25]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcount]; exact hle), hcount]
  rfl

abbrev argEnv (m0 st : MachineData) (p : BitVec 64) (n : Nat) : Env :=
  Env.ofMachine st [(base m0 112, 112), (p, n)]

/-- Set up register arguments and store the work-area pointer above the callee's stack. -/
theorem argBlock (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate)
    {st : MachineState} {ds : List Directive} {j n : Nat} {p : BitVec 64} {S' : SState} {x : Exit}
    {R : MachineState → Prop} (hf : WFr m0 st.data) (hds : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hx : exec ds (argS n) = some (S', x)) (hok : ArgWrite S' = true)
    (hpc : st.pc = Host.addrOf (k0 + j)) (hr : (st.data.regs.getXReg .X23).toBitVec = p)
    (hmap : NativeRustcVm.Mapped st.data.dmem p n) (hnw : NoWrap p n)
    (hap : Apart (base m0 112) 112 p n) (h19 : st.data.regs.getXReg .X19 = m0.regs.X6)
    (cont : ∀ st', WFr m0 st'.data → Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InRange (base m0 112) 112) →
      (whirStackArg st'.data 0).toBitVec = pA m0 →
      Match (argEnv m0 st.data p n) (argS n) st.data → Match (argEnv m0 st.data p n) S' st'.data →
      PcOk (argEnv m0 st.data p n) x (Host.addrOf (k0 + j + ds.length)) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hv := stack_val.1
  have hN := c.hN
  have hF : 112 ≤ whirLevelsStack := by omega
  have hbase := base_toNat (m0 := m0) (F := 112) (by omega)
  have ha := c.stack.1
  have hal : (base m0 112).toNat % 16 = 0 := by omega
  have hwf : (argEnv m0 st.data p n).WF :=
    Env.wf_of ⟨frame_region c hf, ⟨hmap, hnw⟩, trivial⟩ (pairwise_two hap)
  have hm0 : Match (argEnv m0 st.data p n) (argS n) st.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ hal, rfl, fun h ↦ Bool.noConfusion h, trivial⟩
      ?_ ⟨?_, trivial⟩ trivial trivial trivial
    · exact hf.sp.trans (((eval_ptr (r := 0) (m := st.data) (rs := [(base m0 112, 112), (p, n)])
        rfl 0).trans (off_zero _)).symm)
    · exact hr.trans (((eval_ptr (r := 1) (m := st.data) (rs := [(base m0 112, 112), (p, n)])
        rfl 0).trans (off_zero _)).symm)
  simp only [ArgWrite, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hm, hsp⟩, h29⟩ := hok
  refine exec_at (inf hp hds hne) hx hwf hpc hm0 fun st1 hm1 hpc1 ↦ ?_
  have hf1 := Fr.ofBlockW hf hm0 hm1 hwf rfl hsp (fun r hr ↦ by
    simp only [keep, List.mem_singleton] at hr
    subst r
    exact ⟨_, rfl, h29⟩) rfl hF hN slots_le fun w hw ↦ by
      rw [hm] at hw
      simp only [List.mem_singleton] at hw
      subst w
      exact .inl (by decide)
  have hmem : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 112 := by rw [hm]; decide
  have hsame := NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun _ hq ↦
    written_r0 hwf rfl hmem hq
  have harg := NativeRustcVmArm.Transcript.wordAt_write hm1 (r := 0) (o := 0) (v := .reg .X19)
    (b := base m0 112) (sz := 112) rfl (by decide) (by rw [hm]; decide)
  have hparg : (whirStackArg st1.data 0).toBitVec = pA m0 := by
    unfold whirStackArg
    rw [hf1.sp]
    change (NativeRustcVm.wordOf st1.data.dmem (off (base m0 112) 0)).toBitVec = _
    rw [NativeRustcVm.wordOf_of_wordAt harg]
    simp only [Sym.eval, Env.ofMachine_regs, h19]
  exact cont st1 hf1 (hm1.kept hwf) hsame hparg hm0 hm1 hpc1

omit [Host] in
theorem Ctx.frame_apart [Kraken.Labels] (c : Ctx a s0 levels ba b claim m0 rate)
    {p : BitVec 64} {n : Nat} (h : Apart p n (base m0 whirLevelsStack) whirLevelsStack) :
    Apart (base m0 112) 112 p n := by
  have hN := c.hN
  have hv := stack_val.1
  have h1 := base_toNat (m0 := m0) (F := 112) (by omega)
  have h2 := base_toNat (m0 := m0) (F := whirLevelsStack) hN
  exact NativeRustcVm.Apart.mono h.symm (by omega) (by omega) le_rfl le_rfl

/-- Load this rung's rate and query count, then the next rung's fold and rate exponent. -/
theorem next_stage (hp : Placed code k0)
    (hnl : ∀ a s level w, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.NextLevel.entryLabel)
      (NextLevelPre a s level w) (NextLevelPost a s level w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k j n : Nat} {ds : List Directive}
    (hds : ds.IsInfixAt code j) (hne : ds ≠ []) {S' : SState}
    (hx : exec ds (argS n) = some (S', .call NativeRustcVmArm.Vm.NextLevel.entryLabel))
    (hok : NextOk k n S' = true) (hn : n ≤ 24 * (k + 2)) {s : TState} {w : WhirStateW}
    {st : MachineState} (hm : Mid a s0 levels b claim m0 rate k s w st.data)
    (hk1 : k + 1 < levels.length) (hx7 : st.data.regs.X7.toNat = logN m0 - w.alphas.size)
    (hpc : st.pc = Host.addrOf (k0 + j))
    (cont : ∀ st', st'.pc = Host.addrOf (k0 + j + ds.length) → WFr m0 st'.data →
      (st'.data.regs.getXReg .X27).toNat = levels.length → NextResult a s0 levels b claim m0 k st'.data →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hn' : n ≤ levelBytes * levels.length := by unfold levelBytes; omega
  obtain ⟨hmap, hnw⟩ := map_levels c hm.fr hn'
  have hap := c.frame_apart
    (NativeRustcVm.Apart.mono c.lin.2 le_rfl (Nat.add_le_add_left hn' _) le_rfl le_rfl)
  simp only [NextOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haw, hkr⟩, h26⟩, h27⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  refine argBlock hp c hm.fr hds hne hx haw hpc (congrArg UInt64.toBitVec hm.regs.x23)
    hmap hnw hap hm.regs.x19 fun st1 hf1 hkept hsame harg hm0 hm1 hpc1 ↦ ?_
  obtain ⟨hts, hwa⟩ := no_stack_write c hkept hsame hm.ts hm.wa
  have hm' := hm.keep hf1 (hm.regs.ofKeep hm0 hm1 hkr) (Match.reg_eq hm0 hm1 rfl h26)
    (Match.reg_eq hm0 hm1 rfl h27) hts hwa
  have hl := load_level c hm.fr (n := n) (r := 1) (regions := [(base m0 112, 112), (lvA m0, n)]) rfl hm.lt
  have hl' := load_level c hm.fr (n := n) (r := 1) (regions := [(base m0 112, 112), (lvA m0, n)]) rfl hk1
  have hn6 := c.len_le.2
  have e1 : st1.data.regs.X1.toNat = k := by
    change (st1.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [reg_val hm1 h1]
    simp only [Sym.eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  exact next_call hnl c hm' hk1 hpc1 ((reg_of hm1 h0 rfl).trans hm.regs.x20) e1
    ((congrArg BitVec.toNat (reg_val hm1 h2)).trans hl.2.1)
    ((congrArg BitVec.toNat (reg_val hm1 h3)).trans hl.2.2)
    ((congrArg BitVec.toNat (reg_val hm1 h4)).trans hl'.1)
    ((congrArg BitVec.toNat (reg_val hm1 h5)).trans hl'.2.1)
    ((congrArg UInt64.toNat (reg_of hm1 h6 rfl)).trans hm.x26)
    ((congrArg UInt64.toNat (Match.reg_eq hm0 hm1 rfl h7)).trans hx7) harg
    fun m2 hf2 hcount hres ↦ cont ⟨m2, _⟩ rfl hf2 hcount hres

/-- Inspect the `next_level` result and continue with the following rung. -/
theorem cbz_next (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate) {j k : Nat}
    (hcz : b2.IsInfixAt code j) {st : MachineState} (hf : WFr m0 st.data)
    (hcount : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + j)) (hres : NextResult a s0 levels b claim m0 k st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k0 + (j + 1)) → ∀ s' w',
      Head a s0 levels b claim m0 (k + 1) s' w' st'.data →
      (st'.data.regs.getXReg .X27).toNat = levels.length →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hx01 : st.data.regs.X0 = 0 ∨ st.data.regs.X0 = 1 := hres.imp And.left And.left
  refine cbz_step hp hcz hf hpc hx01 (fun h0 st' hpc' hf' _ _ ↦ ?_)
    fun h1 st' hpc' hf' hd' he' ↦ ?_
  · rcases hres with ⟨-, hnone⟩ | ⟨h, -⟩
    · exact exit_none hp c hf' hpc' hnone
    · rw [h0] at h; cases h
  · rcases hres with ⟨h, -⟩ | ⟨-, s', w', hh⟩
    · rw [h1] at h; cases h
    · exact cont st' hpc' s' w'
        ⟨hf', hh.regs.congr he', hd'.symm ▸ hh.ts, hd'.symm ▸ hh.ws, hh.lt, hh.alphas, hh.glued,
          hh.starts, hh.roots, hh.openOk, hh.run⟩ (by rw [he' .X27]; exact hcount)

/-- The compiler also checks X27 against the next index; the rung exists, so it falls through. -/
theorem cmp_stage (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate) {j k : Nat}
    {ds : List Directive} (hds : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hcz : b2.IsInfixAt code (j + ds.length)) {S' : SState}
    (hx : exec ds regsS = some (S', .cond (.cmp .eq .W64 (.reg .X27) (.lit (k + 1))) label_29))
    (hok : RegsOk S' = true) (hk1 : k + 1 < levels.length) {st : MachineState}
    (hf : WFr m0 st.data) (hcount : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + j)) (hres : NextResult a s0 levels b claim m0 k st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k0 + (j + ds.length + 1)) → ∀ s' w',
      Head a s0 levels b claim m0 (k + 1) s' w' st'.data →
      (st'.data.regs.getXReg .X27).toNat = levels.length →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  simp only [RegsOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨hmem, hsp⟩, hkr⟩, h0⟩, h27⟩ := hok
  have hm0 := match_nil st.data
  refine hf.regsBlock (inf hp hds hne) hx hpc hmem hsp (by
    simp only [keptRegs, keep, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
    exact keepR_x29 hkr rfl) fun st1 hf1 hd1 hm1 hpc1 ↦ ?_
  have hn := c.len_le.2
  simp only [PcOk] at hpc1
  rw [eval_cmp_eq _ _ (by omega)] at hpc1
  simp only [Env.ofMachine_regs] at hpc1
  have hc : ¬(st.data.regs.getXReg .X27).toBitVec.toNat = k + 1 := fun h ↦ by
    have : (st.data.regs.getXReg .X27).toNat = k + 1 := h
    omega
  simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have e0 : st1.data.regs.X0 = st.data.regs.X0 := Match.reg_eq (r := .X0) hm0 hm1 rfl h0
  have e27 := Match.reg_eq hm0 hm1 rfl h27
  refine cbz_next hp c hcz hf1 (by rw [e27]; exact hcount) (by rw [hpc1, Nat.add_assoc]) ?_ cont
  rcases hres with ⟨h, hn⟩ | ⟨h, s', w', hh⟩
  · exact .inl ⟨e0.trans h, hn⟩
  · exact .inr ⟨e0.trans h, s', w', hf1, hh.regs.ofKeep hm0 hm1 hkr,
      hd1.symm ▸ hh.ts, hd1.symm ▸ hh.ws, hh.lt, hh.alphas, hh.glued, hh.starts, hh.roots,
      hh.openOk, hh.run⟩

/-- Move the last rung's address to X23, then call `final_level` and return. -/
theorem final_stage (hp : Placed code k0)
    (hfl : ∀ a s level ba b w, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FinalLevel.entryLabel)
      (FinalLevelPre a s level ba b w) (FinalLevelPost a s level b w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k j : Nat} {ds : List Directive}
    (hds : ds.IsInfixAt code j) (hne : ds ≠ []) {S' : SState} {v : Sym}
    (hx : exec ds regsS = some (S', .jump label_3)) (hok : JumpOk v S' = true)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hv : v.eval (Env.ofMachine st.data []) = off (lvA m0) (24 * k))
    (hm : Mid a s0 levels b claim m0 rate k s w st.data) (hk : k + 1 = levels.length)
    (hx7 : st.data.regs.X7.toNat = logN m0 - w.alphas.size)
    (hpc : st.pc = Host.addrOf (k0 + j)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  simp only [JumpOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hok
  obtain ⟨⟨⟨hmem, hsp⟩, h23⟩, hall⟩ := hok
  have hm0 := match_nil st.data
  refine hm.fr.regsBlock (inf hp hds hne) hx hpc hmem hsp (by
    simp only [keptRegs, keep, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
    exact hall .X29 (by simp)) fun st1 hf1 hd1 hm1 hpc1 ↦ ?_
  have hr : ∀ r ∈ [XReg.X7, .X19, .X20, .X21, .X22, .X24, .X26, .X29],
      st1.data.regs.getXReg r = st.data.regs.getXReg r := fun r h ↦
    Match.reg_eq hm0 hm1 (by cases r <;> rfl) (hall r h)
  have e23 := (reg_val hm1 h23).trans hv
  have hle : 24 * k + 24 ≤ levelBytes * levels.length := by unfold levelBytes; rw [← hk]; omega
  have hregion := whirIn_sub c.lin hle
  have hread : NativeRustcVm.Mapped st1.data.dmem (off (lvA m0) (24 * k)) 24 :=
    fun i hi ↦ hf1.kept _ (hregion.1.1 i hi)
  simp only [PcOk] at hpc1
  rw [hp.label (j := b4Offset) label_3_at] at hpc1
  have hargs : FinalOk (after b4 (argS 24)) = true := by decide +kernel
  rw [after_eq run_b4] at hargs
  simp only [FinalOk, Bool.and_eq_true, beq_iff_eq] at hargs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨haw, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hargs
  refine argBlock hp c hf1 b4_in_code (by simp [b4]) run_b4 haw hpc1 e23 hread hregion.1.2
    (c.frame_apart hregion.2) ((hr .X19 (by simp)).trans hm.regs.x19)
    fun st2 hf2 hkept hsame harg _ hm2 hpc2 ↦ ?_
  obtain ⟨hts, hwa⟩ := no_stack_write c hkept hsame (hd1.symm ▸ hm.ts) (hd1.symm ▸ hm.wa)
  obtain ⟨-, hrate, hqueries, hw⟩ := c.levelAt hf1 hm.lt
  have hw1 := hw.getElem (i := 1) (by simp)
  have hw2 := hw.getElem (i := 2) (by simp)
  have e2 : st2.data.regs.X2.toNat = rate + 3 * k :=
    (congrArg BitVec.toNat (reg_val hm2 h2)).trans (load_nat rfl hw1 hrate)
  have e3 : st2.data.regs.X3.toNat = qAt (logN m0) rate k :=
    (congrArg BitVec.toNat (reg_val hm2 h3)).trans (load_nat rfl hw2 hqueries)
  have e1 : st2.data.regs.X1.toNat = k := by
    change (st2.data.regs.getXReg .X1).toNat = k
    rw [reg_of hm2 h1 (w := st1.data.regs.getXReg .X24) rfl, hr .X24 (by simp), hm.regs.x24, ← hk]
    omega
  have epc : st2.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.FinalLevel.entryLabel ∧
      retOf st2.data = Host.addrOf (k0 + b5Offset) :=
    ⟨hpc2.1, by rw [hpc2.2, Nat.add_assoc, b4_next]⟩
  exact final_call hp hfl c hm hf2 hts hwa hk epc
    ((reg_of hm2 h0 rfl).trans ((hr .X20 (by simp)).trans hm.regs.x20)) e1 e2 e3
    ((congrArg UInt64.toNat (reg_of hm2 h4 rfl)).trans
      ((congrArg UInt64.toNat (hr .X26 (by simp))).trans hm.x26))
    ((congrArg UInt64.toNat (reg_of hm2 h5 rfl)).trans
      ((congrArg UInt64.toNat (hr .X7 (by simp))).trans hx7))
    ((reg_of hm2 h6 rfl).trans ((hr .X22 (by simp)).trans hm.regs.x22))
    ((reg_of hm2 h7 rfl).trans ((hr .X21 (by simp)).trans hm.regs.x21)) harg

end

end NativeRustcVmArm.Whir.WhirLevels
