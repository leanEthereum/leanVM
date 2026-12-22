module

public import NativeRustcVmX64.Whir.WhirLevels.Entry

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.WhirLevels

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}

theorem Ctx.apart_fa (c : Ctx a s0 levels ba b claim m0 rate) {x : BitVec 64} {n : Nat}
    (h : NativeRustcVm.Apart x n (stackBelow m0 whirLevelsStack) (whirLevelsStack + 8)) :
    NativeRustcVm.Apart (fa m0) 152 x n := by
  have hf := c.fa_toNat
  have hs := c.stk_toNat
  have := c.hN
  have := frame_le
  refine NativeRustcVm.Apart.symm (NativeRustcVm.Apart.mono_right h ?_ ?_) <;> rw [hf, hs] <;> omega

theorem Ctx.state_region (c : Ctx a s0 levels ba b claim m0 rate) {d : MachineData}
    (hk' : Kept m0.dmem d.dmem) :
    NativeRustcVm.Mapped d.dmem (pA m0) 32 ∧ NativeRustcVm.NoWrap (pA m0) 32 ∧
      NativeRustcVm.Apart (fa m0) 152 (pA m0) 32 := by
  have hp := c.pout.1
  have hs : 32 ≤ whirBytes := by native_decide
  exact ⟨(Mapped.keeps hp.1 hk').mono hs, NativeRustcVm.NoWrap.mono hp.2.1 hs,
    NativeRustcVm.Apart.mono (c.apart_fa hp.2.2.2.2.1) le_rfl le_rfl le_rfl
      (Nat.add_le_add_left hs _)⟩

theorem Ctx.level_region (c : Ctx a s0 levels ba b claim m0 rate) {d : MachineData}
    (hkd : Kept m0.dmem d.dmem) {k n : Nat} (hk : levelBytes * k + n ≤ levelBytes * levels.length) :
    NativeRustcVm.Mapped d.dmem (lvA m0 + BitVec.ofNat 64 (levelBytes * k)) n ∧
      NativeRustcVm.NoWrap (lvA m0 + BitVec.ofNat 64 (levelBytes * k)) n ∧
      NativeRustcVm.Apart (fa m0) 152 (lvA m0 + BitVec.ofNat 64 (levelBytes * k)) n := by
  have hin := whirIn_sub c.lin hk
  exact ⟨Mapped.keeps hin.1.1 hkd, hin.1.2, c.apart_fa hin.2⟩

end

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- The fold call reads the current fold from the level and saves the pre-fold alpha count
in R12. Its only outputs are the state and transcript. -/
theorem fold_step (hp : Placed code k0)
    (hfr : ∀ a s w, Spec (Labels.label NativeRustcVmX64.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w)
      (FoldRoundsPost a s w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat} {s : TState} {w : WhirStateW}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + b1Offset))
    (hh : Head a s0 levels b claim m0 k s w st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal a s0 levels b claim m0 st' ∨
      (st'.pc = Host.addrOf (k0 + b4Offset) ∧
        ∃ s' w' rs, Mid a s0 levels b claim m0 rate k s' w' rs st'.data)) st := by
  have hl := hh.loop
  have hk := hh.lt
  have hl6 := c.len_le
  let lev := lvA m0 + BitVec.ofNat 64 (levelBytes * k)
  obtain ⟨hlm, hlnw, hlap⟩ := c.level_region hl.fr.frame.kept (level_le hk)
  obtain ⟨hpm, hpnw, hpap⟩ := c.state_region hl.fr.frame.kept
  have hsep : NativeRustcVm.Apart lev 24 (pA m0) 32 :=
    NativeRustcVm.Apart.mono (apart_sub c.lp c.lin.1.2 (level_le hk)) le_rfl le_rfl le_rfl
      (Nat.add_le_add_left (by decide : 32 ≤ whirBytes) _)
  let env := frameEnv m0 st.data 144 [(lev, 24), (pA m0, 32)]
    (fun _ ↦ 0) (Host.addrOf (k0 + b3Offset)).toBitVec
  have hwf : env.WF := c.wf hl.fr.frame.kept (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hlm, hlnw⟩
    · exact ⟨hpm, hpnw⟩) (by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr hsep⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlap
    · exact hpap)
  have hm : Match env lvS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hl.fr.frame.rsp_eval, known_ptr rfl hl.r14, known_ptr rfl hl.r13, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  have hcnt : env.regs .rbp ≠ 0 := by
    show reg st.data .rbp ≠ 0
    rw [hl.rbp]
    intro h
    have he := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold levelBytes; omega)] at he
    simp [levelBytes] at he
    omega
  simp only [PcOk, c1_eval env hcnt] at hpc1
  have hpc1' : st1.pc = Host.addrOf (k0 + b2Offset) := hpc1
  refine exec_at (env := env) (infix_of b2_in_code (by simp [b2]) hp)
    (exec_after exit_b1 exit_b2) hwf (fun _ _ ↦ rfl) hpc1' hm1 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid, hlow, hrbp, hrbx, hr14, hr13, hr12, krdi, krsi, krdx⟩ := ok_b2
  obtain ⟨hf2, hs2⟩ := c.blk hl.fr hwf hm2 hmid (by native_decide) hlow
  have hat : At m0 112 st2.data :=
    ⟨hf2.frame.sp.trans (NativeRustcVmX64.Bus.Gkr.off_fb c.stack frame_le (by native_decide)),
      hf2.frame.kept, c.rc_keep hf2.same⟩
  have e : ∀ {r : Reg64} {v : Sym}, (after b2 (after b1 lvS)).reg r = some v →
      reg st2.data r = v.eval env := fun h ↦ hm2.regs _ _ h
  have hdi : reg st2.data .rdi = tA m0 :=
    (e krdi).trans (load_ofMachine (o := 48) rfl hl.words.wt)
  have hdx : reg st2.data .rdx = pA m0 := (e krdx).trans (eval_ptr rfl)
  have hol := (NativeRustcVm.wordsAt_cons_iff.mp (c.levelAt hl.fr.same hk).2.2.2).1
  have hsi : (reg st2.data .rsi).toNat = foldAt k := by
    rw [e krsi]
    change (env.load 1 0 8).toNat = _
    have hload : env.load 1 0 8 = (foldAt k).toUInt64.toBitVec :=
      load_ofMachine (o := 0) (r := 1) rfl (by rw [off_zero]; exact hol)
    rw [hload]
    have : foldAt k ≤ 6 := by unfold foldAt; split_ifs <;> omega
    change (BitVec.ofNat 64 (foldAt k)).toNat = foldAt k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha0 := hh.ws.alphas.2.1
  rw [Array.length_toList, hh.alphas] at ha0
  have h12 : reg st2.data .r12 = BitVec.ofNat 64 (alphasAt k) :=
    (e hr12).trans (load_ofMachine (o := 24) (r := 2) rfl ha0)
  have hpre : FoldRoundsPre a s w st2.data := by
    rw [FoldRoundsPre, hdi, hdx, hsi]
    have ho := whirOut_sub (o := 0) (k := stateBytes) c.pout (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at ho
    refine ⟨c.whirT hat hf2.same fold_le, c.ts_frame (by native_decide) (hm2.kept hwf) hs2 hh.ts,
      WhirStateAt.of_same hh.ws (fun j hj ↦ c.same_frame (by native_decide) hs2 j (by
        have hs : stateBytes ≤ whirBytes := by native_decide
        omega)), ?_, ?_, c.whirOut hat fold_le ho, ?_⟩
    · unfold roundCap foldAt; split_ifs <;> omega
    · rw [hh.alphas, alphasAt_succ]
      have hn := c.logN_le
      have he := c.len_eq
      exact (alphas_le hn.1 hn.2 (by omega)).trans hn.2
    · apply c.got_call hat hf2.same fold_le (by native_decide)
      intro ar har
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with (rfl | rfl | rfl) | har
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · exact ⟨(pA m0, whirBytes), by simp, le_rfl,
          Nat.add_le_add_left (by decide : stateBytes ≤ whirBytes) _⟩
      · exact ⟨_, by simp [har], le_rfl, le_rfl⟩
  refine call_then hpc2 (hfr a s w) hpre fun st3 hpc3 hrsp3 ⟨hok, hsome, hch, hsv⟩ ↦ ?_
  rw [hsi] at hok
  rw [hdi, hdx, hsi] at hsome
  rw [hdi, hdx] at hch
  have hrs : ∀ q, NativeRustcVm.InAny [⟨pA m0, stateBytes⟩, ⟨tA m0, tstateBytes⟩] q → outs m0 q := by
    rintro q ⟨r, hr, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (inRange_mono hq (by decide : stateBytes ≤ whirBytes))
    · exact .inr hq
  obtain ⟨hf3, hkeep⟩ := c.call hf2 (by native_decide) fold_le hsv hrsp3 hrs hch
  have hwords2 := hl.words.keep (fun j hj he ↦ hm2.get?_mem0 hwf
    (not_written0 hwf hm2 (writesIn_of_mid hmid) he (fun z hz _ ↦ .inl (by
      have := (hlow z hz).2
      omega))))
  have hl3 : Loop levels m0 k 40 st3.data :=
    ⟨hf3, (hsv.1 .r14 rfl).trans ((e hr14).trans (eval_ptr rfl)),
      (hsv.1 .rbp rfl).trans ((e hrbp).trans hl.rbp),
      (hsv.1 .rbx rfl).trans ((e hrbx).trans hl.rbx),
      (hsv.1 .r13 rfl).trans ((e hr13).trans (eval_ptr rfl)),
      hwords2.keep fun j hj he ↦ hkeep j (by omega) he⟩
  let env3 := frameEnv m0 st3.data 144 [] (fun _ ↦ 0) 0
  have hwf3 : env3.WF := c.wf hf3.frame.kept (by simp) (List.pairwise_singleton _ _)
  have hm3 : Match env3 bodyS st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf3.frame.rsp_eval, trivial⟩ trivial trivial trivial
  have hpc3' : st3.pc = Host.addrOf (k0 + b3Offset) := hpc3
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf3 nofun hpc3' hm3
    fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hmid4, hmem4, hregs4⟩ := ok_b3
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 hmem4
  have hreg4 : ∀ r v, bodyS.reg r = some v → reg st4.data r = reg st3.data r := fun r v h ↦
    Match.reg_eq hm3 hm4 h (by unfold SState.reg at h ⊢; rw [hregs4]; exact h)
  have hf4 : Fr m0 40 st4.data :=
    ⟨Frame.of_block hf3.frame hwf3 hm4 hmid4 slots_le, by rw [Sm, hd4]; exact hf3.same⟩
  have hl4 : Loop levels m0 k 40 st4.data :=
    ⟨hf4, (hreg4 .r14 _ rfl).trans hl3.r14, (hreg4 .rbp _ rfl).trans hl3.rbp,
      (hreg4 .rbx _ rfl).trans hl3.rbx, (hreg4 .r13 _ rfl).trans hl3.r13,
      hl3.words.keep fun _ _ _ ↦ by rw [hd4]⟩
  have hal : (env3.regs .rax).toNat % 256 = (okWord ((foldRounds (foldAt k) w).run s).isSome).toNat := hok
  simp only [PcOk, c3_eval] at hpc4
  have hrun := hh.run
  rw [c.drop_eq hk] at hrun
  rcases hres : (foldRounds (foldAt k) w).run s with _ | ⟨⟨w', rs⟩, s'⟩
  · simp only [hres, okWord, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero] at hal
    simp only [hal, decide_true, ↓reduceIte] at hpc4
    exact Eventually.mono (none_exit hp c hf4 (hpc4.trans (hp.label label_6_at))
      (hrun.trans (run_none (level := lvl (logN m0) rate k) hres))) fun _ h ↦ Or.inl h
  · simp only [hres, okWord, Option.isSome_some, ↓reduceIte] at hal
    simp only [hal, show (decide ((1 : UInt64).toNat = 0)) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hpc4
    have hpc4' : st4.pc = Host.addrOf (k0 + b4Offset) := hpc4
    obtain ⟨hws', hts'⟩ := hsome w' rs s' hres
    obtain ⟨ha', hg', hr', hxs⟩ := foldRounds_facts hres
    refine .done _ (Or.inr ⟨hpc4', s', w', rs, hl4,
      (hreg4 .r12 _ rfl).trans ((hsv.1 .r12 rfl).trans h12),
      hd4 ▸ hts', hd4 ▸ hws', hk, ?_, ?_, ?_, ?_, ?_, ?_, fun hk1 ↦ ?_, fun hk1 ↦ ?_⟩)
    · rw [ha', hh.alphas, alphasAt_succ]
    · rw [hxs, hh.alphas]
    · rw [hg', hh.glued]
    · intro g hg
      rw [hg'] at hg
      have := hh.starts g hg
      omega
    · rw [hr']; exact hh.roots
    · exact ⟨hr' ▸ hh.openOk.1, hh.openOk.2⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at hrun
      exact hrun.trans (run_final (level := lvl (logN m0) rate k) hres)
    · rw [c.drop_eq hk1] at hrun ⊢
      exact hrun.trans (run_next (level := lvl (logN m0) rate k) hres)

end
end NativeRustcVmX64.Whir.Levels.WL
