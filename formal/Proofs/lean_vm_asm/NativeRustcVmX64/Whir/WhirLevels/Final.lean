module

public import NativeRustcVmX64.Whir.WhirLevels.Mu

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.WhirLevels

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- The final dispatch passes the alpha start and residual domain in R8/R9;
its three stack arguments are lane folds, basis and work. It returns through the common epilogue. -/
theorem final_step (hp : Placed code k0)
    (hfl : ∀ a s level ba b w alphas, Spec (Labels.label NativeRustcVmX64.Vm.FinalLevel.entryLabel)
      (FinalLevelPre a s level ba b w alphas) (FinalLevelPost a s level b w alphas))
    (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat} {s : TState} {w : WhirStateW}
    {rs : Array EW} {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + b8Offset))
    (hmu : MidMu a s0 levels b claim m0 rate k s w rs st.data) (hk : k + 1 = levels.length) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hm := hmu.mid
  have hl := hm.loop
  have hb := c.logN_le
  have hlen := c.len_le
  have hne := c.len_eq
  have hrate := admissible_iff.mp c.adm
  let lev := lvA m0 + BitVec.ofNat 64 (levelBytes * k)
  let cur := lvl (logN m0) rate k
  obtain ⟨hlm, hlnw, hlap⟩ := c.level_region hl.fr.frame.kept (level_le hm.lt)
  let env := frameEnv m0 st.data 144 [(lev, 24)] (fun _ ↦ 0) (Host.addrOf (k0 + b9Offset)).toBitVec
  have hwf : env.WF := c.wf hl.fr.frame.kept (fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst x; exact ⟨hlm, hlnw⟩) (List.pairwise_pair.mpr hlap)
  have hms : Match env finS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hl.fr.frame.rsp_eval, known_ptr rfl hl.r14, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf (fun _ _ ↦ rfl) hpc hms
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hlow, hArg0, hArg1, hArg2, krdi, krsi, krdx, krcx, kr8, kr9⟩ := ok_b8
  obtain ⟨hf1, hs1⟩ := c.blk hl.fr hwf hm1 hmid (by native_decide) hlow
  have hat := c.at_call hf1
  have hsp : rspOf st1.data = fa m0 := by rw [hf1.frame.sp, off_zero]
  have e : ∀ {r : Reg64} {v : Sym}, (after b8 finS).reg r = some v → reg st1.data r = v.eval env :=
    fun h ↦ hm1.regs _ _ h
  have hdi : reg st1.data .rdi = tA m0 := (e krdi).trans (load_ofMachine (o := 48) rfl hl.words.wt)
  have hsi : (reg st1.data .rsi).toNat = k := by
    have hi : env.load 0 56 8 = BitVec.ofNat 64 (levels.length - 1) :=
      load_ofMachine (o := 56) rfl hl.words.wi
    rw [e krsi]
    change (env.load 0 56 8).toNat = k
    rw [hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcur := c.levelAt hl.fr.same hm.lt
  obtain ⟨_, hwc⟩ := NativeRustcVm.wordsAt_cons_iff.mp hcur.2.2.2
  obtain ⟨hwr, hwq⟩ := NativeRustcVm.wordsAt_cons_iff.mp hwc
  have hwq := (NativeRustcVm.wordsAt_cons_iff.mp hwq).1
  have hdx : (reg st1.data .rdx).toNat = cur.logInvRate := by
    have hload : env.load 1 8 8 = cur.logInvRate.toUInt64.toBitVec :=
      load_ofMachine (o := 8) (r := 1) rfl hwr
    rw [e krdx]
    change (env.load 1 8 8).toNat = _
    rw [hload]
    exact Nat.mod_eq_of_lt hcur.2.1
  have hcx : (reg st1.data .rcx).toNat = cur.queries := by
    have hload : env.load 1 16 8 = cur.queries.toUInt64.toBitVec :=
      load_ofMachine (o := 16) (r := 1) rfl (by
        rw [← off_add lev 8 8]
        exact hwq)
    rw [e krcx]
    change (env.load 1 16 8).toNat = _
    rw [hload]
    exact Nat.mod_eq_of_lt hcur.2.2.1
  have hr8 : (reg st1.data .r8).toNat = alphasAt k := by
    rw [e kr8]
    change (reg st.data .r12).toNat = _
    rw [hm.r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold alphasAt; split_ifs <;> omega)]
  have hr9 : (reg st1.data .r9).toNat = logN m0 - w.alphas.size :=
    (congrArg BitVec.toNat (e kr9)).trans hmu.rax
  have ha0 := wordAt_written hm1 (r := 0) rfl (by native_decide) hArg0
    (show (Sym.load 0 72 8).eval env = (UInt64.ofBitVec (reg m0 .rdx)).toBitVec from
      load_ofMachine (o := 72) rfl hl.words.wl)
  have ha1 := wordAt_written hm1 (r := 0) rfl (by native_decide) hArg1
    (show (Sym.load 0 64 8).eval env = (UInt64.ofBitVec (bA m0)).toBitVec from
      load_ofMachine (o := 64) rfl hl.words.wb)
  have ha2 := wordAt_written hm1 (r := 0) rfl (by native_decide) hArg2
    (show (Sym.reg .r13).eval env = (UInt64.ofBitVec (pA m0)).toBitVec from hl.r13)
  have harg0 : (stackArg st1.data 0).toNat = lf m0 := by
    unfold stackArg
    rw [hsp, NativeRustcVm.wordOf_of_wordAt ha0]
  have harg1 : stackArg st1.data 1 = bA m0 := by
    unfold stackArg
    rw [hsp, NativeRustcVm.wordOf_of_wordAt ha1]
  have harg2 : stackArg st1.data 2 = pA m0 := by
    unfold stackArg
    rw [hsp, NativeRustcVm.wordOf_of_wordAt ha2]
  obtain ⟨hargs, hsat, hsap⟩ := c.arg_area hf1
  have hlarge : w.alphas.size ≤ logN m0 := by
    rw [hm.alphas]
    exact alphas_le hb.1 hb.2 (by omega)
  have hsmall : logN m0 - w.alphas.size ≤ 5 := by
    rw [hm.alphas, hk, hne]
    exact mu_final hb.1 hb.2
  have hpoint : w.alphas.size + (logN m0 - w.alphas.size) = logN m0 := by omega
  have hpre : FinalLevelPre a s cur ba b w rs st1.data := by
    unfold FinalLevelPre
    rw [hdi, harg2, harg1, hr8, hr9, harg0, hsp]
    refine ⟨c.whirT hat hf1.same final_le, hargs, c.ts_frame (by native_decide) (hm1.kept hwf) hs1 hm.ts,
      hm.openOk, WhirStateAt.of_same hm.wa (fun j hj ↦
        c.same_frame (by native_decide) hs1 j (lt_of_lt_of_le hj (by decide : stateBytes ≤ whirBytes))),
      hdx, hcx, (alphasAt_succ k).trans hm.alphas.symm, hm.suffix, ?_, ?_, ?_, ?_, ?_, qAt_le _ _ _,
      hm.starts, c.basis_at hf1.same, c.whirOut hat final_le c.pout, c.basisIn hat final_le c.bp,
      c.basisIn hat final_le c.bt, c.bap, hsat, hsap, c.got_level_call hf1 final_le, ?_⟩
    · change foldAt k ≤ roundCap
      unfold foldAt roundCap; split_ifs <;> omega
    · exact Nat.pow_le_pow_right (by native_decide) hsmall
    · rw [hpoint]; exact hb.2
    · rw [hpoint]; exact c.lanes
    · change rate + 3 * k < 64
      omega
    · have hsb : stackBelow st1.data finalLevelStack = stackBelow m0 (144 + finalLevelStack) :=
        stackBelow_callee hat.sp (by have := c.hN; have := final_le; omega)
      have hd := stackBelow_toNat (m := m0) (n := 144 + finalLevelStack)
        (by have := c.hN; have := final_le; omega)
      apply NativeRustcVmX64.GotAt.callee c.basisGot
        (fun l hl i hi ↦ c.got_bytes hf1.same l (by simp at hl; simp [hl]) i hi)
      · rw [hsb, hd, c.stk_toNat]
        have := c.hN
        have := final_le
        omega
      · rw [hsb, hd, c.stk_toNat]
        have := c.hN
        have := final_le
        omega
      · intro ar har
        exact ⟨ar, List.mem_cons_of_mem _ har, le_rfl, le_rfl⟩
  refine call_then hpc1 (hfl a s cur ba b w rs) hpre fun st2 hpc2 hsp2 ⟨hok, ht, hch, hsv⟩ ↦ ?_
  have hr := hm.fin hk
  rw [harg0, hr9, hsi, ← hr] at hok
  rw [hdi, harg0, hr9, hsi, ← hr] at ht
  rw [hdi, harg2] at hch
  obtain ⟨hf2, _⟩ := c.call hf1 (by native_decide) final_le hsv hsp2 (fun _ ↦ inAny_outs) hch
  let env2 := frameEnv m0 st2.data 144 [] (fun _ ↦ 0) 0
  have hwf2 : env2.WF := c.wf hf2.frame.kept (by simp) (List.pairwise_singleton _ _)
  have hm2 : Match env2 retS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf2.frame.rsp_eval, trivial⟩ trivial trivial trivial
  have hpc2' : st2.pc = Host.addrOf (k0 + b9Offset) := hpc2
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 hwf2 nofun hpc2' hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hr3⟩ := ok_b9
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hf3 : Fr m0 96 st3.data :=
    ⟨Frame.of_block hf2.frame hwf2 hm3 hmid3 slots_le, by rw [Sm, hd]; exact hf2.same⟩
  have he : reg st3.data .rax = reg st2.data .rax := hm3.regs .rax _ hr3
  exact return_exit hp c hf3 hpc3 (by unfold OkAl boolRet at *; rw [he]; exact hok) (hd ▸ ht)

end
end NativeRustcVmX64.Whir.Levels.WL
