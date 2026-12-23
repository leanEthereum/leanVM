module

public import NativeRustcVmX64.Whir.WhirLevels.Mu

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.WhirLevels

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- The non-final dispatch passes the current rate/count and next fold/rate by register,
and passes the old challenge length, residual domain and work address by value on the stack. -/
theorem next_step (hp : Placed code k0)
    (hnl : ∀ a s level w alphas, Spec (Labels.label NativeRustcVmX64.Vm.NextLevel.entryLabel)
      (NextLevelPre a s level w alphas) (NextLevelPost a s level w alphas))
    (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat} {s : TState} {w : WhirStateW}
    {rs : Array EW} {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + b5Offset))
    (hmu : MidMu a s0 levels b claim m0 rate k s w rs st.data) (hk : k + 1 < levels.length) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal a s0 levels b claim m0 st' ∨
      (st'.pc = Host.addrOf (k0 + b1Offset) ∧
        ∃ s' w', Head a s0 levels b claim m0 (k + 1) s' w' st'.data)) st := by
  have hm := hmu.mid
  have hl := hm.loop
  have hb := c.logN_le
  have hlen := c.len_le
  have hrate := admissible_iff.mp c.adm
  let lev := lvA m0 + BitVec.ofNat 64 (levelBytes * k)
  let cur := lvl (logN m0) rate k
  let next := lvl (logN m0) rate (k + 1)
  have hnext : lvA m0 + BitVec.ofNat 64 (levelBytes * (k + 1)) = off lev 24 := by
    simp [lev, off, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, levelBytes]
  have hfit : levelBytes * k + 48 ≤ levelBytes * levels.length := by
    unfold levelBytes; omega
  obtain ⟨hlm, hlnw, hlap⟩ := c.level_region hl.fr.frame.kept hfit
  let env := frameEnv m0 st.data 144 [(lev, 48)] (fun _ ↦ 0) (Host.addrOf (k0 + b6Offset)).toBitVec
  have hwf : env.WF := c.wf hl.fr.frame.kept (fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst x; exact ⟨hlm, hlnw⟩) (List.pairwise_pair.mpr hlap)
  have hms : Match env nxS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hl.fr.frame.rsp_eval, known_ptr rfl hl.r14, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf (fun _ _ ↦ rfl) hpc hms
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hlow, hArg0, hArg1, hArg2, kr13, krdi, krsi, krdx, krcx, kr8, kr9,
    krbp, krbx, kr15⟩ := ok_b5
  obtain ⟨hf1, hs1⟩ := c.blk hl.fr hwf hm1 hmid (by native_decide) hlow
  have hat := c.at_call hf1
  have hsp : rspOf st1.data = fa m0 := by rw [hf1.frame.sp, off_zero]
  have e : ∀ {r : Reg64} {v : Sym}, (after b5 nxS).reg r = some v → reg st1.data r = v.eval env :=
    fun h ↦ hm1.regs _ _ h
  have hdi : reg st1.data .rdi = tA m0 := (e krdi).trans (load_ofMachine (o := 48) rfl hl.words.wt)
  have hi : reg st1.data .rbx = BitVec.ofNat 64 k := by
    rw [e krbx]
    change reg st.data .rbx + 1#64 = _
    rw [hl.rbx, BitVec.sub_add_cancel]
  have hsi : (reg st1.data .rsi).toNat = k := by
    rw [e krsi, ← e krbx, hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcur := c.levelAt hl.fr.same hm.lt
  have hnextAt := c.levelAt hl.fr.same hk
  rw [hnext] at hnextAt
  obtain ⟨_, hwc⟩ := NativeRustcVm.wordsAt_cons_iff.mp hcur.2.2.2
  obtain ⟨hwr, hwq⟩ := NativeRustcVm.wordsAt_cons_iff.mp hwc
  have hwq := (NativeRustcVm.wordsAt_cons_iff.mp hwq).1
  obtain ⟨hwf', hwn⟩ := NativeRustcVm.wordsAt_cons_iff.mp hnextAt.2.2.2
  have hwn := (NativeRustcVm.wordsAt_cons_iff.mp hwn).1
  have hdx : (reg st1.data .rdx).toNat = cur.logInvRate := by
    have hload : env.load 1 8 8 = cur.logInvRate.toUInt64.toBitVec :=
      load_ofMachine (o := 8) (r := 1) rfl hwr
    rw [e krdx]
    change (env.load 1 8 8).toNat = _
    rw [hload]
    exact Nat.mod_eq_of_lt hcur.2.1
  have hcx : (reg st1.data .rcx).toNat = cur.queries := by
    have hload : env.load 1 16 8 = cur.queries.toUInt64.toBitVec :=
      load_ofMachine (o := 16) (r := 1) rfl (by rw [← off_add lev 8 8]; exact hwq)
    rw [e krcx]
    change (env.load 1 16 8).toNat = _
    rw [hload]
    exact Nat.mod_eq_of_lt hcur.2.2.1
  have hr8 : (reg st1.data .r8).toNat = next.fold := by
    have hload : env.load 1 24 8 = next.fold.toUInt64.toBitVec :=
      load_ofMachine (o := 24) (r := 1) rfl hwf'
    rw [e kr8]
    change (env.load 1 24 8).toNat = _
    rw [hload]
    exact Nat.mod_eq_of_lt hnextAt.1
  have hr9 : (reg st1.data .r9).toNat = next.logInvRate := by
    have hload : env.load 1 32 8 = next.logInvRate.toUInt64.toBitVec :=
      load_ofMachine (o := 32) (r := 1) rfl (by rw [← off_add lev 24 8]; exact hwn)
    rw [e kr9]
    change (env.load 1 32 8).toNat = _
    rw [hload]
    exact Nat.mod_eq_of_lt hnextAt.2.1
  have ha0 := wordAt_written hm1 (r := 0) rfl (by native_decide) hArg0
    (show (Sym.reg .r12).eval env = (UInt64.ofBitVec (BitVec.ofNat 64 (alphasAt k))).toBitVec from hm.r12)
  have ha1 := wordAt_written hm1 (r := 0) rfl (by native_decide) hArg1
    (show (Sym.reg .rax).eval env = (UInt64.ofBitVec (reg st.data .rax)).toBitVec from rfl)
  have ha2 := wordAt_written hm1 (r := 0) rfl (by native_decide) hArg2
    (show (Sym.reg .r13).eval env = (UInt64.ofBitVec (pA m0)).toBitVec from hl.r13)
  have harg0 : (stackArg st1.data 0).toNat = alphasAt k := by
    unfold stackArg
    rw [hsp, NativeRustcVm.wordOf_of_wordAt ha0]
    change (BitVec.ofNat 64 (alphasAt k)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold alphasAt; split_ifs <;> omega)]
  have harg1 : (stackArg st1.data 1).toNat = logN m0 - w.alphas.size := by
    unfold stackArg
    rw [hsp, NativeRustcVm.wordOf_of_wordAt ha1]
    exact hmu.rax
  have harg2 : stackArg st1.data 2 = pA m0 := by
    unfold stackArg
    rw [hsp, NativeRustcVm.wordOf_of_wordAt ha2]
  obtain ⟨hargs, hsat, hsap⟩ := c.arg_area hf1
  have hpre : NextLevelPre a s cur w rs st1.data := by
    unfold NextLevelPre
    rw [hdi, harg2, harg0, harg1, hr8, hr9, hsp]
    refine ⟨c.whirT hat hf1.same next_le, hargs, c.ts_frame (by native_decide) (hm1.kept hwf) hs1 hm.ts,
      by have := hm.roots; omega, hm.openOk, WhirStateAt.of_same hm.wa (fun j hj ↦
        c.same_frame (by native_decide) hs1 j (lt_of_lt_of_le hj (by decide : stateBytes ≤ whirBytes))),
      hdx, hcx, ?_, hm.suffix, ?_, ?_, qAt_le _ _ _, foldAt_succ_narrow k, ?_, ?_, ?_,
      c.whirOut hat next_le c.pout, hsat, hsap, c.got_level_call hf1 next_le⟩
    · exact (alphasAt_succ k).trans hm.alphas.symm
    · change foldAt k ≤ roundCap
      unfold foldAt roundCap; split_ifs <;> omega
    · change rate + 3 * k < 64
      omega
    · change rate + 3 * (k + 1) < 64
      omega
    · unfold stackCap; omega
    · rw [hm.glued]; unfold gluedCap; omega
  refine call_then hpc1 (hnl a s cur w rs) hpre fun st2 hpc2 hsp2 ⟨hok, ht, hwa, hch, hsv⟩ ↦ ?_
  rw [hsi, harg1, hr8, hr9, nextLevelM_next _ _ next] at hok
  rw [hdi, hsi, harg1, hr8, hr9, nextLevelM_next _ _ next] at ht
  rw [harg2, hsi, harg1, hr8, hr9, nextLevelM_next _ _ next] at hwa
  rw [hdi, harg2] at hch
  obtain ⟨hf2, hkeep⟩ := c.call hf1 (by native_decide) next_le hsv hsp2 (fun _ ↦ inAny_outs) hch
  have hwords2 := (hl.words.keep (fun j hj he ↦ hm1.get?_mem0 hwf
    (not_written0 hwf hm1 (writesIn_of_mid hmid) he (fun z hz _ ↦ .inl (by
      have := (hlow z hz).2; omega))))).keep fun j hj he ↦ hkeep j (by omega) he
  let env2 := frameEnv m0 st2.data 144 [] (fun _ ↦ 0) 0
  have hwf2 : env2.WF := c.wf hf2.frame.kept (by simp) (List.pairwise_singleton _ _)
  have hm2 : Match env2 retS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf2.frame.rsp_eval, trivial⟩ trivial trivial trivial
  have hpc2' : st2.pc = Host.addrOf (k0 + b6Offset) := hpc2
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf2 nofun hpc2' hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hrbp3, hr3, h13, h14⟩ := ok_b6
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hf3 : Fr m0 40 st3.data :=
    ⟨Frame.of_block hf2.frame hwf2 hm3 hmid3 slots_le, by rw [Sm, hd]; exact hf2.same⟩
  have run := hm.nxt hk
  have hal : (env2.regs .rax).toNat % 256 =
      (okWord ((nextLevelM k cur next (logN m0 - w.alphas.size) w rs).run s).isSome).toNat := hok
  simp only [PcOk, c6_eval] at hpc3
  rcases hres : (nextLevelM k cur next (logN m0 - w.alphas.size) w rs).run s with _ | ⟨w', s'⟩
  · simp only [hres, okWord, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero] at hal
    simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact Eventually.mono (none_exit hp c hf3 hpc3 (by rw [run, hres, Option.bind_none])) fun _ h ↦ .inl h
  · simp only [hres, okWord, Option.isSome_some, ↓reduceIte] at hal
    simp only [hal, show (decide ((1 : UInt64).toNat = 0)) = false from rfl, Bool.not_false,
      ↓reduceIte] at hpc3
    have hb' : reg st3.data .rbp = BitVec.ofNat 64 (levelBytes * (levels.length - (k + 1))) := by
      rw [show reg st3.data .rbp = _ from hm3.regs .rbp _ hrbp3,
        show (Sym.reg .rbp).eval env2 = reg st2.data .rbp from rfl,
        show reg st2.data .rbp = reg st1.data .rbp from hsv.1 .rbp rfl, e krbp]
      change (-24#64) + reg st.data .rbp = _
      rw [hl.rbp, show levels.length - k = (levels.length - (k + 1)) + 1 by omega, Nat.mul_succ,
        BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm (-24#64), BitVec.add_assoc]
      rw [show (-24#64 : BitVec 64) + BitVec.ofNat 64 levelBytes = 0#64 from rfl, BitVec.add_zero]
    have hl3 : Loop levels m0 (k + 1) 40 st3.data :=
      ⟨hf3, (hm3.regs .r14 _ h14).trans ((hsv.1 .r15 rfl).trans
        ((e kr15).trans (show (Sym.ptr 1 24).eval env = _ from hnext.symm))), hb',
        (hm3.regs .rbx _ hr3).trans ((hsv.1 .rbx rfl).trans (hi.trans (by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]))),
        (hm3.regs .r13 _ h13).trans ((hsv.1 .r13 rfl).trans ((e kr13).trans hl.r13)),
        hwords2.keep fun _ _ _ ↦ by rw [hd]⟩
    obtain ⟨has, hgs, hrs, hstarts⟩ := nextLevelM_facts hres
    have hnarrow := (nextLevelM_narrow k cur next _ w rs (foldAt_succ_narrow k)).narrow _ _ _
      hres hm.openOk.1
    refine .done _ (.inr ⟨hpc3.trans (hp.label label_1_at), s', w', hl3, hd ▸ ht w' s' hres,
      hd ▸ hwa w' s' hres, hk, (congrArg Array.size has).trans hm.alphas, ?_, hstarts hm.starts, ?_,
      ⟨hnarrow, hm.openOk.2⟩, ?_⟩)
    · rw [hgs, hm.glued]
    · have hroots := hm.roots
      omega
    · rw [run, hres, Option.bind_some]

end
end NativeRustcVmX64.Whir.Levels.WL
