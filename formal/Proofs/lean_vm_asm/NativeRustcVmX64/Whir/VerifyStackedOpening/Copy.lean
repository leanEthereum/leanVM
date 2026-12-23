module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Ladder
public import NativeRustcVmX64.Whir.VerifyStackedOpening.Powers
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names

/-! Copy the accepted ladder and prepare the first fold and work-area pointer. -/

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening
open LeanVM.Parameters NativeRustcVmX64.Layout.Ladder

@[expose] public section

/-- At the final setup block: the copied levels, their count, and the first fold. -/
structure AtB49 [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (ls : List Whir.Level) (m0 st : MachineData) : Prop where
  ok : Ok m0 st 8
  out : Outs a s layout cs m0 st.dmem
  fw : FW st.dmem m0 (fwL m0 ++ claimW (claimOf s layout target cs value) ++ basisW m0 layout cs)
  lad : Whir.ladder layout.stackLog (reg m0 .rdx).toNat = some ls
  len : ls.length ≤ 6
  lv : LevelsAt st.dmem (win m0 368) ls
  rax : reg st .rax = pA m0
  rbx : reg st .rbx = layout.stackLog.toUInt64.toBitVec
  r9 : (reg st .r9).toNat = ls.length
  rdx : (reg st .rdx).toNat = (ls.head?.map (·.fold)).getD 0

end

public section

theorem eval_not_ult [Labels] {env : Env} (X : Sym) {c : Nat} (hc : c < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 X (.lit c))).eval env = !decide ((X.eval env).toNat < c) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc]

/-- A successful ladder starts with a six-variable fold inside the admissible window. -/
theorem ladder_head {μ r : Nat} {ls : List Whir.Level} (hl : Whir.ladder μ r = some ls) :
    16 ≤ μ ∧ ∃ l rest, ls = l :: rest ∧ l.fold = 6 := by
  have ha : Whir.Admissible μ r := by
    by_contra hn
    rw [ladder_none hn] at hl
    cases hl
  rw [ladder_eq ha, Option.some.injEq] at hl
  have hm := (admissible_iff.mp ha).1
  have h3 := (nOf_le μ).1
  have hp : 0 < (ladderW μ r).length := by rw [length_ladderW]; omega
  refine ⟨hm, (ladderW μ r)[0], (ladderW μ r).drop 1, ?_, ?_⟩
  · rw [← hl]
    simpa only [List.drop_zero] using List.drop_eq_getElem_cons hp
  · simp [ladderW, foldAt]

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData} {ls : List Whir.Level}

/-- `memcpy` copies all six physical slots; the model count determines the active prefix. -/
theorem copy_b45 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b45Offset))
    (hA : AtB45 a s layout target cs value ls m0 st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b49Offset) →
      AtB49 a s layout target cs value ls m0 st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hok := hA.ok
  obtain ⟨-, hlen', hcnt, hlv⟩ := hA.lat
  have hlen : ls.length ≤ 6 := hlen'
  rw [off_off] at hlv hcnt
  let os := [48, 56, 64, 80, 112, 24, 32, 40, 288, 296, 304, 312, 320, 328, 336, 280]
  refine h.run hp b45_in_code (List.cons_ne_nil _ _) hpc hok (vars := fun _ ↦ 0) (hok.got_wf h)
    (hok.m_copy h) run_b45 (o := 0) (by native_decide) (by native_decide) fun st1 hok1 hs1 hm1 hpc1 ↦ ?_
  have hout1 := Outs.keep h hA.out (hm1.kept (hok.got_wf h)) (h.blk_stack hs1)
  have hfw1 := FW.block_os (hok.got_wf h) hm1 rfl (hA.fw.append (FW.one hcnt)) os rfl (by native_decide)
  have hlow := sameOutside_low (hok.got_wf h) hm1 (r := 0) rfl (hi := 8) (by omega) (by native_decide)
  have hlv1 : LevelsAt st1.data.dmem (win m0 136) ls := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hlv i hi
    refine ⟨h1, h2, h3, NativeRustcVm.BytesAt.of_sameOutside h4 hlow fun j hj hq ↦ ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      NativeRustcVm.length_wordBytes] at hj
    have hi6 : i < 6 := by omega
    rw [off_off, off_add] at hq
    rw [h.inFrame (by decide : 8 ≤ 568),
      h.win_toNat (lo := 136 + levelBytes * i + j) (by unfold levelBytes; omega)] at hq
    unfold levelBytes at hq
    omega
  have e_di : reg st1.data .rdi = win m0 368 := (hm1.regs .rdi _ rfl).trans (eval_ptr0 368)
  have e_si : reg st1.data .rsi = win m0 136 := (hm1.regs .rsi _ rfl).trans (eval_ptr0 136)
  have e_dx : (reg st1.data .rdx).toNat = 144 := by
    rw [show reg st1.data .rdx = BitVec.ofNat 64 144 from hm1.regs .rdx (.lit 144) rfl]; rfl
  have hN : 560 + 0 ≤ verifyStackedOpeningStack := by rw [stack_eq]; native_decide
  have hw368 := hok1.win_in h (lo := 368) (n := 144) (by omega) (by omega) hN
  have hw136 := hok1.win_in h (lo := 136) (n := 144) (by omega) (by omega) hN
  have t368 := h.win_toNat (lo := 368) (by omega)
  have t136 := h.win_toNat (lo := 136) (by omega)
  have hpre : MemcpyPre st1.data := by
    unfold MemcpyPre
    rw [e_di, e_si, e_dx]
    refine ⟨hok1.stackOk h hN, hw368.1.1, hw136.1.1, hw368.1.2, hw136.1.2, ?_, ?_⟩
    · unfold Apart; rw [t368, t136]; omega
    · have e1 : (rspOf st1.data).toNat = (rspOf m0).toNat - 560 := by
        rw [Ok.sp hok1]; exact h.fbn
      unfold Apart
      rw [t368, e1]
      omega
  refine call_then (P := MemcpyPre) (Q := MemcpyPost) hpc1 hmemcpy hpre
    fun st2 hpc2 hrsp2 ⟨_, hcp, hch, hsv⟩ ↦ ?_
  rw [e_di, e_si, e_dx] at hcp
  rw [e_di, e_dx] at hch
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ NativeRustcVm.InRange (win m0 368) 144 q ∨
        NativeRustcVm.InRange (stackBelow st1.data 0) 0 q) :=
    NativeRustcVm.SameOutside.mono hch fun _ hq ↦ .inl hq
  obtain ⟨hok2, hs2⟩ := hok1.callWin h hsv hrsp2 hN (lo := 368) (n := 144) (by omega) hch'
  have hout2 := Outs.keep h hout1 hsv.2 hs2
  have hfw2 := FW.callWin h hok1 hN (by omega) hch' hfw1
    (fun p hp ↦ by
      have hm : p.1 ∈ os := List.mem_map.mpr ⟨p, hp, rfl⟩
      exact (by decide : ∀ x ∈ os, x + 8 ≤ 368 ∨ 368 + 144 ≤ x) _ hm)
    (le_of_map os rfl (by native_decide))
  have hlv2 := levelsAt_copy hcp hlv1 hlen
  have rbx2 := (hsv.1 .rbx rfl).trans ((regKeep hm1 .rbx rfl).trans hA.rbx)
  have hcount2 : NativeRustcVm.WordAt st2.data.dmem (win m0 280) ls.length.toUInt64 :=
    hfw2.right.get List.mem_cons_self
  refine h.run hp b46_in_code (List.cons_ne_nil _ _) (by rw [hpc2, Nat.add_assoc, b45_next]) hok2
    (vars := fun _ ↦ 0) (hok2.wf0 h) hok2.m_reg run_b46 (o := 8) (by native_decide) (by native_decide)
    fun st3 hok3 _ hm3 hpc3 ↦ ?_
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq (hok2.wf0 h) rfl
  have hl280 : (frameEnv m0 st2.data 560 [] (fun _ ↦ 0)
      (Host.addrOf (k + b46Offset + b46.length)).toBitVec).load 0 280 8 = ls.length.toUInt64.toBitVec :=
    load_ofMachine (r := 0) rfl hcount2
  have hreadlen : ((frameEnv m0 st2.data 560 [] (fun _ ↦ 0)
      (Host.addrOf (k + b46Offset + b46.length)).toBitVec).load 0 280 8).toNat = ls.length := by
    rw [hl280]; exact u64n (by omega)
  have e3_r9 : (reg st3.data .r9).toNat = ls.length :=
    (congrArg BitVec.toNat (hm3.regs .r9 _ rfl)).trans hreadlen
  simp only [PcOk] at hpc3
  rw [eval_not_ult _ (by native_decide)] at hpc3
  change (st3.pc = if !decide (_ < 7) = true then _ else _) at hpc3
  rw [show ((Sym.load 0 280 8).eval (frameEnv m0 st2.data 560 [] (fun _ ↦ 0)
    (Host.addrOf (k + b46Offset + b46.length)).toBitVec)).toNat = ls.length from hreadlen] at hpc3
  simp only [show ls.length < 7 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
  obtain ⟨ham, hanw, haap⟩ := h.arg_ok
  have hwf4 : ∀ ret, (frameEnv m0 st3.data 560 [(rspOf m0 + 8#64, 24)] (fun _ ↦ 0) ret).WF :=
    fun _ ↦ hok3.wf1 h ham hanw haap
  have hm4 : ∀ ret, Match (frameEnv m0 st3.data 560 [(rspOf m0 + 8#64, 24)] (fun _ ↦ 0) ret) argS
      st3.data := fun _ ↦ match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hok3.fr.rsp_eval, trivial⟩ trivial trivial argAl_ok
  refine h.run hp b47_in_code (List.cons_ne_nil _ _) (by rw [hpc3, Nat.add_assoc, b46_next]) hok3
    (hwf4 _) (hm4 _) run_b47 (o := 8) (by native_decide) (by native_decide) fun st4 hok4 _ hm4' hpc4 ↦ ?_
  have hd4 : st4.data.dmem = st3.data.dmem := hm4'.dmem_eq (hwf4 _) rfl
  have e4_rax : reg st4.data .rax = pA m0 :=
    (hm4'.regs .rax _ rfl).trans (hok3.argLoad h (i := 2) (by omega))
  obtain ⟨-, l, rest, hls, _⟩ := ladder_head hA.lad
  have hpos : 0 < ls.length := by rw [hls]; simp
  simp only [PcOk] at hpc4
  rw [eval_test0] at hpc4
  rw [show ((Sym.reg .r9).eval (frameEnv m0 st3.data 560 [(rspOf m0 + 8#64, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + b47Offset + b47.length)).toBitVec)).toNat = ls.length from e3_r9] at hpc4
  simp only [show ls.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine h.run hp b48_in_code (List.cons_ne_nil _ _) (by rw [hpc4, Nat.add_assoc, b47_next]) hok4
    (vars := fun _ ↦ 0) (hok4.wf0 h) hok4.m_reg run_b48 (o := 8) (by native_decide) (by native_decide)
    fun st5 hok5 _ hm5 hpc5 ↦ ?_
  have hd5 := hm5.dmem_eq (hok4.wf0 h) rfl
  have hkeep : st5.data.dmem = st2.data.dmem := hd5.trans (hd4.trans hd3)
  have e5_rbx := (regKeep hm5 .rbx rfl).trans ((regKeep hm4' .rbx rfl).trans ((regKeep hm3 .rbx rfl).trans rbx2))
  have e5_r9 := (congrArg BitVec.toNat ((regKeep hm5 .r9 rfl).trans (regKeep hm4' .r9 rfl))).trans e3_r9
  simp only [PcOk] at hpc5
  refine cont st5 (by rw [hpc5, Nat.add_assoc, b48_next])
    ⟨hok5, hkeep.symm ▸ hout2, hkeep.symm ▸ hfw2.left, hA.lad, hlen, hkeep.symm ▸ hlv2,
      (regKeep hm5 .rax rfl).trans e4_rax, e5_rbx, e5_r9, ?_⟩
  obtain ⟨hf, -, -, hws⟩ := hlv2 0 hpos
  have hw0 := (NativeRustcVm.wordsAt_cons_iff.mp hws).1
  rw [Nat.mul_zero, off_zero] at hw0
  rw [show reg st5.data .rdx = _ from hm5.regs .rdx _ rfl]
  show ((frameEnv m0 st4.data 560 [] (fun _ ↦ 0) _).load 0 368 8).toNat = _
  have hw04 : NativeRustcVm.WordAt st4.data.dmem (win m0 368) ls[0].fold.toUInt64 := by
    rw [hd4, hd3]; exact hw0
  rw [load_ofMachine (r := 0) rfl hw04, u64n hf]
  simp [hls]

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
