module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateSumcheckRoundPoly.Names
public import NativeRustcVmArm.Sumcheck.Gkr.Frame

/-! Read a coordinate, form the equality option and obtain a round's polynomial. -/

namespace NativeRustcVmArm.Sumcheck.Gkr

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfGkrStep
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Sumcheck

@[expose] public section

/-- The state after reading the successful round polynomial and before squeezing. -/
structure Mid (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW) (n : Nat)
    (m0 : MachineData) (i : Nat) (xs msg : Array EW) (s1 : TState) (m : MachineData) : Prop where
  fr : FrG m0 n m
  lt : i < n
  regs : Regs pt n m0 i m
  run : (sumcheckFn claim (cntG m0) (pt[·]?) (i + 1)).run s =
    some ((xs.push s1.sponge.squeeze.1, polyEval msg s1.sponge.squeeze.1),
      { s1 with sponge := s1.sponge.squeeze.2 })
  xsz : xs.size = i
  xs : NativeRustcVm.EWsAt m.dmem (slG m0) xs.toList
  msz : msg.size = cntG m0
  msg : NativeRustcVm.EWsAt m.dmem (base m0 256 + BitVec.ofNat 64 8) msg.toList
  ts : TStateAt m.dmem (tG m0) a s1

/-- A rejection has returned, or all rounds succeeded and the claim is ready to copy. -/
abbrev Goal [Host] (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW) (n : Nat)
    (m0 : MachineData) (k : Nat) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ SumcheckGkrPost a s claim pt m0 st.data) ∨
    (st.pc = Host.addrOf (k + b11Offset) ∧ Done a s claim pt n m0 st.data)

abbrev HeadGoal [Host] (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW) (n : Nat)
    (m0 : MachineData) (k i : Nat) (st : MachineState) : Prop :=
  Goal a s claim pt n m0 k st ∨
    (st.pc = Host.addrOf (k + b8Offset) ∧ ∃ xs msg s1, Mid a s claim pt n m0 i xs msg s1 st.data)

/-- The registers needed by the loop. -/
def loopRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28]

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {claim : EW} {pt : Array EW}
  {n : Nat} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem Regs.transfer {i : Nat} {m m' : MachineData} (h : Regs pt n m0 i m)
    (hs : ∀ r ∈ loopRegs, m'.regs.getXReg r = m.regs.getXReg r) : Regs pt n m0 i m' := by
  constructor
  · rw [hs .X19 (by simp [loopRegs])]; exact h.x19
  · rw [hs .X20 (by simp [loopRegs])]; exact h.x20
  · rw [hs .X21 (by simp [loopRegs])]; exact h.x21
  · rw [hs .X22 (by simp [loopRegs])]; exact h.x22
  · rw [hs .X23 (by simp [loopRegs])]; exact h.x23
  · rw [hs .X24 (by simp [loopRegs])]; exact h.x24
  · rw [hs .X25 (by simp [loopRegs])]; exact h.x25
  · rw [hs .X26 (by simp [loopRegs])]; exact h.x26
  · rw [hs .X27 (by simp [loopRegs])]; exact h.x27
  · rw [hs .X28 (by simp [loopRegs])]; exact h.x28

omit [Host] in
theorem loopRegs_saved {r : XReg} (hr : r ∈ loopRegs) : calleeSaved r = true := by
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Write the option tag, call the round reader, then take its success or failure branch. -/
theorem read_round (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Labels.label NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hpre : GPre a s claim pt n m0) {i : Nat} {m : MachineData} (hi : Inv a s claim pt n m0 i m)
    (hx8 : m.regs.X8 = if i < pt.size then 1 else 0)
    (hv : ∀ h : i < pt.size, NativeRustcVm.EWAt m.dmem (base m0 256 + BitVec.ofNat 64 136) pt[i]) :
    Eventually (step1 Host.exe) (HeadGoal a s claim pt n m0 k i) ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  obtain ⟨c, ⟨xs, si, hrun, hsz, hxs, hts⟩, hc⟩ := hi.run
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (by simp [b6])
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (by simp [b7])
  have hl8 := hp.label (j := b12Offset) label_8_at
  have hwf := Bus.wf_frame (F := 256) hS (by native_decide) hi.fr.kept
  have hm : Match (Env.ofMachine m [(base m0 256, 256)]) frS m :=
    Bus.match_frame hS (by native_decide) (by native_decide) hi.fr.sp
  refine exec_then hk6 run_b6 hwf hm fun st2 hm2 hpc2 ↦ ?_
  have hfr2 : FrG m0 n st2.data := Bus.Fr.block hi.fr g.hN (by native_decide) hm2 hwf rfl
    (by native_decide) (by native_decide) slotsG8
  have htagmem : ∀ q, Written (Env.ofMachine m [(base m0 256, 256)]) (after b6 frS) q →
      InRange (base m0 256 + BitVec.ofNat 64 128) 8 q := by
    intro q hq
    have hb := g.ctx.noWrap_frame (o := 128) (n := 8) (by native_decide)
    rw [show base m0 256 = frAt m0 256 from rfl, Sym.inRange_iff hb, g.ctx.frame_toNat (by decide : 128 ≤ 256)]
    have hW : ∀ w ∈ (after b6 frS).mem, w.r = 0 ∧ 128 ≤ w.off ∧ w.off + w.n ≤ 136 := by
      rw [after_eq run_b6]; native_decide
    have hb0 : (Env.ofMachine m [(base m0 256, 256)]).regions[0]? = some (base m0 256, 256) := rfl
    have hnum : (base m0 256).toNat + 128 ≤ q.toNat ∧ q.toNat < (base m0 256).toNat + 136 :=
      Written.toNat hb0 hW hq
    rw [base_toNat (Nat.le_trans g.ctx.le g.hN)] at hnum
    omega
  have hR : ∀ q, Written (Env.ofMachine m [(base m0 256, 256)]) (after b6 frS) q →
      InRange (stackBelow m0 sumcheckGkrStack) sumcheckGkrStack q :=
    fun q hq ↦ g.frame_stack (by decide : 128 + 8 ≤ 256) (htagmem q hq)
  have hs2 := hm2.sameOutside hwf
  have hts2 := g.t_keep hs2 (hm2.kept hwf) (fun q hq ↦ .inl (hR q hq)) hts
  have hxs2 := g.sl_keep hs2 (fun q hq ↦ .inl (hR q hq))
    (by simp [hsz]; exact Nat.le_of_lt hi.lt) hxs
  have hc2 := g.claim_keep hs2 (fun q hq ↦ .inl (hR q hq)) hc
  have htag := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm2 (r := 0) (o := 128) rfl
    (by native_decide) (v := .reg .X8) (by native_decide)
  change NativeRustcVm.WordAt st2.data.dmem (base m0 256 + BitVec.ofNat 64 128) m.regs.X8 at htag
  rw [hx8] at htag
  have he2 : OptEWAt st2.data.dmem (base m0 256 + BitVec.ofNat 64 128) pt[i]? := by
    by_cases h : i < pt.size
    · rw [Array.getElem?_eq_getElem h]
      refine ⟨by simpa only [h, ↓reduceIte] using htag, ?_⟩
      rw [off, NativeRustcVm.addr_add_add]
      refine NativeRustcVm.BytesAt.of_sameOutside (hv h) hs2 fun j hj hq ↦ ?_
      have hw := htagmem _ hq
      have hb := g.ctx.noWrap_frame (o := 128) (n := 8) (by native_decide)
      have hlen := NativeRustcVm.length_ewBytes pt[i]
      rw [hlen] at hj
      rw [show base m0 256 = frAt m0 256 from rfl, Sym.inRange_iff hb, g.ctx.frame_toNat (by decide : 128 ≤ 256)] at hw
      rw [NativeRustcVm.addr_add_add, g.ctx.frame_toNat (by omega : 136 + j ≤ 256)] at hw
      omega
    · rw [Array.getElem?_eq_none (by omega)]
      simpa only [h, ↓reduceIte, OptEWAt] using htag
  have h0 : st2.data.regs.X0.toBitVec = tG m0 :=
    (hm2.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec hi.regs.x24)
  have h1 : st2.data.regs.X1.toNat = cntG m0 := by
    exact congrArg BitVec.toNat ((hm2.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hi.regs.x23))
  have h2 : st2.data.regs.X2.toBitVec = cpG m0 :=
    (hm2.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec hi.regs.x20)
  have h3 : st2.data.regs.X3.toBitVec = base m0 256 + BitVec.ofNat 64 128 := hm2.regs .X3 _ rfl
  have h4 : st2.data.regs.X4.toBitVec = base m0 256 + BitVec.ofNat 64 8 := hm2.regs .X4 _ rfl
  have hr2 : Regs pt n m0 i st2.data := hi.regs.transfer (keepRegs hm hm2 (by native_decide))
  refine call_then hpc2 (hrp a si c pt[i]?)
    (g.roundPolyPre hfr2 hts2 hc2 he2 h0 h1 h2 h3 h4) fun st3 hpc3 hpost3 ↦ ?_
  obtain ⟨hfr3, hmsg3, hsl3, -⟩ := g.afterRoundPoly hfr2 hpost3 h0 h4 keepG_saved
  have hok3 := hpost3.1
  change st3.data.regs.X0 = okWord ((sumcheckRoundPoly st2.data.regs.X1.toNat c pt[i]?).run si).isSome at hok3
  rw [h1] at hok3 hmsg3
  have hr3 : Regs pt n m0 i st3.data := hr2.transfer (fun r hr ↦ hpost3.2.2.2.2.1 r (loopRegs_saved hr))
  have hwf3 := Bus.wf_frame (F := 256) hS (by native_decide) hfr3.kept
  have hm3 : Match (Env.ofMachine st3.data [(base m0 256, 256)]) frS st3.data :=
    Bus.match_frame hS (by native_decide) (by native_decide) hfr3.sp
  refine exec_at hk7 run_b7 hwf3 hpc3 hm3 fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hfr4, hd4⟩ := frBlock hfr3 hS (by native_decide) (by native_decide) hm4 rfl rfl (by native_decide) (by native_decide)
  have hr4 : Regs pt n m0 i st4.data := hr3.transfer (keepRegs hm3 hm4 (by native_decide))
  have hX0 : (Env.ofMachine st3.data [(base m0 256, 256)]).regs .X0 = st3.data.regs.X0.toBitVec := rfl
  simp only [PcOk, SBool.eval, Sym.eval, hX0, getLsbD_low_zero] at hpc4
  cases hr : (sumcheckRoundPoly (cntG m0) c pt[i]?).run si with
  | none =>
    rw [hr] at hok3
    have hpc : st4.pc = Host.addrOf (k + b12Offset) := by
      rw [hpc4, hok3]; simp [okWord, hl8]
    have hnone := sumcheckFn_run_none_le (E := (pt[·]?))
      (sumcheckFn_run_succ_none hrun hr) (show i + 1 ≤ n by have := hi.lt; omega)
    obtain ⟨d4, pc4⟩ := st4
    simp only at hpc
    subst hpc
    exact Eventually.mono (exit_fail hp hpre hfr4 hr4.x19 hr4.x20 hnone) fun st h ↦ .inl (.inl h)
  | some p =>
    obtain ⟨msg, s1⟩ := p
    rw [hr] at hok3
    have hpc : st4.pc = Host.addrOf (k + b8Offset) := by
      rw [hpc4, hok3]; simp [okWord]; rfl
    obtain ⟨hmsg, hts3⟩ := hmsg3 msg s1 hr
    refine Eventually.done _ (.inr ⟨hpc, xs, msg, s1, hfr4, hi.lt, hr4,
      sumcheckFn_run_succ_some hrun hr, hsz, ?_, roundPoly_size g.ok.2.2.2.2.1 hr, ?_, ?_⟩)
    · rw [hd4]; exact hsl3 xs.toList (by simp [hsz]; have := hi.lt; omega) hxs2
    · rw [hd4]; exact hmsg
    · rw [hd4]; exact hts3

/-- Test the point length and copy a cubic coordinate only when one exists. -/
theorem head_spec (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Labels.label NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hpre : GPre a s claim pt n m0) {i : Nat} {m : MachineData} (hi : Inv a s claim pt n m0 i m) :
    Eventually (step1 Host.exe) (HeadGoal a s claim pt n m0 k i) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  have hsz : pt.size = m0.regs.X5.toNat := hpre.1.2.1
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (by simp [b3])
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (by simp [b4])
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (by simp [b5])
  have hl4 := hp.label (j := b5Offset) label_4_at
  have hl5 := hp.label (j := b6Offset) label_5_at
  have hwf := Bus.wf_frame (F := 256) hS (by native_decide) hi.fr.kept
  have hm : Match (Env.ofMachine m [(base m0 256, 256)]) frS m :=
    Bus.match_frame hS (by native_decide) (by native_decide) hi.fr.sp
  refine exec_then hk3 run_b3 hwf hm fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hfr2, hd2⟩ := frBlock hi.fr hS (by native_decide) (by native_decide) hm2 rfl rfl (by native_decide) (by native_decide)
  have hr2 : Regs pt n m0 i st2.data := hi.regs.transfer (keepRegs hm hm2 (by native_decide))
  have hrun2 : RoundsG a s claim pt m0 st2.data.dmem i := by rw [hd2]; exact hi.run
  have hc : ((SBool.cmp CmpOp.ult RegWidth.W64 (.reg .X27) (.reg .X21)).not.eval
      (Env.ofMachine m [(base m0 256, 256)])) = !(decide (i < pt.size)) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64]
    show (!(BitVec.ult (m.regs.getXReg .X27).toBitVec (m.regs.getXReg .X21).toBitVec)) = _
    rw [hi.regs.x21, BitVec.ult]
    congr 2
    rw [show (m.regs.getXReg .X27).toBitVec.toNat = i from hi.regs.x27, hsz]
    rfl
  simp only [PcOk] at hpc2
  rw [hc] at hpc2
  by_cases h : i < pt.size
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
    let p := ptG m0 + BitVec.ofNat 64 (24 * i)
    have hpi : NativeRustcVm.EWAt st2.data.dmem p pt[i] :=
      (pt_keep hpre hfr2).getElem (i := i) (by simpa using h)
    obtain ⟨hpt, hnw, hst, -, -, -⟩ := hpre.1.2.2
    change NoWrap (ptG m0) (24 * pt.size) at hnw
    change Apart (ptG m0) (24 * pt.size) (stackBelow m0 sumcheckGkrStack) sumcheckGkrStack at hst
    have hpoff : p.toNat = (ptG m0).toNat + 24 * i := by
      unfold NoWrap at hnw
      exact NativeRustcVm.toNat_add_ofNat (by omega)
    have hrd : Readable m0 p 24 := by
      have hmap := hpt.mapped
      rw [Array.length_toList] at hmap
      exact ⟨NativeRustcVm.Mapped.sub hmap (by omega), NativeRustcVm.NoWrap.sub hnw (by omega)⟩
    have hap : OffStack m0 p 24 sumcheckGkrStack :=
      NativeRustcVm.Apart.mono hst (by rw [hpoff]; omega) (by rw [hpoff]; omega) (le_refl _) (le_refl _)
    let ep := Env.ofMachine st2.data [(base m0 256, 256), (p, 24)]
    have hwfp : ep.WF := Bus.wf_frame2 hS (by native_decide) hfr2.kept hrd hap
    have hmp : Match ep ptS st2.data := match_ofMachine
      ⟨rfl, fun _ ↦ Bus.base_aligned hS (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by simp [Sym.eval, hfr2.sp])
      ⟨by simpa [Sym.eval] using hr2.x22, by simpa [Sym.eval] using hr2.x28, trivial⟩
      trivial trivial trivial
    refine exec_at hk4 run_b4 hwfp hpc2 hmp fun st3 hm3 hpc3 ↦ ?_
    have hfr3 : FrG m0 n st3.data := Bus.Fr.block hfr2 g.hN (by native_decide) hm3 hwfp rfl
      (by native_decide) (by native_decide) slotsG8
    have hw : ∀ q, Written ep (after b4 ptS) q → InRange (stackBelow m0 sumcheckGkrStack) sumcheckGkrStack q :=
      fun q hq ↦ g.ctx.inRange_frame (Written.inRange (r := 0) rfl g.ctx.noWrap_fr
        (by rw [after_eq run_b4]; native_decide) hq)
    have hs3 := hm3.sameOutside hwfp
    have hr3 : Regs pt n m0 i st3.data := hr2.transfer (keepRegs hmp hm3 (by native_decide))
    obtain ⟨c, ⟨xs, si, hrun, hsz', hxs, hts⟩, hc⟩ := hrun2
    have hi3 : Inv a s claim pt n m0 i st3.data := ⟨hfr3, hi.lt, hr3,
      c, ⟨xs, si, hrun, hsz', g.sl_keep hs3 (fun q hq ↦ .inl (hw q hq))
        (by simp [hsz']; have := hi.lt; omega) hxs,
        g.t_keep hs3 (hm3.kept hwfp) (fun q hq ↦ .inl (hw q hq)) hts⟩,
      g.claim_keep hs3 (fun q hq ↦ .inl (hw q hq)) hc⟩
    have hv3 : NativeRustcVm.EWAt st3.data.dmem (base m0 256 + BitVec.ofNat 64 136) pt[i] := by
      obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.1 hpi
      have w0 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 136) rfl
        (by native_decide) (v := .load 1 0 8) (by native_decide)
      have w8 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 144) rfl
        (by native_decide) (v := .load 1 8 8) (by native_decide)
      have w16 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 152) rfl
        (by native_decide) (v := .load 1 16 8) (by native_decide)
      rw [NativeRustcVm.ewAt_iff]
      simp only [NativeRustcVm.addr_add_add]
      refine ⟨?_, ?_, ?_⟩
      · convert w0 using 1
        show pt[i].c0 = UInt64.ofBitVec (Env.load _ 1 0 8)
        rw [NativeRustcVmArm.Sumcheck.load_word (by rw [NativeRustcVm.addr_add_zero]; exact h0)]
      · convert w8 using 1
        show pt[i].c1 = UInt64.ofBitVec (Env.load _ 1 8 8)
        rw [NativeRustcVmArm.Sumcheck.load_word h1]
      · convert w16 using 1
        show pt[i].c2 = UInt64.ofBitVec (Env.load _ 1 16 8)
        rw [NativeRustcVmArm.Sumcheck.load_word h2]
    have hx8 : st3.data.regs.X8 = if i < pt.size then 1 else 0 := by
      simp only [h, ↓reduceIte]; exact UInt64.toBitVec_inj.mp (hm3.regs .X8 _ rfl)
    obtain ⟨d3, pc3⟩ := st3
    simp only [PcOk] at hpc3
    rw [hl5] at hpc3
    subst hpc3
    exact read_round hp hrp hpre hi3 hx8 fun _ ↦ hv3
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hpc2
    rw [hl4] at hpc2
    have hwf2 := Bus.wf_frame (F := 256) hS (by native_decide) hfr2.kept
    have hm2' : Match (Env.ofMachine st2.data [(base m0 256, 256)]) frS st2.data :=
      Bus.match_frame hS (by native_decide) (by native_decide) hfr2.sp
    refine exec_at hk5 run_b5 hwf2 hpc2 hm2' fun st3 hm3 hpc3 ↦ ?_
    obtain ⟨hfr3, hd3⟩ := frBlock hfr2 hS (by native_decide) (by native_decide) hm3 rfl rfl (by native_decide) (by native_decide)
    have hr3 : Regs pt n m0 i st3.data := hr2.transfer (keepRegs hm2' hm3 (by native_decide))
    have hi3 : Inv a s claim pt n m0 i st3.data := ⟨hfr3, hi.lt, hr3, by rw [hd3]; exact hrun2⟩
    have hx8 : st3.data.regs.X8 = if i < pt.size then 1 else 0 := by
      simp only [h, ↓reduceIte]; exact UInt64.toBitVec_inj.mp (hm3.regs .X8 _ rfl)
    obtain ⟨d3, pc3⟩ := st3
    simp only [PcOk] at hpc3
    subst hpc3
    exact read_round hp hrp hpre hi3 hx8 fun hh ↦ absurd hh h

end

end NativeRustcVmArm.Sumcheck.Gkr
