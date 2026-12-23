module

public import NativeRustcVmX64.Whir.FinalLevel.GluedStep

/-! Scan the glued records and hand the exact terminal weight to the verdict check. -/

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVm (WordAt EWsAt)

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {rounds : Array EW} {m : MachineData} {k : Nat}

private structure GluedDone (a : NativeRustcVm.Region) (m base d : MachineData) (w : WhirStateW)
    (folded tail : Array EW) (claim weight : EW) (t : TState) : Prop where
  live : TerminalLive a m base d folded (termPoint w tail).size t
  claimAt : TermClaim m d w claim
  w24 : WordAt d.dmem (loc m 24) weight.c0
  w96 : WordAt d.dmem (loc m 96) weight.c1
  w104 : WordAt d.dmem (loc m 104) weight.c2

omit [Host] in
private theorem terminal_inputs {base d : MachineData} {folded tail : Array EW} {claim weight : EW} {t : TState}
    (T : TailDone a m base w folded tail claim t)
    (I : GluedDone a m base d w folded tail claim weight t) : TerminalInputs a m d w folded tail claim weight t := by
  have p : NativeRustcVm.BufEWAt d.dmem (off (pA m) 24) 30 (termPoint w tail).toList :=
    NativeRustcVm.Layout.BufEWAt.of_same T.point (I.live.work.sub (o := 24) (k := 728) (by native_decide)) (by native_decide)
  have pwords : EWsAt d.dmem (off (pA m) 32) (termPoint w tail).toList := by
    have hp := p.2.2
    change EWsAt _ (off (off (pA m) 24) 8) _ at hp
    rw [off_off] at hp
    exact hp
  have ht := pwords.drop w.alphas.size
  change EWsAt d.dmem (off (off (pA m) 32) (24 * w.alphas.size)) (List.drop w.alphas.size (w.alphas ++ tail).toList) at ht
  rw [off_off, Array.toList_append, ← Array.length_toList (xs := w.alphas), List.drop_left] at ht
  rw [Array.length_toList] at ht
  exact ⟨I.live.fr, ht, T.tailSize, I.claimAt.tailPtr, I.live.residual, I.live.len, T.foldSize, I.live.foldAt,
    I.claimAt.c0, I.claimAt.c1, I.claimAt.c2, I.w24, I.w96, I.w104, I.live.ts⟩

private theorem glued_end (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    {base : MachineData} {st : MachineState} {folded tail : Array EW} {claim weight : EW} {t : TState}
    (T : TailDone a m base w folded tail claim t)
    (hpc : st.pc = Host.addrOf (k + b35Offset)) (I : GluedInv a m base st.data w folded tail claim weight t w.glued.size)
    {R : MachineState → Prop}
    (cont : ∀ v, v.pc = Host.addrOf (k + b36Offset) → GluedDone a m base v.data w folded tail claim weight t →
      Eventually (step1 Host.exe) R v) : Eventually (step1 Host.exe) R st := by
  let E := argEnv m st.data 2256 24 [] (fun _ ↦ 0) 0
  have wf : E.WF := c.wf0 I.live.fr.frame.kept
  refine exec_at (infix_of b35_in_code (by simp [b35]) hp) run_b35 wf nofun hpc (match_body I.live.fr)
    fun v hv pcv ↦ ?_
  have cap : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  obtain ⟨fr, work, hl, hbase, hfold, hts⟩ := I.live.block c wf hv (o := 8) (by native_decide) (by native_decide) cap
  have cAt := I.claimAt.block wf hv (by native_decide) (ranges := [(96, 112)]) (by native_decide) (by native_decide)
  have w24 := bytes_blk wf hv (by native_decide) (rs := [(96, 112)]) (by native_decide)
    (j := 24) (by rw [NativeRustcVm.length_wordBytes]; native_decide) (by simp [NativeRustcVm.length_wordBytes]) I.acc0
  have w96 : WordAt v.data.dmem (loc m 96) weight.c1 := by
    have hw := wordAt_write hv (r := 0) (o := 96) (sz := 2288) (v := .reg .r14) rfl (by native_decide) (by native_decide)
    change WordAt v.data.dmem (loc m 96) (UInt64.ofBitVec (reg st.data .r14)) at hw
    rwa [I.acc1, UInt64.ofBitVec_toBitVec] at hw
  have w104 : WordAt v.data.dmem (loc m 104) weight.c2 := by
    have hw := wordAt_write hv (r := 0) (o := 104) (sz := 2288) (v := .reg .r13) rfl (by native_decide) (by native_decide)
    change WordAt v.data.dmem (loc m 104) (UInt64.ofBitVec (reg st.data .r13)) at hw
    rwa [I.acc2, UInt64.ofBitVec_toBitVec] at hw
  refine cont v (pcv.trans (by rw [Nat.add_assoc]; rfl)) ⟨?_, cAt, w24, w96, w104⟩
  exact ⟨fr, work, hl, hbase, hfold, hts, (hv.regs .rbx _ rfl).trans I.live.residual,
    (congrArg BitVec.toNat (hv.regs .rbp _ rfl)).trans I.live.pointLen⟩

private theorem glued_loop (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {base : MachineData} {folded tail : Array EW} {claim : EW} {t : TState}
    (T : TailDone a m base w folded tail claim t) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b36Offset) →
      GluedDone a m base st'.data w folded tail claim (finalWeight (laneFolds m) b w tail) t →
      Eventually (step1 Host.exe) R st') :
    ∀ n i, i + n = w.glued.size → i < w.glued.size → ∀ st,
      st.pc = Host.addrOf (k + b31Offset) → GluedInv a m base st.data w folded tail claim (gluedWeight m b w tail i) t i →
      Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro i hn hi; omega
  | succ n ih =>
    intro i hn hi st pc I
    refine gstep hp c hge T hi pc I (fun v pcv hv Iv ↦ ?_) (fun v pcv hv Iv ↦ ?_)
    · rw [← gluedWeight_succ m b w tail hi] at Iv
      exact ih (i + 1) (by omega) hv v pcv Iv
    · rw [← gluedWeight_succ m b w tail hi] at Iv
      have Iv' := hv ▸ Iv
      rw [gluedWeight_full] at Iv'
      exact glued_end hp c T pcv Iv' cont

private theorem glued (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {base : MachineData} {st : MachineState} {folded tail : Array EW} {claim : EW} {t : TState}
    (T : TailDone a m base w folded tail claim t)
    (hpc : st.pc = Host.addrOf (k + b29Offset))
    (I : BasisAt a m base st.data folded tail w claim (b.eval (rotated m (termPoint w tail))) t)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b36Offset) →
      GluedDone a m base st'.data w folded tail claim (finalWeight (laneFolds m) b w tail) t →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let initial := b.eval (rotated m (termPoint w tail))
  let E := argEnv m st.data 2256 24 [(pA m, whirBytes)] (fun _ ↦ 0) 0
  have wf : E.WF := c.wf1 I.live.fr.frame.kept (Mapped.keeps c.pout.1.1 I.live.fr.frame.kept)
    c.geo.pW (c.geo.pS.imp_left fun h ↦ le_trans h (Nat.sub_le_sub_left (by native_decide) _))
  have ap : E.load 0 2280 8 = pA m := load_ofMachine rfl (c.arg_keep I.live.fr.same (i := 2) (by native_decide))
  have hm : Match E work st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Frame.rsp_evalA I.live.fr.frame, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change E.load 0 2280 8 = E.base 1 + 0#64
    rw [BitVec.add_zero]
    exact ap
  have wc : WordAt st.data.dmem (off (pA m) gluedOff) w.glued.size.toUInt64 :=
    NativeRustcVm.Layout.WordAt.of_same T.gluedCount (I.live.work.sub (o := gluedOff) (k := 8) (by native_decide)) le_rfl
  have gn : E.load 1 752 8 = BitVec.ofNat 64 w.glued.size := load_ofMachine rfl wc
  have ksz : w.glued.size ≤ 5 := T.gluedLe
  have small := ult_ofNat (by omega : w.glued.size < 6) (by decide : 6 < 2 ^ 64)
  refine exec_at (infix_of b29_in_code (by simp [b29]) hp) run_b29 wf nofun hpc hm fun v hv pcv ↦ ?_
  have cap : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  obtain ⟨fr, work', hl, hbase, hfold, hts⟩ := I.live.block c wf hv (o := 8) (by native_decide) (by native_decide) cap
  have live : TerminalLive a m base v.data folded (termPoint w tail).size t :=
    ⟨fr, work', hl, hbase, hfold, hts, (hv.regs .rbx _ rfl).trans I.live.residual,
      (congrArg BitVec.toNat (hv.regs .rbp _ rfl)).trans I.live.pointLen⟩
  have cs : TermClaim m st.data w claim := ⟨I.c0, I.c1, I.c2, I.tailPtr⟩
  have cAt := cs.block wf hv (by native_decide) (ranges := [(24, 32), (88, 112)]) (by native_decide) (by native_decide)
  obtain ⟨w0, w1, w2⟩ := NativeRustcVm.ewAt_iff.mp I.weight
  rw [off_add] at w1 w2
  have e0 : E.load 0 56 8 = initial.c0.toBitVec := load_ofMachine rfl w0
  have e1 : E.load 0 64 8 = initial.c1.toBitVec := load_ofMachine rfl w1
  have e2 : E.load 0 72 8 = initial.c2.toBitVec := load_ofMachine rfl w2
  have w24 : WordAt v.data.dmem (loc m 24) initial.c0 := by
    have h := wordAt_write hv (r := 0) (o := 24) (sz := 2288) (v := .load 0 56 8) rfl (by native_decide) (by native_decide)
    simpa only [Sym.eval, e0, UInt64.ofBitVec_toBitVec] using h
  have w96 : WordAt v.data.dmem (loc m 96) initial.c1 := by
    have h := wordAt_write hv (r := 0) (o := 96) (sz := 2288) (v := .load 0 64 8) rfl (by native_decide) (by native_decide)
    simpa only [Sym.eval, e1, UInt64.ofBitVec_toBitVec] using h
  have w104 : WordAt v.data.dmem (loc m 104) initial.c2 := by
    have h := wordAt_write hv (r := 0) (o := 104) (sz := 2288) (v := .load 0 72 8) rfl (by native_decide) (by native_decide)
    simpa only [Sym.eval, e2, UInt64.ofBitVec_toBitVec] using h
  let nExpr : Sym := .ite (.cmp .ult .W64 (.load 1 752 8) (.lit 6))
    (.bin .mul .W64 (.load 1 752 8) (.lit 2576)) (.lit 0)
  have num : nExpr.eval E = BitVec.ofNat 64 (gluedBytes * w.glued.size) := by
    simp only [nExpr, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, gn, small, ite_true]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  have guard : SBool.eval E (.cmp .eq .W64 (.bin .and .W64 nExpr nExpr) (.lit 0)) = decide (w.glued.size = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, num, BitVec.and_self]
    by_cases hz : w.glued.size = 0
    · rw [hz]; rfl
    · rw [decide_eq_false hz]
      apply beq_eq_false_iff_ne.mpr
      intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at h'
      change (2576 * w.glued.size) % 18446744073709551616 = 0 at h'
      have hn : 2576 * w.glued.size < 18446744073709551616 :=
        (Nat.mul_le_mul_left 2576 ksz).trans_lt (by native_decide)
      rw [Nat.mod_eq_of_lt hn] at h'
      exact (Nat.ne_of_gt (Nat.mul_pos (by native_decide) (Nat.pos_of_ne_zero hz))) h'
  change v.pc = (if SBool.eval E (.cmp .eq .W64 (.bin .and .W64 nExpr nExpr) (.lit 0))
    then Labels.label label_22 else Host.addrOf (k + b29Offset + b29.length)) at pcv
  rw [guard] at pcv
  by_cases hz : w.glued.size = 0
  · simp only [decide_eq_true hz, ite_true] at pcv
    have wt : initial = finalWeight (laneFolds m) b w tail := by
      rw [← gluedWeight_full, hz]; rfl
    exact cont v (pcv.trans (label_of_infix hp b36_in_code (by native_decide))) ⟨live, cAt, wt ▸ w24, wt ▸ w96, wt ▸ w104⟩
  · simp only [decide_eq_false hz, Bool.false_eq_true, ite_false] at pcv
    have ptr : reg v.data .r15 = glueAddr m 0 := by
      change v.data.regs.get64 .r15 = _
      rw [hv.regs .r15 _ rfl]
      simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, gn, small, ite_true, ap]
      rw [BitVec.add_comm 760#64]; rfl
    have count : reg v.data .r12 = BitVec.ofNat 64 (gluedBytes * (w.glued.size - 0)) := (hv.regs .r12 _ rfl).trans num
    let E30 := argEnv m v.data 2256 24 [] (fun _ ↦ 0) 0
    have wf30 : E30.WF := c.wf0 fr.frame.kept
    have pc30 : v.pc = Host.addrOf (k + b30Offset) := pcv.trans (by rw [Nat.add_assoc]; rfl)
    refine exec_at (infix_of b30_in_code (by simp [b30]) hp) run_b30 wf30 nofun pc30 (match_body fr)
      fun z hz30 pcz ↦ ?_
    have dz : z.data.dmem = v.data.dmem := hz30.dmem_eq wf30 rfl
    have frz := (c.blk fr wf30 hz30 (o' := 8) (by native_decide) (hi := 0) (by native_decide) (by native_decide)).1
    have I0 : GluedInv a m base z.data w folded tail claim (gluedWeight m b w tail 0) t 0 :=
      ⟨⟨frz, dz ▸ live.work, dz ▸ live.len, dz ▸ live.basePtr, dz ▸ live.foldAt, dz ▸ live.ts,
        (hz30.regs .rbx _ rfl).trans live.residual, (congrArg BitVec.toNat (hz30.regs .rbp _ rfl)).trans live.pointLen⟩,
        cAt.congr dz, (hz30.regs .r15 _ rfl).trans ptr, (hz30.regs .r12 _ rfl).trans count, dz ▸ w24,
        (hz30.regs .r14 _ rfl).trans (load_ofMachine rfl w96),
        (hz30.regs .r13 _ rfl).trans (load_ofMachine rfl w104)⟩
    exact glued_loop hp c hge T cont w.glued.size 0 (Nat.zero_add _) (by omega) z
      (pcz.trans (by rw [Nat.add_assoc]; rfl)) I0

/-- The nonrejecting middle of the terminal check: rotate, evaluate the basis, and fold glued weights. -/
public theorem rotateAndGlue (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hbw : ∀ ba b, Spec (Labels.label NativeRustcVmX64.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b))
    (hge : ∀ g, Spec (Labels.label NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {st : MachineState} {folded tail : Array EW} {claim : EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b21Offset)) (T : TailDone a m st.data w folded tail claim t)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b36Offset) →
      TerminalInputs a m st'.data w folded tail claim (finalWeight (laneFolds m) b w tail) t →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have cap : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  refine point hp c hset hext hpc T fun u pc I ↦ ?_
  refine rotate hp c hbw pc I cap fun v pv J ↦ ?_
  exact glued hp c hge T pv J fun z pz K ↦ cont z pz (terminal_inputs T K)

end NativeRustcVmX64.Whir.Levels.FL
