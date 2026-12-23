module

public import NativeRustcVmX64.Whir.FinalLevel.Ext
public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names

/-! Assemble the rotated basis point from two slices of the unrotated point. -/

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVmX64.Arrays (calleeRegs mem_calleeRegs)
open NativeRustcVm (WordAt EWAt EWsAt BufEWAt)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev rotated (m : MachineData) (p : Array EW) : Array EW :=
  p.extract (laneFolds m) p.size ++ p.extract 0 (laneFolds m)

/-- The terminal calls only use locals, leaving the unrotated point and glued records intact. -/
structure TerminalLive (a : NativeRustcVm.Region) (m base d : MachineData) (folded : Array EW)
    (n : Nat) (t : TState) : Prop where
  fr : Fr m 8 d
  work : Same base.dmem d.dmem (pA m) whirBytes
  len : WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64
  basePtr : WordAt d.dmem (loc m 128) (UInt64.ofBitVec (off (pA m) 32))
  foldAt : EWsAt d.dmem (loc m 936) folded.toList
  ts : TStateAt d.dmem (tA m) a t
  residual : reg d .rbx = reg m .r9
  pointLen : (reg d .rbp).toNat = n

/-- Live ABI before the basis call, with all three limbs of the reduced claim. -/
structure PointAt (a : NativeRustcVm.Region) (m base d : MachineData) (folded tail : Array EW)
    (w : WhirStateW) (claim : EW) (t : TState) : Prop where
  live : TerminalLive a m base d folded (w.alphas ++ tail).size t
  buf : BufEWAt d.dmem (loc m 208) 30 (rotated m (w.alphas ++ tail)).toList
  c0 : WordAt d.dmem (loc m 32) claim.c0
  c1 : reg d .r13 = claim.c1.toBitVec
  c2 : reg d .r12 = claim.c2.toBitVec
  tailPtr : reg d .r15 = off (pA m) (32 + 24 * w.alphas.size)

/-- The locals written during the terminal computations. -/
abbrev termWrites : List (Nat × Nat) := [(0, 80), (88, 128), (136, 936)]

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {rounds : Array EW} {m : MachineData}

omit [Labels] in
/-- The read representation of an unrotated point slice. -/
theorem terminalSlice {d : Mem 64} {xs : Array EW} (h : EWsAt d (off (pA m) 32) xs.toList)
    (i j : Nat) : EWsAt d (off (pA m) (32 + 24 * i)) (xs.extract i j).toList := by
  rw [Array.toList_extract, ← off_off]
  simpa only [List.extract] using (h.drop i).take (j - i)

theorem TerminalLive.block (c : Ctx a s level ba b w rounds m) {base d d' : MachineData}
    {folded : Array EW} {n : Nat} {t : TState} (I : TerminalLive a m base d folded n t)
    {rest : List (BitVec 64 × Nat)} {S : SState} {ret : BitVec 64}
    (wf : (argEnv m d 2256 24 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (argEnv m d 2256 24 rest (fun _ ↦ 0) ret) S d')
    {o : Nat} (mid : MidOk 2256 o slots S = true) (wr : Wr termWrites S)
    (hfold : folded.size ≤ 32) :
    Fr m o d' ∧ Same base.dmem d'.dmem (pA m) whirBytes ∧
      WordAt d'.dmem (loc m 80) (2 ^ mu m).toUInt64 ∧
      WordAt d'.dmem (loc m 128) (UInt64.ofBitVec (off (pA m) 32)) ∧
      EWsAt d'.dmem (loc m 936) folded.toList ∧ TStateAt d'.dmem (tA m) a t := by
  have hw : ∀ x ∈ S.mem, x.r = 0 ∧ x.off + x.n ≤ 936 := by
    intro x hx
    obtain ⟨hr, z, hz, -, hw⟩ := wr x hx
    simp only [termWrites, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> exact ⟨hr, by omega⟩
  obtain ⟨fr, hs⟩ := c.blk I.fr wf hm mid (by decide : 936 ≤ 2208) hw
  have hin := writesIn_of_mid mid
  refine ⟨fr, I.work.trans (c.workFrame (by native_decide) hs), ?_, ?_, ?_,
    c.ts_frame (by native_decide) (hm.kept wf) hs I.ts⟩
  · exact bytes_blk wf hm hin wr (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by simp [termWrites, NativeRustcVm.length_wordBytes]) I.len
  · exact bytes_blk wf hm hin wr (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by simp [termWrites, NativeRustcVm.length_wordBytes]) I.basePtr
  · exact bytes_blk wf hm hin wr (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega)
      (by simp [termWrites]) I.foldAt

omit [Labels] in
/-- Reassemble the terminal data after a local-only call. -/
theorem terminal_after_call {base d d' : MachineData} {folded : Array EW} {n : Nat} {t : TState}
    {lo len : Nat} (fr : Fr m 8 d') (hw : Same base.dmem d.dmem (pA m) whirBytes)
    (hl : WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64)
    (hp : WordAt d.dmem (loc m 128) (UInt64.ofBitVec (off (pA m) 32)))
    (hf : EWsAt d.dmem (loc m 936) folded.toList) (hfold : folded.size ≤ 32)
    (hk : KeepF m d.dmem d'.dmem lo len) (hw' : Same d.dmem d'.dmem (pA m) whirBytes)
    (hr : reg d' .rbx = reg m .r9) (hn : (reg d' .rbp).toNat = n) (ht : TStateAt d'.dmem (tA m) a t)
    (hlo : lo + len ≤ 80 ∨ 136 ≤ lo ∧ lo + len ≤ 936) : TerminalLive a m base d' folded n t := by
  refine ⟨fr, hw.trans hw', hk.word (by native_decide) (by native_decide) (by omega) hl,
    hk.word (by native_decide) (by native_decide) (by omega) hp,
    hk.ews (by native_decide) (by rw [Array.length_toList]; omega) (by omega) hf, ht, hr, hn⟩

omit [Labels] in
/-- The rotation preserves length when the split falls within the point. -/
theorem rotated_size {p : Array EW} (h : laneFolds m ≤ p.size) : (rotated m p).size = p.size := by
  simp only [rotated, Array.size_append, Array.size_extract, Nat.min_self, Nat.min_eq_left h, Nat.sub_zero]
  omega

end

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {rounds : Array EW} {m : MachineData} {k : Nat}

private theorem spill_claim (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {st : MachineState} {folded tail : Array EW} {claim : EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b21Offset)) (T : TailDone a m st.data w folded tail claim t)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b22Offset) →
      TerminalLive a m st.data st'.data folded (w.alphas ++ tail).size t →
      WordAt st'.data.dmem (loc m 32) claim.c0 → reg st'.data .r13 = claim.c1.toBitVec →
      reg st'.data .r12 = claim.c2.toBitVec → reg st'.data .r15 = off (pA m) (32 + 24 * w.alphas.size) →
      reg st'.data .r14 = stackArg m 0 → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfold : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  have hP : (w.alphas ++ tail).size = w.alphas.size + mu m := by simp [T.tailSize]
  have Live : TerminalLive a m st.data st.data folded (w.alphas ++ tail).size t :=
    ⟨T.fr, fun _ _ ↦ rfl, T.len, T.base, T.foldAt, T.ts, T.residual, T.pointLen.trans hP.symm⟩
  let ret := (Host.addrOf (k + b21Offset + b21.length)).toBitVec
  let E := argEnv m st.data 2256 24 [(gotAddr "memset", 8)] (fun _ ↦ 0) ret
  have hg := c.got.1 "memset" (by simp)
  have nw : NativeRustcVm.NoWrap (gotAddr "memset") 8 := hg.2.1
  have hap : (gotAddr "memset").toNat + 8 ≤ (rspOf m).toNat - 2256 ∨
      (rspOf m).toNat + 32 ≤ (gotAddr "memset").toNat := by
    have h := c.got.1 "memset" (by simp)
    have hp := h.2.2.2 _ (by simp : (rspOf m + 8#64, 24) ∈ _)
    have hstk : Apart (gotAddr "memset") 8 (stackBelow m finalLevelStack) (finalLevelStack + 8) := h.2.2.1
    unfold Apart at hp hstk
    rw [c.arg_toNat] at hp
    rw [c.stk_toNat, stack_eq] at hstk
    have hN := c.geo.hN
    generalize (gotAddr "memset").toNat = g at hp hstk ⊢
    generalize (rspOf m).toNat = sp at hp hstk hN ⊢
    clear * - hp hstk hN
    rcases hstk with hstk | hstk
    · exact .inl (hstk.trans (Nat.sub_le_sub_left (by native_decide) sp))
    · rw [← Nat.add_assoc, Nat.sub_add_cancel hN] at hstk
      rcases hp with hp | hp
      · have hlt : g < sp + 8 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hp
        exact False.elim (Nat.not_lt_of_ge hstk hlt)
      · exact .inr (by simpa only [Nat.add_assoc] using hp)
  have wm : Mapped st.data.dmem (gotAddr "memset") 8 :=
    Mapped.keeps (c.got.mapped (by simp)) T.fr.frame.kept
  have wf : E.WF := c.wf1 T.fr.frame.kept wm nw hap
  have hm : Match E zeroS st.data := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Frame.rsp_evalA T.fr.frame, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      have hb := c.got_bytes T.fr "memset" (by simp) i hi
      have ho := c.got.byte (by simp : "memset" ∈ _) hi
      rw [← hb] at ho
      simpa [E, argEnv, Sym.eval, Env.base] using ho
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) run_b21 wf (fun _ _ ↦ rfl) hpc hm
    fun v hv pcv ↦ ?_
  obtain ⟨fr, hw, hl, hbase, hfa, hts⟩ := Live.block c wf hv (o := 0) (by native_decide) (by native_decide) hfold
  have oc := T.outcome.2
  rw [off_off] at oc
  obtain ⟨c0, c1, c2⟩ := NativeRustcVm.ewAt_iff.mp oc
  rw [off_add] at c1 c2
  have l0 : E.load 0 216 8 = claim.c0.toBitVec := load_ofMachine rfl c0
  have l1 : E.load 0 224 8 = claim.c1.toBitVec := load_ofMachine rfl c1
  have l2 : E.load 0 232 8 = claim.c2.toBitVec := load_ofMachine rfl c2
  have cl0 : WordAt v.data.dmem (loc m 32) claim.c0 := by
    have he := wordAt_write hv (r := 0) (o := 32) (sz := 2288) (v := .load 0 216 8) rfl (by native_decide) (by native_decide)
    simpa only [Sym.eval, l0, UInt64.ofBitVec_toBitVec] using he
  have e0 : reg v.data .rdi = loc m 216 := (hv.regs .rdi _ rfl).trans (eval_ptr0A 216)
  have e2 : reg v.data .rdx = 720#64 := hv.regs .rdx _ rfl
  have dst := (c.inLoc (by native_decide) fr (N' := 0) (by native_decide) (j := 216) (n := 720) (by native_decide) (by native_decide)).1
  have hpre : MemsetPre v.data := by
    dsimp only [MemsetPre]
    rw [e0, e2]
    refine ⟨(c.sctx (by native_decide)).stackOk (c.at_call (by native_decide) fr) (by native_decide), dst.1, dst.2, ?_⟩
    unfold Apart
    rw [fr.frame.sp, c.loc_toNat (by decide : 216 < 2288), c.loc_toNat (by decide : 0 < 2288)]
    omega
  refine call_then pcv hset hpre fun v' pc' sp' ⟨_, _, hs, hsv⟩ ↦ ?_
  rw [e0, e2] at hs
  have ch : Changes v.data v'.data 0 (loc m 216) 720 := fun q hq ↦ hs q (fun h ↦ hq (.inl h))
  obtain ⟨fr', keep⟩ := c.call (by native_decide) fr (by native_decide) hsv sp' (lo := 216) (n := 720)
    (by native_decide) (by native_decide) (fun _ h ↦ .inr h) ch
  have live := terminal_after_call fr' hw hl hbase hfa hfold keep
    (c.workCall fr (by native_decide) (by native_decide) ch)
    ((hsv.1 .rbx rfl).trans ((hv.regs .rbx _ rfl).trans T.residual))
    ((congrArg BitVec.toNat ((hsv.1 .rbp rfl).trans (hv.regs .rbp _ rfl))).trans Live.pointLen)
    (c.ts_call (by native_decide) fr (by native_decide) hsv (fun _ h ↦ c.loc_not_t (by native_decide) h) ch hts)
    (by decide : 216 + 720 ≤ 80 ∨ 136 ≤ 216 ∧ 216 + 720 ≤ 936)
  exact cont v' (pc'.trans (by rw [Nat.add_assoc]; rfl)) live
    (KeepF.word keep (by native_decide) (by native_decide) (by native_decide) cl0)
    ((hsv.1 .r13 rfl).trans ((hv.regs .r13 _ rfl).trans l1))
    ((hsv.1 .r12 rfl).trans ((hv.regs .r12 _ rfl).trans l2))
    ((hsv.1 .r15 rfl).trans ((hv.regs .r15 _ rfl).trans T.tailPtr))
    ((hsv.1 .r14 rfl).trans ((hv.regs .r14 _ rfl).trans
      (load_ofMachine rfl (c.arg_keep T.fr.same (i := 0) (by native_decide)))))

set_option maxHeartbeats 250000 in
/-- Rotate once at the lane-fold boundary, retaining the unrotated tail for MLE. -/
public theorem point (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {st : MachineState} {folded tail : Array EW} {claim : EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b21Offset)) (T : TailDone a m st.data w folded tail claim t)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b27Offset) →
      PointAt a m st.data st'.data folded tail w claim t → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let P := w.alphas ++ tail
  let n := laneFolds m
  have hP : P.size = w.alphas.size + mu m := by simp [P, T.tailSize]
  have cap : P.size ≤ 30 := hP.symm ▸ c.alphas
  have hn : n ≤ P.size := hP.symm ▸ c.lanes
  have hfold : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  let suffix := P.extract n P.size
  let front := P.extract 0 n
  have hsl : suffix.toList.length = P.size - n := by simp [suffix]
  have hpl : front.toList.length = n := by simp [front, Nat.min_eq_left hn]
  have fit : suffix.toList.length + front.toList.length ≤ 30 := by rw [hsl, hpl]; omega
  have fitS : 32 + 24 * n + 24 * suffix.toList.length ≤ whirBytes := by
    rw [hsl]; unfold whirBytes; omega
  have fitP : 32 + 24 * front.toList.length ≤ whirBytes := by rw [hpl]; unfold whirBytes; omega
  have startS : 32 + 24 * n < whirBytes := by unfold whirBytes; omega
  have eStack : 2256 + bufEWExtendStack ≤ finalLevelStack := by native_decide
  refine spill_claim hp c hset hpc T fun u pc22 I cl0 cl1 cl2 tailPtr lane ↦ ?_
  have wf := c.wf0 I.fr.frame.kept (ret := 0)
  have hm := match_body I.fr (ret := 0)
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) run_b22 wf nofun pc22 hm fun v hv pcv ↦ ?_
  have n14 : (reg u.data .r14).toNat = n := congrArg BitVec.toNat lane
  have hn' : ¬ (reg u.data .rbp).toNat < (reg u.data .r14).toNat := by rw [I.pointLen, n14]; exact Nat.not_lt_of_ge hn
  have hc : SBool.eval (argEnv m u.data 2256 24 [] (fun _ ↦ 0) 0)
      (.cmp .ult .W64 (.reg .rbp) (.reg .r14)) = false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, argEnv, Env.ofMachine_regs, BitVec.ult,
      decide_eq_false hn']
  simp only [PcOk, hc, Bool.false_eq_true, ite_false] at pcv
  have pc23 : v.pc = Host.addrOf (k + b23Offset) := pcv.trans (by rw [Nat.add_assoc]; rfl)
  have dv : v.data.dmem = u.data.dmem := hv.dmem_eq wf rfl
  have frv := (c.blk I.fr wf hv (o' := 8) (by native_decide) (hi := 0) (by native_decide) (by native_decide)).1
  have vkeep (r : Reg64) (hr : calleeSaved r = true) : reg v.data r = reg u.data r := by
    exact NativeRustcVmX64.Arrays.regs_eq_of hm hv (rs := calleeRegs) (by native_decide) r (mem_calleeRegs hr)
  have vlen : (reg v.data .rdx).toNat = suffix.toList.length := by
    change (v.data.regs.get64 .rdx).toNat = _
    rw [hv.regs .rdx _ rfl]
    change ((reg u.data .rbp) - (reg u.data .r14)).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, n14, I.pointLen]; exact hn), I.pointLen, n14, hsl]
  let r23 := (Host.addrOf (k + b23Offset + b23.length)).toBitVec
  let E23 := argEnv m v.data 2256 24 [] (fun _ ↦ 0) r23
  have wf23 : E23.WF := c.wf0 frv.frame.kept
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) run_b23 wf23 (fun _ _ ↦ rfl) pc23 (match_body frv)
    fun v' h23 pc24 ↦ ?_
  have J : TerminalLive a m st.data v.data folded P.size t :=
    ⟨frv, dv ▸ I.work, dv ▸ I.len, dv ▸ I.basePtr, dv ▸ I.foldAt, dv ▸ I.ts,
      (vkeep .rbx rfl).trans I.residual, (congrArg BitVec.toNat (vkeep .rbp rfl)).trans I.pointLen⟩
  obtain ⟨fr23, wo23, le23, ba23, fo23, ts23⟩ := J.block c wf23 h23 (o := 0) (by native_decide) (by native_decide) hfold
  have b23len : (reg v'.data .rdx).toNat = suffix.toList.length := (congrArg BitVec.toNat (h23.regs .rdx _ rfl)).trans vlen
  have bp23 : reg v'.data .rdi = loc m 208 := (h23.regs .rdi _ rfl).trans (eval_ptr0A 208)
  have p23 : reg v'.data .rsi = off (pA m) (32 + 24 * n) := by
    change v'.data.regs.get64 .rsi = _
    rw [h23.regs .rsi _ rfl]
    change 32#64 + E23.load 0 2280 8 + ((reg v.data .r14 + reg v.data .r14 * 2#64) * 8#64) = _
    have he : E23.load 0 2280 8 = pA m := load_ofMachine rfl (c.arg_keep frv.same (i := 2) (by native_decide))
    rw [he, NativeRustcVmX64.Arrays.ewBytesIndex,
      vkeep .r14 rfl, n14, BitVec.add_comm 32#64]
    exact off_off (pA m) 32 (24 * n)
  have b0 : BufEWAt v'.data.dmem (loc m 208) 30 [] := by
    refine ⟨by native_decide, ?_, ?_⟩
    · exact wordAt_write h23 (r := 0) (o := 208) (sz := 2288) (v := .lit 0) rfl (by native_decide) (by native_decide)
    · intro i hi; simp at hi
  have pbuf : BufEWAt v'.data.dmem (off (pA m) 24) 30 P.toList :=
    NativeRustcVm.Layout.BufEWAt.of_same T.point (wo23.sub (o := 24) (k := 728) (by native_decide)) (by native_decide)
  have point23 : EWsAt v'.data.dmem (off (pA m) 32) P.toList := by
    have hp := pbuf.2.2
    change EWsAt _ (off (off (pA m) 24) 8) P.toList at hp
    rw [off_off] at hp
    exact hp
  have sp23 : EWsAt v'.data.dmem (off (pA m) (32 + 24 * n)) suffix.toList :=
    terminalSlice (m := m) (xs := P) point23 n P.size
  have wc23 := bytes_blk wf23 h23 (by native_decide) (rs := [(0, 8), (208, 216)])
    (by native_decide) (j := 32) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (by simp [NativeRustcVm.length_wordBytes]) (dv ▸ cl0)
  have hb24 : exec b24 body = some (after b24 body, .cond cAl label_25) :=
    run_b24.trans (by rw [after_eq run_b24])
  refine ext_call hp c hext pc24.1 (pc24.2.trans (by rw [Nat.add_assoc]; rfl)) b24_in_code rfl
    hb24 (by native_decide) fr23 (j := 208) (by native_decide) (by native_decide)
    bp23 b0 p23 b23len sp23 (c.workSlice fr23 eStack startS fitS)
    (c.workLocApart startS fitS (o := 208) (l := 728) (by native_decide)) (by rw [List.length_nil, Nat.zero_add, hsl]; omega)
    fun u2 pc25 fr2 buf2 cs2 ke2 wo2 ts2 ↦ ?_
  have keep2 (r : Reg64) (hr : calleeSaved r = true) : reg u2.data r = reg u.data r := by
    rw [cs2 r hr, ← vkeep r hr]
    exact NativeRustcVmX64.Arrays.regs_eq_of (match_body frv) h23 (rs := calleeRegs) (by native_decide) r (mem_calleeRegs hr)
  have Live2 := terminal_after_call fr2 wo23 le23 ba23 fo23 hfold ke2 wo2
    ((keep2 .rbx rfl).trans I.residual) ((congrArg BitVec.toNat (keep2 .rbp rfl)).trans I.pointLen) (ts2 ts23)
    (by decide : 208 + 728 ≤ 80 ∨ 136 ≤ 208 ∧ 208 + 728 ≤ 936)
  have cl02 := ke2.word (by native_decide) (by native_decide) (by native_decide) wc23
  let r25 := (Host.addrOf (k + b25Offset + b25.length)).toBitVec
  let E25 := argEnv m u2.data 2256 24 [] (fun _ ↦ 0) r25
  have wf25 : E25.WF := c.wf0 fr2.frame.kept
  refine exec_at (infix_of b25_in_code (by simp [b25]) hp) run_b25 wf25 (fun _ _ ↦ rfl)
    (pc25.trans (by rw [Nat.add_assoc]; rfl)) (match_body fr2) fun u3 h25 pc26 ↦ ?_
  obtain ⟨fr25, wo25, le25, ba25, fo25, ts25⟩ := Live2.block c wf25 h25 (o := 0)
    (by native_decide) (by native_decide) hfold
  have cl03 := bytes_blk wf25 h25 (by native_decide) (rs := [(0, 8)]) (by native_decide)
    (j := 32) (by rw [NativeRustcVm.length_wordBytes]; native_decide) (by simp [NativeRustcVm.length_wordBytes]) cl02
  have buf3 : BufEWAt u3.data.dmem (loc m 208) 30 suffix.toList := by
    rw [List.nil_append] at buf2
    refine ⟨buf2.1, ?_, ?_⟩
    · exact bytes_blk wf25 h25 (by native_decide) (rs := [(0, 8)]) (by native_decide)
        (by rw [NativeRustcVm.length_wordBytes]; native_decide) (by simp [NativeRustcVm.length_wordBytes]) buf2.2.1
    · have hbytes := buf2.2.2
      rw [off_add] at hbytes ⊢
      exact bytes_blk wf25 h25 (by native_decide) (rs := [(0, 8)]) (by native_decide)
        (by rw [NativeRustcVm.length_ewsBytes, hsl]; omega) (by simp) hbytes
  have e25di : reg u3.data .rdi = loc m 208 := (h25.regs .rdi _ rfl).trans (eval_ptr0A 208)
  have e25dx : (reg u3.data .rdx).toNat = front.toList.length := by
    change (u3.data.regs.get64 .rdx).toNat = _
    rw [h25.regs .rdx _ rfl]
    change (reg u2.data .r14).toNat = _
    rw [keep2 .r14 rfl, n14, hpl]
  have e25si : reg u3.data .rsi = off (pA m) 32 := by
    change u3.data.regs.get64 .rsi = _
    rw [h25.regs .rsi _ rfl]
    change E25.load 0 2280 8 + 32#64 = _
    have he : E25.load 0 2280 8 = pA m := load_ofMachine rfl (c.arg_keep fr2.same (i := 2) (by native_decide))
    rw [he]
  have pbuf' : BufEWAt u3.data.dmem (off (pA m) 24) 30 P.toList :=
    NativeRustcVm.Layout.BufEWAt.of_same T.point (wo25.sub (o := 24) (k := 728) (by native_decide)) (by native_decide)
  have point25 : EWsAt u3.data.dmem (off (pA m) 32) P.toList := by
    have hp := pbuf'.2.2
    change EWsAt _ (off (off (pA m) 24) 8) P.toList at hp
    rw [off_off] at hp
    exact hp
  have hprefix : EWsAt u3.data.dmem (off (pA m) 32) front.toList := by
    have := terminalSlice (m := m) (xs := P) point25 0 n
    simpa only [Nat.mul_zero, Nat.add_zero] using this
  have hb26 : exec b26 body = some (after b26 body, .cond cAl label_25) :=
    run_b26.trans (by rw [after_eq run_b26])
  refine ext_call hp c hext pc26.1 (pc26.2.trans (by rw [Nat.add_assoc]; rfl)) b26_in_code rfl
    hb26 (by native_decide) fr25 (j := 208) (by native_decide) (by native_decide)
    e25di buf3 e25si e25dx hprefix (c.workSlice fr25 eStack (by decide : 32 < whirBytes) fitP)
    (c.workLocApart (by decide : 32 < whirBytes) fitP (o := 208) (l := 728) (by native_decide)) fit
    fun v4 pc27 fr4 buf4 cs4 ke4 wo4 ts4 ↦ ?_
  have keep4 (r : Reg64) (hr : calleeSaved r = true) : reg v4.data r = reg u.data r := by
    rw [cs4 r hr, ← keep2 r hr]
    exact NativeRustcVmX64.Arrays.regs_eq_of (match_body fr2) h25 (rs := calleeRegs) (by native_decide) r (mem_calleeRegs hr)
  refine cont v4 (pc27.trans (by rw [Nat.add_assoc]; rfl)) ⟨?_, ?_, ?_,
    (keep4 .r13 rfl).trans cl1, (keep4 .r12 rfl).trans cl2, (keep4 .r15 rfl).trans tailPtr⟩
  · exact terminal_after_call fr4 wo25 le25 ba25 fo25 hfold ke4 wo4
      ((keep4 .rbx rfl).trans I.residual) ((congrArg BitVec.toNat (keep4 .rbp rfl)).trans I.pointLen) (ts4 ts25)
      (by decide : 208 + 728 ≤ 80 ∨ 136 ≤ 208 ∧ 208 + 728 ≤ 936)
  · simpa only [rotated, Array.toList_append] using buf4
  · exact ke4.word (by native_decide) (by native_decide) (by native_decide) cl03

end NativeRustcVmX64.Whir.Levels.FL
