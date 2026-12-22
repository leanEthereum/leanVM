module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Layer
public import NativeRustcVm.Sumcheck.RoundPoly
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmX64.Sumcheck.Common

/-! The second sumcheck uses a copy of the preceding option's cubic payload. It writes
11 challenges; on success the code reads exactly three cubic values. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt tstateBytes off off_off)
open NativeRustcVm (EWAt EWsAt WordAt)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The spill words and outputs of the first sumcheck that the second part keeps. -/
structure BackLive (m : MachineData) (c : KeccakClaimW) (ch : EW) (pt : Array EW) (d : DataMem) : Prop where
  args : BackArgs m d
  mu : NativeRustcVm.BufEWAt d (backLoc m 2352) 16 (keccakInstanceWeights ch).toList
  kappa : EWAt d (backLoc m 288) (sumE (keccakInstanceWeights ch))
  point : EWsAt d (backLoc m 1368) pt.toList
  psz : pt.size = c.point.size
  cap : pt.size ≤ 30
  pointCount : WordAt d (backLoc m 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size))

/-- Plain sumcheck's claim and parameter state immediately before its call. -/
structure PlainIn (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt : Array EW) (v : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : BackLive m c ch pt d.dmem
  claim : EWAt d.dmem (backLoc m 336) v
  tapeReg : reg d .rbp = tA m
  slotsReg : reg d .rbx = backLoc m 2088

/-- The plain sumcheck's result before executing `read_scalars`. -/
structure PlainOut (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt lp : Array EW) (v : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : BackLive m c ch pt d.dmem
  locals : EWsAt d.dmem (backLoc m 2088) lp.toList
  lsz : lp.size = 11
  claim : EWAt d.dmem (backLoc m 584) v
  tapeReg : reg d .rbp = tA m

/-- Both sumchecks and the read succeeded, leaving the value to be checked in registers. -/
structure C4 (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt lp t : Array EW) (v : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : BackLive m c ch pt d.dmem
  locals : EWsAt d.dmem (backLoc m 2088) lp.toList
  lsz : lp.size = 11
  values : EWsAt d.dmem (backLoc m 216) t.toList
  tsz : t.size = 3
  v0 : reg d .r12 = v.c0.toBitVec
  v1 : reg d .r15 = v.c1.toBitVec
  v2 : reg d .r14 = v.c2.toBitVec

end

public section

variable {m : MachineData} {c : KeccakClaimW} {pt : Array EW} {ch : EW}

/-- The fixed frame slices that carry the first sumcheck through later calls. -/
theorem BackLive.keep {d d' : DataMem} (h : BackLive m c ch pt d)
    (hargs : FrSame m d d' 48 168) (hk : FrSame m d d' 288 24)
    (hp : FrSame m d d' 1368 720) (hm : FrSame m d d' 2352 392) : BackLive m c ch pt d' :=
  ⟨h.args.keep hargs (by native_decide) (by native_decide), hm.buf h.mu, hk.ew h.kappa,
    hp.ews h.point (by simpa using Nat.mul_le_mul_left 24 h.cap), h.psz, h.cap,
    (hargs.sub (o' := 120) (n' := 8) (by native_decide) (by native_decide)).word h.pointCount (by native_decide)⟩

/-- A frame slice is unchanged by a write to a disjoint local. -/
theorem keep_local (g : Geo m) {d d' : DataMem} {o n l v : Nat}
    (hs : SameOutside d d' (Local m o n)) (hon : o + n ≤ 3928) (hlv : l + v ≤ 3928)
    (hap : l + v ≤ o ∨ o + n ≤ l) : FrSame m d d' l v := by
  intro i hi
  have hw : Local m l v (backLoc m (l + i)) := by
    change InRange (backLoc m l) v (off (stackBelow m frameBytes) (l + i))
    rw [← off_off]
    exact NativeRustcVm.inRange_add hi (by omega)
  exact hs _ (back_miss g hlv hon hap hw)

/-- Three 64-bit words at consecutive offsets are the three limbs of a cubic element. -/
theorem back_ewAt {d : DataMem} {o : Nat} {x : EW}
    (h0 : WordAt d (backLoc m o) x.c0) (h1 : WordAt d (backLoc m (o + 8)) x.c1)
    (h2 : WordAt d (backLoc m (o + 16)) x.c2) : EWAt d (backLoc m o) x := by
  apply NativeRustcVm.ewAt_iff.mpr
  refine ⟨h0, ?_, ?_⟩
  · change WordAt d (off (backLoc m o) 8) x.c1
    rwa [off_off]
  · change WordAt d (off (backLoc m o) 16) x.c2
    rwa [off_off]

/-- `testb %al,%al` uses exactly the boolean specified by `read_scalars`. -/
theorem back_test_al [Labels] {d : MachineData} {env : Env} (hr : env.regs .rax = reg d .rax)
    {b : Bool} (h : OkAl d b) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval env = !b := by
  simp only [SBool.eval, Sym.eval, hr]
  rw [NativeRustcVmX64.Sumcheck.testAl_eq]
  unfold OkAl boolRet at h
  rw [h]
  cases b <;> rfl

end

public section

variable [Host] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {k : Nat} {pt lp : Array EW} {ch v : EW} {ss : TState} {d : MachineData}

/-- `b44` copies every limb before clearing the separate local challenge buffer. -/
theorem init_plain (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hms : Spec (Labels.label "memset") MemsetPre MemsetPost)
    (h : C3 m a c ch pt v ss d)
    (cont : ∀ d', PlainIn m a c ch pt v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b45Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b44Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  obtain ⟨hwf, hm0⟩ := back_got_env hpre hW h.body (l := "memset") (by simp)
    (ret := (Host.addrOf (k + b44Offset + b44.length)).toBitVec)
  refine h.body.blk (o' := 0) g hwf (blk hp b44_in_code (by simp [b44])) e44 (fun _ _ ↦ rfl)
    hm0 (by native_decide) (hex0 (by native_decide)) fun st hm hpc hb _ ↦ ?_
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h.value
  change WordAt d.dmem (off (backLoc m 584) 8) v.c1 at h1
  change WordAt d.dmem (off (backLoc m 584) 16) v.c2 at h2
  rw [off_off] at h1 h2
  have hc0 := back_store hm (o := 336) (v := .load 0 584 8) (by native_decide) (by native_decide)
  have hc1 := back_store hm (o := 344) (v := .load 0 592 8) (by native_decide) (by native_decide)
  have hc2 := back_store hm (o := 352) (v := .load 0 600 8) (by native_decide) (by native_decide)
  simp only [Sym.eval, back_load h0, back_load h1, back_load h2, UInt64.ofBitVec_toBitVec] at hc0 hc1 hc2
  have hv := back_ewAt hc0 hc1 hc2
  have hts := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
  have hrbp : reg st.data .rbp = tA m := (hm.regs .rbp _ rfl).trans h.tapeReg
  have hrbx : reg st.data .rbx = backLoc m 2088 := (hm.regs .rbx (.ptr 0 2088) rfl).trans rfl
  have hdi : reg st.data .rdi = backLoc m 2088 := (hm.regs .rdi (.ptr 0 2088) rfl).trans rfl
  have hdx : (reg st.data .rdx).toNat = 264 := congrArg BitVec.toNat (hm.regs .rdx (.lit 264) rfl)
  have hLive : BackLive m c ch pt d.dmem := ⟨h.args, h.mu, h.kappa, h.point, h.psz,
    by rw [h.psz]; exact (claimPt hpre h.body).1, h.pointCount⟩
  have hsBlock {o n : Nat} (hl : o + n ≤ 3928) (hs : missB o n _ = true) :=
    frSame_blk hwf hm (by native_decide) hl hs
  have hLive' := hLive.keep (hsBlock (by native_decide) (by native_decide))
    (hsBlock (by native_decide) (by native_decide)) (hsBlock (by native_decide) (by native_decide))
    (hsBlock (by native_decide) (by native_decide))
  refine back_memset hpre hW hms hpc hb (by native_decide) (by native_decide) hdi hdx fun d' hb' hsv hs ↦ ?_
  have hkeep {o n : Nat} (hl : o + n ≤ 3928) (ha : o + n ≤ 2088 ∨ 2352 ≤ o) :=
    keep_local g hs (by native_decide) hl ha
  exact cont d' ⟨hb', back_tape_local hpre (by native_decide) hsv.2 hs hts,
    hLive'.keep (hkeep (by native_decide) (by native_decide)) (hkeep (by native_decide) (by native_decide))
      (hkeep (by native_decide) (by native_decide)) (hkeep (by native_decide) (by native_decide)),
    (hkeep (o := 336) (n := 24) (by native_decide) (by native_decide)).ew hv,
    (hsv.1 .rbp rfl).trans hrbp, (hsv.1 .rbx rfl).trans hrbx⟩

/-- `b45` and `b46`: the plain sumcheck with count four and precisely eleven rounds. -/
theorem run_plain (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hspl : ∀ s x, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    (h : PlainIn m a c ch pt v ss d) (hrun : runL s c m = rest4 c ch pt v ss)
    (cont : ∀ lp v' s' d', PlainOut m a c ch pt lp v' s' d' → runL s c m = rest5 c ch pt lp v' s' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b47Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b45Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have hS := pre_stack hpre
  have hN : 3920 + sumcheckPlainStack ≤ verifyLayerStack := by native_decide
  refine back_block (o := 0) g hS h.body (blk hp b45_in_code (by simp [b45])) e45
    (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
  have hwf := wf0 hS h.body (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b45Offset + b45.length)).toBitVec)
  have hf {o n : Nat} (h1 : 8 ≤ o) (h2 : o + n ≤ 3928) : FrSame m d.dmem st.data.dmem o n := by
    refine frSame_blk hwf hm (by native_decide) h2 ?_
    simp [missB, h1]
  have hl := h.live.keep (hf (by native_decide) (by native_decide)) (hf (by native_decide) (by native_decide))
    (hf (by native_decide) (by native_decide)) (hf (by native_decide) (by native_decide))
  have hc := (hf (o := 336) (n := 24) (by native_decide) (by native_decide)).ew h.claim
  have ht := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
  have e0 : reg st.data .rdi = backLoc m 576 := (hm.regs .rdi (.ptr 0 576) rfl).trans rfl
  have e1 : reg st.data .rsi = tA m := (hm.regs .rsi _ rfl).trans h.tapeReg
  have e2 : reg st.data .rdx = backLoc m 336 := (hm.regs .rdx (.ptr 0 336) rfl).trans rfl
  have e3 : (reg st.data .rcx).toNat = 4 := congrArg BitVec.toNat (hm.regs .rcx (.lit 4) rfl)
  have e4 : reg st.data .r8 = backLoc m 2088 := (hm.regs .r8 _ rfl).trans h.slotsReg
  have e5 : (reg st.data .r9).toNat = 11 := congrArg BitVec.toNat (hm.regs .r9 (.lit 11) rfl)
  have hrbp : reg st.data .rbp = tA m := (hm.regs .rbp _ rfl).trans h.tapeReg
  have hpre' : SumcheckPlainPre a ss v st.data := by
    unfold SumcheckPlainPre SumcheckClaimOk
    rw [e0, e1, e2, e3, e4, e5]
    exact ⟨back_scOk hpre hb ht hN (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) e2, hc,
      back_out hpre hW hb hN (by native_decide) (by native_decide), back_apart g (by native_decide) (by native_decide) (by native_decide),
      back_apart g (by native_decide) (by native_decide) (by native_decide)⟩
  refine call_then hpc (hspl ss v) hpre' fun st' hpc' hsp' ⟨hout, hso, hsv⟩ ↦ ?_
  rw [e0, e1, e3, e4, e5] at hout
  rw [e0, e1, e2, e4, e5] at hso
  have hx : SameOutside st.data.dmem st'.data.dmem (fun q ↦
      InRange (stackBelow st.data sumcheckPlainStack) sumcheckPlainStack q ∨ ScWrites m 2088 11 336 q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ by
      rcases hq with hq | hq | hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))
      · exact .inl hq
  have hb' := sc_body hpre hb hN (by native_decide) (by native_decide) (by native_decide) (by native_decide) hsv hsp' hx
  have hk {o n : Nat} := sc_keep hpre hb hN (by native_decide) (by native_decide) hx (j := o) (l := n)
  have hl' := hl.keep (hk (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide))
    (hk (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide))
    (hk (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide))
    (hk (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide))
  change st'.pc = Host.addrOf (k + b46Offset) at hpc'
  refine back_at_pc hpc' (back_block (o := 8) g hS hb' (blk hp b46_in_code (by simp [b46])) e46
    (by native_decide) (by native_decide) fun st'' hm' hpc'' hb'' ↦ ?_)
  have hd : st''.data.dmem = st'.data.dmem := hm'.dmem_eq (wf0 hS hb') rfl
  have ht1 (w : UInt64) (hw : w = 0 ∨ w = 1) (ha : WordAt st'.data.dmem (backLoc m 576) w) :
      (envB m st'.data [] (fun _ ↦ 0) (Host.addrOf (k + b46Offset + b46.length)).toBitVec).load 0 576 1 =
        BitVec.ofNat 64 w.toNat := load1_of_tag hw ha
  simp only [PcOk, SBool.eval, Sym.eval] at hpc''
  cases hr : (sumcheckPlain v 4 11).run ss with
  | none =>
    rw [hr] at hout
    simp only [ht1 0 (.inl rfl) hout.1] at hpc''
    change st''.pc = Labels.label ".LVerifyLayer_39" at hpc''
    have he : runL s c m = none := by rw [hrun, rest4]; change ((sumcheckPlain v 4 11).run ss).bind _ = _; rw [hr]; rfl
    exact back_at_pc (hpc''.trans (hp.label label_39_at)) (exit39 hp hpre hW hb'' he)
  | some out =>
    obtain ⟨⟨lp, v'⟩, s'⟩ := out
    rw [hr] at hout
    simp only [ht1 1 (.inr rfl) hout.1.1] at hpc''
    change st''.pc = Host.addrOf (k + b47Offset) at hpc''
    have hn := NativeRustcVmX64.Bus.Gkr.sumcheckFn_size v 4 (fun _ ↦ none) 11
      (by rw [NativeRustcVm.Sumcheck.sumcheckFn_none]; exact hr)
    have he : runL s c m = rest5 c ch pt lp v' s' := by
      rw [hrun, rest4]; change ((sumcheckPlain v 4 11).run ss).bind _ = _; rw [hr]; rfl
    have hv : EWAt st'.data.dmem (off (backLoc m 576) 8) v' := hout.1.2
    rw [off_off] at hv
    exact back_at_pc hpc'' (cont lp v' s' st''.data ⟨hb'',
      by rw [hd]; exact hout.2.2 _ _ rfl, by rwa [hd],
      by rw [hd]; exact hout.2.1 _ _ _ rfl, hn, by rwa [hd],
      (hm'.regs .rbp _ rfl).trans ((hsv.1 .rbp rfl).trans hrbp)⟩ he)

/-- `b47` and `b48` read the three cubic values and reject on a short transcript. -/
theorem read_three (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (h : PlainOut m a c ch pt lp v ss d) (hrun : runL s c m = rest5 c ch pt lp v ss)
    (cont : ∀ t s' d', C4 m a c ch pt lp t v s' d' →
      runL s c m = (if checkB c (sumE (keccakInstanceWeights ch)) lp t v then rest6 ch pt lp t s' else none) →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b49Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b47Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have hS := pre_stack hpre
  have hN : 3920 + readScalarsStack ≤ verifyLayerStack := by native_decide
  refine back_block (o := 0) g hS h.body (blk hp b47_in_code (by simp [b47])) e47
    (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
  have hwf := wf0 hS h.body (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b47Offset + b47.length)).toBitVec)
  have hf {o n : Nat} (h1 : o + n ≤ 3928) (hr : missB o n _ = true) :=
    frSame_blk hwf hm (by native_decide) h1 hr
  have hl := h.live.keep (hf (by native_decide) (by native_decide)) (hf (by native_decide) (by native_decide))
    (hf (by native_decide) (by native_decide)) (hf (by native_decide) (by native_decide))
  have hloc := (hf (o := 2088) (n := 264) (by native_decide) (by native_decide)).ews h.locals
    (by simp [h.lsz])
  have ht := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
  obtain ⟨hv0, hv1, hv2⟩ := NativeRustcVm.ewAt_iff.mp h.claim
  change WordAt d.dmem (off (backLoc m 584) 8) v.c1 at hv1
  change WordAt d.dmem (off (backLoc m 584) 16) v.c2 at hv2
  rw [off_off] at hv1 hv2
  have hv0' : reg st.data .r12 = v.c0.toBitVec := (hm.regs .r12 (.load 0 584 8) rfl).trans (back_load hv0)
  have hv1' : reg st.data .r15 = v.c1.toBitVec := (hm.regs .r15 (.load 0 592 8) rfl).trans (back_load hv1)
  have hv2' : reg st.data .r14 = v.c2.toBitVec := (hm.regs .r14 (.load 0 600 8) rfl).trans (back_load hv2)
  have e0 : reg st.data .rdi = tA m := (hm.regs .rdi _ rfl).trans h.tapeReg
  have e1 : reg st.data .rsi = backLoc m 216 := (hm.regs .rsi (.ptr 0 216) rfl).trans rfl
  have e2 : (reg st.data .rdx).toNat = 3 := congrArg BitVec.toNat (hm.regs .rdx (.lit 3) rfl)
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hat := hb.at_ hpre hW (by native_decide)
  have hgot : GotAt st.data readScalarsStack [(tA m, tstateBytes), (a.addr, a.size),
      (backLoc m 216, 72), (rcAddr, 192)] ["memcpy"] := by
    have hs : (["memcpy"] : List Label).Sublist ["memcpy", "memset"] := by native_decide
    apply GotAt.symbols (hs := hs)
    apply hb.got hpre hW (by native_decide) (by native_decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨(tA m, tstateBytes), by simp [gotAreas], le_rfl, le_rfl⟩
    · exact ⟨(a.addr, a.size), by simp [gotAreas], le_rfl, le_rfl⟩
    · have hsb : (stackBelow m 5240).toNat = (rspOf m).toNat - 5240 := g.sbN
      have hf := g.fa (o := 216) (by native_decide)
      have hn := g.hN
      refine ⟨_, List.mem_cons_self, ?_, ?_⟩ <;> simp only [stack_eq, hsb, hf] <;> omega
    · exact ⟨(rcAddr, 192), by simp [gotAreas], le_rfl, le_rfl⟩
  have hpre' : ReadScalarsPre a ss st.data := by
    unfold ReadScalarsPre
    rw [e0, e1, e2]
    exact ⟨cx.stackOk hat hN, cx.rcAt hat hN, ht, cx.tstateOk hat hN,
      back_out hpre hW hb hN (by native_decide) (by native_decide), hgot⟩
  refine call_then hpc (hrs ss) hpre' fun st' hpc' hsp' ⟨hok, hxs, hts, hso, hsv⟩ ↦ ?_
  rw [e2] at hok hxs hts hso
  rw [e1] at hxs hso
  rw [e0] at hts hso
  have hx : SameOutside st.data.dmem st'.data.dmem (fun q ↦
      InRange (stackBelow st.data readScalarsStack) readScalarsStack q ∨
        Local m 216 72 q ∨ InRange (tA m) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
      · exact .inl hq
  have hb' := hb.backCall hpre hW hN hsv hsp' hx fun _ hq ↦ hq.elim
    (fun hq ↦ .inr (back_sub g (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) hq))
    (fun hq ↦ .inl (.inl hq))
  have hk {o n : Nat} (ho : 8 ≤ o) (hl : o + n ≤ 3920) (hd : o + n ≤ 216 ∨ 288 ≤ o) :
      FrSame m st.data.dmem st'.data.dmem o n :=
    frSame_call g hb (by native_decide) hx ho (by omega) fun q hq hq' ↦ hq.elim
      (back_miss g (by omega) (by native_decide) hd hq')
      (fun ht ↦ (cx.stack_not_t (back_stack hpre hl hq')).1 ht)
  have hl' := hl.keep (hk (by native_decide) (by native_decide) (by native_decide)) (hk (by native_decide) (by native_decide) (by native_decide))
    (hk (by native_decide) (by native_decide) (by native_decide)) (hk (by native_decide) (by native_decide) (by native_decide))
  have hlp := (hk (o := 2088) (n := 264) (by native_decide) (by native_decide) (by native_decide)).ews hloc (by simp [h.lsz])
  change st'.pc = Host.addrOf (k + b48Offset) at hpc'
  refine back_at_pc hpc' (back_block (o := 8) g hS hb' (blk hp b48_in_code (by simp [b48])) e48
    (by native_decide) (by native_decide) fun st'' hm' hpc'' hb'' ↦ ?_)
  simp only [PcOk] at hpc''
  rw [back_test_al rfl hok] at hpc''
  have hd : st''.data.dmem = st'.data.dmem := hm'.dmem_eq (wf0 hS hb') rfl
  cases hr : (readScalars 3).run ss with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc''
    have he : runL s c m = none := by rw [hrun, rest5, hr]; rfl
    exact back_at_pc (hpc''.trans (hp.label label_39_at)) (exit39 hp hpre hW hb'' he)
  | some p =>
    obtain ⟨t, s'⟩ := p
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc''
    change st''.pc = Host.addrOf (k + b49Offset) at hpc''
    rw [hr] at hts hxs
    have he : runL s c m =
        (if checkB c (sumE (keccakInstanceWeights ch)) lp t v then rest6 ch pt lp t s' else none) := by
      rw [hrun, rest5, hr]; rfl
    exact back_at_pc hpc'' (cont t s' st''.data ⟨hb'', by rw [hd]; exact hts _ _ rfl, by rwa [hd],
      by rwa [hd], h.lsz, by rw [hd]; exact hxs _ _ rfl,
      NativeRustcVm.Sumcheck.readScalars_size hr,
      (hm'.regs .r12 _ rfl).trans ((hsv.1 .r12 rfl).trans hv0'),
      (hm'.regs .r15 _ rfl).trans ((hsv.1 .r15 rfl).trans hv1'),
      (hm'.regs .r14 _ rfl).trans ((hsv.1 .r14 rfl).trans hv2')⟩ he)

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
