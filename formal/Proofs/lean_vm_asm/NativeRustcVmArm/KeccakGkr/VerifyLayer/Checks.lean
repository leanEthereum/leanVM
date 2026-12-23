module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Calls
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfVerifyLayer.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVm.Sumcheck.Model

/-! Native fixed-degree equality and plain sumchecks use the same local result option. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region EWAt EWsAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)

public section

variable [Host] {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

omit [Host] in
/-- Separation between two locals follows from their offsets. -/
theorem locals_apart [Labels] (h : VerifyLayerPre a s c m0) {o n p l : Nat}
    (ho : o + n ≤ frameBytes) (hp : p + l ≤ frameBytes) (hs : o + n ≤ p ∨ p + l ≤ o) :
    Apart (loc m0 o) n (loc m0 p) l := by
  have cx := ctx h
  unfold Apart
  have h₁ : (loc m0 o).toNat = m0.regs.SP.toNat - frameBytes + o := cx.frame_toNat (by omega)
  have h₂ : (loc m0 p).toNat = m0.regs.SP.toNat - frameBytes + p := cx.frame_toNat (by omega)
  rw [h₁, h₂]
  omega

/-- Build the common proof obligations for three disjoint local buffers. -/
theorem sumcheck_local (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    {s₁ : TState} (ht : TStateAt m.dmem (tA m0) a s₁) {v : EW} {n N o p cl count : Nat}
    (hn : frameBytes + N ≤ verifyLayerStack) (ho : o + 32 ≤ frameBytes)
    (hp : p + 24 * n ≤ frameBytes) (hc : cl + 24 ≤ frameBytes)
    (hop : o + 32 ≤ p ∨ p + 24 * n ≤ o) (hco : cl + 24 ≤ o ∨ o + 32 ≤ cl)
    (hcp : cl + 24 ≤ p ∨ p + 24 * n ≤ cl) (hcount : 2 ≤ count ∧ count ≤ maxCount)
    (hcl : m.regs.X2.toBitVec = loc m0 cl) (hv : EWAt m.dmem (loc m0 cl) v) :
    SumcheckOk a s₁ v m (tA m0) (loc m0 o) (loc m0 p) count n N := by
  have cx := ctx h
  have ha := hb.at_ h
  unfold SumcheckOk
  rw [hcl]
  exact ⟨cx.stackOk ha hn, cx.rcAt ha hn, ht, cx.tstateOk ha hn, hcount.1, hcount.2,
    cx.outOk ha hn ho, cx.outOk ha hn hp, locals_apart h ho hp hop, hv,
    cx.outOk ha hn hc, locals_apart h hc ho hco, locals_apart h hc hp hcp⟩

omit [Host] in
/-- A local lying in an encompassing range of the frame. -/
theorem local_sub [Labels] (h : VerifyLayerPre a s c m0) {o p l N : Nat} {q : BitVec 64}
    (hle : o ≤ p) (hbig : p + l ≤ o + N) (hn : o + N ≤ frameBytes)
    (hq : InRange (loc m0 p) l q) : InRange (loc m0 o) N q := by
  have he : loc m0 p = loc m0 o + BitVec.ofNat 64 (p - o) := by
    rw [loc, loc, NativeRustcVm.addr_add_add, Nat.add_sub_of_le hle]
  rw [he] at hq
  exact range_sub ((ctx h).noWrap_frame hn) (by omega) hq

/-- Normalize the write footprint of either sumcheck to its calling frame. -/
theorem sumcheck_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    {N o p cl n lo sz : Nat} (hN : frameBytes + N ≤ verifyLayerStack) (hlo : lo + sz ≤ localBytes)
    (ho : lo ≤ o ∧ o + 32 ≤ lo + sz) (hp : lo ≤ p ∧ p + 24 * n ≤ lo + sz)
    (hc : lo ≤ cl ∧ cl + 24 ≤ lo + sz)
    (hx : st.data.regs.X0.toBitVec = loc m0 o) (ht : st.data.regs.X1.toBitVec = tA m0)
    (hcl : st.data.regs.X2.toBitVec = loc m0 cl)
    {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hs : Spec (Labels.label l) P Q) {next : Int64}
    (hpc : st.pc = Labels.label l ∧ retOf st.data = next) (hP : P st.data)
    (hf : ∀ m', Q st.data m' → SumcheckFrame st.data m' (loc m0 p) n N)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → Q st.data m' →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data N) N q ∨
        InRange (loc m0 lo) sz q ∨ InRange (tA m0) tstateBytes q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hl : lo + sz ≤ frameBytes := hlo.trans (by native_decide)
  refine call_foot h hb hN hlo
    (X := fun q ↦ InRange (loc m0 lo) sz q ∨ InRange (tA m0) tstateBytes q)
    (fun _ hw ↦ hw.elim Or.inr fun ht' ↦ .inl (.inl ht')) hs hpc hP (fun m' hq ↦ ?_) cont
  obtain ⟨hm, hsv⟩ := hf m' hq
  rw [hx, ht, hcl] at hm
  refine ⟨NativeRustcVm.SameOutside.mono hm (fun q hw ↦ ?_), hsv⟩
  rcases hw with hu | hu | hu | hu | hu
  · exact .inr (.inl (local_sub h ho.1 ho.2 hl hu))
  · exact .inr (.inl (local_sub h hp.1 hp.2 hl hu))
  · exact .inr (.inl (local_sub h hc.1 hc.2 hl hu))
  · exact .inr (.inr hu)
  · exact .inl hu

open NativeRustcVm.Sumcheck (sumcheckFn_getElem?)

/-- The fixed equality-mode call really runs degree three, using the old point in X3/X4,
not the generic degree argument ABI. -/
theorem equality_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    {s₁ : TState} {v : EW} {pt : Array EW} (hn : pt.size ≤ 30)
    (ht : TStateAt st.data.dmem (tA m0) a s₁) (hv : EWAt st.data.dmem (loc m0 2488) v)
    (hx0 : st.data.regs.X0.toBitVec = loc m0 2824) (hx1 : st.data.regs.X1.toBitVec = tA m0)
    (hx2 : st.data.regs.X2.toBitVec = loc m0 2488) (hx4 : st.data.regs.X4.toNat = pt.size)
    (hx5 : st.data.regs.X5.toBitVec = loc m0 1744) (hx6 : st.data.regs.X6.toNat = pt.size)
    (hpt : SumcheckPointOk st.data st.data.regs.X3.toBitVec (tA m0) (loc m0 1744) pt pt.size sumcheckLayerStack)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a s₁ v pt) (SumcheckLayerPost a s₁ v pt)) {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' →
      SumcheckOut m'.dmem (tA m0) a (loc m0 2824) (loc m0 1744)
        ((sumcheck v 3 (pt.map some)).run s₁) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m'.dmem (fun q ↦
        InRange (stackBelow st.data sumcheckLayerStack) sumcheckLayerStack q ∨
        InRange (loc m0 1744) 1112 q ∨ InRange (tA m0) tstateBytes q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hN : frameBytes + sumcheckLayerStack ≤ verifyLayerStack := by native_decide
  have hsz : 1744 + 24 * pt.size ≤ 2464 := by omega
  have hpre : SumcheckLayerPre a s₁ v pt st.data := by
    unfold SumcheckLayerPre
    rw [hx0, hx1, hx4, hx5, hx6]
    exact ⟨sumcheck_local h hb ht (o := 2824) (p := 1744) (cl := 2488) hN (by native_decide)
      (hsz.trans (by native_decide)) (by native_decide) (.inr (hsz.trans (by native_decide))) (by native_decide)
      (.inr (hsz.trans (by native_decide))) (by native_decide) hx2 hv, rfl, hpt⟩
  refine sumcheck_call h hb (N := sumcheckLayerStack) (n := pt.size) (lo := 1744) (sz := 1112)
    hN (by native_decide) (by native_decide) ⟨by native_decide, hsz.trans (by native_decide)⟩ (by native_decide) hx0 hx1 hx2 hs hpc hpre
    (fun m' hq ↦ ?_) fun m' hb' hq hg hm ↦ ?_
  · have hf := hq.2
    rw [hx5, hx6] at hf
    exact hf
  · have hq := hq.1
    rw [hx0, hx1, hx5, hx6, sumcheckFn_getElem?] at hq
    exact cont m' hb' hq hg hm

/-- The local equality reduction uses 11 rounds of the plain degree-four call. -/
theorem plain_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    {s₁ : TState} {v : EW}
    (ht : TStateAt st.data.dmem (tA m0) a s₁) (hv : EWAt st.data.dmem (loc m0 2464) v)
    (hx0 : st.data.regs.X0.toBitVec = loc m0 2824) (hx1 : st.data.regs.X1.toBitVec = tA m0)
    (hx2 : st.data.regs.X2.toBitVec = loc m0 2464) (hx3 : st.data.regs.X3.toNat = 4)
    (hx4 : st.data.regs.X4.toBitVec = loc m0 2488) (hx5 : st.data.regs.X5.toNat = 11)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s₁ v) (SumcheckPlainPost a s₁ v)) {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' →
      SumcheckOut m'.dmem (tA m0) a (loc m0 2824) (loc m0 2488) ((sumcheckPlain v 4 11).run s₁) →
      SameOutside st.data.dmem m'.dmem (fun q ↦
        InRange (stackBelow st.data sumcheckPlainStack) sumcheckPlainStack q ∨
        InRange (loc m0 2464) 392 q ∨ InRange (tA m0) tstateBytes q) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hN : frameBytes + sumcheckPlainStack ≤ verifyLayerStack := by native_decide
  have hpre : SumcheckPlainPre a s₁ v st.data := by
    unfold SumcheckPlainPre
    rw [hx0, hx1, hx3, hx4, hx5]
    exact sumcheck_local h hb ht (o := 2824) (p := 2488) (cl := 2464) hN
      (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) hx2 hv
  refine sumcheck_call h hb (N := sumcheckPlainStack) (n := 11) (p := 2488) (lo := 2464) (sz := 392)
    hN (by native_decide) (by native_decide) (by native_decide) (by native_decide) hx0 hx1 hx2 hs hpc hpre
    (fun m' hq ↦ ?_) fun m' hb' hq hg hm ↦ ?_
  · have hf := hq.2
    rw [hx4, hx5] at hf
    exact hf
  · have hq := hq.1
    rw [hx0, hx1, hx3, hx4, hx5] at hq
    exact cont m' hb' hq hm hg
open NativeRustcVmArm.Vm.VerifyLayer

/-- The equality-mode result is decoded from the 64-bit option tag before its payload is read. -/
theorem equality_run {k : Nat} (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {ch v : EW} {s₁ : TState}
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a s₁ v c.point) (SumcheckLayerPost a s₁ v c.point))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b37Offset)) (hb : Body m0 st.data)
    (hv : EWAt st.data.dmem (loc m0 2488) v) (ht : TStateAt st.data.dmem (tA m0) a s₁)
    (hx20 : (st.data.regs.getXReg .X20).toBitVec = tA m0)
    (hx27 : (st.data.regs.getXReg .X27).toNat = c.point.size) (hn : c.point.size ≤ 30)
    (hpt : ∀ m : MachineData, Body m0 m →
      m.dmem = st.data.dmem → m.regs.X2.toBitVec = loc m0 2488 →
      m.regs.X3 = st.data.regs.getXReg .X29 →
      SumcheckPointOk m m.regs.X3.toBitVec (tA m0) (loc m0 1744) c.point c.point.size sumcheckLayerStack)
    (hrun : runL s c m0 = ((sumcheck v 3 (c.point.map some)).run s₁).bind
      fun r ↦ rest4 c ch r.1.1 r.1.2 r.2)
    (cont : ∀ st' xs cl ts, st'.pc = Host.addrOf (k + b39Offset) → Body m0 st'.data →
      EWAt st'.data.dmem (loc m0 2832) cl → EWsAt st'.data.dmem (loc m0 1744) xs.toList →
      TStateAt st'.data.dmem (tA m0) a ts →
      (sumcheck v 3 (c.point.map some)).run s₁ = some ((xs, cl), ts) →
      (∀ r ∈ ([.X19, .X20, .X25, .X27, .X29] : List XReg), st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem st'.data.dmem (fun q ↦
        InRange (base m0 (frameBytes + sumcheckLayerStack)) sumcheckLayerStack q ∨
        InRange (loc m0 1744) 1112 q ∨ InRange (tA m0) tstateBytes q) →
      Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  refine block h hb (blk hp b37_in_code (by simp [b37])) e37 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wf_fr h hb) rfl
  have h0 : st1.data.regs.X0.toBitVec = loc m0 2824 := hm1.regs .X0 (.ptr 0 2824) rfl
  have h1 : st1.data.regs.X1.toBitVec = tA m0 := (hm1.regs .X1 (.reg .X20) rfl).trans hx20
  have h2 : st1.data.regs.X2.toBitVec = loc m0 2488 := hm1.regs .X2 (.ptr 0 2488) rfl
  have h3 : st1.data.regs.X3 = st.data.regs.getXReg .X29 := Bus.Gkr.reg_of hm1 (r := .X3) (r' := .X29) rfl
  have h4 : st1.data.regs.X4.toNat = c.point.size :=
    (congrArg BitVec.toNat (hm1.regs .X4 (.reg .X27) rfl)).trans hx27
  have h5 : st1.data.regs.X5.toBitVec = loc m0 1744 := hm1.regs .X5 (.ptr 0 1744) rfl
  have h6 : st1.data.regs.X6.toNat = c.point.size :=
    (congrArg BitVec.toNat (hm1.regs .X6 (.reg .X27) rfl)).trans hx27
  refine equality_call h hb1 hn (hd1.symm ▸ ht) (hd1.symm ▸ hv) h0 h1 h2 h4 h5 h6
    (hpt st1.data hb1 hd1 h2 h3) hs (next := Host.addrOf (k + b38Offset))
    (by simpa only [PcOk, Nat.add_assoc, b37_next] using hc1) fun m2 hb2 hout hg hmem ↦ ?_
  refine block h hb2 (blk hp b38_in_code (by simp [b38])) e38 rfl rfl (by native_decide)
    fun st2 hb3 hm2 hc2 ↦ ?_
  have hd2 : st2.data.dmem = m2.dmem := hm2.dmem_eq (wf_fr h hb2) rfl
  have hbr := branch_at hc2
  let r := (sumcheck v 3 (c.point.map some)).run s₁
  have he : Labels.label label_36 = Host.addrOf (k + b75Offset) := hp.label (j := b75Offset) label_36_at
  have loadTag {word : UInt64} (hw : NativeRustcVm.WordAt m2.dmem (loc m0 2824) word) :
      (Env.ofMachine m2 [(base m0 frameBytes, frameBytes)]).load 0 2824 8 = word.toBitVec :=
    load_word hw
  cases hr : r with
  | none =>
    have ht0 : NativeRustcVm.WordAt m2.dmem (loc m0 2824) 0 := by
      have hd : (sumcheck v 3 (c.point.map some)).run s₁ = none := hr
      have hh := hout.1
      rw [hd] at hh
      exact hh
    have hpc' := hbr.1 (by simp only [SBool.eval, Sym.eval, loadTag ht0]; native_decide)
    have hnil : runL s c m0 = none := by rw [hrun, show (sumcheck v 3 (c.point.map some)).run s₁ = none from hr]; rfl
    exact reject hp h (hpc'.trans he) hb3 hnil
  | some out =>
    obtain ⟨⟨xs, cl⟩, ts⟩ := out
    have hr' : (sumcheck v 3 (c.point.map some)).run s₁ = some ((xs, cl), ts) := hr
    have ht1 : NativeRustcVm.WordAt m2.dmem (loc m0 2824) 1 ∧ EWAt m2.dmem (loc m0 2832) cl := by
      have hh := hout.1
      rw [hr'] at hh
      simpa only [Option.map_some, NativeRustcVm.Transcript.OptEWAt, NativeRustcVm.Transcript.off,
        loc, NativeRustcVm.addr_add_add] using hh
    have hpc' : st2.pc = Host.addrOf (k + b39Offset) := by
      have hh := hbr.2 (by simp only [SBool.eval, Sym.eval, loadTag ht1.1]; native_decide)
      simpa only [Nat.add_assoc, b38_next] using hh
    refine cont st2 xs cl ts hpc' hb3 (hd2.symm ▸ ht1.2) (hd2.symm ▸ hout.2.1 xs cl ts hr')
      (hd2.symm ▸ hout.2.2 (xs, cl) ts hr') hr' ?_ ?_
    · intro r' hrr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrr
      rcases hrr with rfl | rfl | rfl | rfl | rfl <;>
        exact (Bus.Gkr.reg_of hm2 rfl).trans ((hg _ rfl).trans (Bus.Gkr.reg_of hm1 rfl))
    · rw [hd2, ← hd1]
      have hsp := stackBelow_eq hb1.sp ((show frameBytes + sumcheckLayerStack ≤ verifyLayerStack by native_decide).trans h.1.2.1)
      rwa [hsp] at hmem

/-- The native plain step copies the previous option's payload, clears the 11 slots, and calls
the four-coefficient sumcheck. A zero result tag rejects. -/
theorem plain_run {k : Nat} (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {ch v : EW} {pt : Array EW} {s₁ : TState}
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s₁ v) (SumcheckPlainPost a s₁ v))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b39Offset)) (hb : Body m0 st.data)
    (hv : EWAt st.data.dmem (loc m0 2832) v) (ht : TStateAt st.data.dmem (tA m0) a s₁)
    (hx20 : (st.data.regs.getXReg .X20).toBitVec = tA m0)
    (hrun : runL s c m0 = rest4 c ch pt v s₁)
    (cont : ∀ st' lp cl ts, st'.pc = Host.addrOf (k + b42Offset) → Body m0 st'.data →
      EWAt st'.data.dmem (loc m0 2832) cl → EWsAt st'.data.dmem (loc m0 2488) lp.toList →
      TStateAt st'.data.dmem (tA m0) a ts →
      (sumcheckPlain v 4 11).run s₁ = some ((lp, cl), ts) →
      NativeRustcVm.Layout.Same st.data.dmem st'.data.dmem (loc m0 0) 2464 →
      NativeRustcVm.Layout.Same st.data.dmem st'.data.dmem (loc m0 3736) 24 →
      BeforeLocal m0 st.data.dmem st'.data.dmem →
      (∀ r ∈ ([.X19, .X20, .X25, .X27] : List XReg), st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hfr := (Bus.frame_mapped h.1 bounds_frame).2
  have hC := ctx h
  have hF := bounds_frame.trans h.1.2.1
  refine block h hb (blk hp b39_in_code (by simp [b39])) e39 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hwf := wf_fr h hb
  have ht1 : TStateAt st1.data.dmem (tA m0) a s₁ :=
    ht.frame (hm1.kept hwf) (fun _ hw ↦ Bus.Gkr.frame_not_tstate hC hw)
      (NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun _ hw ↦
        Bus.Written.inRange (r := 0) rfl hfr (by native_decide) hw)
  have hv1 : EWAt st1.data.dmem (loc m0 2464) v := by
    rw [NativeRustcVm.ewAt_iff] at hv ⊢
    have ld0 : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2832 8 = v.c0.toBitVec :=
      load_word hv.1
    have ld1 : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2840 8 = v.c1.toBitVec :=
      load_word (env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) (r := 0) (off := 2840)
        ((NativeRustcVm.addr_add_add (base m0 frameBytes) 2832 8) ▸ hv.2.1)
    have ld2 : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2848 8 = v.c2.toBitVec :=
      load_word (env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) (r := 0) (off := 2848)
        ((NativeRustcVm.addr_add_add (base m0 frameBytes) 2832 16) ▸ hv.2.2)
    have hv0 := Bus.wordAt_write hm1 (r := 0) (o := 2464) (sz := frameBytes)
      rfl (by native_decide) (v := .load 0 2832 8) (by native_decide)
    have hv1 := Bus.wordAt_write hm1 (r := 0) (o := 2472) (sz := frameBytes)
      rfl (by native_decide) (v := .load 0 2840 8) (by native_decide)
    have hv2 := Bus.wordAt_write hm1 (r := 0) (o := 2480) (sz := frameBytes)
      rfl (by native_decide) (v := .load 0 2848 8) (by native_decide)
    rw [Sym.eval, ld0, UInt64.ofBitVec_toBitVec] at hv0
    rw [Sym.eval, ld1, UInt64.ofBitVec_toBitVec] at hv1
    rw [Sym.eval, ld2, UInt64.ofBitVec_toBitVec] at hv2
    exact ⟨hv0, (NativeRustcVm.addr_add_add (base m0 frameBytes) 2464 8).symm ▸ hv1,
      (NativeRustcVm.addr_add_add (base m0 frameBytes) 2464 16).symm ▸ hv2⟩
  have h0 : st1.data.regs.X0.toBitVec = loc m0 2488 := hm1.regs .X0 (.ptr 0 2488) rfl
  have h2 : st1.data.regs.X2.toNat = 264 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 264) rfl)
  refine zero_call h hb1 hz (o := 2488) (n := 264) (by native_decide) (next := Host.addrOf (k + b40Offset))
    (by simpa only [PcOk, Nat.add_assoc, b39_next] using hc1) h0 h2 fun m2 hb2 hg hk hmem ↦ ?_
  have ht2 : TStateAt m2.dmem (tA m0) a s₁ := ht1.frame hk (fun _ hw ↦
    Bus.Gkr.frame_not_tstate hC (range_sub hfr (show 2488 + 264 ≤ frameBytes by native_decide) hw)) hmem
  have hv2 : EWAt m2.dmem (loc m0 2464) v :=
    NativeRustcVm.BytesAt.of_sameOutside hv1 hmem fun j hj hw ↦ by
      rw [NativeRustcVm.length_ewBytes] at hj
      rw [NativeRustcVm.addr_add_add] at hw
      exact Bus.Gkr.not_loc hF (show 2488 + 264 ≤ frameBytes by native_decide)
        (by unfold frameBytes; omega) (.inl (by omega)) hw
  refine block h hb2 (blk hp b40_in_code (by simp [b40])) e40 rfl rfl (by native_decide)
    fun st2 hb3 hm2 hc2 ↦ ?_
  have hdm2 : st2.data.dmem = m2.dmem := hm2.dmem_eq (wf_fr h hb2) rfl
  have h0' : st2.data.regs.X0.toBitVec = loc m0 2824 := hm2.regs .X0 (.ptr 0 2824) rfl
  have h1' : st2.data.regs.X1.toBitVec = tA m0 := by
    show (st2.data.regs.getXReg .X1).toBitVec = tA m0
    rw [Bus.Gkr.reg_of hm2 (r := .X1) (r' := .X20) rfl, hg .X20 rfl, Bus.Gkr.reg_of hm1 (r' := .X20) rfl]
    exact hx20
  have h2' : st2.data.regs.X2.toBitVec = loc m0 2464 := hm2.regs .X2 (.ptr 0 2464) rfl
  have h3' : st2.data.regs.X3.toNat = 4 := congrArg BitVec.toNat (hm2.regs .X3 (.lit 4) rfl)
  have h4' : st2.data.regs.X4.toBitVec = loc m0 2488 := hm2.regs .X4 (.ptr 0 2488) rfl
  have h5' : st2.data.regs.X5.toNat = 11 := congrArg BitVec.toNat (hm2.regs .X5 (.lit 11) rfl)
  refine plain_call h hb3 (hdm2.symm ▸ ht2) (hdm2.symm ▸ hv2) h0' h1' h2' h3' h4' h5' hs
    (next := Host.addrOf (k + b41Offset)) (by simpa only [PcOk, Nat.add_assoc, b40_next] using hc2)
    fun m3 hb4 hout hmem3 hg3 ↦ ?_
  refine block h hb4 (blk hp b41_in_code (by simp [b41])) e41 rfl rfl (by native_decide)
    fun st3 hb5 hm3 hc3 ↦ ?_
  have hd3 : st3.data.dmem = m3.dmem := hm3.dmem_eq (wf_fr h hb4) rfl
  have hbr := branch_at hc3
  let r := (sumcheckPlain v 4 11).run s₁
  have loadTag {word : UInt64} (hword : word = 0 ∨ word = 1)
      (hw : NativeRustcVm.WordAt m3.dmem (loc m0 2824) word) :
      (Env.ofMachine m3 [(base m0 frameBytes, frameBytes)]).load 0 2824 4 = BitVec.ofNat 64 word.toNat :=
    NativeRustcVmArm.Transcript.load4_of_tag hword hw
  cases hr : r with
  | none =>
    have ht0 : NativeRustcVm.WordAt m3.dmem (loc m0 2824) 0 := by
      have hh := hout.1
      rw [show (sumcheckPlain v 4 11).run s₁ = none from hr] at hh
      exact hh
    have hpc' := hbr.1 (by simp only [SBool.eval, Sym.eval, loadTag (.inl rfl) ht0]; native_decide)
    have he : Labels.label label_36 = Host.addrOf (k + b75Offset) := hp.label (j := b75Offset) label_36_at
    have hnil : runL s c m0 = none := by
      rw [hrun, rest4, show LeanVM.Protocol.Verifier.keccakLocalBits = 11 from rfl,
        show (sumcheckPlain v 4 11).run s₁ = none from hr]
      rfl
    exact reject hp h (hpc'.trans he) hb5 hnil
  | some out =>
    obtain ⟨⟨lp, cl⟩, ts⟩ := out
    have hr' : (sumcheckPlain v 4 11).run s₁ = some ((lp, cl), ts) := hr
    have ht1 : NativeRustcVm.WordAt m3.dmem (loc m0 2824) 1 ∧ EWAt m3.dmem (loc m0 2832) cl := by
      have hh := hout.1
      rw [hr'] at hh
      simpa only [Option.map_some, NativeRustcVm.Transcript.OptEWAt, NativeRustcVm.Transcript.off,
        loc, NativeRustcVm.addr_add_add] using hh
    have hpc' : st3.pc = Host.addrOf (k + b42Offset) := by
      have hh := hbr.2 (by simp only [SBool.eval, Sym.eval, loadTag (.inr rfl) ht1.1]; native_decide)
      simpa only [Nat.add_assoc, b41_next] using hh
    have hkeep {o n : Nat} (hon : o + n ≤ frameBytes) (hgap : o + n ≤ 2464 ∨ 3592 ≤ o) :
        NativeRustcVm.Layout.Same st.data.dmem st3.data.dmem (loc m0 o) n := by
      intro i hi
      rw [NativeRustcVm.addr_add_add, hd3]
      have hno : ¬ InRange (loc m0 2464) 392 (loc m0 (o + i)) :=
        Bus.Gkr.not_loc hF (show 2464 + 392 ≤ frameBytes by native_decide) (by omega) (by omega)
      have hf : InRange (base m0 frameBytes) frameBytes (loc m0 (o + i)) :=
        NativeRustcVm.inRange_add (by omega) (by native_decide)
      have hN : frameBytes + sumcheckPlainStack ≤ verifyLayerStack := by native_decide
      have hst := hC.stackOk (hb3.at_ h) hN
      have hpa := hC.apart_frame (hb3.at_ h) hN hon
      have hself : InRange (loc m0 o) n (loc m0 (o + i)) := by
        simp only [loc, ← NativeRustcVm.addr_add_add]
        exact NativeRustcVm.inRange_add hi (by unfold frameBytes at hon; omega)
      rw [hmem3 _ (fun hw ↦ hw.elim
        (fun hs' ↦ NativeRustcVm.Apart.not_inRange hpa (hC.noWrap_frame hon) (Bus.stack_noWrap hst) hself hs')
        fun hw ↦ hw.elim hno (Bus.Gkr.frame_not_tstate hC hf).1), hdm2,
        hmem _ (Bus.Gkr.not_loc hF (show 2488 + 264 ≤ frameBytes by native_decide) (by omega) (by omega))]
      exact hm1.get?_mem0 hwf (Bus.Gkr.not_written hwf (sizes := [frameBytes]) rfl (r := 0)
        (b := base m0 frameBytes) rfl (show o + i < frameBytes by omega)
        (fun w hw ↦ .inl (by
          have hww : ∀ q ∈ ([⟨0, 2480, 8, .load 0 2848 8⟩, ⟨0, 2472, 8, .load 0 2840 8⟩,
                ⟨0, 2464, 8, .load 0 2832 8⟩] : List Write),
              q.r = 0 ∧ 2464 ≤ q.off ∧ q.off + q.n ≤ 2488 := by native_decide
          obtain ⟨hr, hlo, hhi⟩ := hww w hw
          exact ⟨hr, by omega⟩)))
    have hbefore : BeforeLocal m0 st.data.dmem st3.data.dmem := by
      have h₀ := before_block h hm1 hwf (by native_decide)
      have h₁ : BeforeLocal m0 st1.data.dmem st2.data.dmem := by
        rw [hdm2]
        exact NativeRustcVm.SameOutside.mono hmem fun _ hq ↦
          .inl (hC.inRange_frame (range_sub hfr (show 2488 + 264 ≤ frameBytes by native_decide) hq))
      have h₂ := before_call h hb3 (N := sumcheckPlainStack) (o := 2464) (n := 392) (by native_decide) (by native_decide) hmem3
      rw [hd3]
      exact h₀.trans (h₁.trans h₂)
    refine cont st3 lp cl ts hpc' hb5 (hd3.symm ▸ ht1.2) (hd3.symm ▸ hout.2.1 lp cl ts hr')
      (hd3.symm ▸ hout.2.2 (lp, cl) ts hr') hr' (hkeep (by native_decide) (.inl (by native_decide)))
      (hkeep (by native_decide) (.inr (by native_decide))) hbefore ?_
    intro r' hrr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrr
    rcases hrr with rfl | rfl | rfl | rfl <;>
      exact (Bus.Gkr.reg_of hm3 rfl).trans ((hg3 _ rfl).trans ((Bus.Gkr.reg_of hm2 rfl).trans
        ((hg _ rfl).trans (Bus.Gkr.reg_of hm1 rfl))))


end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
