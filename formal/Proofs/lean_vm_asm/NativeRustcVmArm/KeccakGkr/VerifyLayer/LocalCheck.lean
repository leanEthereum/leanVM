module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Reduction
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.FrontModel
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVm.Arrays.EqKernel
public import NativeRustcVmArm.Bus.Frame
public import NativeRustcVm.Arrays.Folds
import Mathlib.Tactic.FinCases

/-! The two equality tables, the factored local dot product, and the cubic equality check. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyLayer
open NativeVm.Model
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm (Region EWAt EWsAt WordAt BufEWAt)
open NativeRustcVm.KeccakGkr (off weightsOff weightsBytes eqOff scratchBytes)

public section

/-- The state before constructing the local point's slice and lane equality tables. -/
structure AtLocalCheck (a : Region) (m0 m : MachineData) (s' : TState) (c : KeccakClaimW) (ch val : EW)
    (point localPoint t : Array EW) : Prop where
  body : Body m0 m
  ts : TStateAt m.dmem (tA m0) a s'
  pointAt : EWsAt m.dmem (loc m0 1744) point.toList
  pointSize : point.size ≤ 30
  localAt : EWsAt m.dmem (loc m0 2488) localPoint.toList
  bitWeights : NativeRustcVm.KeccakGkr.WeightsAt m.dmem (layerInputWeights m0) c
  localSize : localPoint.size = 11
  tAt : EWsAt m.dmem (loc m0 2752) t.toList
  tSize : t.size = 3
  kappa : EWAt m.dmem (loc m0 3736) (sumE (keccakInstanceWeights ch))
  muAt : BufEWAt m.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList
  tr : WordAt m.dmem (loc m0 56) m0.regs.X0
  scratch : WordAt m.dmem (loc m0 72) m0.regs.X4
  weights : WordAt m.dmem (loc m0 80) (UInt64.ofBitVec (off (sA m0) weightsOff))
  claim : WordAt m.dmem (loc m0 88) m0.regs.X3
  muDest : WordAt m.dmem (loc m0 48) (UInt64.ofBitVec (off (cA m0) 24))
  x19 : m.regs.X19.toBitVec = loc m0 2488
  x21 : m.regs.X21 = val.c0
  x29 : m.regs.X29 = val.c1
  x22 : m.regs.X22 = val.c2
  x25 : m.regs.X25.toBitVec = layerInputWeights m0
  x26 : m.regs.X26.toBitVec = off (sA m0) eqOff
  x27 : m.regs.X27.toNat = point.size
  x28 : m.regs.X28.toBitVec = sA m0

private theorem word_bitVec {w : UInt64} : w.toNat = w.toBitVec.toNat := (UInt64.toNat_toBitVec w).symm

private theorem load_local {m0 m : MachineData} {o : Nat} {w : UInt64}
    (h : WordAt m.dmem (loc m0 o) w) :
    (Env.ofMachine m [(base m0 frameBytes, frameBytes)]).load 0 o 8 = w.toBitVec :=
  Sumcheck.load_word h

private theorem keep_local_block {L : Labels} {m0 m m' : MachineData} {S : SState}
    {a : Region} {s : TState} {c : KeccakClaimW} (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    (hm : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m')
    {lo hi o : Nat} (hlo : lo < hi) (hhi : hi ≤ frameBytes)
    (hw : (S.mem.all fun w ↦ w.r == 0 && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)) = true)
    {bs : List UInt8} (hbs : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs)
    (ho : o + bs.length ≤ frameBytes) (hd : o + bs.length ≤ lo ∨ hi ≤ o) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs := by
  have hs := Bus.same_of_writes_in hm (wf_fr h hb) (r := 0) rfl (Bus.frame_mapped h.1 bounds_frame).2 hlo hhi hw
  refine hbs.of_sameOutside hs fun i hi' hq ↦ ?_
  rw [NativeRustcVm.addr_add_add] at hq
  exact Bus.Gkr.not_loc (m0 := m0) (F := frameBytes) (bounds_frame.trans h.1.2.1)
    (o := lo) (n := hi - lo) (by omega) (by omega) (by omega) hq

private theorem local_slice {m : MachineData} {q : BitVec 64} {xs : Array EW} {r n : UInt64}
    (hr : r.toBitVec = q) (hn : n.toNat = xs.size) (hx : EWsAt m.dmem q xs.toList) :
    slice m r n = xs := by
  unfold slice
  rw [hr, hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hx]

private abbrev limbs (v : EW) (i : Fin 3) : UInt64 := if i.val = 0 then v.c0 else if i.val = 1 then v.c1 else v.c2
private abbrev elemLoad (o : Nat) (i : Fin 3) : Sym := .load 0 (o + 8 * i.val) 8
private abbrev sumTerm (u v : Sym) : Sym := .bin .eor .W64 u v

private theorem elemLoad_eval {L : Labels} {m0 m : MachineData} {o : Nat} {v : EW}
    (hx : EWAt m.dmem (loc m0 o) v) (i : Fin 3) :
    (elemLoad o i).eval (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) = (limbs v i).toBitVec := by
  rw [NativeRustcVm.ewAt_iff] at hx
  fin_cases i
  · exact load_local hx.1
  · change (Env.ofMachine m [(base m0 frameBytes, frameBytes)]).load 0 (o + 8) 8 = v.c1.toBitVec
    exact load_local (by simpa only [loc, NativeRustcVm.addr_add_add] using hx.2.1)
  · change (Env.ofMachine m [(base m0 frameBytes, frameBytes)]).load 0 (o + 16) 8 = v.c2.toBitVec
    exact load_local (by simpa only [loc, NativeRustcVm.addr_add_add] using hx.2.2)

private theorem elemWrite {L : Labels} {m0 m m' : MachineData} {S : SState}
    {addr : Nat} {v : EW} {e : Fin 3 → Sym}
    (hm : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m')
    (hle : addr + 24 ≤ frameBytes)
    (hw : ∀ i j, j < 8 → findWrite 0 (addr + 8 * i.val + j) S.mem = some (e i, j))
    (hv : ∀ i, (e i).eval (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) = (limbs v i).toBitVec) :
    EWAt m'.dmem (loc m0 addr) v := by
  have hw' (i : Fin 3) : WordAt m'.dmem (loc m0 (addr + 8 * i.val)) (limbs v i) := by
    have hh := Bus.wordAt_write hm (r := 0) (o := addr + 8 * i.val) (sz := frameBytes) rfl
      (by have := i.isLt; omega) (v := e i) (hw i)
    rwa [hv i, UInt64.ofBitVec_toBitVec] at hh
  rw [NativeRustcVm.ewAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hh : WordAt m'.dmem (loc m0 (addr + 0)) v.c0 := hw' 0
    rwa [Nat.add_zero] at hh
  · have hh : WordAt m'.dmem (loc m0 (addr + 8)) v.c1 := hw' 1
    simpa only [loc, NativeRustcVm.addr_add_add] using hh
  · have hh : WordAt m'.dmem (loc m0 (addr + 16)) v.c2 := hw' 2
    simpa only [loc, NativeRustcVm.addr_add_add] using hh

private theorem sumTerm_eval {L : Labels} (env : Env) {x y : EW} {i : Fin 3} {u v : Sym}
    (hu : u.eval env = (limbs x i).toBitVec) (hv : v.eval env = (limbs y i).toBitVec) :
    (sumTerm u v).eval env = (limbs (x + y) i).toBitVec := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext, hu, hv]
  fin_cases i <;> rfl

private abbrev localEnv (m0 m : MachineData) := Env.ofMachine m [(base m0 frameBytes, frameBytes)]

private abbrev checkWrites (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (base m0 (frameBytes + ewMulStack)) ewMulStack q ∨ InRange (loc m0 3592) 216 q

private structure CheckFrame (m0 m m' : MachineData) : Prop where
  same : SameOutside m.dmem m'.dmem (checkWrites m0)
  kept : Kept m.dmem m'.dmem

private theorem CheckFrame.trans {m0 m m' m'' : MachineData}
    (h : CheckFrame m0 m m') (h' : CheckFrame m0 m' m'') : CheckFrame m0 m m'' :=
  ⟨NativeRustcVm.SameOutside.trans' h.same h'.same, fun p hp ↦ h'.kept p (h.kept p hp)⟩

private theorem check_frame_block {L : Labels} {m0 m m' : MachineData} {S : SState}
    {a : Region} {s : TState} {c : KeccakClaimW} (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    (hm : Match (localEnv m0 m) S m')
    (hw : (S.mem.all fun w ↦ w.r == 0 && decide (3592 ≤ w.off) && decide (w.off + w.n ≤ 3808)) = true) :
    CheckFrame m0 m m' :=
  ⟨NativeRustcVm.SameOutside.mono
      (Bus.same_of_writes_in hm (wf_fr h hb) (r := 0) rfl (Bus.frame_mapped h.1 bounds_frame).2
        (by native_decide) (by native_decide) hw) (fun _ hw' ↦ .inr hw'), hm.kept (wf_fr h hb)⟩

private theorem check_frame_call {L : Labels} {m0 m m' : MachineData} {o : Nat}
    {a : Region} {s : TState} {c : KeccakClaimW} (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    (ho : 3592 ≤ o) (hi : o + 24 ≤ localBytes) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem
      (fun q ↦ InRange (stackBelow m ewMulStack) ewMulStack q ∨ InRange (loc m0 o) 24 q)) :
    CheckFrame m0 m m' := by
  refine ⟨NativeRustcVm.SameOutside.mono hs (fun q hq ↦ ?_), hk⟩
  rcases hq with hk' | hw
  · exact .inl ((stackBelow_eq hb.sp ((show frameBytes + ewMulStack ≤ verifyLayerStack by native_decide).trans h.1.2.1)) ▸ hk')
  · have he : loc m0 o = loc m0 3592 + BitVec.ofNat 64 (o - 3592) := by
      rw [loc, loc, NativeRustcVm.addr_add_add, Nat.add_sub_of_le ho]
    rw [he] at hw
    exact .inr (range_sub ((ctx h).noWrap_frame (show 3592 + 216 ≤ frameBytes by native_decide))
      (by change o + 24 ≤ 3808 at hi; omega) hw)

private theorem CheckFrame.as_call {L : Labels} {m0 m m' : MachineData}
    {a : Region} {s : TState} {c : KeccakClaimW} (hf : CheckFrame m0 m m') (h : VerifyLayerPre a s c m0)
    (hb : Body m0 m) : SameOutside m.dmem m'.dmem
      (fun q ↦ InRange (stackBelow m ewMulStack) ewMulStack q ∨ InRange (loc m0 3592) 216 q) := by
  rw [stackBelow_eq hb.sp ((show frameBytes + ewMulStack ≤ verifyLayerStack by native_decide).trans h.1.2.1)]
  exact hf.same

private theorem CheckFrame.localBytes {H : Host} {m0 m m' : MachineData} {o : Nat} {bs : List UInt8}
    {a : Region} {s : TState} {c : KeccakClaimW} (hf : CheckFrame m0 m m') (h : VerifyLayerPre a s c m0)
    (hb : Body m0 m) (ho : o + bs.length ≤ 3592) (hbs : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs := by
  refine keep_local h hb (by native_decide) (hf.as_call h hb) (ho.trans (by native_decide)) (fun i hi ↦ ?_) hbs
  exact Bus.Gkr.not_loc (m0 := m0) (F := frameBytes) (bounds_frame.trans h.1.2.1)
    (o := 3592) (n := 216) (by native_decide)
    (by change o + i < 3904; omega) (.inl (by omega))

private theorem CheckFrame.transcript {H : Host} {m0 m m' : MachineData}
    {a : Region} {s s' : TState} {c : KeccakClaimW} (hf : CheckFrame m0 m m') (h : VerifyLayerPre a s c m0)
    (hb : Body m0 m) (ht : TStateAt m.dmem (tA m0) a s') : TStateAt m'.dmem (tA m0) a s' :=
  keep_ts_local h hb (by native_decide) (by native_decide) hf.kept (hf.as_call h hb) ht

private theorem CheckFrame.scratch {L : Labels} {m0 m m' : MachineData} {o : Nat} {bs : List UInt8}
    {a : Region} {s : TState} {c : KeccakClaimW} (hf : CheckFrame m0 m m') (h : VerifyLayerPre a s c m0)
    (hb : Body m0 m) (ho : o + bs.length ≤ scratchBytes)
    (hbs : NativeRustcVm.BytesAt m.dmem (off (sA m0) o) bs) :
    NativeRustcVm.BytesAt m'.dmem (off (sA m0) o) bs := by
  have hn := (ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)).2
  have ha := ws_stack h (w := ⟨sA m0, scratchBytes⟩) (by simp)
  apply hbs.of_sameOutside (hf.as_call h hb)
  intro i hi hq
  have hw : InRange (sA m0) scratchBytes (off (sA m0) o + BitVec.ofNat 64 i) := by
    rw [off, NativeRustcVm.addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by have h' : (sA m0).toNat + scratchBytes ≤ 2 ^ 64 := hn; omega)
  apply NativeRustcVm.Apart.not_inRange ha hn (Bus.stack_noWrap h.1) hw
  rcases hq with hs | hf
  · exact (ctx h).inRange_stack (hb.at_ h) (by native_decide) hs
  · exact (ctx h).inRange_frame (range_sub (ctx h).noWrap_fr (show 3592 + 216 ≤ frameBytes by native_decide) hf)

variable {H : Host} {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

private theorem mul_locals (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {o i j : Nat} (ho : o + 24 ≤ localBytes) (hi : i + 24 ≤ frameBytes) (hj : j + 24 ≤ frameBytes)
    {p : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = p)
    (x0 : st.data.regs.X0.toBitVec = loc m0 o) (x1 : st.data.regs.X1.toBitVec = loc m0 i)
    (x2 : st.data.regs.X2.toBitVec = loc m0 j) {u v : EW}
    (hu : EWAt st.data.dmem (loc m0 i) u) (hv : EWAt st.data.dmem (loc m0 j) v)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 o) (u * v) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem →
      SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data ewMulStack) ewMulStack q ∨ InRange (loc m0 o) 24 q) →
      Eventually (step1 Host.exe) R ⟨m', p⟩) : Eventually (step1 Host.exe) R st := by
  have he : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have iOk := (ctx h).outOk (hb.at_ h) he hi
  have jOk := (ctx h).outOk (hb.at_ h) he hj
  exact mul_call h hb hMul ho hpc x0 (x1.symm ▸ hu) (x2.symm ▸ hv)
    (x1.symm ▸ iOk.2.1) (x1.symm ▸ iOk.2.2.2.2.1)
    (x2.symm ▸ jOk.2.1) (x2.symm ▸ jOk.2.2.2.2.1) cont

private theorem keep_mul {m m' : MachineData} (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {o p : Nat} {v : EW} (ho : o + 24 ≤ frameBytes) (hp : p + 24 ≤ frameBytes)
    (hd : o + 24 ≤ p ∨ p + 24 ≤ o)
    (hs : SameOutside m.dmem m'.dmem
      (fun q ↦ InRange (stackBelow m ewMulStack) ewMulStack q ∨ InRange (loc m0 p) 24 q))
    (hv : EWAt m.dmem (loc m0 o) v) : EWAt m'.dmem (loc m0 o) v := by
  have hl := NativeRustcVm.length_ewBytes v
  refine keep_local h hb (N := ewMulStack) (by native_decide) hs (by rw [hl]; exact ho) ?_ hv
  intro i hi
  rw [hl] at hi
  exact Bus.Gkr.not_loc (m0 := m0) (F := frameBytes) (bounds_frame.trans h.1.2.1)
    (o := p) (n := 24) hp (by omega) (by omega)

private abbrev regs0 : Fin 3 → XReg := ![.X20, .X23, .X19]
private abbrev regs1 : Fin 3 → XReg := ![.X24, .X27, .X25]
private abbrev accumAt (m : MachineData) (v : EW) : Prop := ∀ i, m.regs.getXReg (regs0 i) = limbs v i
private abbrev evalsAt (m : MachineData) (v w : EW) : Prop :=
  accumAt m v ∧ ∀ i, m.regs.getXReg (regs1 i) = limbs w i

private theorem evalsAt.keep {m m' : MachineData} {v w : EW} (he : evalsAt m v w)
    (h : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : evalsAt m' v w :=
  ⟨fun i ↦ (h _ (by fin_cases i <;> rfl)).trans (he.1 i),
   fun i ↦ (h _ (by fin_cases i <;> rfl)).trans (he.2 i)⟩

private theorem keep_regs {L : Labels} {m0 m m' : MachineData} {S : SState} {r : XReg}
    (hm : Match (localEnv m0 m) S m') (hr : S.reg r = some (.reg r)) :
    m'.regs.getXReg r = m.regs.getXReg r := Bus.Gkr.reg_of hm hr

private theorem checked_value (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b54Offset)) (hb : Body m0 st.data)
    {acc t0 t1 t2 κ : EW} (ha : accumAt st.data acc)
    (ht0 : EWAt st.data.dmem (loc m0 2752) t0) (ht1 : EWAt st.data.dmem (loc m0 2776) t1)
    (ht2 : EWAt st.data.dmem (loc m0 2800) t2) (hk : EWAt st.data.dmem (loc m0 3736) κ)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → CheckFrame m0 st.data m' →
      EWAt m'.dmem (loc m0 3616) (acc * (κ * t0 + (κ + t1) * t2)) → evalsAt m' t0 t1 →
      (∀ r ∈ [XReg.X21, .X22, .X26, .X28, .X29], m'.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b57Offset)⟩) :
    Eventually (step1 Host.exe) R st := by
  refine block h hb (blk hp b54_in_code (by simp [b54])) e54 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hw1 := check_frame_block h hb hm1 (by native_decide)
  have acc1 : EWAt st1.data.dmem (loc m0 3592) acc :=
    elemWrite hm1 (e := fun i ↦ .reg (regs0 i)) (by native_decide)
      (by intro i; fin_cases i <;> native_decide)
      (fun i ↦ congrArg UInt64.toBitVec (ha i))
  have t01 : EWAt st1.data.dmem (loc m0 3784) t0 :=
    elemWrite hm1 (e := elemLoad 2752) (by native_decide) (by intro i; fin_cases i <;> native_decide)
      (elemLoad_eval ht0)
  have ev1 : evalsAt st1.data t0 t1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · apply UInt64.toBitVec_inj.mp
      exact (hm1.regs (regs0 i) (elemLoad 2752 i) (by fin_cases i <;> rfl)).trans (elemLoad_eval ht0 i)
    · apply UInt64.toBitVec_inj.mp
      exact (hm1.regs (regs1 i) (elemLoad 2776 i) (by fin_cases i <;> rfl)).trans (elemLoad_eval ht1 i)
  have k1 : EWAt st1.data.dmem (loc m0 3736) κ :=
    Bus.Gkr.keep_block hm1 (wf_fr h hb) (sizes := [frameBytes]) rfl (r := 0)
      (sz := frameBytes) rfl (o := 3736) (L := 24) (by native_decide) (by native_decide)
      (by rw [NativeRustcVm.length_ewBytes]) hk
  refine mul_locals h hb1 hMul (o := 3640) (i := 3736) (j := 3784) (by native_decide) (by native_decide) (by native_decide)
    (p := Host.addrOf (k + b55Offset)) (by simpa only [PcOk, Nat.add_assoc, b54_next] using hc1)
    (hm1.regs .X0 (.ptr 0 3640) rfl) (hm1.regs .X1 (.ptr 0 3736) rfl)
    (hm1.regs .X2 (.ptr 0 3784) rfl) k1 t01
    fun m2 hb2 p2 sav2 hk2 hs2 ↦ ?_
  have hstep2 := check_frame_call h hb1 (by native_decide) (by native_decide) hk2 hs2
  have k2 := keep_mul h hb1 (o := 3736) (p := 3640) (by native_decide) (by native_decide) (.inr (by native_decide)) hs2 k1
  have acc2 := keep_mul h hb1 (o := 3592) (p := 3640) (by native_decide) (by native_decide) (.inl (by native_decide)) hs2 acc1
  have t22 := (hw1.trans hstep2).localBytes h hb (by rw [NativeRustcVm.length_ewBytes]; native_decide) ht2
  have ev2 := ev1.keep sav2
  refine block h hb2 (blk hp b55_in_code (by simp [b55])) e55 rfl rfl (by native_decide)
    fun st3 hb3 hm3 hc3 ↦ ?_
  have hstep3 := check_frame_block h hb2 hm3 (by native_decide)
  have kt13 : EWAt st3.data.dmem (loc m0 3784) (κ + t1) :=
    elemWrite hm3 (e := fun i ↦ sumTerm (elemLoad 3736 i) (.reg (regs1 i))) (by native_decide)
      (by intro i; fin_cases i <;> native_decide)
      (fun i ↦ sumTerm_eval _ (elemLoad_eval k2 i) (congrArg UInt64.toBitVec (ev2.2 i)))
  have keep3 (r : XReg) (hr : calleeSaved r = true) : st3.data.regs.getXReg r = m2.regs.getXReg r := by
    apply keep_regs hm3
    cases r <;> first | rfl | exact absurd hr (by native_decide)
  have p3 : EWAt st3.data.dmem (loc m0 3640) (κ * t0) :=
    keep_local_block h hb2 hm3 (lo := 3784) (hi := 3808) (by native_decide) (by native_decide)
      (by native_decide) p2 (by rw [NativeRustcVm.length_ewBytes]; native_decide) (.inl (by rw [NativeRustcVm.length_ewBytes]; native_decide))
  have acc3 : EWAt st3.data.dmem (loc m0 3592) acc :=
    keep_local_block h hb2 hm3 (lo := 3784) (hi := 3808) (by native_decide) (by native_decide)
      (by native_decide) acc2 (by rw [NativeRustcVm.length_ewBytes]; native_decide) (.inl (by rw [NativeRustcVm.length_ewBytes]; native_decide))
  have t23 := hstep3.localBytes h hb2 (by rw [NativeRustcVm.length_ewBytes]; native_decide) t22
  refine mul_locals h hb3 hMul (o := 3664) (i := 3784) (j := 2800) (by native_decide) (by native_decide) (by native_decide)
    (p := Host.addrOf (k + b56Offset)) (by simpa only [PcOk, Nat.add_assoc, b55_next] using hc3)
    (hm3.regs .X0 (.ptr 0 3664) rfl) (hm3.regs .X1 (.ptr 0 3784) rfl)
    (hm3.regs .X2 (.ptr 0 2800) rfl) kt13 t23
    fun m4 hb4 q4 sav4 hk4 hs4 ↦ ?_
  have hstep4 := check_frame_call h hb3 (by native_decide) (by native_decide) hk4 hs4
  have p4 := keep_mul h hb3 (o := 3640) (p := 3664) (by native_decide) (by native_decide) (.inl (by native_decide)) hs4 p3
  have acc4 := keep_mul h hb3 (o := 3592) (p := 3664) (by native_decide) (by native_decide) (.inl (by native_decide)) hs4 acc3
  refine block h hb4 (blk hp b56_in_code (by simp [b56])) e56 rfl rfl (by native_decide)
    fun st5 hb5 hm5 hc5 ↦ ?_
  have hstep5 := check_frame_block h hb4 hm5 (by native_decide)
  have sum5 : EWAt st5.data.dmem (loc m0 3784) ((κ + t1) * t2 + κ * t0) :=
    elemWrite hm5 (e := fun i ↦ sumTerm (elemLoad 3664 i) (elemLoad 3640 i)) (by native_decide)
      (by intro i; fin_cases i <;> native_decide)
      (fun i ↦ sumTerm_eval _ (elemLoad_eval q4 i) (elemLoad_eval p4 i))
  have comm (x y : EW) : x + y = y + x := by
    rcases x with ⟨x₀, x₁, x₂⟩
    rcases y with ⟨y₀, y₁, y₂⟩
    change (⟨x₀ ^^^ y₀, x₁ ^^^ y₁, x₂ ^^^ y₂⟩ : EW) =
      ⟨y₀ ^^^ x₀, y₁ ^^^ x₁, y₂ ^^^ x₂⟩
    rw [UInt64.xor_comm x₀, UInt64.xor_comm x₁, UInt64.xor_comm x₂]
  rw [comm ((κ + t1) * t2)] at sum5
  have acc5 : EWAt st5.data.dmem (loc m0 3592) acc :=
    keep_local_block h hb4 hm5 (lo := 3784) (hi := 3808) (by native_decide) (by native_decide)
      (by native_decide) acc4 (by rw [NativeRustcVm.length_ewBytes]; native_decide) (.inl (by rw [NativeRustcVm.length_ewBytes]; native_decide))
  have keep5 (r : XReg) (hr : calleeSaved r = true) : st5.data.regs.getXReg r = m4.regs.getXReg r := by
    apply keep_regs hm5
    cases r <;> first | rfl | exact absurd hr (by native_decide)
  refine mul_locals h hb5 hMul (o := 3616) (i := 3592) (j := 3784) (by native_decide) (by native_decide) (by native_decide)
    (p := Host.addrOf (k + b57Offset)) (by simpa only [PcOk, Nat.add_assoc, b56_next] using hc5)
    (hm5.regs .X0 (.ptr 0 3616) rfl) (hm5.regs .X1 (.ptr 0 3592) rfl)
    (hm5.regs .X2 (.ptr 0 3784) rfl) acc5 sum5
    fun m6 hb6 ans sav6 hk6 hs6 ↦ ?_
  have hstep6 := check_frame_call h hb5 (by native_decide) (by native_decide) hk6 hs6
  refine cont m6 hb6 (hw1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans hstep6))))) ans
    ((((ev2.keep keep3).keep sav4).keep keep5).keep sav6) ?_
  intro r hr
  have hr' : calleeSaved r = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hfirst : st1.data.regs.getXReg r = st.data.regs.getXReg r := by
    apply keep_regs hm1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
  exact (sav6 r hr').trans ((keep5 r hr').trans ((sav4 r hr').trans
    ((keep3 r hr').trans ((sav2 r hr').trans hfirst))))

private theorem compare_limb (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {st : MachineState} (hb : Body m0 st.data) {j n o : Nat} {b : List Directive} {S : SState} {r : XReg}
    (hbCode : b.IsInfixAt code j) (hne : b ≠ []) (hpc : st.pc = Host.addrOf (k + j))
    (hn : j + b.length = n)
    (he : exec b frS = some (S, .cond (.not (.cmp .eq .W64 (.load 0 o 8) (.reg r))) label_36))
    (hsp : S.sp = frS.sp) (hmem : S.mem = [])
    (hregs : ∀ r', calleeSaved r' = true → S.reg r' = some (.reg r'))
    {x y : UInt64} (hx : WordAt st.data.dmem (loc m0 o) x) (hy : st.data.regs.getXReg r = y)
    (hbad : x ≠ y → runL s c m0 = none)
    (cont : ∀ m', Body m0 m' → m'.dmem = st.data.dmem →
      (∀ r', calleeSaved r' = true → m'.regs.getXReg r' = st.data.regs.getXReg r') → x = y →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + n)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  refine block h hb (blk hp hbCode hne) he hpc hsp (by simp [hmem])
    fun st' hb' hm hc ↦ ?_
  have hcmp : (.not (.cmp .eq .W64 (.load 0 o 8) (.reg r)) : SBool).eval (localEnv m0 st.data) =
      !(x.toBitVec == y.toBitVec) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, load_local hx]
    change (!(x.toBitVec == (st.data.regs.getXReg r).toBitVec)) = _
    rw [hy]
  have hd := hm.dmem_eq (wf_fr h hb) hmem
  by_cases hxy : x = y
  · have hc' := (branch_at hc).2 (by rw [hcmp, hxy]; simp)
    have hc'' : st'.pc = Host.addrOf (k + n) := by
      simpa only [Nat.add_assoc, hn] using hc'
    have hrun := cont st'.data hb' hd (fun r' hr ↦ keep_regs hm (hregs r' hr)) hxy
    cases st' with
    | mk m' pc =>
      change pc = Host.addrOf (k + n) at hc''
      subst pc
      exact hrun
  · have hneq : (x.toBitVec == y.toBitVec) = false :=
      beq_eq_false_iff_ne.mpr (fun bad ↦ hxy (UInt64.toBitVec_inj.mp bad))
    have hc' := (branch_at hc).1 (by rw [hcmp, hneq]; rfl)
    have hr : st'.pc = Host.addrOf (k + b75Offset) :=
      hc'.trans (hp.label (j := b75Offset) label_36_at)
    exact reject hp h hr hb' (hbad hxy)

private abbrev resultRegs : Fin 3 → XReg := ![.X21, .X29, .X22]
private abbrev resultAt (m : MachineData) (x : EW) : Prop :=
  ∀ i, m.regs.getXReg (resultRegs i) = limbs x i

private theorem compare_value (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b57Offset)) (hb : Body m0 st.data)
    {v val : EW} (hv : EWAt st.data.dmem (loc m0 3616) v) (hr : resultAt st.data val)
    (hbad : v ≠ val → runL s c m0 = none)
    (cont : ∀ m', Body m0 m' → m'.dmem = st.data.dmem →
      (∀ r', calleeSaved r' = true → m'.regs.getXReg r' = st.data.regs.getXReg r') → v = val →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + b60Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  rw [NativeRustcVm.ewAt_iff] at hv
  refine compare_limb hp h hb b57_in_code (by simp [b57]) hpc b57_next e57 rfl rfl
    (by intro r h'; cases r <;> first | rfl | exact absurd h' (by native_decide)) hv.1 (hr 0)
    (fun hneq ↦ hbad (fun h' ↦ hneq (congrArg EW.c0 h'))) fun m1 hb1 hd1 keep1 he0 ↦ ?_
  have hv1 : WordAt m1.dmem (loc m0 3624) v.c1 := by
    rw [hd1]
    simpa only [loc, NativeRustcVm.addr_add_add] using hv.2.1
  refine compare_limb hp h hb1 b58_in_code (by simp [b58]) rfl b58_next e58 rfl rfl
    (by intro r h'; cases r <;> first | rfl | exact absurd h' (by native_decide)) hv1
    ((keep1 .X29 rfl).trans (hr 1))
    (fun hneq ↦ hbad (fun h' ↦ hneq (congrArg EW.c1 h'))) fun m2 hb2 hd2 keep2 he1 ↦ ?_
  have hv2 : WordAt m2.dmem (loc m0 3632) v.c2 := by
    rw [hd2, hd1]
    simpa only [loc, NativeRustcVm.addr_add_add] using hv.2.2
  refine compare_limb hp h hb2 b59_in_code (by simp [b59]) rfl b59_next e59 rfl rfl
    (by intro r h'; cases r <;> first | rfl | exact absurd h' (by native_decide)) hv2
    ((keep2 .X22 rfl).trans ((keep1 .X22 rfl).trans (hr 2)))
    (fun hneq ↦ hbad (fun h' ↦ hneq (congrArg EW.c2 h'))) fun m3 hb3 hd3 keep3 he2 ↦ ?_
  refine cont m3 hb3 (hd3.trans (hd2.trans hd1))
    (fun r hc ↦ (keep3 r hc).trans ((keep2 r hc).trans (keep1 r hc))) ?_
  change v.c0 = val.c0 at he0
  change v.c1 = val.c1 at he1
  change v.c2 = val.c2 at he2
  cases v
  cases val
  congr

/-- Local tables and the accumulated lane dot at the entrance to the final equality. -/
structure AtCheckedDot (a : Region) (m0 m : MachineData) (s' : TState) (c : KeccakClaimW) (ch val : EW)
    (point localPoint t : Array EW) : Prop where
  body : Body m0 m
  ts : TStateAt m.dmem (tA m0) a s'
  pointAt : EWsAt m.dmem (loc m0 1744) point.toList
  pointSize : point.size ≤ 30
  tAt : EWsAt m.dmem (loc m0 2752) t.toList
  tSize : t.size = 3
  kappa : EWAt m.dmem (loc m0 3736) (sumE (keccakInstanceWeights ch))
  muAt : BufEWAt m.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList
  tr : WordAt m.dmem (loc m0 56) m0.regs.X0
  scratch : WordAt m.dmem (loc m0 72) m0.regs.X4
  weights : WordAt m.dmem (loc m0 80) (UInt64.ofBitVec (off (sA m0) weightsOff))
  claim : WordAt m.dmem (loc m0 88) m0.regs.X3
  muDest : WordAt m.dmem (loc m0 48) (UInt64.ofBitVec (off (cA m0) 24))
  lenAt : WordAt m.dmem (loc m0 96) point.size.toUInt64
  laneAt : EWsAt m.dmem (loc m0 2824) (laneEq localPoint).toList
  laneSize : (laneEq localPoint).size = 32
  sliceAt : EWsAt m.dmem (off (sA m0) eqOff) (sliceEq localPoint).toList
  sliceSize : (sliceEq localPoint).size = 64
  result0 : m.regs.X21 = val.c0
  result1 : m.regs.X29 = val.c1
  result2 : m.regs.X22 = val.c2
  acc0 : m.regs.X20 = (keccakLocalDot (laneEq localPoint) (sliceEq localPoint) c.weights).c0
  acc1 : m.regs.X23 = (keccakLocalDot (laneEq localPoint) (sliceEq localPoint) c.weights).c1
  acc2 : m.regs.X19 = (keccakLocalDot (laneEq localPoint) (sliceEq localPoint) c.weights).c2
  x26 : m.regs.X26.toBitVec = off (sA m0) eqOff
  x28 : m.regs.X28.toBitVec = sA m0

private theorem elemAt {d : DataMem} {m0 : MachineData} {o : Nat} {xs : Array EW}
    (h : EWsAt d (loc m0 o) xs.toList) {i : Nat} (hi : i < xs.size) :
    EWAt d (loc m0 (o + 24 * i)) (xs.getD i 0) := by
  have hi' : i < xs.toList.length := by simpa using hi
  have he := NativeRustcVm.EWsAt.getElem h hi'
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hi', Option.getD_some]
  rwa [loc, NativeRustcVm.addr_add_add] at he

/-- Multiply the checked terms, compare all three limbs, and either reject or reach the squeeze. -/
theorem local_check_tail (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {s' : TState} {ch val : EW} {point localPoint t : Array EW}
    (hpc : st.pc = Host.addrOf (k + b54Offset)) (hi : AtCheckedDot a m0 st.data s' c ch val point localPoint t)
    (hmodel : runL s c m0 = if checkB c (sumE (keccakInstanceWeights ch)) localPoint t val
      then rest6 ch point localPoint t s' else none)
    (cont : ∀ m', AtReduction a m0 m' s' ch point localPoint t → runL s c m0 = rest6 ch point localPoint t s' →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + b60Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  let acc := keccakLocalDot (laneEq localPoint) (sliceEq localPoint) c.weights
  let κ := sumE (keccakInstanceWeights ch)
  let v := acc * (κ * t.getD 0 0 + (κ + t.getD 1 0) * t.getD 2 0)
  have hacc : accumAt st.data acc := by
    intro i
    fin_cases i
    · exact hi.acc0
    · exact hi.acc1
    · exact hi.acc2
  have tAt (i : Fin 3) : EWAt st.data.dmem (loc m0 (2752 + 24 * i.val)) (t.getD i.val 0) :=
    elemAt hi.tAt (by rw [hi.tSize]; exact i.isLt)
  refine checked_value hp h hMul hpc hi.body hacc (tAt 0) (tAt 1) (tAt 2) hi.kappa
    fun m1 hb1 hf hval hrs hkeep ↦ ?_
  have hres : resultAt m1 val := by
    intro i
    fin_cases i
    · exact (hkeep .X21 (by simp)).trans hi.result0
    · exact (hkeep .X29 (by simp)).trans hi.result1
    · exact (hkeep .X22 (by simp)).trans hi.result2
  have hcheck : checkB c κ localPoint t val = (v == val) := rfl
  refine compare_value hp h (st := ⟨m1, Host.addrOf (k + b57Offset)⟩) (v := v) rfl hb1 hval hres
    (fun hneq ↦ by rw [hmodel, hcheck, beq_eq_false_iff_ne.mpr hneq]; rfl)
    fun m2 hb2 hd keep he ↦ ?_
  have hk (r : XReg) (h : calleeSaved r = true) := keep r h
  have retain (o : Nat) (bs : List UInt8) :
      o + bs.length ≤ 3592 → NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs →
      NativeRustcVm.BytesAt m2.dmem (loc m0 o) bs := by
    rw [hd]; exact hf.localBytes h hi.body
  have pointLen : point.toList.length ≤ 30 := by simpa using hi.pointSize
  have t2Out : EWAt m2.dmem (loc m0 2800) (t.getD 2 0) :=
    retain _ _ (by rw [NativeRustcVm.length_ewBytes]; native_decide) (tAt 2)
  have tr := retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.tr
  have sc := retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.scratch
  have wt := retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.weights
  have cl := retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.claim
  have md := retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.muDest
  have len := retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.lenAt
  have pt := retain _ _ (by rw [NativeRustcVm.length_ewsBytes]; omega) hi.pointAt
  have lane : EWsAt m2.dmem (loc m0 2824) (laneEq localPoint).toList :=
    retain _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.laneSize]) hi.laneAt
  have slice : EWsAt m2.dmem (off (sA m0) eqOff) (sliceEq localPoint).toList := by
    rw [hd]
    exact hf.scratch h hi.body (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.sliceSize]; native_decide) hi.sliceAt
  have mu : BufEWAt m2.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList := by
    refine ⟨hi.muAt.1, retain _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) hi.muAt.2.1, ?_⟩
    rw [loc, NativeRustcVm.addr_add_add]
    apply retain 1360
    · rw [NativeRustcVm.length_ewsBytes]; have := hi.muAt.1; omega
    · change EWsAt st.data.dmem (base m0 frameBytes + BitVec.ofNat 64 (1352 + 8)) _
      rw [← NativeRustcVm.addr_add_add]
      exact hi.muAt.2.2
  have ts : TStateAt m2.dmem (tA m0) a s' := hd.symm ▸ hf.transcript h hi.body hi.ts
  refine cont m2 ⟨hb2, ts, tr, ?_, ?_, ?_, ?_, ?_, ?_, t2Out, sc, wt, cl, md, mu, pt, hi.pointSize, len,
    lane, slice, hi.laneSize, hi.sliceSize, ?_, ?_⟩ ?_
  · exact (hk .X20 rfl).trans (hrs.1 0)
  · exact (hk .X23 rfl).trans (hrs.1 1)
  · exact (hk .X19 rfl).trans (hrs.1 2)
  · exact (hk .X24 rfl).trans (hrs.2 0)
  · exact (hk .X27 rfl).trans (hrs.2 1)
  · exact (hk .X25 rfl).trans (hrs.2 2)
  · exact (congrArg UInt64.toBitVec ((hk .X26 rfl).trans (hkeep .X26 (by simp)))).trans hi.x26
  · exact (congrArg UInt64.toBitVec ((hk .X28 rfl).trans (hkeep .X28 (by simp)))).trans hi.x28
  · rw [hmodel, hcheck, he]; simp

/-- The facts at the end of the two equality-kernel calls. -/
structure AtLocalEq (a : Region) (m0 m : MachineData) (s' : TState) (c : KeccakClaimW) (ch val : EW)
    (point localPoint t : Array EW) : Prop extends AtLocalCheck a m0 m s' c ch val point localPoint t where
  laneAt : EWsAt m.dmem (loc m0 2824) (laneEq localPoint).toList
  sliceAt : EWsAt m.dmem (off (sA m0) eqOff) (sliceEq localPoint).toList

private theorem eq_sizes {p : Array EW} (h : p.size = 11) :
    (laneEq p).size = 32 ∧ (sliceEq p).size = 64 := by
  simp [laneEq, sliceEq, NativeRustcVm.size_eqKernel, h]

private theorem zip_dot_fold (L R : Array EW) (n : Nat) (hl : n ≤ L.size) (hr : n ≤ R.size) :
    Nat.fold n (fun i _ acc ↦ acc + L.getD i 0 * R.getD i 0) 0 =
      (List.zipWith (· * ·) (L.toList.take n) (R.toList.take n)).foldl (· + ·) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : n < L.toList.length := by rw [Array.length_toList]; omega
    have hR : n < R.toList.length := by rw [Array.length_toList]; omega
    rw [Nat.fold_succ, ih (by omega) (by omega), NativeRustcVm.zipFold_take_succ _ _ _ _ _ hL hR]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
      ← Array.getElem?_toList, List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR, Option.getD_some, Option.getD_some]

private abbrev laneRow (w : Array EW) (j : Nat) : Array EW := w.extract (64 * j) (64 * j + 64)

private theorem laneRow_size {w : Array EW} (hw : w.size = 1600) {j : Nat} (hj : j < 25) :
    (laneRow w j).size = 64 := by
  rw [laneRow, Array.size_extract, hw, Nat.min_eq_left (by omega)]
  omega

private theorem laneRow_getD {w : Array EW} (hw : w.size = 1600) {j z : Nat} (hj : j < 25) (hz : z < 64) :
    (laneRow w j).getD z 0 = w.getD (64 * j + z) 0 := by
  have hl : z < (laneRow w j).size := by rw [laneRow_size hw hj]; exact hz
  have hr : 64 * j + z < w.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hl, Array.getElem?_eq_getElem hr, Option.getD_some, Option.getD_some]
  exact Array.getElem_extract hl

private theorem lane_dot {p w : Array EW} (hp : p.size = 11) (hw : w.size = 1600) {j : Nat} (hj : j < 25) :
    dot (sliceEq p) (laneRow w j) =
      Nat.fold 64 (fun z _ acc ↦ acc + (sliceEq p).getD z 0 * w.getD (64 * j + z) 0) 0 := by
  have hL := (eq_sizes hp).2
  have hR := laneRow_size hw hj
  calc
    _ = Nat.fold 64 (fun z _ acc ↦ acc + (sliceEq p).getD z 0 * (laneRow w j).getD z 0) 0 := by
      have hL' : (sliceEq p).toList.length ≤ 64 := by simp [hL]
      have hR' : (laneRow w j).toList.length ≤ 64 := by rw [Array.length_toList, hR]
      rw [zip_dot_fold _ _ _ (by omega) (by omega), List.take_of_length_le hL', List.take_of_length_le hR']
      simpa only [Array.toArray_toList] using NativeRustcVm.dot_eq (sliceEq p).toList (laneRow w j).toList
    _ = _ := by
      have hfun : (fun z (_ : z < 64) (acc : EW) ↦ acc + (sliceEq p).getD z 0 * (laneRow w j).getD z 0) =
          fun z (_ : z < 64) acc ↦ acc + (sliceEq p).getD z 0 * w.getD (64 * j + z) 0 := by
        funext z hz acc
        rw [laneRow_getD hw hj hz]
      rw [hfun]

private abbrev localAcc (p w : Array EW) (n : Nat) : EW :=
  Nat.fold n (fun j _ acc ↦ acc + (laneEq p).getD j 0 *
    Nat.fold 64 (fun z _ acc ↦ acc + (sliceEq p).getD z 0 * w.getD (64 * j + z) 0) 0) 0

private theorem localAcc_add {p w : Array EW} (hp : p.size = 11) (hw : w.size = 1600)
    {j : Nat} (hj : j < 25) :
    localAcc p w (j + 1) = localAcc p w j + (laneEq p).getD j 0 * dot (sliceEq p) (laneRow w j) := by
  rw [localAcc, Nat.fold_succ, lane_dot hp hw hj]

private theorem scratch_apart (h : VerifyLayerPre a s c m0) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ scratchBytes) :
    Apart (off (sA m0) o) n (stackBelow m0 verifyLayerStack) verifyLayerStack := by
  have hs := ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)
  have ha : Apart (sA m0) scratchBytes (stackBelow m0 verifyLayerStack) verifyLayerStack :=
    ws_stack h (w := ⟨sA m0, scratchBytes⟩) (by simp)
  have hn' : (sA m0).toNat + scratchBytes ≤ 2 ^ 64 := hs.2
  have hb : (off (sA m0) o).toNat = (sA m0).toNat + o := NativeRustcVm.toNat_add_ofNat (by omega)
  exact (NativeRustcVm.Apart.mono_right ha.symm (by rw [hb]; omega) (by rw [hb]; omega)).symm

private theorem scratch_nw (h : VerifyLayerPre a s c m0) {o n : Nat} (ho : o + n ≤ scratchBytes) :
    NoWrap (off (sA m0) o) n :=
  NativeRustcVm.NoWrap.sub ((ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)).2) ho

private abbrev inOff (m0 : MachineData) : Nat := if m0.regs.X2.toNat = 0 then 0 else weightsOff

private theorem input_at (m0 : MachineData) : layerInputWeights m0 = off (sA m0) (inOff m0) := by
  unfold layerInputWeights inOff
  split <;> simp only [off, sA, NativeRustcVm.addr_add_zero]

private theorem weight_row {m : MachineData} {j : Nat}
    (h : NativeRustcVm.KeccakGkr.WeightsAt m.dmem (layerInputWeights m0) c) :
    EWsAt m.dmem (layerInputWeights m0 + BitVec.ofNat 64 (1536 * j)) (laneRow c.weights j).toList := by
  have hh := (h.2.drop (64 * j)).take 64
  rw [laneRow, Array.toList_extract, List.extract_eq_drop_take', List.drop_take]
  rw [show 64 * j + 64 - 64 * j = 64 by omega]
  rw [show 24 * (64 * j) = 1536 * j by omega] at hh
  exact hh

private abbrev dotWrites (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (base m0 (frameBytes + dotStack)) dotStack q ∨
    InRange (loc m0 3664) 24 q ∨ InRange (loc m0 3784) 24 q

private structure DotFrame (m0 m m' : MachineData) : Prop where
  same : SameOutside m.dmem m'.dmem (dotWrites m0)
  kept : Kept m.dmem m'.dmem

private theorem DotFrame.trans {m m' m'' : MachineData}
    (h : DotFrame m0 m m') (h' : DotFrame m0 m' m'') : DotFrame m0 m m'' :=
  ⟨NativeRustcVm.SameOutside.trans' h.same h'.same, fun p hp ↦ h'.kept p (h.kept p hp)⟩

private theorem dot_frame_call {m m' : MachineData} {N : Nat} {X : BitVec 64 → Prop}
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m) (hN : N ≤ dotStack)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ X q))
    (hk : Kept m.dmem m'.dmem) (hx : ∀ q, X q → InRange (loc m0 3664) 24 q ∨ InRange (loc m0 3784) 24 q) :
    DotFrame m0 m m' := by
  have hr : frameBytes + dotStack ≤ m0.regs.SP.toNat :=
    (show frameBytes + dotStack ≤ verifyLayerStack by native_decide).trans h.1.2.1
  have hr' : frameBytes + N ≤ m0.regs.SP.toNat := (Nat.add_le_add_left hN _).trans hr
  refine ⟨NativeRustcVm.SameOutside.mono hs (fun q hq ↦ ?_), hk⟩
  rcases hq with hq | hq
  · left
    rw [stackBelow_eq hb.sp hr', Sym.inRange_iff (NativeRustcVm.NoWrap.mono (base_noWrap hr') (by omega)),
      base_toNat hr'] at hq
    rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono (base_noWrap hr) (by omega)), base_toNat hr]
    omega
  · exact .inr (hx q hq)

private theorem DotFrame.as_call {m m' : MachineData} (hf : DotFrame m0 m m')
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m) :
    SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m dotStack) dotStack q ∨
      InRange (loc m0 3664) 24 q ∨ InRange (loc m0 3784) 24 q) := by
  rw [stackBelow_eq hb.sp ((show frameBytes + dotStack ≤ verifyLayerStack by native_decide).trans h.1.2.1)]
  exact hf.same

private theorem DotFrame.localBytes {m m' : MachineData} (hf : DotFrame m0 m m')
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ frameBytes) (h1 : o + bs.length ≤ 3664 ∨ 3688 ≤ o)
    (h2 : o + bs.length ≤ 3784 ∨ 3808 ≤ o) (hbs : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs := by
  refine keep_local h hb (by native_decide) (hf.as_call h hb) ho (fun i hi hq ↦ ?_) hbs
  rcases hq with hq | hq
  · exact Bus.Gkr.not_loc (m0 := m0) (F := frameBytes) (bounds_frame.trans h.1.2.1)
      (o := 3664) (n := 24) (by native_decide) (by omega) (by omega) hq
  · exact Bus.Gkr.not_loc (m0 := m0) (F := frameBytes) (bounds_frame.trans h.1.2.1)
      (o := 3784) (n := 24) (by native_decide) (by omega) (by omega) hq

private theorem DotFrame.full_stack {m m' : MachineData} (hf : DotFrame m0 m m')
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m) :
    SameOutside m.dmem m'.dmem (InRange (stackBelow m0 verifyLayerStack) verifyLayerStack) := by
  refine NativeRustcVm.SameOutside.mono (hf.as_call h hb) fun q hq ↦ ?_
  rcases hq with hk | hw | hw
  · exact (ctx h).inRange_stack (hb.at_ h) (by native_decide) hk
  · exact (ctx h).inRange_frame (range_sub (ctx h).noWrap_fr (show 3664 + 24 ≤ frameBytes by native_decide) hw)
  · exact (ctx h).inRange_frame (range_sub (ctx h).noWrap_fr (show 3784 + 24 ≤ frameBytes by native_decide) hw)

private theorem DotFrame.scratch {m m' : MachineData} (hf : DotFrame m0 m m') (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ scratchBytes)
    (hw : NativeRustcVm.BytesAt m.dmem (off (sA m0) o) bs) :
    NativeRustcVm.BytesAt m'.dmem (off (sA m0) o) bs := by
  refine hw.of_sameOutside (hf.full_stack h hb) fun i hi hq ↦ ?_
  have hpos : 0 < bs.length := by omega
  exact NativeRustcVm.Apart.not_inRange_add (scratch_apart h hpos ho) (scratch_nw h ho)
    (Bus.stack_noWrap h.1) hi hq

private theorem DotFrame.transcript {m m' : MachineData} (hf : DotFrame m0 m m')
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m) {s' : TState} (ht : TStateAt m.dmem (tA m0) a s') :
    TStateAt m'.dmem (tA m0) a s' := by
  refine ht.frame hf.kept (fun q hq ↦ ?_) (hf.full_stack h hb)
  exact ⟨NativeRustcVm.Apart.not_inRange (ws_stack h (w := ⟨tA m0, tstateBytes⟩) (by simp)).symm
    (Bus.stack_noWrap h.1) ht.footprint.1.2 hq,
    NativeRustcVm.Apart.not_inRange (ro_stack h (r := a) (by simp)).symm
      (Bus.stack_noWrap h.1) ht.footprint.2.1.2 hq⟩

private theorem scratch_slice {m : MachineData} (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {o N : Nat} {xs : Array EW} {r n : UInt64} (hN : frameBytes + N ≤ verifyLayerStack)
    (hr : r.toBitVec = off (sA m0) o) (hn : n.toNat = xs.size)
    (hpos : 0 < xs.size) (ho : o + 24 * xs.size ≤ scratchBytes)
    (hx : EWsAt m.dmem (off (sA m0) o) xs.toList) : SliceOk m r n N := by
  unfold SliceOk Readable OffStack
  rw [hr, hn]
  have hm := hx.mapped
  rw [Array.length_toList] at hm
  exact ⟨⟨hm, scratch_nw h ho⟩, (ctx h).apart (hb.at_ h) hN (scratch_apart h (by omega) ho)⟩

private theorem dot_call_local (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hDot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    {p : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧ retOf st.data = p)
    (x0 : st.data.regs.X0.toBitVec = loc m0 3784)
    {o₁ o₂ : Nat} {u v : Array EW}
    (h1 : st.data.regs.X1.toBitVec = off (sA m0) o₁) (h2 : st.data.regs.X3.toBitVec = off (sA m0) o₂)
    (hu : EWsAt st.data.dmem (off (sA m0) o₁) u.toList) (hv : EWsAt st.data.dmem (off (sA m0) o₂) v.toList)
    (hl : st.data.regs.X2.toNat = u.size) (hr : st.data.regs.X4.toNat = v.size)
    (hlu : 0 < u.size) (hlv : 0 < v.size) (hou : o₁ + 24 * u.size ≤ scratchBytes) (hov : o₂ + 24 * v.size ≤ scratchBytes)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 3784) (dot u v) → DotFrame m0 st.data m' →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', p⟩) : Eventually (step1 Host.exe) R st := by
  have he : frameBytes + dotStack ≤ verifyLayerStack := by native_decide
  have ho := (ctx h).outOk (hb.at_ h) he (show 3784 + 24 ≤ frameBytes by native_decide)
  have pre : DotPre st.data := by
    unfold DotPre
    rw [x0]
    exact ⟨(ctx h).stackOk (hb.at_ h) he, scratch_slice h hb he h1 hl hlu hou hu,
      scratch_slice h hb he h2 hr hlv hov hv, ⟨ho.1, ho.2.1⟩, ho.2.2.2.2.1,
      by rw [hl, hr]; omega⟩
  refine call_foot h hb he (show 3784 + 24 ≤ localBytes by native_decide)
    (fun _ hw ↦ Or.inr hw) hDot hpc pre (fun m' hp ↦ ⟨?_, hp.2.2⟩) fun m' hb' hp hg hs ↦ ?_
  · have hs := hp.2.1
    unfold Changes at hs
    rw [x0] at hs
    exact NativeRustcVm.SameOutside.mono hs fun _ hh ↦ hh.symm
  · have hew := hp.1
    rw [x0, local_slice h1 hl hu, local_slice h2 hr hv] at hew
    exact cont m' hb' hew (dot_frame_call h hb (Nat.le_refl _) hs hp.2.2.2.2 (fun _ hw ↦ .inr hw)) hg

private abbrev loopKeeps : List XReg := [.X21, .X22, .X26, .X28, .X29]

private theorem loopKeeps_saved {r : XReg} (hr : r ∈ loopKeeps) : calleeSaved r = true := by
  simp only [loopKeeps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

private structure DotLive (m0 start : MachineData) (c : KeccakClaimW) (p : Array EW)
    (j : Nat) (m : MachineData) : Prop where
  body : Body m0 m
  kept : DotFrame m0 start m
  sum : accumAt m (localAcc p c.weights j)
  count : m.regs.X24.toBitVec = BitVec.ofNat 64 (25 - j)
  row : m.regs.X25.toBitVec = layerInputWeights m0 + BitVec.ofNat 64 (1536 * j)
  lane : m.regs.X27.toBitVec = loc m0 (2824 + 24 * j)
  fixed : ∀ r ∈ loopKeeps, m.regs.getXReg r = start.regs.getXReg r

private theorem dot_NoWrite {m m' : MachineData} {S : SState} (hm : Match (localEnv m0 m) S m')
    (hwf : (localEnv m0 m).WF) (hw : S.mem = []) : DotFrame m0 m m' :=
  ⟨NativeRustcVm.SameOutside.of_eq (hm.dmem_eq hwf hw) _, hm.kept hwf⟩

private theorem dot_step (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hDot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {start : MachineData} (hStart : Body m0 start) {p : Array EW} (hpSize : p.size = 11)
    (hW : NativeRustcVm.KeccakGkr.WeightsAt start.dmem (layerInputWeights m0) c)
    (hL : EWsAt start.dmem (loc m0 2824) (laneEq p).toList)
    (hZ : EWsAt start.dmem (off (sA m0) eqOff) (sliceEq p).toList)
    (h26 : start.regs.X26.toBitVec = off (sA m0) eqOff)
    {st : MachineState} {j : Nat} (hj : j < 25)
    (hpc : st.pc = Host.addrOf (k + b51Offset)) (hi : DotLive m0 start c p j st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + if j + 1 = 25 then b54Offset else b51Offset) →
      DotLive m0 start c p (j + 1) st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have szL := (eq_sizes hpSize).1
  have szZ := (eq_sizes hpSize).2
  have szW : c.weights.size = 1600 := hW.1
  have szR := laneRow_size szW hj
  have off_bound : inOff m0 ≤ 38400 := by unfold inOff; split <;> native_decide
  have hWspan : inOff m0 + 24 * c.weights.size ≤ scratchBytes := by
    rw [szW]; change inOff m0 + 24 * 1600 ≤ 167400; omega
  have hRowSpan : (inOff m0 + 1536 * j) + 24 * (laneRow c.weights j).size ≤ scratchBytes := by
    rw [szR]; change inOff m0 + 1536 * j + 24 * 64 ≤ 167400; omega
  have hZspan : eqOff + 24 * (sliceEq p).size ≤ scratchBytes := by rw [szZ]; native_decide
  have weightAt : EWsAt st.data.dmem (layerInputWeights m0) c.weights.toList := by
    rw [input_at]
    have hw := hW.2
    rw [input_at] at hw
    exact hi.kept.scratch h hStart (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; exact hWspan) hw
  have zAt := hi.kept.scratch h hStart (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; exact hZspan) hZ
  have rowAt := weight_row (j := j) ⟨hW.1, weightAt⟩
  have rowAddr : layerInputWeights m0 + BitVec.ofNat 64 (1536 * j) = off (sA m0) (inOff m0 + 1536 * j) := by
    rw [input_at, off, off, NativeRustcVm.addr_add_add]
  rw [rowAddr] at rowAt
  refine block h hi.body (blk hp b51_in_code (by simp [b51])) e51 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hdm1 := hm1.dmem_eq (wf_fr h hi.body) rfl
  have frame1 := dot_NoWrite hm1 (wf_fr h hi.body) rfl
  have x1 : st1.data.regs.X1.toBitVec = off (sA m0) eqOff :=
    (hm1.regs .X1 (.reg .X26) rfl).trans
      ((congrArg UInt64.toBitVec (hi.fixed .X26 (by simp [loopKeeps]))).trans h26)
  have x3 : st1.data.regs.X3.toBitVec = off (sA m0) (inOff m0 + 1536 * j) :=
    (hm1.regs .X3 (.reg .X25) rfl).trans (hi.row.trans rowAddr)
  have xn : st1.data.regs.X2.toNat = (sliceEq p).size :=
    (word_bitVec.trans (congrArg BitVec.toNat (hm1.regs .X2 (.lit 64) rfl))).trans szZ.symm
  have xr : st1.data.regs.X4.toNat = (laneRow c.weights j).size :=
    (word_bitVec.trans (congrArg BitVec.toNat (hm1.regs .X4 (.lit 64) rfl))).trans szR.symm
  refine dot_call_local h hb1 hDot (p := Host.addrOf (k + b52Offset))
    (by simpa only [PcOk, Nat.add_assoc, b51_next] using hc1)
    (hm1.regs .X0 (.ptr 0 3784) rfl) x1 x3 (hdm1.symm ▸ zAt) (hdm1.symm ▸ rowAt)
    xn xr (by omega) (by omega) hZspan hRowSpan fun m2 hb2 hdot df2 sav2 ↦ ?_
  have df := hi.kept.trans (frame1.trans df2)
  have laneAt : EWsAt m2.dmem (loc m0 2824) (laneEq p).toList := by
    have ll : (laneEq p).toList.length = 32 := by rw [Array.length_toList, szL]
    have hl := (NativeRustcVm.length_ewsBytes (laneEq p).toList).trans (congrArg (24 * ·) ll)
    exact df.localBytes h hStart (by rw [hl]; native_decide) (.inl (by rw [hl]; native_decide)) (.inl (by rw [hl]; native_decide)) hL
  have hlane := elemAt laneAt (i := j) (by omega)
  refine block h hb2 (blk hp b52_in_code (by simp [b52])) e52 rfl rfl (by native_decide)
    fun st3 hb3 hm3 hc3 ↦ ?_
  have hdm3 : st3.data.dmem = m2.dmem := hm3.dmem_eq (wf_fr h hb2) rfl
  have df3 := dot_NoWrite hm3 (wf_fr h hb2) rfl
  have keep1 (r : XReg) (hr : calleeSaved r = true) : st1.data.regs.getXReg r = st.data.regs.getXReg r := by
    apply keep_regs hm1
    cases r <;> first | rfl | exact absurd hr (by native_decide)
  have keep3 (r : XReg) (hr : calleeSaved r = true) : st3.data.regs.getXReg r = st.data.regs.getXReg r := by
    have hk : st3.data.regs.getXReg r = m2.regs.getXReg r := by
      apply keep_regs hm3
      cases r <;> first | rfl | exact absurd hr (by native_decide)
    exact hk.trans ((sav2 r hr).trans (keep1 r hr))
  have hx1 : st3.data.regs.X1.toBitVec = loc m0 (2824 + 24 * j) :=
    (hm3.regs .X1 (.reg .X27) rfl).trans <|
      (congrArg UInt64.toBitVec ((sav2 .X27 rfl).trans (keep1 .X27 rfl))).trans hi.lane
  have hLaneBound : 2824 + 24 * j + 24 ≤ frameBytes := by change _ ≤ 3904; omega
  refine mul_locals h hb3 hMul (o := 3664) (i := 2824 + 24 * j) (j := 3784)
    (by native_decide) hLaneBound (by native_decide) (p := Host.addrOf (k + b53Offset))
    (by simpa only [PcOk, Nat.add_assoc, b52_next] using hc3)
    (hm3.regs .X0 (.ptr 0 3664) rfl) hx1 (hm3.regs .X2 (.ptr 0 3784) rfl)
    (hdm3.symm ▸ hlane) (hdm3.symm ▸ hdot) fun m4 hb4 hProd sav4 hk4 hs4 ↦ ?_
  have df4 := dot_frame_call h hb3 (N := ewMulStack) (by native_decide) hs4 hk4 (fun _ hw ↦ .inl hw)
  have keep4 (r : XReg) (hr : calleeSaved r = true) := (sav4 r hr).trans (keep3 r hr)
  have hcount : m4.regs.X24.toBitVec = BitVec.ofNat 64 (25 - j) :=
    (congrArg UInt64.toBitVec (keep4 .X24 rfl)).trans hi.count
  have hsum4 : accumAt m4 (localAcc p c.weights j) := fun i ↦
    (keep4 _ (by fin_cases i <;> rfl)).trans (hi.sum i)
  refine block h hb4 (blk hp b53_in_code (by simp [b53])) e53 rfl rfl (by native_decide)
    fun st5 hb5 hm5 hc5 ↦ ?_
  have df5 := dot_NoWrite hm5 (wf_fr h hb4) rfl
  have hn : st5.pc = Host.addrOf (k + if j + 1 = 25 then b54Offset else b51Offset) := by
    have hbEval : (.not (.cmp .eq .W64 (.reg .X24) (.lit 1)) : SBool).eval (localEnv m0 m4) =
        !(BitVec.ofNat 64 (25 - j) == 1#64) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
      change (!(m4.regs.X24.toBitVec == 1#64)) = _
      rw [hcount]
    by_cases hlast : j + 1 = 25
    · have hOne : 25 - j = 1 := by omega
      have hn := (branch_at hc5).2 (by rw [hbEval, hOne]; native_decide)
      simpa only [Nat.add_assoc, b53_next, hlast, ite_true] using hn
    · have ho : (BitVec.ofNat 64 (25 - j) == 1#64) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro he
        have he' := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he'
        change 25 - j = 1 at he'
        omega
      have hn := (branch_at hc5).1 (by rw [hbEval, ho]; rfl)
      simpa only [hlast, ite_false] using hn.trans (hp.label (j := b51Offset) label_26_at)
  have acc5 : accumAt st5.data (localAcc p c.weights (j + 1)) := by
    intro i
    rw [localAcc_add hpSize szW hj]
    apply UInt64.toBitVec_inj.mp
    have hv := hm5.regs (regs0 i) (sumTerm (elemLoad 3664 i) (.reg (regs0 i))) (by fin_cases i <;> rfl)
    rw [hv]
    simp only [Sym.eval, BinOp.apply, low_W64, ext]
    have hProdI := elemLoad_eval (L := inferInstance) hProd i
    have hAccI := congrArg UInt64.toBitVec (hsum4 i)
    change (elemLoad 3664 i).eval (localEnv m0 m4) ^^^ (m4.regs.getXReg (regs0 i)).toBitVec = _
    rw [hProdI, hAccI, BitVec.xor_comm]
    fin_cases i <;> rfl
  refine cont st5 hn ⟨hb5, df.trans (df3.trans (df4.trans df5)), acc5, ?_, ?_, ?_, ?_⟩
  · have hc := hm5.regs .X24 (.bin .sub .W64 (.reg .X24) (.lit 1)) rfl
    change st5.data.regs.X24.toBitVec = _ at hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext] at hc
    change _ = m4.regs.X24.toBitVec - 1#64 at hc
    rw [hc, hcount]
    have hj'' : 25 - j = (25 - (j + 1)) + 1 := by omega
    conv_lhs => rw [hj'', BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · have hc := hm5.regs .X25 (.bin .add .W64 (.reg .X25) (.lit 1536)) rfl
    change st5.data.regs.X25.toBitVec = _ at hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext] at hc
    change _ = m4.regs.X25.toBitVec + 1536#64 at hc
    rw [hc, show m4.regs.X25 = st.data.regs.X25 from keep4 .X25 rfl, hi.row]
    change (layerInputWeights m0 + BitVec.ofNat 64 (1536 * j)) + BitVec.ofNat 64 1536 = _
    rw [NativeRustcVm.addr_add_add, show 1536 * j + 1536 = 1536 * (j + 1) by omega]
  · have hc := hm5.regs .X27 (.bin .add .W64 (.reg .X27) (.lit 24)) rfl
    change st5.data.regs.X27.toBitVec = _ at hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext] at hc
    change _ = m4.regs.X27.toBitVec + 24#64 at hc
    rw [hc, show m4.regs.X27 = st.data.regs.X27 from keep4 .X27 rfl, hi.lane]
    change (base m0 frameBytes + BitVec.ofNat 64 (2824 + 24 * j)) + BitVec.ofNat 64 24 = _
    rw [NativeRustcVm.addr_add_add, show 2824 + 24 * j + 24 = 2824 + 24 * (j + 1) by omega]
  · intro r hr
    have hh : st5.data.regs.getXReg r = m4.regs.getXReg r := by
      apply keep_regs hm5
      simp only [loopKeeps, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact hh.trans ((keep4 r (loopKeeps_saved hr)).trans (hi.fixed r hr))

private theorem dot_loop (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hDot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {p : Array EW} (hpSize : p.size = 11)
    (hW : NativeRustcVm.KeccakGkr.WeightsAt st.data.dmem (layerInputWeights m0) c)
    (hL : EWsAt st.data.dmem (loc m0 2824) (laneEq p).toList)
    (hZ : EWsAt st.data.dmem (off (sA m0) eqOff) (sliceEq p).toList)
    (h26 : st.data.regs.X26.toBitVec = off (sA m0) eqOff)
    (hpc : st.pc = Host.addrOf (k + b51Offset)) (hi : DotLive m0 st.data c p 0 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b54Offset) ∧
      DotLive m0 st.data c p 25 st'.data) st := by
  refine Sym.loop (fun n st' ↦ ∃ j, n = 25 - j ∧ j < 25 ∧
    st'.pc = Host.addrOf (k + b51Offset) ∧ DotLive m0 st.data c p j st'.data) ?_
    ⟨0, rfl, by native_decide, hpc, hi⟩
  intro _ st' ⟨j, hrem, hj, hpc', hj'⟩
  refine dot_step hp h hDot hMul hi.body hpSize hW hL hZ h26 hj hpc' hj' fun s' hc ho ↦ .done _ ?_
  by_cases hlast : j + 1 = 25
  · exact .inl ⟨by simpa only [hlast, ite_true] using hc, hlast ▸ ho⟩
  · exact .inr ⟨25 - (j + 1), by omega, j + 1, rfl, by omega, by simpa only [hlast, ite_false] using hc, ho⟩

private theorem keep_scratch_stack {m m' : MachineData} (h : VerifyLayerPre a s c m0)
    (hs : SameOutside m.dmem m'.dmem (InRange (stackBelow m0 verifyLayerStack) verifyLayerStack))
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ scratchBytes)
    (hw : NativeRustcVm.BytesAt m.dmem (off (sA m0) o) bs) :
    NativeRustcVm.BytesAt m'.dmem (off (sA m0) o) bs := by
  refine hw.of_sameOutside hs fun i hi hq ↦ ?_
  have hpos : 0 < bs.length := by omega
  exact NativeRustcVm.Apart.not_inRange_add (scratch_apart h hpos ho) (scratch_nw h ho)
    (Bus.stack_noWrap h.1) hi hq

/-- Sum the twenty-five slice dots against their lane weights. -/
theorem local_dot_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hDot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {s' : TState} {ch val : EW} {point p t : Array EW}
    (hpc : st.pc = Host.addrOf (k + b50Offset)) (hi : AtLocalEq a m0 st.data s' c ch val point p t)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b54Offset) → AtCheckedDot a m0 st'.data s' c ch val point p t →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine block h hi.body (blk hp b50_in_code (by simp [b50])) e50 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hwf := wf_fr h hi.body
  have hs := Bus.same_of_writes_in hm1 hwf (r := 0) rfl (Bus.frame_mapped h.1 bounds_frame).2
    (lo := 96) (hi := 104) (by native_decide) (by native_decide) (by native_decide)
  have hs' : SameOutside st.data.dmem st1.data.dmem (InRange (stackBelow m0 verifyLayerStack) verifyLayerStack) :=
    NativeRustcVm.SameOutside.mono hs fun _ hw ↦
      (ctx h).inRange_frame (range_sub (ctx h).noWrap_fr (show 96 + 8 ≤ frameBytes by native_decide) hw)
  have ht1 := keep_ts_local h hi.body (N := 0) (o := 96) (n := 8) (by native_decide) (by native_decide)
    (hm1.kept hwf) (NativeRustcVm.SameOutside.mono hs (fun _ hw ↦ .inr hw)) hi.ts
  have szL := (eq_sizes hi.localSize).1
  have szZ := (eq_sizes hi.localSize).2
  have szW : c.weights.size = 1600 := hi.bitWeights.1
  have hW1 : NativeRustcVm.KeccakGkr.WeightsAt st1.data.dmem (layerInputWeights m0) c := by
    refine ⟨hi.bitWeights.1, ?_⟩
    have hW := hi.bitWeights.2
    rw [input_at] at hW ⊢
    apply keep_scratch_stack h hs' _ hW
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szW]
    unfold inOff
    split <;> native_decide
  have hZ1 : EWsAt st1.data.dmem (off (sA m0) eqOff) (sliceEq p).toList :=
    keep_scratch_stack h hs' (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szZ]; native_decide) hi.sliceAt
  have retain1 (o : Nat) (bs : List UInt8) :
      o + bs.length ≤ frameBytes → (o + bs.length ≤ 96 ∨ 104 ≤ o) →
      NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs → NativeRustcVm.BytesAt st1.data.dmem (loc m0 o) bs :=
    fun ho hd hw ↦ keep_local_block h hi.body hm1 (lo := 96) (hi := 104) (by native_decide) (by native_decide) (by native_decide) hw ho hd
  have hL1 : EWsAt st1.data.dmem (loc m0 2824) (laneEq p).toList :=
    retain1 _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szL]; native_decide) (.inr (by native_decide)) hi.laneAt
  have hr27 : st.data.regs.X27 = point.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [hi.x27, UInt64.toNat_ofNat_of_lt']
    exact hi.pointSize.trans_lt (by native_decide)
  have len1 : WordAt st1.data.dmem (loc m0 96) point.size.toUInt64 := by
    have hw := Bus.wordAt_write hm1 (r := 0) (o := 96) (sz := frameBytes) rfl (by native_decide) (v := .reg .X27) (by native_decide)
    change WordAt st1.data.dmem (loc m0 96) (UInt64.ofBitVec st.data.regs.X27.toBitVec) at hw
    rwa [UInt64.ofBitVec_toBitVec, hr27] at hw
  have keep1 : ∀ r ∈ loopKeeps, st1.data.regs.getXReg r = st.data.regs.getXReg r := by
    intro r hr
    apply keep_regs hm1
    simp only [loopKeeps, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
  have x26 : st1.data.regs.X26.toBitVec = off (sA m0) eqOff :=
    (congrArg UInt64.toBitVec (keep1 .X26 (by simp [loopKeeps]))).trans hi.x26
  have hLive : DotLive m0 st1.data c p 0 st1.data := by
    refine ⟨hb1, ⟨NativeRustcVm.SameOutside.refl _ _, fun _ h' ↦ h'⟩, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
    · intro i
      apply UInt64.toBitVec_inj.mp
      have hzero : (limbs (localAcc p c.weights 0) i).toBitVec = 0#64 := by
        have hzero' : localAcc p c.weights 0 = 0 := by simp [localAcc]
        rw [hzero']
        fin_cases i <;> rfl
      rw [hzero]
      exact hm1.regs (regs0 i) (.lit 0) (by fin_cases i <;> rfl)
    · exact hm1.regs .X24 (.lit 25) rfl
    · change _ = layerInputWeights m0 + BitVec.ofNat 64 0
      rw [NativeRustcVm.addr_add_zero]
      exact (hm1.regs .X25 (.reg .X25) rfl).trans hi.x25
    · exact hm1.regs .X27 (.ptr 0 2824) rfl
  refine (dot_loop hp h hDot hMul hi.localSize hW1 hL1 hZ1 x26
    (by simpa only [PcOk, Nat.add_assoc, b50_next] using hc1) hLive).bind fun st2 ⟨hc2, h2⟩ ↦ ?_
  have hKeep (r : XReg) (hr : r ∈ loopKeeps) := (h2.fixed r hr).trans (keep1 r hr)
  have retain2 (o : Nat) (bs : List UInt8) :
      o + bs.length ≤ frameBytes → (o + bs.length ≤ 3664 ∨ 3688 ≤ o) →
      (o + bs.length ≤ 3784 ∨ 3808 ≤ o) → NativeRustcVm.BytesAt st1.data.dmem (loc m0 o) bs →
      NativeRustcVm.BytesAt st2.data.dmem (loc m0 o) bs :=
    fun ho h' h'' hw ↦ h2.kept.localBytes h hb1 ho h' h'' hw
  have low (o : Nat) (bs : List UInt8) (ho : o + bs.length ≤ 3592) (hd : o + bs.length ≤ 96 ∨ 104 ≤ o)
      (hw : NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs) : NativeRustcVm.BytesAt st2.data.dmem (loc m0 o) bs :=
    retain2 _ _ (ho.trans (by native_decide)) (.inl (ho.trans (by native_decide))) (.inl (ho.trans (by native_decide)))
      (retain1 _ _ (ho.trans (by native_decide)) hd hw)
  have pointLen : point.toList.length ≤ 30 := by simpa using hi.pointSize
  have pt := low _ _ (by rw [NativeRustcVm.length_ewsBytes]; omega) (.inr (by native_decide)) hi.pointAt
  have tr := low _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) hi.tr
  have sc := low _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) hi.scratch
  have wt := low _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) hi.weights
  have cl := low _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes])) hi.claim
  have md := low _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) hi.muDest
  have tv := low _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.tSize]; native_decide)
    (.inr (by native_decide)) hi.tAt
  have κ1 := retain1 _ _ (by rw [NativeRustcVm.length_ewBytes]; native_decide)
    (.inr (by native_decide)) hi.kappa
  have κ2 := retain2 _ _ (by rw [NativeRustcVm.length_ewBytes]; native_decide)
    (.inr (by native_decide)) (.inl (by rw [NativeRustcVm.length_ewBytes]; native_decide)) κ1
  have mu : BufEWAt st2.data.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList := by
    refine ⟨hi.muAt.1, low _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide) (.inr (by native_decide)) hi.muAt.2.1, ?_⟩
    rw [loc, NativeRustcVm.addr_add_add]
    apply low 1360
    · rw [NativeRustcVm.length_ewsBytes]; have := hi.muAt.1; omega
    · exact .inr (by native_decide)
    · change EWsAt st.data.dmem (base m0 frameBytes + BitVec.ofNat 64 (1352 + 8)) _
      rw [← NativeRustcVm.addr_add_add]
      exact hi.muAt.2.2
  have lane2 := retain2 _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szL]; native_decide)
    (.inl (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szL]; native_decide))
    (.inl (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szL]; native_decide)) hL1
  have slice2 := h2.kept.scratch h hb1 (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, szZ]; native_decide) hZ1
  refine cont st2 hc2 ⟨h2.body, h2.kept.transcript h hb1 ht1, pt, hi.pointSize, tv, hi.tSize, κ2, mu, tr, sc, wt, cl, md,
    retain2 _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide))
      (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) len1, lane2, szL, slice2, szZ,
    ?_, ?_, ?_, h2.sum 0, h2.sum 1, h2.sum 2, ?_, ?_⟩
  · exact (hKeep .X21 (by simp [loopKeeps])).trans hi.x21
  · exact (hKeep .X29 (by simp [loopKeeps])).trans hi.x29
  · exact (hKeep .X22 (by simp [loopKeeps])).trans hi.x22
  · exact (congrArg UInt64.toBitVec (hKeep .X26 (by simp [loopKeeps]))).trans hi.x26
  · exact (congrArg UInt64.toBitVec (hKeep .X28 (by simp [loopKeeps]))).trans hi.x28

private theorem run_kernel (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hEq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {p : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel ∧ retOf st.data = p)
    (pre : EqKernelPre st.data) {xs : Array EW} {n o k' : Nat} {addr : BitVec 64}
    (hIn : slice st.data st.data.regs.X0 st.data.regs.X1 = xs)
    (h1 : st.data.regs.X1.toNat = xs.size) (h2 : st.data.regs.X2.toBitVec = addr)
    (h3 : st.data.regs.X3.toNat = n) (hcap : 2 ^ xs.size ≤ n) (hok : o + k' ≤ localBytes)
    (hFoot : ∀ q, InRange addr (24 * n) q → outs m0 q ∨ InRange (loc m0 o) k' q)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWsAt m'.dmem addr (eqKernel xs).toList → m'.regs.X0 = 1 →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem →
      SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data eqKernelStack) eqKernelStack q ∨ InRange addr (24 * n) q) →
      Eventually (step1 Host.exe) R ⟨m', p⟩) : Eventually (step1 Host.exe) R st := by
  have he : frameBytes + eqKernelStack ≤ verifyLayerStack := by native_decide
  refine call_foot h hb he hok hFoot hEq hpc pre (fun m' hp ↦ ⟨?_, hp.2.2⟩) fun m' hb' hp hg hs ↦ ?_
  · have hs := hp.2.1
    unfold Changes at hs
    rw [h2, h3] at hs
    exact NativeRustcVm.SameOutside.mono hs fun _ hh ↦ hh.symm
  · have ret := hp.1
    rw [h1, h2, h3, hIn, ite_eq_left hcap] at ret
    exact cont m' hb' ret.2.2 ret.1 hg hp.2.2.2.2 hs

private theorem kernel_ok_branch (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {st : MachineState} (hb : Body m0 st.data) {j n : Nat} {b : List Directive} {S : SState}
    (hbCode : b.IsInfixAt code j) (hne : b ≠ []) (hpc : st.pc = Host.addrOf (k + j))
    (hn : j + b.length = n)
    (he : exec b frS = some (S, .cond (.not (.bit .W32 (.reg .X0) 0)) label_36))
    (hsp : S.sp = frS.sp) (hmem : S.mem = [])
    (hregs : ∀ r', calleeSaved r' = true → S.reg r' = some (.reg r'))
    (h0 : st.data.regs.X0 = 1) {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → m'.dmem = st.data.dmem →
      (∀ r', calleeSaved r' = true → m'.regs.getXReg r' = st.data.regs.getXReg r') →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + n)⟩) :
    Eventually (step1 Host.exe) R st := by
  refine block h hb (blk hp hbCode hne) he hpc hsp (by simp [hmem])
    fun st' hb' hm hc ↦ ?_
  have hc' := (branch_at hc).2 (by
    have hreg : st.data.regs.getXReg .X0 = 1 := h0
    simp only [SBool.eval, Sym.eval, Env.ofMachine, hreg]
    native_decide)
  have hc'' : st'.pc = Host.addrOf (k + n) := by simpa only [Nat.add_assoc, hn] using hc'
  have hrun := cont st'.data hb' (hm.dmem_eq (wf_fr h hb) hmem) (fun r hr ↦ keep_regs hm (hregs r hr))
  cases st' with
  | mk m' pc =>
    change pc = Host.addrOf (k + n) at hc''
    subst pc
    exact hrun

private theorem local_slice_ok {m : MachineData} (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {o n N : Nat} {r sz : UInt64} (hN : frameBytes + N ≤ verifyLayerStack)
    (ho : o + 24 * n ≤ frameBytes) (hr : r.toBitVec = loc m0 o) (hn : sz.toNat = n) : SliceOk m r sz N := by
  unfold SliceOk Readable OffStack
  rw [hr, hn]
  have hok := (ctx h).outOk (hb.at_ h) hN ho
  exact ⟨⟨hok.1, hok.2.1⟩, hok.2.2.2.2.1⟩

private theorem eqSep (h : VerifyLayerPre a s c m0) :
    Apart (off (sA m0) eqOff) 1536 (layerInputWeights m0) weightsBytes := by
  have hn := (ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)).2
  rw [input_at]
  have ha := NativeRustcVm.apart_of_le (N := scratchBytes) (o := eqOff) (n := 1536)
    (o' := inOff m0) (n' := weightsBytes) hn (by native_decide)
    (by unfold inOff; split <;> native_decide) (.inr (by unfold inOff; split <;> native_decide))
  exact ha

private theorem eq_transcript_sep (h : VerifyLayerPre a s c m0) :
    Apart (off (sA m0) eqOff) 1536 (tA m0) tstateBytes ∧ Apart (off (sA m0) eqOff) 1536 a.addr a.size := by
  have ha : Apart (tA m0) tstateBytes (sA m0) scratchBytes :=
    NativeRustcVm.Disjoint.apart (pre_areas h).2.1 (i := 1) (j := 3)
      (show 1 < 4 by native_decide) (show 3 < 4 by native_decide) (by native_decide)
  have ha' : Apart (sA m0) scratchBytes a.addr a.size :=
    ws_ro h (w := ⟨sA m0, scratchBytes⟩) (r := a) (by simp) (by simp)
  have hn : (sA m0).toNat + scratchBytes ≤ 2 ^ 64 := (ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)).2
  have he : (off (sA m0) eqOff).toNat = (sA m0).toNat + eqOff :=
    NativeRustcVm.toNat_add_ofNat (by change (sA m0).toNat + 167400 ≤ 2 ^ 64 at hn; change _ + 161280 < _; omega)
  have hs : (sA m0).toNat ≤ (off (sA m0) eqOff).toNat := by rw [he]; omega
  have ht : (off (sA m0) eqOff).toNat + 1536 ≤ (sA m0).toNat + scratchBytes := by
    rw [he]; change (sA m0).toNat + 161280 + 1536 ≤ (sA m0).toNat + 167400; omega
  exact ⟨(NativeRustcVm.Apart.mono_right ha hs ht).symm,
    (NativeRustcVm.Apart.mono_right ha'.symm hs ht).symm⟩

/-- Build the two kernels of the local point, in scratch (slice) and in the frame (lane). -/
theorem local_eq_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hEq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {st : MachineState} {s' : TState} {ch val : EW} {point p t : Array EW}
    (hpc : st.pc = Host.addrOf (k + b46Offset)) (hi : AtLocalCheck a m0 st.data s' c ch val point p t)
    {R : MachineState → Prop}
    (cont : ∀ m', AtLocalEq a m0 m' s' c ch val point p t →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b50Offset)⟩) :
    Eventually (step1 Host.exe) R st := by
  have hN : frameBytes + eqKernelStack ≤ verifyLayerStack := by native_decide
  have zSize : (p.extract 0 6).size = 6 := by simp [hi.localSize]
  have lSize : (p.extract 6 p.size).size = 5 := by simp [hi.localSize]
  have zAt : EWsAt st.data.dmem (loc m0 2488) (p.extract 0 6).toList := by
    rw [Array.toList_extract, List.extract_eq_drop_take']; exact hi.localAt.take 6
  have lAt : EWsAt st.data.dmem (loc m0 2632) (p.extract 6 p.size).toList := by
    have ha := hi.localAt.drop 6
    have hlen : p.toList.length = p.size := Array.length_toList
    rw [Array.toList_extract, List.extract_eq_drop_take', ← hlen, List.take_length]
    rw [loc, NativeRustcVm.addr_add_add] at ha
    exact ha
  have outEq : Apart (off (sA m0) eqOff) 1536 (stackBelow m0 verifyLayerStack) verifyLayerStack :=
    scratch_apart h (by native_decide) (by native_decide)
  have eqNW : NoWrap (off (sA m0) eqOff) 1536 := scratch_nw h (by native_decide)
  refine block h hi.body (blk hp b46_in_code (by simp [b46])) e46 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wf_fr h hi.body) rfl
  have keep1 (r : XReg) (hr : calleeSaved r = true) : st1.data.regs.getXReg r = st.data.regs.getXReg r := by
    apply keep_regs hm1
    cases r <;> first | rfl | exact absurd hr (by native_decide)
  have x0 : st1.data.regs.X0.toBitVec = loc m0 2488 := hm1.regs .X0 (.ptr 0 2488) rfl
  have x1 : st1.data.regs.X1.toNat = 6 := word_bitVec.trans (congrArg BitVec.toNat (hm1.regs .X1 (.lit 6) rfl))
  have x2 : st1.data.regs.X2.toBitVec = off (sA m0) eqOff :=
    (hm1.regs .X2 (.reg .X26) rfl).trans hi.x26
  have x3 : st1.data.regs.X3.toNat = 64 := word_bitVec.trans (congrArg BitVec.toNat (hm1.regs .X3 (.lit 64) rfl))
  have pre1 : EqKernelPre st1.data := by
    refine ⟨(ctx h).stackOk (hb1.at_ h) hN, by rw [x1]; native_decide,
      local_slice_ok h hb1 hN (show 2488 + 24 * 6 ≤ frameBytes by native_decide) x0 x1, ?_, ?_⟩
    · unfold SliceOk Readable OffStack
      rw [x2, x3]
      have hm := (ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)).1
      have hmap := NativeRustcVm.Mapped.sub hm (show eqOff + 1536 ≤ scratchBytes by native_decide)
      exact ⟨⟨fun i hii ↦ hb1.kept _ (hmap i hii), eqNW⟩, (ctx h).apart (hb1.at_ h) hN outEq⟩
    · rw [x0, x1, x2, x3]
      exact (ctx h).apart_of_stack (by native_decide) outEq
  have hSlice1 := local_slice x0 (x1.trans zSize.symm) (hd1.symm ▸ zAt)
  have footZ (q : BitVec 64) (hq : InRange (off (sA m0) eqOff) 1536 q) : outs m0 q := by
    right; right
    have he : off (sA m0) eqOff = off (sA m0) weightsOff + BitVec.ofNat 64 (eqOff - weightsOff) := by
      rw [off, off, NativeRustcVm.addr_add_add]
      rfl
    rw [he] at hq
    exact range_sub (scratch_nw h (show weightsOff + (NativeRustcVm.KeccakGkr.rowsOff - weightsOff) ≤ scratchBytes by native_decide))
      (by native_decide) hq
  refine run_kernel h hb1 hEq (p := Host.addrOf (k + b47Offset))
    (by simpa only [PcOk, Nat.add_assoc, b46_next] using hc1) pre1 hSlice1 (x1.trans zSize.symm) x2 x3
    (by rw [zSize]; native_decide) (o := 0) (k' := 0) (by native_decide) (fun q hq ↦ .inl (footZ q hq))
    fun m2 hb2 hZ hz keep2 hk2 hs2 ↦ ?_
  have hkEq (q : BitVec 64) (hq : InRange (stackBelow st1.data eqKernelStack) eqKernelStack q) :
      InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q :=
    (ctx h).inRange_stack (hb1.at_ h) hN hq
  have keepLocal2 (o : Nat) (bs : List UInt8) (ho : o + bs.length ≤ frameBytes)
      (hw : NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs) :
      NativeRustcVm.BytesAt m2.dmem (loc m0 o) bs := by
    refine keep_local h hb1 hN hs2 ho (fun i hii hq ↦ ?_) (hd1.symm ▸ hw)
    have hh : (base m0 frameBytes).toNat + frameBytes ≤ 2 ^ 64 := (ctx h).noWrap_fr
    have hloc : InRange (base m0 frameBytes) frameBytes (loc m0 (o + i)) :=
      NativeRustcVm.inRange_add (by omega) (by omega)
    have hl := (ctx h).inRange_frame hloc
    exact NativeRustcVm.Apart.not_inRange outEq eqNW (Bus.stack_noWrap h.1) hq hl
  have ts2 : TStateAt m2.dmem (tA m0) a s' := by
    have ht : TStateAt st1.data.dmem (tA m0) a s' := hd1.symm ▸ hi.ts
    refine ht.frame hk2 (fun q hq ↦ ?_) hs2
    rcases hq with hq | hq
    · exact ⟨NativeRustcVm.Apart.not_inRange (ws_stack h (w := ⟨tA m0, tstateBytes⟩) (by simp)).symm
        (Bus.stack_noWrap h.1) ht.footprint.1.2 (hkEq q hq),
        NativeRustcVm.Apart.not_inRange (ro_stack h (r := a) (by simp)).symm
          (Bus.stack_noWrap h.1) ht.footprint.2.1.2 (hkEq q hq)⟩
    · have hsep := eq_transcript_sep h
      exact ⟨NativeRustcVm.Apart.not_inRange hsep.1 eqNW ht.footprint.1.2 hq,
        NativeRustcVm.Apart.not_inRange hsep.2 eqNW ht.footprint.2.1.2 hq⟩
  refine kernel_ok_branch hp h hb2 b47_in_code (by simp [b47]) rfl b47_next e47 rfl rfl
    (by intro r _; cases r <;> rfl) hz fun m3 hb3 hd3 keep3 ↦ ?_
  refine block h hb3 (blk hp b48_in_code (by simp [b48])) e48 rfl rfl (by native_decide)
    fun st4 hb4 hm4 hc4 ↦ ?_
  have hd4 : st4.data.dmem = m2.dmem := (hm4.dmem_eq (wf_fr h hb3) rfl).trans hd3
  have y0 : st4.data.regs.X0.toBitVec = loc m0 2632 := by
    have hh := hm4.regs .X0 (.bin .add .W64 (.reg .X19) (.lit 144)) rfl
    change st4.data.regs.X0.toBitVec = _ at hh
    simp only [Sym.eval, BinOp.apply, ext, low_W64] at hh
    change _ = m3.regs.X19.toBitVec + 144#64 at hh
    rw [hh, show m3.regs.X19 = st.data.regs.X19 from (keep3 .X19 rfl).trans ((keep2 .X19 rfl).trans (keep1 .X19 rfl)),
      hi.x19]
    change (base m0 frameBytes + BitVec.ofNat 64 2488) + BitVec.ofNat 64 144 = _
    rw [NativeRustcVm.addr_add_add]
  have y1 : st4.data.regs.X1.toNat = 5 := word_bitVec.trans (congrArg BitVec.toNat (hm4.regs .X1 (.lit 5) rfl))
  have y2 : st4.data.regs.X2.toBitVec = loc m0 2824 := hm4.regs .X2 (.ptr 0 2824) rfl
  have y3 : st4.data.regs.X3.toNat = 32 := word_bitVec.trans (congrArg BitVec.toNat (hm4.regs .X3 (.lit 32) rfl))
  have pre4 : EqKernelPre st4.data := by
    refine ⟨(ctx h).stackOk (hb4.at_ h) hN, by rw [y1]; native_decide,
      local_slice_ok h hb4 hN (show 2632 + 24 * 5 ≤ frameBytes by native_decide) y0 y1,
      local_slice_ok h hb4 hN (show 2824 + 24 * 32 ≤ frameBytes by native_decide) y2 y3, ?_⟩
    rw [y0, y1, y2, y3]
    unfold Apart
    have he (o : Nat) (ho : o ≤ frameBytes) : (loc m0 o).toNat = m0.regs.SP.toNat - frameBytes + o :=
      (ctx h).frame_toNat ho
    rw [he 2632 (by native_decide), he 2824 (by native_decide)]
    omega
  have lAt4 : EWsAt st4.data.dmem (loc m0 2632) (p.extract 6 p.size).toList := by
    rw [hd4]
    exact keepLocal2 _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, lSize]; native_decide) lAt
  refine run_kernel h hb4 hEq (p := Host.addrOf (k + b49Offset))
    (by simpa only [PcOk, Nat.add_assoc, b48_next] using hc4) pre4
    (local_slice y0 (y1.trans lSize.symm) lAt4) (y1.trans lSize.symm) y2 y3
    (by rw [lSize]; native_decide) (o := 2824) (k' := 768) (by native_decide) (fun _ hw ↦ .inr hw)
    fun m5 hb5 hL hl keep5 hk5 hs5 ↦ ?_
  refine kernel_ok_branch hp h hb5 b49_in_code (by simp [b49]) rfl b49_next e49 rfl rfl
    (by intro r _; cases r <;> rfl) hl fun m6 hb6 hd6 keep6 ↦ ?_
  have ts6 : TStateAt m6.dmem (tA m0) a s' := by
    rw [hd6]
    exact keep_ts_local h hb4 hN (show 2824 + 768 ≤ frameBytes by native_decide) hk5 hs5 (hd4.symm ▸ ts2)
  have save (r : XReg) (hr : calleeSaved r = true) : m6.regs.getXReg r = st.data.regs.getXReg r := by
    have hr4 : st4.data.regs.getXReg r = m3.regs.getXReg r := by
      apply keep_regs hm4
      cases r <;> first | rfl | exact absurd hr (by native_decide)
    exact (keep6 r hr).trans ((keep5 r hr).trans (hr4.trans ((keep3 r hr).trans ((keep2 r hr).trans (keep1 r hr)))))
  have keepLocal (o : Nat) (bs : List UInt8) (ho : o + bs.length ≤ frameBytes)
      (hdis : o + bs.length ≤ 2824 ∨ 3592 ≤ o) (hw : NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs) :
      NativeRustcVm.BytesAt m6.dmem (loc m0 o) bs := by
    rw [hd6]
    refine keep_local h hb4 hN hs5 ho (fun i hii ↦ ?_) (hd4.symm ▸ keepLocal2 o bs ho hw)
    exact Bus.Gkr.not_loc (m0 := m0) (F := frameBytes) (bounds_frame.trans h.1.2.1)
      (o := 2824) (n := 768) (by native_decide) (by omega) (by omega)
  have hs5' : SameOutside st4.data.dmem m5.dmem (InRange (stackBelow m0 verifyLayerStack) verifyLayerStack) := by
    apply NativeRustcVm.SameOutside.mono hs5
    intro q hq
    rcases hq with hq | hq
    · exact (ctx h).inRange_stack (hb4.at_ h) hN hq
    · exact (ctx h).inRange_frame (range_sub (ctx h).noWrap_fr (show 2824 + 768 ≤ frameBytes by native_decide) hq)
  have hweightsBound : inOff m0 + weightsBytes ≤ scratchBytes := by unfold inOff; split <;> native_decide
  have hweightlen : (c.weights.toList.flatMap NativeRustcVm.ewBytes).length = weightsBytes := by
    have hlen : c.weights.toList.length = 1600 := by rw [Array.length_toList]; exact hi.bitWeights.1
    rw [NativeRustcVm.length_ewsBytes, hlen]; rfl
  have weights2 : EWsAt m2.dmem (layerInputWeights m0) c.weights.toList := by
    apply (hd1.symm ▸ hi.bitWeights.2).of_sameOutside hs2
    intro i hii hq
    change i < (c.weights.toList.flatMap NativeRustcVm.ewBytes).length at hii
    rw [hweightlen] at hii
    have hwr : NoWrap (layerInputWeights m0) weightsBytes := by rw [input_at]; exact scratch_nw h hweightsBound
    rcases hq with hq | hq
    · have hap : Apart (layerInputWeights m0) weightsBytes (stackBelow m0 verifyLayerStack) verifyLayerStack := by
        rw [input_at]; exact scratch_apart h (by native_decide) hweightsBound
      exact NativeRustcVm.Apart.not_inRange_add hap hwr (Bus.stack_noWrap h.1) hii (hkEq _ hq)
    · exact NativeRustcVm.Apart.not_inRange_add (eqSep h).symm hwr eqNW hii hq
  have weights6 : EWsAt m6.dmem (layerInputWeights m0) c.weights.toList := by
    rw [hd6, input_at]
    apply keep_scratch_stack h hs5' (by rw [hweightlen]; exact hweightsBound)
    rw [← input_at, hd4]; exact weights2
  have Z6 : EWsAt m6.dmem (off (sA m0) eqOff) (sliceEq p).toList := by
    rw [hd6]
    apply keep_scratch_stack h hs5' (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, (eq_sizes hi.localSize).2]; native_decide)
    rw [hd4]; exact hZ
  have ptLen : point.toList.length ≤ 30 := by simpa using hi.pointSize
  have pt6 := keepLocal _ _ (by rw [NativeRustcVm.length_ewsBytes]; change 1744 + 24 * point.toList.length ≤ 3904; omega)
    (.inl (by rw [NativeRustcVm.length_ewsBytes]; omega)) hi.pointAt
  have lp6 := keepLocal _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.localSize]; native_decide)
    (.inl (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.localSize]; native_decide)) hi.localAt
  have t6 := keepLocal _ _ (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.tSize]; native_decide)
    (.inl (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.tSize])) hi.tAt
  have k6 := keepLocal _ _ (by rw [NativeRustcVm.length_ewBytes]; native_decide) (.inr (by native_decide)) hi.kappa
  have mu6 : BufEWAt m6.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList := by
    refine ⟨hi.muAt.1, keepLocal _ _ (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) hi.muAt.2.1, ?_⟩
    rw [loc, NativeRustcVm.addr_add_add]
    apply keepLocal 1360
    · rw [NativeRustcVm.length_ewsBytes]; have := hi.muAt.1; change 1360 + 24 * _ ≤ 3904; omega
    · left; rw [NativeRustcVm.length_ewsBytes]; have := hi.muAt.1; omega
    · change EWsAt st.data.dmem (base m0 frameBytes + BitVec.ofNat 64 (1352 + 8)) _
      rw [← NativeRustcVm.addr_add_add]
      exact hi.muAt.2.2
  have keepWord (o : Nat) (u : UInt64) (ho : o + 8 ≤ 2824)
      (hw : WordAt st.data.dmem (loc m0 o) u) : WordAt m6.dmem (loc m0 o) u :=
    keepLocal _ _ (by rw [NativeRustcVm.length_wordBytes]; exact ho.trans (by native_decide))
      (.inl (by rwa [NativeRustcVm.length_wordBytes])) hw
  refine cont m6 ⟨⟨hb6, ts6, pt6, hi.pointSize, lp6, ⟨hi.bitWeights.1, weights6⟩, hi.localSize, t6, hi.tSize,
    k6, mu6, keepWord 56 _ (by native_decide) hi.tr, keepWord 72 _ (by native_decide) hi.scratch,
    keepWord 80 _ (by native_decide) hi.weights, keepWord 88 _ (by native_decide) hi.claim,
    keepWord 48 _ (by native_decide) hi.muDest,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hd6.symm ▸ hL, Z6⟩
  · exact (congrArg UInt64.toBitVec (save .X19 rfl)).trans hi.x19
  · exact (save .X21 rfl).trans hi.x21
  · exact (save .X29 rfl).trans hi.x29
  · exact (save .X22 rfl).trans hi.x22
  · exact (congrArg UInt64.toBitVec (save .X25 rfl)).trans hi.x25
  · exact (congrArg UInt64.toBitVec (save .X26 rfl)).trans hi.x26
  · exact (congrArg UInt64.toNat (save .X27 rfl)).trans hi.x27
  · exact (congrArg UInt64.toBitVec (save .X28 rfl)).trans hi.x28

/-- The exact local-check phase from kernel construction through the checked branch. -/
theorem local_check_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hEq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hDot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {s' : TState} {ch val : EW} {point p t : Array EW}
    (hpc : st.pc = Host.addrOf (k + b46Offset)) (hi : AtLocalCheck a m0 st.data s' c ch val point p t)
    (hmodel : runL s c m0 = if checkB c (sumE (keccakInstanceWeights ch)) p t val then rest6 ch point p t s' else none)
    (cont : ∀ m', AtReduction a m0 m' s' ch point p t → runL s c m0 = rest6 ch point p t s' →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + b60Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st :=
  local_eq_run hp h hEq hpc hi fun _ he ↦
    local_dot_run hp h hDot hMul rfl he fun _ hc hd ↦ local_check_tail hp h hMul hc hd hmodel cont

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
