module

public import NativeRustcVmArm.Bus.GkrStep.Exec
public import NativeRustcVmArm.Bus.GkrModel
public import NativeRustcVmArm.Tables.Frame
public import NativeRustcVmArm.Tables.Common

/-! The GKR step's frame, output geometry, and the states between its phases. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVmArm.Sumcheck (Ctx At)
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

abbrev slots : List (Nat × XReg) :=
  [(2000, .X29), (2008, .X30), (2016, .X28), (2024, .X27), (2032, .X26), (2040, .X25),
    (2048, .X24), (2056, .X23), (2064, .X22), (2072, .X21), (2080, .X20), (2088, .X19)]

abbrev keep : List XReg := []

abbrev loc (m0 : MachineData) (o : Nat) : BitVec 64 := base m0 2096 + BitVec.ofNat 64 o

abbrev dst (m0 : MachineData) (o : Nat) : BitVec 64 := m0.regs.X2.toBitVec + BitVec.ofNat 64 o

def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange m0.regs.X0.toBitVec tstateBytes q ∨ InRange m0.regs.X2.toBitVec gkrStateBytes q

abbrev SFr (m0 : MachineData) := Fr m0 2096 gkrStepStack slots keep (outs m0)

abbrev run0 (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) : Option (GkrStateW × TState) :=
  (gkrStep m0.regs.X1.toNat g0).run s0

abbrev Goal [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (st : MachineState) : Prop := st.pc = retOf m0 ∧ GkrStepPost a s0 g0 m0 st.data

abbrev envF [Labels] (m0 m : MachineData) := Env.ofMachine m [(base m0 2096, 2096)]

abbrev envP [Labels] (m0 m : MachineData) := Env.ofMachine m [(base m0 2096, 2096), (m0.regs.X2.toBitVec, 1592)]

end

public section

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 2096 := by native_decide

theorem slots_ge : ∀ p ∈ slots, 2000 ≤ p.1 ∧ p.1 + 8 ≤ 2096 := by native_decide

theorem slots_lo {endOff : Nat} (h : endOff ≤ 2000) : ∀ p ∈ slots, endOff ≤ p.1 ∧ p.1 + 8 ≤ 2096 :=
  fun p hp ↦ ⟨le_trans h (slots_ge p hp).1, (slots_ge p hp).2⟩

theorem N_ge : 2096 ≤ gkrStepStack := by native_decide

theorem le_sq : 2096 + squeezeStack ≤ gkrStepStack := by native_decide
theorem le_pe : 2096 + polyEvalStack ≤ gkrStepStack := by native_decide
theorem le_sc : 2096 + sumcheckGkrStack ≤ gkrStepStack := by native_decide
theorem le_rs : 2096 + readScalarsStack ≤ gkrStepStack := by native_decide
theorem le_prod : 2096 + prodEStack ≤ gkrStepStack := by native_decide
theorem le_samp : 2096 + sampleChallengesStack ≤ gkrStepStack := by native_decide
theorem le_mle : 2096 + mleStack ≤ gkrStepStack := by native_decide

theorem add_loc (m0 : MachineData) (o i : Nat) : loc m0 o + BitVec.ofNat 64 i = loc m0 (o + i) :=
  NativeRustcVm.addr_add_add _ _ _

theorem add_dst (m0 : MachineData) (o i : Nat) : dst m0 o + BitVec.ofNat 64 i = dst m0 (o + i) :=
  NativeRustcVm.addr_add_add _ _ _

/-- The nonzero supported strides give two or four children. -/
theorem arity_cases {step : Nat} (h : step = 1 ∨ step = 2) : 2 ^ step = 2 ∨ 2 ^ step = 4 := by
  rcases h with rfl | rfl <;> native_decide

theorem lsl_one (x : UInt64) (h : x.toNat = 1 ∨ x.toNat = 2) :
    BinOp.apply .lslv .W64 (BitVec.ofNat 64 1) x.toBitVec = BitVec.ofNat 64 (2 ^ x.toNat) := by
  rcases h with h | h
  · rw [show x = 1 from UInt64.toNat_inj.mp h]; native_decide
  · rw [show x = 2 from UInt64.toNat_inj.mp h]; native_decide

theorem orr_one (x : UInt64) (h : x.toNat = 1 ∨ x.toNat = 2) :
    BinOp.apply .orr .W64 (BinOp.apply .lslv .W64 (BitVec.ofNat 64 1) x.toBitVec)
      (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ x.toNat + 1) := by
  rcases h with h | h
  · rw [show x = 1 from UInt64.toNat_inj.mp h]; native_decide
  · rw [show x = 2 from UInt64.toNat_inj.mp h]; native_decide

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

theorem pre_stack (h : GkrStepPre a s0 g0 m0) : StackOk m0 gkrStepStack := h.1
theorem pre_ts (h : GkrStepPre a s0 g0 m0) : TStateAt m0.dmem m0.regs.X0.toBitVec a s0 := h.2.2.1
theorem pre_step (h : GkrStepPre a s0 g0 m0) : m0.regs.X1.toNat = 1 ∨ m0.regs.X1.toNat = 2 := h.2.2.2.2.1
theorem pre_size (h : GkrStepPre a s0 g0 m0) : g0.point.size + m0.regs.X1.toNat ≤ busPointCap := h.2.2.2.2.2.1
theorem pre_gk (h : GkrStepPre a s0 g0 m0) :
    GkrOk m0 m0.regs.X0.toBitVec a m0.regs.X2.toBitVec gkrStepStack := h.2.2.2.2.2.2.1
theorem pre_gs (h : GkrStepPre a s0 g0 m0) : GkrStateWAt m0.dmem m0.regs.X2.toBitVec g0 := h.2.2.2.2.2.2.2

theorem ctx (h : GkrStepPre a s0 g0 m0) : Ctx m0 m0.regs.X0.toBitVec a gkrStepStack 2096 :=
  ctx_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 N_ge rfl

theorem outs_not_rc (h : GkrStepPre a s0 g0 m0) : ∀ q, outs m0 q → ¬InRange rcAddr 192 q :=
  fun _ hq ↦ hq.elim (ctx h).not_rc_tstate (out_not_rc (ctx h) (pre_gk h))

theorem outs_not_frame (h : GkrStepPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬InRange (base m0 2096) 2096 q := fun _ hq ↦
  hq.elim (tstate_not_frame (ctx h)) (out_not_frame (ctx h) (pre_gk h))

theorem at_ (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : SFr m0 m) : At m0 2096 m :=
  Bus.Gkr.Fr.at_ (ctx h) hf (outs_not_rc h)

theorem arity_le (h : GkrStepPre a s0 g0 m0) : 24 * 2 ^ m0.regs.X1.toNat ≤ 96 := by
  rcases arity_cases (pre_step h) with h2 | h4
  · rw [h2]; native_decide
  · rw [h4]

theorem loc_in (h : GkrStepPre a s0 g0 m0) {o n : Nat} (ho : o + n ≤ 2096) {q : BitVec 64}
    (hq : InRange (loc m0 o) n q) : InRange (base m0 2096) 2096 q :=
  NativeRustcVm.InRange.of_sub hq (ctx h).noWrap_fr ho

theorem loc_apart (h : GkrStepPre a s0 g0 m0) {o n o' n' : Nat}
    (ho : o + n ≤ 2096) (ho' : o' + n' ≤ 2096) (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (loc m0 o) n (loc m0 o') n' := by
  have e : (loc m0 o).toNat = m0.regs.SP.toNat - 2096 + o := (ctx h).frame_toNat (by omega)
  have e' : (loc m0 o').toNat = m0.regs.SP.toNat - 2096 + o' := (ctx h).frame_toNat (by omega)
  change (loc m0 o).toNat + n ≤ (loc m0 o').toNat ∨ (loc m0 o').toNat + n' ≤ (loc m0 o).toNat
  rw [e, e']; omega

theorem wk (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : SFr m0 m) {N o n : Nat}
    (hle : 2096 + N ≤ gkrStepStack) (hon : o + n ≤ 2096) :
    Readable m (loc m0 o) n ∧ OffStack m (loc m0 o) n N :=
  Bus.local_ok (pre_stack h) hle hon hf.kept hf.sp

theorem p_apart (h : GkrStepPre a s0 g0 m0) {q : BitVec 64}
    (hq : InRange m0.regs.X2.toBitVec gkrStateBytes q) :
    ¬InRange m0.regs.X0.toBitVec tstateBytes q ∧ ¬InRange a.addr a.size q :=
  Tables.out_not_ts (pre_ts h) (pre_gk h) q hq

theorem wf_p (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : SFr m0 m) : (envP m0 m).WF :=
  Bus.wf_frame2 (pre_stack h) N_ge hf.kept ⟨(pre_gk h).1, (pre_gk h).2.1⟩ (pre_gk h).2.2.2.2.1

/-- A local-only write (and the callee's stack) leaves the modeled transcript alone. -/
theorem keep_ts (h : GkrStepPre a s0 g0 m0) {m m' : MachineData} (hf : SFr m0 m)
    {N o n : Nat} (hle : 2096 + N ≤ gkrStepStack) (hon : o + n ≤ 2096)
    (hkeep : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q))
    {s : TState} (ht : TStateAt m.dmem m0.regs.X0.toBitVec a s) : TStateAt m'.dmem m0.regs.X0.toBitVec a s := by
  refine ht.frame hkeep (fun q hq ↦ hq.elim (fun hq ↦ ?_) (fun hq ↦ frame_not_tstate (ctx h) (loc_in h hon hq))) hs
  have c := ctx h
  have ha := at_ h hf
  have hn := Tables.callee_noWrap c ha hle
  have ha' := c.tstateOk ha hle
  exact ⟨Tables.not_callee hn c.fp.1.2 ha'.1 hq, Tables.not_callee hn c.fp.2.1.2 ha'.2.1 hq⟩

end

section
variable [Labels] {m0 m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}

/-- The value of a statically formed frame pointer. -/
theorem reg_loc {r : XReg} {o : Nat}
    (hm : Match (Env.ofMachine m ((base m0 2096, 2096) :: rs)) S m') (hr : S.reg r = some (.ptr 0 o)) :
    (m'.regs.getXReg r).toBitVec = loc m0 o := by
  rw [hm.regs r _ hr, Tables.eval_ptr0]
  rfl

theorem reg_nat {r : XReg} {n : Nat}
    (hm : Match (Env.ofMachine m rs) S m') (hr : S.reg r = some (.lit n)) (hn : n < 2 ^ 64) :
    (m'.regs.getXReg r).toNat = n := by
  show (m'.regs.getXReg r).toBitVec.toNat = n
  rw [reg_lit hm hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

end

/-- Registers that route the state, step, and variable-length slices after the sumcheck. -/
structure Args (m0 : MachineData) (n : Nat) (m : MachineData) : Prop where
  step : m.regs.getXReg .X19 = m0.regs.X1
  state : m.regs.getXReg .X20 = m0.regs.X2
  transcript : m.regs.getXReg .X21 = m0.regs.X0
  count : (m.regs.getXReg .X22).toNat = n
  arity : (m.regs.getXReg .X23).toNat = 2 ^ m0.regs.X1.toNat
  point : (m.regs.getXReg .X24).toBitVec = dst m0 80
  children : (m.regs.getXReg .X25).toBitVec = loc m0 1544

theorem Args.keep {m0 m m' : MachineData} {n : Nat} (ha : Args m0 n m)
    (h : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25], m'.regs.getXReg r = m.regs.getXReg r) :
    Args m0 n m' := by
  constructor
  · rw [h _ (by simp)]; exact ha.step
  · rw [h _ (by simp)]; exact ha.state
  · rw [h _ (by simp)]; exact ha.transcript
  · rw [h _ (by simp)]; exact ha.count
  · rw [h _ (by simp)]; exact ha.arity
  · rw [h _ (by simp)]; exact ha.point
  · rw [h _ (by simp)]; exact ha.children

theorem Args.call {m0 m m' : MachineData} {n : Nat} (ha : Args m0 n m)
    (h : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : Args m0 n m' := by
  refine ha.keep fun r hr ↦ h r ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Args.block [Labels] {m0 m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)} {n : Nat}
    (ha : Args m0 n m) (hm : Match (Env.ofMachine m rs) S m')
    (h : [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25].all (fun r ↦ S.reg r == some (.reg r)) = true) :
    Args m0 n m' := ha.keep fun r hr ↦ reg_of hm (beq_iff_eq.mp (List.all_eq_true.mp h r hr))

structure ClaimRegs (cl : EW) (m : MachineData) : Prop where
  c0 : m.regs.getXReg .X28 = cl.c0
  c1 : m.regs.getXReg .X27 = cl.c1
  c2 : m.regs.getXReg .X26 = cl.c2

theorem ClaimRegs.call {m m' : MachineData} {cl : EW} (hc : ClaimRegs cl m)
    (h : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : ClaimRegs cl m' :=
  ⟨(h .X28 rfl).trans hc.c0, (h .X27 rfl).trans hc.c1, (h .X26 rfl).trans hc.c2⟩

/-- At the first read, the sumcheck's claim is in registers and its point is in the frame. -/
structure AtChildren [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (c cl : EW) (xs : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  args : Args m0 xs.size m
  claim : ClaimRegs cl m
  size : xs.size + m0.regs.X1.toNat ≤ busPointCap
  xi : EWAt m.dmem (loc m0 1976) c
  xsAt : EWsAt m.dmem (loc m0 32) xs.toList
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  run : run0 s0 g0 m0 = gkrChildren m0.regs.X1.toNat c cl xs s

/-- At the first multilinear evaluation, all three child slices and both points are live. -/
structure AtEval [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (xs ys h0 h1 h2 : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  args : Args m0 xs.size m
  size : xs.size + m0.regs.X1.toNat ≤ busPointCap
  ysize : ys.size = m0.regs.X1.toNat
  xsAt : EWsAt m.dmem (loc m0 32) xs.toList
  ysAt : EWsAt m.dmem (loc m0 1904) ys.toList
  c0 : EWsAt m.dmem (loc m0 1544) h0.toList
  c1 : EWsAt m.dmem (loc m0 1640) h1.toList
  c2 : EWsAt m.dmem (loc m0 1736) h2.toList
  sz0 : h0.size = 2 ^ m0.regs.X1.toNat
  sz1 : h1.size = 2 ^ m0.regs.X1.toNat
  sz2 : h2.size = 2 ^ m0.regs.X1.toNat
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  run : run0 s0 g0 m0 = some (⟨#[multilinearEval h0 ys, multilinearEval h1 ys, multilinearEval h2 ys], ys ++ xs⟩, s)

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

/-- The common epilogue keeps X0 and restores the caller's registers and SP. -/
theorem exit_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {m : MachineData}
    (hf : SFr m0 m) (h0 : m.regs.X0 = okWord (run0 s0 g0 m0).isSome)
    (hok : ∀ g' s', run0 s0 g0 m0 = some (g', s') →
      TStateAt m.dmem m0.regs.X0.toBitVec a s' ∧ GkrStateWAt m.dmem m0.regs.X2.toBitVec g') :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b30Offset)⟩ := by
  have hwf := Bus.wf_frame h.1 N_ge hf.kept
  have hm := Bus.match_frame h.1 N_ge rfl hf.sp
  refine exec_then (b30_in_code.trans hp.1 (by simp [b30])) run_b30 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hret, hsv⟩ := hf.exit hm' hwf (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have e0 : st.data.regs.X0 = m.regs.X0 := reg_of hm' (r := .X0) (r' := .X0) rfl
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hret], e0.trans h0,
    fun g' s' hr ↦ by rw [hd]; exact hok g' s' hr, ?_, hsv⟩
  rw [hd]
  exact NativeRustcVm.SameOutside.mono hf.same fun _ hz ↦ hz.elim (.inr ∘ .inr) fun hw ↦ hw.elim .inl (.inr ∘ .inl)

/-- The common rejection branch, including failed proof reads. -/
theorem fail_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {m : MachineData}
    (hf : SFr m0 m) (hr : run0 s0 g0 m0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b29Offset)⟩ := by
  refine Bus.Gkr.Fr.runBlock h.1 N_ge rfl hf (b29_in_code.trans hp.1 (by simp [b29])) run_b29
    rfl rfl (by native_decide) (by native_decide) fun st hf' _ hm hpc ↦ ?_
  simp only [PcOk] at hpc
  refine Bus.Gkr.at_pc hpc (exit_spec hp h hf' ?_ fun _ _ he ↦ by rw [hr] at he; cases he)
  rw [hr]
  exact UInt64.toBitVec_inj.mp (reg_lit hm (r := .X0) (n := 0) rfl)

end

end

end NativeRustcVmArm.Bus.GkrStep
