module

public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVmArm.Ring.Claim.Exec
public import NativeRustcVmArm.Ring.Switch.Basic
public import NativeRustcVmArm.Whir.MathFrame
public meta import NativeRustcVmArm.Ring.Frame

/-!
# `ring_claim_weight`: its frame, the prologue and `eq_eval_fn`

From the entry state `m0` (the `Option<EW>` at X0, the placement X1, X2, `r` X3, X4, the
coefficients X5, `x` X6, X7): the frame (`CFr`: 144 bytes, X19 to X24 and X30 saved from
byte `80`, `eq_eval_fn`'s `EW` at byte `0`, `ring_weight`'s `Option<EW>` at byte `24`).
`stepEntry` (`b0`): the arguments of `eq_above` (`eval_satSub`, `eval_shr`, `eval_above`,
`eval_min`: the values the executor computes), `eq_eval_fn`, `eqAbove`.
-/

namespace NativeRustcVmArm.Ring.Claim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.RingClaimWeight NativeRustcVmArm.Whir

set_option linter.concreteInstances false

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (Nat × XReg) :=
  [(80, .X30), (96, .X24), (104, .X23), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

/-- The callee-saved registers the prologue does not save. -/
def keep : List XReg := [.X25, .X26, .X27, .X28, .X29]

/-- The output's address. -/
def oA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec

/-- The frame, before multiplication writes to the output. -/
abbrev CFr (m0 m : MachineData) : Prop :=
  Fr m0 144 ringClaimWeightStack slots keep (fun _ ↦ False) m

/-- The frame, allowing writes to the output. -/
abbrev RetFr (m0 m : MachineData) : Prop :=
  Fr m0 144 ringClaimWeightStack slots keep (InRange (oA m0) 32) m

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := base m0 144

/-- The environment between the calls: the frame. -/
abbrev envM (m0 m : MachineData) : Env := Env.ofMachine m [(fb m0, 144)]

/-- The environment after `ring_weight`: the frame, the output. -/
abbrev envR (m0 m : MachineData) : Env := Env.ofMachine m [(fb m0, 144), (oA m0, 32)]

/-- `x`. -/
def xOf (m0 : MachineData) : Array EW := slice m0 m0.regs.X6 m0.regs.X7

/-- `eq_above(p, x)`. -/
def eqOf (m0 : MachineData) : EW := eqAbove (placementArg m0) (xOf m0)

/-- After equality evaluation: its value in the frame and the ring arguments in saved registers. -/
structure Mid1 (m0 m : MachineData) : Prop where
  fr : CFr m0 m
  eqv : NativeRustcVm.EWAt m.dmem (fb m0) (eqOf m0)
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  x20 : m.regs.getXReg .X20 = m0.regs.X6
  x21 : m.regs.getXReg .X21 = m0.regs.X5
  x22 : m.regs.getXReg .X22 = m0.regs.X4
  x23 : m.regs.getXReg .X23 = m0.regs.X3
  x24 : (m.regs.getXReg .X24).toNat = min m0.regs.X1.toNat m0.regs.X7.toNat

end

/-! ## The values `b0` computes -/

section
variable [Labels] (env : Env)

/-- `subs; csel lo`: the saturating difference. -/
theorem eval_satSub (r s : XReg) :
    ((Sym.ite (.cmp .ult .W64 (.reg r) (.reg s)) (.lit 0) (.bin .sub .W64 (.reg r) (.reg s))).eval
      env).toNat = (env.regs r).toNat - (env.regs s).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  split <;> rename_i hc <;> simp only [BitVec.ult, decide_eq_true_eq] at hc
  · simp; omega
  · rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]

/-- `lsr; cmp #63; csel hi`: `shr`. -/
theorem eval_shr (r s : XReg) :
    ((Sym.ite (.and (.not (.cmp .ult .W64 (.reg s) (.lit 63)))
        (.not (.cmp .eq .W64 (.reg s) (.lit 63))))
      (.lit 0) (.bin .lsrv .W64 (.reg r) (.reg s))).eval env).toNat =
      (env.regs r).toNat >>> (env.regs s).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have hr := (env.regs r).isLt
  split <;> rename_i hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at hc
    have : 63 < (env.regs s).toNat := by
      obtain ⟨h1, h2⟩ := hc
      have h3 : (env.regs s).toNat ≠ 63 := fun h ↦ h2 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp at h1; omega
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
    have : (env.regs s).toNat ≤ 63 := by
      by_cases h : (env.regs s).toNat < 63
      · omega
      · have := hc (by simpa using h); have := congrArg BitVec.toNat this; simp at this; omega
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (show (env.regs s).toNat < 64 by omega)]

/-- `madd; csel hi`: the address of the remaining point, or the empty-slice pointer `8`. -/
theorem eval_above (r s n : XReg) :
    (Sym.ite (.and (.not (.cmp .ult .W64 (.reg s) (.reg n))) (.not (.cmp .eq .W64 (.reg s) (.reg n))))
      (.lit 8) (.bin .add .W64 (.bin .mul .W64 (.reg s) (.lit 24)) (.reg r))).eval env =
      if (env.regs n).toNat < (env.regs s).toNat then 8#64
      else env.regs r + BitVec.ofNat 64 (24 * (env.regs s).toNat) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  split <;> rename_i hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    have h3 : (env.regs s).toNat ≠ (env.regs n).toNat := fun h ↦ h2 (BitVec.eq_of_toNat_eq h)
    rw [ite_eq_left (show (env.regs n).toNat < (env.regs s).toNat by omega)]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
    have hle : ¬ (env.regs n).toNat < (env.regs s).toNat := by
      intro h
      have := congrArg BitVec.toNat (hc (by omega))
      omega
    rw [ite_eq_right hle, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mul_comm]

/-- `cmp; csel lo`: the minimum. -/
theorem eval_min (s n : XReg) :
    ((Sym.ite (.cmp .ult .W64 (.reg s) (.reg n)) (.reg s) (.reg n)).eval env).toNat =
      min (env.regs s).toNat (env.regs n).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  split <;> rename_i hc <;> simp only [BitVec.ult, decide_eq_true_eq] at hc <;> omega

end

/-! ## The frame -/

public section

variable {m0 : MachineData}

theorem stack_eq : ringClaimWeightStack = 1824 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 144 := by native_decide

theorem keep_cs : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem xOf_size : (xOf m0).size = m0.regs.X7.toNat := by simp [xOf, slice]

section
variable (h : RingClaimWeightPre m0)
include h

theorem hN : ringClaimWeightStack ≤ m0.regs.SP.toNat := h.1.2.1

theorem fbN : (fb m0).toNat = m0.regs.SP.toNat - 144 :=
  base_toNat (by have := hN h; rw [stack_eq] at this; omega)

theorem fbw : NoWrap (fb m0) 144 := base_noWrap (by have := hN h; rw [stack_eq] at this; omega)

theorem out_frame : Apart (oA m0) 32 (fb m0) 144 :=
  apart_frame (hN h) (by native_decide) h.2.2.2.2.2.2.2

/-- A range in the frame is apart from a callee's stack. -/
theorem apart_callee {m : MachineData} (hfr : CFr m0 m) {o n N' : Nat} (hon : o + n ≤ 144)
    (hle : 144 + N' ≤ ringClaimWeightStack) :
    Apart (fb m0 + BitVec.ofNat 64 o) n (stackBelow m N') N' := by
  have h1 := fbN h
  have h2 := hN h
  have hSP := m0.regs.SP.toNat_lt
  rw [stackBelow_eq hfr.sp (by omega)]
  have h3 := base_toNat (m0 := m0) (F := 144 + N') (by omega)
  unfold Apart
  rw [NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

/-- Bytes apart from the stack are the entry's in every state of the frame. -/
theorem same_of {m : MachineData} (hfr : CFr m0 m) {a : BitVec 64} {n : Nat}
    (ha : Apart a n (stackBelow m0 ringClaimWeightStack) ringClaimWeightStack) (hw : NoWrap a n)
    {j : Nat} (hj : j < n) :
    m.dmem.get? (a + BitVec.ofNat 64 j) = m0.dmem.get? (a + BitVec.ofNat 64 j) :=
  hfr.same _ fun hq ↦ hq.elim (fun hq ↦ NativeRustcVm.Apart.not_inRange_add ha hw
    (base_noWrap (hN h)) hj hq) id

/-- A slice apart from the stack reads as at the entry in every state of the frame. -/
theorem slice_same {m : MachineData} (hfr : CFr m0 m) {a n : UInt64}
    (ha : SliceOk m0 a n ringClaimWeightStack) : slice m a n = slice m0 a n := by
  unfold slice
  rw [NativeRustcVm.ewsOf_congr fun j hj ↦ same_of h hfr ha.2 ha.1.2 hj]

omit h in
/-- A slice of the entry's, readable in every state of the frame. -/
theorem readable_of {m : MachineData} (hfr : CFr m0 m) {a : BitVec 64} {n : Nat}
    (ha : Readable m0 a n) : Readable m a n :=
  ⟨fun j hj ↦ hfr.kept _ (ha.1 j hj), ha.2⟩

end

theorem envM_wf (h : RingClaimWeightPre m0) {m : MachineData} (hfr : CFr m0 m) :
    (envM m0 m).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ hfr.kept _ (frame_mapped h.1 (by native_decide) i hi), fbw h⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem envR_wf (h : RingClaimWeightPre m0) {m : MachineData} (hk : Kept m0.dmem m.dmem) :
    (envR m0 m).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ hk _ (frame_mapped h.1 (by native_decide) i hi), fbw h⟩,
    ⟨fun i hi ↦ hk _ (h.2.2.2.2.2.2.1.1 i hi), h.2.2.2.2.2.2.1.2⟩, trivial⟩
    (List.pairwise_pair.mpr (out_frame h).symm)

/-! ## `eq_above` -/

/-- The elements from `x + 24·vc`: `x`'s from `vc`. -/
theorem slice_above {m : MachineData} {a n : UInt64} {v : Nat} (hv : v ≤ n.toNat)
    {a' n' : UInt64} (ha' : a'.toBitVec = a.toBitVec + BitVec.ofNat 64 (24 * v))
    (hn' : n'.toNat = n.toNat - v) :
    slice m a' n' = (slice m a n).extract v (slice m a n).size := by
  unfold slice
  rw [ha', hn', ← Switch.ewsOf_drop m.dmem a.toBitVec (n.toNat - v) v,
    show v + (n.toNat - v) = n.toNat by omega]
  simp

/-- An empty rest when `vc > |x|`. -/
theorem slice_above_nil {m : MachineData} {a n : UInt64} {v : Nat} (hv : n.toNat < v)
    {a' n' : UInt64} (hn' : n'.toNat = 0) :
    slice m a' n' = (slice m a n).extract v (slice m a n).size := by
  unfold slice
  rw [hn']
  apply Array.ext (by simp; omega) fun i h1 h2 ↦ by simp at h1

/-- `x.get(..vc).unwrap_or(x)`: the first `min(vc, |x|)` elements. -/
theorem slice_low {m : MachineData} {a n : UInt64} {v : Nat} {n' : UInt64}
    (hn' : n'.toNat = min v n.toNat) : slice m a n' = (slice m a n).extract 0 v := by
  unfold slice
  rw [hn']
  apply Array.ext (by simp) fun i h1 h2 ↦ by simp

section
variable [Labels]

theorem reg_of {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : XReg} {v : Sym} (he : S.reg r = some v) {w : UInt64} (hw : v.eval env = w.toBitVec) :
    m.regs.getXReg r = w :=
  UInt64.toBitVec_inj.mp ((hm.regs r v he).trans hw)

omit [Labels] in
theorem keep_regs {S : SState}
    (h25 : S.reg .X25 = some (.reg .X25)) (h26 : S.reg .X26 = some (.reg .X26))
    (h27 : S.reg .X27 = some (.reg .X27)) (h28 : S.reg .X28 = some (.reg .X28))
    (h29 : S.reg .X29 = some (.reg .X29)) {r : XReg} (hr : r ∈ keep) :
    S.reg r = some (.reg r) := by
  simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem matchM (h : RingClaimWeightPre m0) {m : MachineData} (hfr : CFr m0 m) :
    Match (envM m0 m) midS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide), trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval]) trivial trivial trivial trivial

end

variable [Host] {k : Nat}

theorem hb {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hp : Placed code k) : ds.IsInfixAt Host.prog (k + j) :=
  h.trans hp.1 hne

/-- **The prologue and `eq_eval_fn`** (`b0`). -/
theorem stepEntry (hp : Placed code k) (h : RingClaimWeightPre m0)
    (hee : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel) EqEvalFnOfProgramEvaluatePre
      EqEvalFnOfProgramEvaluatePost)
    {R : MachineState → Prop}
    (cont : ∀ m1, Mid1 m0 m1 → Eventually (step1 Host.exe) R ⟨m1, Host.addrOf (k + NativeRustcVmArm.Vm.RingClaimWeight.b1Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + NativeRustcVmArm.Vm.RingClaimWeight.b0Offset)⟩ := by
  have hfw := fbw h
  have hN' := hN h
  rw [stack_eq] at hN'
  have hwf : (Env.ofMachine m0 [(fb m0, 144)]).WF :=
    Env.wf_of ⟨⟨frame_mapped h.1 (by native_decide), hfw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m0 [(fb m0, 144)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide), trivial⟩
      (by
        show m0.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 (144 : Nat)
        rw [BitVec.ofInt_natCast, base_add_eq])
      trivial trivial trivial trivial
  refine exec_then (hb b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st hm1 hpc ↦ ?_
  have hfr1 : CFr m0 st.data :=
    Fr.ofPrologue (rs := []) (hN h) (by native_decide) hm1 hwf rfl (by native_decide) slots_le
      (by native_decide) (fun _ hr ↦ keep_regs rfl rfl rfl rfl rfl hr)
  have e0 : st.data.regs.X0.toBitVec = fb m0 := by
    have := hm1.regs .X0 (.ptr 0 0) rfl
    change (st.data.regs.getXReg .X0).toBitVec = _
    simpa [Sym.eval] using this
  have e1 : st.data.regs.X1.toNat = m0.regs.X7.toNat - m0.regs.X1.toNat := by
    have := congrArg BitVec.toNat (hm1.regs .X1 _ rfl)
    rw [eval_satSub] at this
    exact this
  have e4 : st.data.regs.X4.toNat = m0.regs.X7.toNat - m0.regs.X1.toNat := by
    have := congrArg BitVec.toNat (hm1.regs .X4 _ rfl)
    rw [eval_satSub] at this
    exact this
  have e2 : st.data.regs.X2.toNat = m0.regs.X2.toNat >>> m0.regs.X1.toNat := by
    have := congrArg BitVec.toNat (hm1.regs .X2 _ rfl)
    rw [eval_shr] at this
    exact this
  have e3 : st.data.regs.X3.toBitVec = if m0.regs.X7.toNat < m0.regs.X1.toNat then 8#64
      else m0.regs.X6.toBitVec + BitVec.ofNat 64 (24 * m0.regs.X1.toNat) := by
    have := hm1.regs .X3 _ rfl
    rw [eval_above] at this
    exact this
  have e24 : (st.data.regs.getXReg .X24).toNat = min m0.regs.X1.toNat m0.regs.X7.toNat := by
    have := congrArg BitVec.toNat (hm1.regs .X24 _ rfl)
    rw [eval_min] at this
    exact this
  have hx := h.2.2.2.2.2.1
  have hx64 := h.2.2.1
  have hsl : slice st.data st.data.regs.X3 st.data.regs.X4 =
      (xOf m0).extract m0.regs.X1.toNat (xOf m0).size := by
    unfold xOf
    rw [← slice_same h hfr1 hx]
    by_cases hlt : m0.regs.X7.toNat < m0.regs.X1.toNat
    · exact slice_above_nil hlt (by rw [e4]; omega)
    · rw [ite_eq_right hlt] at e3
      exact slice_above (by omega) e3 e4
  have hpre : EqEvalFnOfProgramEvaluatePre st.data := by
    have hxs : OffStack st.data m0.regs.X6.toBitVec (24 * m0.regs.X7.toNat) eqEvalFnStack :=
      hfr1.apart (hN h) hx.2 (by native_decide)
    have hf : Readable st.data (fb m0) 144 :=
      readable_of hfr1 ⟨frame_mapped h.1 (by native_decide), hfw⟩
    refine ⟨hfr1.stackOk h.1 (by native_decide) (by native_decide), by omega, ?_, ?_, ?_⟩
    · unfold SliceOk
      by_cases hlt : m0.regs.X7.toNat < m0.regs.X1.toNat
      · rw [ite_eq_left hlt] at e3
        rw [show st.data.regs.X4.toNat = 0 by omega, Nat.mul_zero]
        refine ⟨⟨fun j hj ↦ absurd hj (by omega), by unfold NoWrap; omega⟩, ?_⟩
        unfold OffStack Apart
        have hle : 144 + eqEvalFnStack ≤ m0.regs.SP.toNat :=
          Nat.le_trans (by native_decide) (hN h)
        rw [e3, stackBelow_eq hfr1.sp hle, base_toNat hle]
        left
        change 8 ≤ m0.regs.SP.toNat - (144 + 736)
        omega
      · rw [ite_eq_right hlt] at e3
        rw [e3, e4, show 24 * (m0.regs.X7.toNat - m0.regs.X1.toNat) =
          24 * m0.regs.X7.toNat - 24 * m0.regs.X1.toNat by omega]
        exact ⟨Readable.sub (readable_of hfr1 hx.1) (by omega), OffStack.sub hxs hx.1.2 (by omega)⟩
    · rw [e0]
      exact Readable.mono hf (by native_decide)
    · rw [e0, ← NativeRustcVm.addr_add_zero (fb m0)]
      exact apart_callee h hfr1 (by decide : 0 + 24 ≤ 144) (by native_decide)
  refine Fr.leafIn hfr1 (hN h) (N' := eqEvalFnStack) (lo := 0) (n := 24)
    (by native_decide) (by native_decide) keep_cs (by native_decide) (fun _ h ↦ h.elim) hee hpc hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦
      hq.elim (fun hq ↦ .inr (.inl (by simpa [e0] using hq))) .inl, hq.2.2⟩)
    fun m1 hfr2 hq hcs ↦ ?_
  rw [show k + b0Offset + b0.length = k + b1Offset from by rw [Nat.add_assoc, b0_next]]
  refine cont m1 ⟨hfr2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq := hq.1
    rw [e0, hsl, e2, show st.data.regs.X1.toNat = (xOf m0).size - m0.regs.X1.toNat by
      rw [xOf_size, e1]] at heq
    exact heq
  · rw [hcs .X19 rfl]; exact reg_of hm1 (v := .reg .X0) rfl rfl
  · rw [hcs .X20 rfl]; exact reg_of hm1 (v := .reg .X6) rfl rfl
  · rw [hcs .X21 rfl]; exact reg_of hm1 (v := .reg .X5) rfl rfl
  · rw [hcs .X22 rfl]; exact reg_of hm1 (v := .reg .X4) rfl rfl
  · rw [hcs .X23 rfl]; exact reg_of hm1 (v := .reg .X3) rfl rfl
  · rw [hcs .X24 rfl]; exact e24

end

end NativeRustcVmArm.Ring.Claim
