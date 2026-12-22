module

public import NativeRustcVmArm.Bus.AccumulateSide.Exec
public import NativeRustcVmArm.Bus.AccumulateSide.Model
public import NativeRustcVmArm.Bus.AccumulateSide.Pre
public import NativeRustcVmArm.Bus.GkrCommon
public import NativeRustcVmArm.Bus.Frame
public import NativeRustcVmArm.Ring.Track

/-!
# `accumulate_side`: what its proof shares

The frame is 368 bytes, with X19 through X30 saved in its final 96 bytes.
The body writes the caller's forms and scratch; only the epilogue writes the output option.

The arguments the body keeps (the registers at the entry, the stack arguments) are a table
`sv m0`; where the body keeps them, registers and frame words, is a `Ring.Holds` description
(`Ring/Track.lean`), carried through blocks by `trackOk` and through calls by `callSafe`.

- `ev_satSub`, `ev_shr`, `ev_above`: the registers `eq_above`'s inlined head computes.
- `eqAbove_pre`, `eqAbove_ret`: `eq_eval_fn`'s call for `eq_above p point`.
- `Fr.blockA`: a block of the frame reading the stack arguments.
-/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)
open LeanVM.Protocol.Verifier (Placement)

public section

/-! ## The frame -/

/-- The frame's bytes. -/
abbrev F : Nat := frameBytes

/-- The frame's saved registers. -/
abbrev slots : List (Nat × XReg) :=
  [(272, .X29), (280, .X30), (288, .X28), (296, .X27), (304, .X26), (312, .X25),
    (320, .X24), (328, .X23), (336, .X22), (344, .X21), (352, .X20), (360, .X19)]

/-- Every callee-saved register is saved. -/
abbrev keep : List XReg := []

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide

/-- The forms and the temporary FormBuf: the outputs until the epilogue. -/
@[expose] def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange m0.regs.X1.toBitVec formsBytes q ∨ InRange m0.regs.X2.toBitVec formBufBytes q

/-- All the outputs. -/
@[expose] def outsO (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange m0.regs.X0.toBitVec 32 q ∨ outs m0 q

/-- Every input byte is retained across the body and epilogue. This does not require the input
regions to be disjoint from one another. -/
theorem Pre.input_kept [Labels] {L : LayoutW} {rows : Array Nat}
    {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}
    {m m' : MachineData} (h : Pre L rows bl Fm SL m)
    (hs : SameOutside m.dmem m'.dmem
      (fun q ↦ outsO m q ∨ InRange (stackBelow m accumulateSideStack) accumulateSideStack q))
    {x : BitVec 64 × Nat} (hx : x ∈ inputs m bl.length) {i : Nat} (hi : i < x.2) :
    m'.dmem.get? (x.1 + BitVec.ofNat 64 i) = m.dmem.get? (x.1 + BitVec.ofNat 64 i) := by
  have ⟨hok, hap⟩ := h.inputOk x hx
  have hout (y : BitVec 64 × Nat) (hy : y ∈ written m) :=
    NativeRustcVm.Apart.not_inRange_add (hap y hy) hok.1.2 (h.outputOk y hy).1.1.2 hi
  apply hs
  rintro (ho | ht)
  · rcases ho with ho | ho | ho
    · exact hout (_, 32) (by simp [written]) ho
    · exact hout (_, formsBytes) (by simp [written]) ho
    · exact hout (_, formBufBytes) (by simp [written]) ho
  · exact NativeRustcVm.Apart.not_inRange_add hok.2 hok.1.2 (Bus.stack_noWrap h.stack) hi ht

abbrev N : Nat := accumulateSideStack

theorem N_eq : N = 1152 := by native_decide
theorem le_ee : F + eqEvalFnStack ≤ N := by native_decide
theorem le_mul : F + ewMulStack ≤ N := by native_decide
theorem le_bf : F + blockFormStack ≤ N := by native_decide
theorem le_as : F + formBufAddScaledStack ≤ N := by native_decide
theorem le_pw : F + paddingWeightStack ≤ N := by native_decide
theorem le_ev : F + evaluateStack ≤ N := by native_decide
theorem ee_eq : eqEvalFnStack = 736 := by native_decide

/-! ## The arguments -/

/-- Entry registers and stack words, followed by derived framework and layout arguments. -/
@[expose] def sv (m0 : MachineData) : Nat → UInt64
  | 0 => m0.regs.X0 | 1 => m0.regs.X1 | 2 => m0.regs.X2 | 3 => m0.regs.X3
  | 4 => m0.regs.X4 | 5 => m0.regs.X5 | 6 => m0.regs.X6 | 7 => m0.regs.X7
  | 8 => stackArg m0 0 | 9 => stackArg m0 8 | 10 => stackArg m0 16 | 11 => stackArg m0 24
  | 12 => stackArg m0 32 | 13 => stackArg m0 40 | 14 => stackArg m0 48 | 15 => stackArg m0 56
  | 17 => NativeRustcVm.wordOf m0.dmem (m0.regs.X7.toBitVec + 8#64)
  | 18 => m0.regs.X7 + 16
  | 19 =>
    let n := stackArg m0 8
    let f := NativeRustcVm.wordOf m0.dmem (m0.regs.X7.toBitVec + 8#64)
    if n.toNat < f.toNat then n else f
  | 20 => m0.regs.X6 + 32
  | 21 => m0.regs.X6 + 80
  | 22 => m0.regs.X3 * 7912 + m0.regs.X1
  | 23 => m0.regs.X2 + 8
  | _ => 0

/-! ## Descriptions -/

section
variable [Labels] {rs : List (BitVec 64 × Nat)} {V : Nat → UInt64} {D : List (Sym × Nat)}
  {m : MachineData}

theorem Holds.reg (h : Holds rs V D m) {r : XReg} {i : Nat} (hp : (Sym.reg r, i) ∈ D) :
    m.regs.getXReg r = V i := by
  have := h _ hp
  simp only [tval, Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec] at this
  exact this

theorem Holds.load (h : Holds rs V D m) {o i : Nat} (hp : (Sym.load 0 o 8, i) ∈ D) :
    (Env.ofMachine m rs).load 0 o 8 = (V i).toBitVec := by
  have := h _ hp
  simp only [tval, Sym.eval] at this
  rw [← this]

/-- A location of region `0` or a register. -/
@[expose] def loc0 : Sym → Bool
  | .reg _ => true
  | .load 0 _ 8 => true
  | _ => false

theorem Holds.append {D' : List (Sym × Nat)} (h : Holds rs V D m) (h' : Holds rs V D' m) :
    Holds rs V (D ++ D') m := fun p hp ↦ (List.mem_append.mp hp).elim (h p) (h' p)

/-- **A description over another list of regions** with the same region `0`'s base. -/
theorem Holds.reg0 {rs' : List (BitVec 64 × Nat)} (h : Holds rs V D m)
    (hD : D.all (fun p ↦ loc0 p.1) = true) (h0 : (rs[0]?).map (·.1) = (rs'[0]?).map (·.1)) :
    Holds rs' V D m := by
  intro p hp
  rw [← h p hp]
  have hl := List.all_eq_true.mp hD p hp
  unfold tval
  congr 1
  match hs : p.1, hl with
  | .reg r, _ => rfl
  | .load 0 o 8, _ =>
    simp only [Sym.eval, Env.load, Env.base_ofMachine_eq, h0]
    rfl

end

/-! ## `eq_above`'s head -/

section
variable [Labels] (env : Env)

/-- `subs; csel lo`: the saturating difference. -/
theorem ev_satSub (a b : Sym) :
    ((Sym.ite (.cmp .ult .W64 a b) (.lit 0) (.bin .sub .W64 a b)).eval env).toNat =
      (a.eval env).toNat - (b.eval env).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  split <;> rename_i hc <;> simp only [BitVec.ult, decide_eq_true_eq] at hc
  · simp; omega
  · rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]

/-- `lsr; cmp #63; csel hi`: `shr`. -/
theorem ev_shr (a s : Sym) :
    ((Sym.ite (.and (.not (.cmp .ult .W64 s (.lit 63))) (.not (.cmp .eq .W64 s (.lit 63))))
      (.lit 0) (.bin .lsrv .W64 a s)).eval env).toNat =
      (a.eval env).toNat >>> (s.eval env).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have hr := (a.eval env).isLt
  split <;> rename_i hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at hc
    have : 63 < (s.eval env).toNat := by
      obtain ⟨h1, h2⟩ := hc
      have h3 : (s.eval env).toNat ≠ 63 := fun h ↦ h2 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp at h1; omega
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
    have : (s.eval env).toNat ≤ 63 := by
      by_cases h : (s.eval env).toNat < 63
      · omega
      · have := hc (by simpa using h); have := congrArg BitVec.toNat this; simp at this; omega
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (show (s.eval env).toNat < 64 by omega)]

/-- The point's suffix starts at `24 * start`, or at the empty slice pointer `8`. -/
theorem ev_above (n p s z : Sym) (hz : z.eval env = 8#64) :
    (Sym.ite (.cmp .ult .W64 n s) z
      (.bin .add .W64 (.bin .mul .W64 s (.lit 24)) p)).eval env =
      if (n.eval env).toNat < (s.eval env).toNat then 8#64
      else p.eval env + BitVec.ofNat 64 (24 * (s.eval env).toNat) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult]
  by_cases hc : (n.eval env).toNat < (s.eval env).toNat
  · simp [hc, hz]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.add_comm, BitVec.ofNat_mul]
    simp [BitVec.mul_comm]

end

/-! ## `eq_eval_fn` for `eq_above` -/

/-- The elements from `a + 24 v`: those of the `n` from `a` past the first `v`. -/
theorem slice_above {m : MachineData} {a n : UInt64} {v : Nat}
    {a' n' : UInt64} (ha' : a'.toBitVec = a.toBitVec + BitVec.ofNat 64 (24 * v))
    (hn' : n'.toNat = n.toNat - v) :
    slice m a' n' = (slice m a n).extract v (slice m a n).size := by
  unfold slice
  have hsub : NativeRustcVm.ewsOf m.dmem (a.toBitVec + BitVec.ofNat 64 (24 * v)) (n.toNat - v) =
      (NativeRustcVm.ewsOf m.dmem a.toBitVec n.toNat).drop v := by
    apply List.ext_getElem
    · simp [NativeRustcVm.ewsOf]
    · intro i hi hj
      simp only [NativeRustcVm.ewsOf, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [NativeRustcVm.addr_add_add, ← Nat.mul_add]
  rw [ha', hn', hsub]
  apply Array.ext (by simp) fun i h1 h2 ↦ by simp

theorem slice_nil {m : MachineData} {a n : UInt64} {v : Nat} (hv : n.toNat < v)
    {a' n' : UInt64} (hn' : n'.toNat = 0) :
    slice m a' n' = (slice m a n).extract v (slice m a n).size := by
  unfold slice
  rw [hn']
  apply Array.ext (by simp; omega) fun i h1 h2 ↦ by simp at h1

/-- `x.get(..v).unwrap_or(x)`: the first `min v |x|` elements. -/
theorem slice_low {m : MachineData} {a n : UInt64} {v : Nat} {n' : UInt64}
    (hn' : n'.toNat = min v n.toNat) : slice m a n' = (slice m a n).extract 0 v := by
  unfold slice
  rw [hn']
  apply Array.ext (by simp) fun i h1 h2 ↦ by simp

/-- **`eq_eval_fn`'s result** is `eq_above p` of the point (`pa`, `pn`). -/
theorem eqAbove_ret {st m' : MachineData} {p : Placement} {pa pn : UInt64}
    (h1 : st.regs.X1.toNat = pn.toNat - p.variableCount)
    (h2 : st.regs.X2.toNat = p.index >>> p.variableCount)
    (h3 : st.regs.X3.toBitVec = if pn.toNat < p.variableCount then 8#64
      else pa.toBitVec + BitVec.ofNat 64 (24 * p.variableCount))
    (h4 : st.regs.X4.toNat = pn.toNat - p.variableCount)
    (hq : EqEvalFnOfProgramEvaluatePost st m') :
    NativeRustcVm.EWAt m'.dmem st.regs.X0.toBitVec (eqAbove p (slice st pa pn)) := by
  have hsz : (slice st pa pn).size = pn.toNat := by simp [slice]
  have hext : slice st st.regs.X3 st.regs.X4 =
      (slice st pa pn).extract p.variableCount (slice st pa pn).size := by
    by_cases hlt : pn.toNat < p.variableCount
    · exact slice_nil (n' := st.regs.X4) hlt (by omega)
    · rw [ite_eq_right hlt] at h3
      exact slice_above h3 h4
  have hout := hq.1
  rw [h1, h2, hext, hsz] at hout
  unfold eqAbove
  rw [hsz]
  exact hout

/-- **`eq_eval_fn`'s precondition** at a call from the frame. -/
theorem eqAbove_pre {st : MachineData} {p : Placement} {pa pn : UInt64}
    (hS : StackOk st eqEvalFnStack) (hpn : pn.toNat < 64)
    (hsl : SliceOk st pa pn eqEvalFnStack) (h8 : 8 ≤ (stackBelow st eqEvalFnStack).toNat)
    (h1 : st.regs.X1.toNat = pn.toNat - p.variableCount)
    (h3 : st.regs.X3.toBitVec = if pn.toNat < p.variableCount then 8#64
      else pa.toBitVec + BitVec.ofNat 64 (24 * p.variableCount))
    (h4 : st.regs.X4.toNat = pn.toNat - p.variableCount)
    (hout : Readable st st.regs.X0.toBitVec 24)
    (hapOut : OffStack st st.regs.X0.toBitVec 24 eqEvalFnStack) :
    EqEvalFnOfProgramEvaluatePre st := by
  refine ⟨hS, by rw [h1, h4]; omega, ?_, hout, hapOut⟩
  unfold SliceOk
  by_cases hlt : pn.toNat < p.variableCount
  · rw [ite_eq_left hlt] at h3
    rw [h3, show st.regs.X4.toNat = 0 by omega, Nat.mul_zero]
    refine ⟨⟨fun j hj ↦ absurd hj (by omega), by unfold NoWrap; simp⟩, ?_⟩
    unfold OffStack Apart
    left
    simpa using h8
  · rw [ite_eq_right hlt] at h3
    rw [h3, h4]
    obtain ⟨⟨hm, hnw⟩, hap⟩ := hsl
    unfold NoWrap at hnw
    unfold OffStack Apart at hap
    rcases NativeRustcVm.toNat_add_ofNat_le (a := pa.toBitVec) (i := 24 * p.variableCount)
      (by omega) with ha | ⟨ha0, hae⟩
    · refine ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
      · rw [NativeRustcVm.addr_add_add]; exact hm _ (by omega)
      · unfold NoWrap; rw [ha]; omega
      · unfold OffStack Apart; rw [ha]; omega
    · have hz : pn.toNat - p.variableCount = 0 := by omega
      rw [hz, Nat.mul_zero]
      refine ⟨⟨fun j hj ↦ absurd hj (by omega), by unfold NoWrap; omega⟩, ?_⟩
      unfold OffStack Apart; rw [ha0]; omega

end

end NativeRustcVmArm.Bus.AccumulateSide
