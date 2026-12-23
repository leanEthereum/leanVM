module

public import ProverX64V3Clmul.Ntt.HandOver.Walks
public import ProverX64V3Clmul.Ntt.HandOver.Basic

/-!
# `hand_over`'s closure: a claim's context

`CCtx`: the job's arguments (`HandOverSpec`'s), the claim, the runtime's state and the machine at the
claim's entry; `Ok`: `HandOverSpec`'s hypotheses and the trampoline's precondition (`JobSpec`'s).

The claim's stack is the `S` bytes below the entry's RSP; the closure's frame `F` is 32 bytes below
it (the sink's call's return address at `F`, the pushes at `F + 8` to `F + 24`, the closure's
return address at `F + 32`). `loopCtx mf`: the loop's context (`Ctx`, the site `site`), its `Stk`
the claim's scratch stack, the frame's bytes from `F + 8` those of `mf`; `Ok.loop`: its hypotheses.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

/-- A claim of `hand_over`'s job: the job's arguments, the claim, the runtime at `σ0` with the
workers' scratches holding `lines`, the machine at the trampoline's entry `m0`. -/
structure CCtx extends HoArgs where
  S : Nat
  cell : BitVec 64
  c : Claim
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  m0 : MachineData

namespace CCtx

variable (x : CCtx)

/-- The closure's frame: 32 bytes below the entry's RSP. -/
def F : BitVec 64 := rspOf x.m0 - 32#64

/-- The loop's context, the frame's bytes from `F + 8` those of `mf`. -/
def loopCtx (mf : DataMem) : Ctx :=
  { toHoArgs := x.toHoArgs, L := site, c := x.c, σ0 := x.σ0, lines := x.lines, m0 := x.m0, F := x.F,
    Stk := scratch x.m0 x.S, mf := mf, r0 := reg x.m0 }

/-- The loop's context at the entry's memory: the job's regions, invariant, bytes, readiness, effects,
none of which reads the frame. -/
abbrev y : Ctx := x.loopCtx x.m0.dmem

/-- The job. -/
def job [Kraken.Labels] : Job :=
  ⟨x.env, addrOf handOverVtableLabel, x.held / 2 ^ x.lr, vtEntry handOverVtableLabel⟩

end CCtx

/-- **The claim's hypotheses**: `HandOverSpec`'s, and the trampoline's precondition (`JobSpecIn`'s, the
memory the runtime could hand out at the claim's entry among the sink's `Fresh`). -/
structure CCtx.Ok [Host] (x : CCtx) : Prop where
  lr : x.lr ≤ 63
  dvdHeld : 2 ^ x.lr ∣ x.held
  dvdFirst : 2 ^ x.lr ∣ x.firstRow
  fh : x.firstRow + x.held < 2 ^ 64
  ss : x.Ss + 32 ≤ x.S
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  rsJ : ∀ p, InRegions x.rs p → ¬ x.J p
  sink : SinkSpecR x.rt x.Ss x.s x.j x.J x.H
  steps : x.j.Steps
  seq : SinkSeq x.j x.J x.H (InRange x.w (8 * (x.held * x.numNtts)))
  heapReads : HeapReads x.J x.H
  claim : ClaimOf x.T x.job.tasks x.c
  pre : ClaimPre x.S x.job x.cell x.Inv x.Jc x.Ready x.c x.m0
  heap : HeapPre x.S x.σ0 x.T x.tbs x.off x.lines x.H x.m0
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  offRt : ∀ p, x.Jc p ∨ scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p
  fresh : ∀ p, RtMem x.σ0 x.T x.lines x.m0.dmem p → x.j.Fresh p

section
variable [Host] {x : CCtx}

namespace CCtx.Ok

variable (h : x.Ok)
include h

theorem stackOk : StackOk x.m0 x.S := h.pre.2.2.2.1
theorem rsp16 : (rspOf x.m0).toNat % 16 = 8 := h.pre.2.2.2.2.1
theorem stackJ : ∀ p, scratchRet x.m0 x.S p → ¬ x.Jc p := h.pre.2.2.2.2.2.1
theorem inv : x.Inv x.m0.dmem := h.pre.2.2.2.2.2.2.2.1
theorem ready : x.Ready x.c x.m0.dmem := h.pre.2.2.2.2.2.2.2.2.1
theorem df : x.m0.df = false := h.pre.2.2.2.2.2.2.2.2.2

theorem S_le : x.S ≤ (rspOf x.m0).toNat := h.stackOk.1
theorem rsp_lt : (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := h.stackOk.2.1

theorem F_toNat : x.F.toNat = (rspOf x.m0).toNat - 32 := by
  have := h.S_le
  have := h.ss
  unfold CCtx.F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stackBase_toNat : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by
  have := h.S_le
  have : x.S < 2 ^ 64 := by have := h.rsp_lt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

/-- The claim's stack and return address, as an interval. -/
theorem scratchRet_iff {p : BitVec 64} :
    scratchRet x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat + 8 := by
  unfold scratchRet
  have := h.stackBase_toNat
  have := h.S_le
  have := h.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

theorem scratch_iff {p : BitVec 64} :
    scratch x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat := by
  unfold scratch
  have := h.stackBase_toNat
  have := h.S_le
  have := h.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-- **The claim's stack and return address are `Safe`.** -/
theorem stack_safe {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p := by
  refine ⟨fun hj ↦ h.stackJ p hp (.inr hj), (h.offRt p (.inr hp)).1, ?_, fun b hb hin ↦ h.heap.2 b hb p hin hp,
    fun i hi hin ↦ (h.offRt p (.inr hp)).2.2 i hi (.inr hin)⟩
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact h.stackOk.2.2 _ hi

theorem stack_got {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : GotApart p 1 := (h.offRt p (.inr hp)).2.1

theorem scratch_ret {p : BitVec 64} (hp : scratch x.m0 x.S p) : scratchRet x.m0 x.S p := by
  rw [h.scratch_iff] at hp
  rw [h.scratchRet_iff]
  omega

/-- The frame is on the claim's stack. -/
theorem frame_stack {i : Nat} (hi : i < 40) : scratchRet x.m0 x.S (x.F + BitVec.ofNat 64 i) := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [h.scratchRet_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame's bytes below `32` are the claim's scratch stack. -/
theorem frame_scratch {i : Nat} (hi : i < 32) : scratch x.m0 x.S (x.F + BitVec.ofNat 64 i) := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [h.scratch_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The loop's hypotheses**, for any frame's bytes `mf`. -/
theorem loop (mf : DataMem) : (x.loopCtx mf).Ok where
  lr := h.lr
  dvdHeld := h.dvdHeld
  dvdFirst := h.dvdFirst
  fh := h.fh
  nw := h.nw
  rsJ := h.rsJ
  sink := h.sink
  steps := h.steps
  seq := h.seq
  heapReads := h.heapReads
  stop_le := h.claim.2.1
  inv := h.inv
  ready := h.ready
  rtAt := h.rtAt
  tls := h.tls
  heap := h.heap.1
  offRt := fun p hp ↦ h.offRt p (.inl hp)
  fresh := h.fresh
  fsz8 := (by decide : 8 ≤ 40)
  frNw := by
    show x.F.toNat + 40 ≤ 2 ^ 64
    have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss; omega
  f16 := by
    show x.F.toNat % 16 = 8
    have := h.F_toNat; have := h.rsp16; have := h.S_le; have := h.ss; omega
  ssF := by
    show x.Ss ≤ x.F.toNat
    have := h.F_toNat; have := h.S_le; have := h.ss; omega
  frSafe := fun i hi ↦ h.stack_safe (h.frame_stack hi)
  frRs := fun i hi hr ↦ h.stackJ _ (h.frame_stack hi) (.inl (inRegions_of_tail hr))
  stkSafe := fun p hp ↦ h.stack_safe (h.scratch_ret hp)
  stkGot := fun p hp ↦ h.stack_got (h.scratch_ret hp)
  stkRs := fun p hp hr ↦ h.stackJ p (h.scratch_ret hp) (.inl hr)
  stkCell := fun p hp i hi hin ↦ (h.offRt p (.inr (h.scratch_ret hp))).2.2 i hi (.inl hin)
  slotStk := fun i hi ↦ h.frame_scratch (by omega)
  sinkStk := fun p h1 h2 ↦ by
    show scratch x.m0 x.S p
    have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
    change x.F.toNat - x.Ss ≤ p.toNat at h1
    change p.toNat < x.F.toNat at h2
    rw [h.scratch_iff]
    omega

end CCtx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
