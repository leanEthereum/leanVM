module

public import ProverX64V3Clmul.Ntt.HandOver.Seq
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `hand_over`'s closure: a claim's context

`Ctx`: the job's arguments (`HandOverSpec`'s), the claim, the runtime's state and the machine at the
claim's entry; `Ok`: `HandOverSpec`'s hypotheses and the trampoline's precondition (`JobSpec`'s).

- the claim's stack: `S` bytes below the entry's RSP; the closure's frame `F`, 32 bytes below it
  (the sink's call's return address at `F`, the pushes at `F + 8` to `F + 24`);
- `Safe` bytes (`Seq`): the claim's stack and return address (`stack_safe`), its regions
  (`rs_safe`), the workers' `SCRATCH` cells (`cell_safe`);
- the rows a task hands the sink (`rows`): the window's, kept where the window's words are
  (`rows_congr`), in memory as `KsAt` (`ksAt_rows`);
- the calls' effects `E t` after the tasks before `t`, the window kept (`E_win`), the next tasks'
  blocks ready for the sink (`E_ready`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

/-- A claim of `hand_over`'s job: the job's arguments, the claim, the runtime at `σ0` with the
workers' scratches holding `lines`, the machine at the trampoline's entry `m0`. -/
structure Ctx where
  rt : Runtime
  S : Nat
  Ss : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  cell : BitVec 64
  numNtts : Nat
  firstRow : Nat
  held : Nat
  lr : Nat
  env : BitVec 64
  e : BitVec 64
  clp : BitVec 64
  hs : BitVec 64
  view : BitVec 64
  w : BitVec 64
  pf : BitVec 64
  pl : BitVec 64
  s : Sink
  j : SinkJob
  J : BitVec 64 → Prop
  H : DataMem → List (BitVec 64 × Nat)
  c : Claim
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  m0 : MachineData

namespace Ctx

variable (x : Ctx)

/-- A task's words. -/
def chunk : Nat := x.numNtts * 2 ^ x.lr

/-- The window's words. -/
def len : Nat := x.held * x.numNtts

/-- The job's regions (`HandOverSpec`'s). -/
def rs : List (BitVec 64 × Nat) :=
  [(x.env, 8), (x.e, 16), (x.clp, 8), (x.view, 24), (x.hs, 32), (x.pf, 8), (x.pl, 1),
    (x.s.vtable + BitVec.ofNat 64 vtableCall, 8), winRegion x.w x.numNtts x.held]

/-- The job. -/
def job [Kraken.Labels] : Job :=
  ⟨x.env, addrOf handOverVtableLabel, x.held / 2 ^ x.lr, vtEntry handOverVtableLabel⟩

/-- The job's invariant. -/
def Inv (d : DataMem) : Prop :=
  ChunksEnvAt d x.env x.e x.clp x.hs x.view x.w (x.numNtts * 2 ^ x.lr) (x.held * x.numNtts) ∧
    WordsAt d x.hs [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat), (24, x.pl.toNat)] ∧
    UsizeAt d x.pf x.firstRow ∧ BytesAt d x.pl [UInt8.ofNat x.lr] ∧ Mapped d x.w (8 * (x.held * x.numNtts)) ∧
    VtableSlotAt d x.s.vtable vtableCall x.s.entry ∧ x.j.Inv d ∧
    ∀ b ∈ x.H d, ∀ i < b.2, ¬ InRegions x.rs (b.1 + BitVec.ofNat 64 i)

/-- The job's bytes. -/
def Jc (p : BitVec 64) : Prop := InRegions x.rs p ∨ x.J p

/-- Block `i`'s first row. -/
def first (i : Nat) : Nat := x.firstRow + i * 2 ^ x.lr

/-- Block `i`'s rows in memory `d`, as the sink is handed them. -/
def rows (d : DataMem) (i : Nat) : List K :=
  handRows x.numNtts x.firstRow x.lr i (winBuf d x.w x.numNtts x.firstRow)

/-- A claim ready (`HandOverSpec`'s). -/
def Ready (c : Claim) (d : DataMem) : Prop :=
  ∀ i, c.start ≤ i → i < c.stop →
    ¬ x.j.Done d (x.firstRow + i * 2 ^ x.lr) ∧
      x.j.Fits x.lr (x.firstRow + i * 2 ^ x.lr) (2 ^ x.lr * x.numNtts) d ∧
      x.j.Pre (x.firstRow + i * 2 ^ x.lr)
        (handRows x.numNtts x.firstRow x.lr i (winBuf d x.w x.numNtts x.firstRow)) d

/-- Task `i`'s effect: the sink's call on its block. -/
def body (i : Nat) (d : DataMem) : DataMem :=
  x.j.eff (x.firstRow + i * 2 ^ x.lr)
    (handRows x.numNtts x.firstRow x.lr i (winBuf d x.w x.numNtts x.firstRow)) d

/-- The calls' effects after the claim's tasks before `t`. -/
def E (t : Nat) : DataMem := (List.range' x.c.start (t - x.c.start)).foldl (fun d i ↦ x.body i d) x.m0.dmem

/-- The closure's frame: 32 bytes below the entry's RSP. -/
def F : BitVec 64 := rspOf x.m0 - 32#64

/-- The bytes the claim keeps as at its entry: its regions, the workers' `SCRATCH` cells, its
return address. -/
def Keep (p : BitVec 64) : Prop :=
  InRegions x.rs p ∨ (∃ i < x.T, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p) ∨
    InRange (rspOf x.m0) 8 p

end Ctx

/-- **The claim's hypotheses**: `HandOverSpec`'s, and the trampoline's precondition (`JobSpecIn`'s, the
memory the runtime could hand out at the claim's entry among the sink's `Fresh`). -/
structure Ctx.Ok [Host] (x : Ctx) : Prop where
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
variable [Host] {x : Ctx}

namespace Ctx.Ok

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
  unfold Ctx.F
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
theorem stack_safe {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : Safe x.σ0 x.m0 x.J x.H p := by
  refine ⟨fun hj ↦ h.stackJ p hp (.inr hj), (h.offRt p (.inr hp)).1, ?_, fun b hb hin ↦ h.heap.2 b hb p hin hp⟩
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact h.stackOk.2.2 _ hi

theorem stack_got {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : GotApart p 1 := (h.offRt p (.inr hp)).2.1

theorem scratch_ret {p : BitVec 64} (hp : scratch x.m0 x.S p) : scratchRet x.m0 x.S p := by
  rw [h.scratch_iff] at hp
  rw [h.scratchRet_iff]
  omega

end Ctx.Ok

/-! ## The regions' bytes -/

omit [Host] in
theorem usize_mapped {d : DataMem} {a : BitVec 64} {n o i : Nat} (hu : UsizeAt d (a + BitVec.ofNat 64 o) n)
    (h1 : o ≤ i) (h2 : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := hu.2 (i - o) (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
  rw [NativeRustcX64.Sym.addr_add, Nat.add_sub_cancel' h1] at this
  rw [this]
  rfl

omit [Host] in
theorem usize_mapped0 {d : DataMem} {a : BitVec 64} {n i : Nat} (hu : UsizeAt d a n) (h2 : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome :=
  usize_mapped (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hu)
    (Nat.zero_le _) h2

namespace Ctx.Ok
variable (h : x.Ok)
include h

omit [Host] h in
/-- **The job's regions are data memory** where the invariant holds. -/
theorem rs_mapped {d : DataMem} (hi : x.Inv d) {p : BitVec 64} (hp : InRegions x.rs p) :
    (d.get? p).isSome := by
  obtain ⟨r, hr, hin⟩ := hp
  obtain ⟨e, hi'⟩ := inRange_base hin
  rw [← e]
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, hwin, hvt, -, -⟩ := hi
  generalize (p - r.1).toNat = i at hi'
  simp only [Ctx.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact usize_mapped0 he hi'
  · by_cases h8 : i < 8
    · exact usize_mapped0 he0 h8
    · exact usize_mapped (o := 8) he8 (by omega) hi'
  · exact usize_mapped0 hc hi'
  · by_cases h8 : i < 8
    · exact usize_mapped0 hv0 h8
    · by_cases h16 : i < 16
      · exact usize_mapped (o := 8) hv8 (by omega) h16
      · exact usize_mapped (o := 16) hv16 (by omega) hi'
  · have hw' := fun o v (ho : (o, v) ∈ [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat),
      (24, x.pl.toNat)]) ↦ hw (o, v) ho
    by_cases h8 : i < 8
    · exact usize_mapped (o := 0) (hw' 0 x.s.data.toNat (by simp)) (by omega) (by omega)
    · by_cases h16 : i < 16
      · exact usize_mapped (o := 8) (hw' 8 x.s.vtable.toNat (by simp)) (by omega) h16
      · by_cases h24 : i < 24
        · exact usize_mapped (o := 16) (hw' 16 x.pf.toNat (by simp)) (by omega) h24
        · exact usize_mapped (o := 24) (hw' 24 x.pl.toNat (by simp)) (by omega) (by simpa using hi')
  · exact usize_mapped0 hpf hi'
  · have hi0 : i = 0 := by simpa using hi'
    subst hi0
    rw [hpl 0 (by simp)]
    rfl
  · exact hvt.1.1 i hi'
  · exact hwin i hi'

/-- **The job's regions are `Safe`.** -/
theorem rs_safe {p : BitVec 64} (hp : InRegions x.rs p) : Safe x.σ0 x.m0 x.J x.H p := by
  refine ⟨h.rsJ p hp, (h.offRt p (.inl (.inl hp))).1, rs_mapped h.inv hp, fun b hb hin ↦ ?_⟩
  obtain ⟨e, hi⟩ := inRange_base hin
  exact h.inv.2.2.2.2.2.2.2 b hb _ hi (by rw [e]; exact hp)

/-- **The workers' `SCRATCH` cells are `Safe`.** -/
theorem cell_safe {i : Nat} (hi : i < x.T) {p : BitVec 64}
    (hp : InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p) : Safe x.σ0 x.m0 x.J x.H p := by
  refine ⟨fun hj ↦ (h.offRt p (.inl (.inr hj))).2.2 i hi (.inl hp), ((h.tls i hi).2.2.2 p hp).1, ?_,
    fun b hb hin ↦ ((h.heap.1 b hb).2 p hin).2.2 i hi (.inl hp)⟩
  obtain ⟨e, hi'⟩ := inRange_base hp
  rw [← e]
  exact (h.tls i hi).1.2.2.2.2.2.2.2.2.1 _ hi'

/-- **The kept bytes are `Safe`.** -/
theorem keep_safe {p : BitVec 64} (hp : x.Keep p) : Safe x.σ0 x.m0 x.J x.H p := by
  rcases hp with hp | ⟨i, hi, hp⟩ | hp
  · exact h.rs_safe hp
  · exact h.cell_safe hi hp
  · refine h.stack_safe ?_
    rw [h.scratchRet_iff]
    have := h.rsp_lt
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    omega

/-- The kept bytes are off the claim's stack. -/
theorem keep_not_scratch {p : BitVec 64} (hp : x.Keep p) : ¬ scratch x.m0 x.S p := by
  intro hsc
  have hr := h.scratch_ret hsc
  rcases hp with hp | ⟨i, hi, hp⟩ | hp
  · exact h.stackJ p hr (.inl hp)
  · exact (h.offRt p (.inr hr)).2.2 i hi (.inl hp)
  · rw [h.scratch_iff] at hsc
    have := h.rsp_lt
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    omega

end Ctx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
