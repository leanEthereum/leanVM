module

public import ProverX64V3Clmul.Ntt.HandOver.Seq
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `hand_over`'s task loop: its context

`hand_over`'s closure (`TwiddlesAdditiveNttF64Closure0`) loops over a claim's tasks, calling the
sink once a task, and `transform` inlines a copy of that loop (directives 1356 to 1413) over its own
frame. The loop's proof is one, over its site (`HoSite`: the code's directives, the frame region's
size, the registers) and its context:

`Ctx`: the job's arguments (`HandOverSpec`'s), the claim, the runtime's state and the machine at the
loop's start, and the frame: the sink's call's return address at `F`, the frame region `F` to
`F + fsz` (RSP `F + 8` at the loop's head), the bytes `Stk` the loop and the sink's stack may write
(the call's slot, the sink's `Ss` bytes below `F`), the frame's bytes from `F + 8` as in `mf`.
`Ok`: `HandOverSpec`'s hypotheses on the job, and the frame's facts at the start.

- `Safe` bytes (`Seq`): the frame and `Stk`, the job's regions (`rs_safe`), the workers' `SCRATCH`
  cells (`cell_safe`);
- the rows a task hands the sink (`rows`): the window's, kept where the window's words are
  (`rows_congr`), in memory as `KsAt` (`ksAt_rows`);
- the calls' effects `E t` after the tasks before `t`, the window kept (`E_win`), the next tasks'
  blocks ready for the sink (`E_ready`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

/-- **A copy of `hand_over`'s task loop** in some code (directives relative to its placement):
- `head`: the loop's head (the view's chunk read, its test);
- `d64`, `d32`: the `div`s by the chunk (64- and 32-bit), which the walks stop at;
- `ret`: the directive after the sink's call through its vtable;
- `exit`: where the loop goes after the claim's last task;
- `panic`: the division by zero's panic (a chunk of `0`), `panicRet` the directive after its call;
- `fsz`: the frame region's bytes from the sink's call's return address (RSP its `8` at the head);
- `cR`, `bR`, `eR`: the registers of the task, the claim's end and the environment's words;
- `inc`: the task's register is incremented before the sink's call (else after). -/
structure HoSite where
  head : Nat
  d64 : Nat
  d32 : Nat
  ret : Nat
  exit : Nat
  panic : Nat
  panicRet : Nat
  fsz : Nat
  cR : Reg64
  bR : Reg64
  eR : Reg64
  inc : Bool
  deriving DecidableEq, Repr

/-- **The job's arguments** (`HandOverSpec`'s): the runtime, the sink's stack `Ss`, `T` workers with
their blocks of thread-local storage `tbs` and `SCRATCH`'s `@DTPOFF` `off`; the window of `held` rows
from `firstRow` at `w`, `numNtts` words a row, blocks of `2^lr` rows; the environment's word `env`
holding `e`, the captures' word `clp`, the captures `hs`, the view `view`, `first_row` at `pf`,
`log_rows` at `pl`; the sink `s` with its job `j`, its bytes `J` and its heap `H`. -/
structure HoArgs where
  rt : Runtime
  Ss : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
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

/-- A run of the loop: its site, the job's arguments, the claim, the runtime at `σ0` with the
workers' scratches holding `lines`, the machine `m0` at the start (the regions kept from it), the
frame (`F`, `Stk`, the frame's bytes from `F + 8` those of `mf`), the registers the loop keeps
(`r0`). -/
structure Ctx extends HoArgs where
  L : HoSite
  c : Claim
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  m0 : MachineData
  F : BitVec 64
  Stk : BitVec 64 → Prop
  mf : DataMem
  r0 : Reg64 → BitVec 64

namespace HoArgs

variable (x : HoArgs)

/-- A task's words. -/
def chunk : Nat := x.numNtts * 2 ^ x.lr

/-- The window's words. -/
def len : Nat := x.held * x.numNtts

/-- The job's regions (`HandOverSpec`'s). -/
def rs : List (BitVec 64 × Nat) :=
  [(x.env, 8), (x.e, 16), (x.clp, 8), (x.view, 24), (x.hs, 32), (x.pf, 8), (x.pl, 1),
    (x.s.vtable + BitVec.ofNat 64 vtableCall, 8), winRegion x.w x.numNtts x.held]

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

end HoArgs

namespace Ctx

variable (x : Ctx)

/-- The calls' effects after the claim's tasks before `t`. -/
def E (t : Nat) : DataMem := (List.range' x.c.start (t - x.c.start)).foldl (fun d i ↦ x.body i d) x.m0.dmem

/-- The bytes the loop keeps as at its start: its regions, the workers' `SCRATCH` cells. -/
def Keep (p : BitVec 64) : Prop :=
  InRegions x.rs p ∨ ∃ i < x.T, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p

/-- The bytes the loop may change from its start: `Stk`, the sink's bytes and its heap's blocks at
the start, and the memory the runtime may change then. -/
def Wr (p : BitVec 64) : Prop :=
  x.Stk p ∨ x.J p ∨ HeapAt x.H x.m0.dmem p ∨ x.σ0.own p ∨ (x.m0.dmem.get? p).isNone ∨
    ∃ i < x.T, InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2 p

end Ctx

/-- **The loop's hypotheses**: `HandOverSpec`'s on the job (the sink's contract as `SinkSpecR`, its
calls composing in a row as `SinkSeq`), the claim's blocks the job's, the job's invariant and the
claim's readiness at the start, the runtime and the workers' scratches there, the job's heap live
and its bytes off the runtime's state, the memory the runtime could hand out at the start among the
sink's `Fresh` (`JobSpecIn`'s); the frame region `F` to `F + fsz`, its base `8` modulo `16`
(the sink's call's RSP), its bytes and `Stk`'s `Safe`, off the job's regions, the call's slot and
the sink's `Ss` bytes below `F` in `Stk`, `Stk` off the workers' `SCRATCH` cells. -/
structure Ctx.Ok [Host] (x : Ctx) : Prop where
  lr : x.lr ≤ 63
  dvdHeld : 2 ^ x.lr ∣ x.held
  dvdFirst : 2 ^ x.lr ∣ x.firstRow
  fh : x.firstRow + x.held < 2 ^ 64
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  rsJ : ∀ p, InRegions x.rs p → ¬ x.J p
  sink : SinkSpecR x.rt x.Ss x.s x.j x.J x.H
  steps : x.j.Steps
  seq : SinkSeq x.j x.J x.H (InRange x.w (8 * (x.held * x.numNtts)))
  heapReads : HeapReads x.J x.H
  stop_le : x.c.stop ≤ x.held / 2 ^ x.lr
  inv : x.Inv x.m0.dmem
  ready : x.Ready x.c x.m0.dmem
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  heap : JobHeap x.σ0 x.T x.tbs x.off x.lines x.H x.m0.dmem
  offRt : ∀ p, x.Jc p → OffRt x.σ0 x.T x.tbs x.off x.lines p
  fresh : ∀ p, RtMem x.σ0 x.T x.lines x.m0.dmem p → x.j.Fresh p
  fsz8 : 8 ≤ x.L.fsz
  frNw : x.F.toNat + x.L.fsz ≤ 2 ^ 64
  f16 : x.F.toNat % 16 = 8
  ssF : x.Ss ≤ x.F.toNat
  frSafe : ∀ i < x.L.fsz, Safe x.σ0 x.T x.lines x.m0 x.J x.H (x.F + BitVec.ofNat 64 i)
  frRs : ∀ i < x.L.fsz, ¬ InRegions x.rs.tail (x.F + BitVec.ofNat 64 i)
  stkSafe : ∀ p, x.Stk p → Safe x.σ0 x.T x.lines x.m0 x.J x.H p
  stkGot : ∀ p, x.Stk p → GotApart p 1
  stkRs : ∀ p, x.Stk p → ¬ InRegions x.rs p
  stkCell : ∀ p, x.Stk p → ∀ i < x.T, ¬ InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p
  slotStk : ∀ i < 8, x.Stk (x.F + BitVec.ofNat 64 i)
  sinkStk : ∀ p, x.F.toNat - x.Ss ≤ p.toNat → p.toNat < x.F.toNat → x.Stk p

/-! ## The regions' bytes -/

theorem inRegions_of_tail {l : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InRegions l.tail p) :
    InRegions l p :=
  let ⟨r, hr, hin⟩ := h
  ⟨r, List.mem_of_mem_tail hr, hin⟩

theorem usize_mapped {d : DataMem} {a : BitVec 64} {n o i : Nat} (hu : UsizeAt d (a + BitVec.ofNat 64 o) n)
    (h1 : o ≤ i) (h2 : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := hu.2 (i - o) (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
  rw [NativeRustcX64.Sym.addr_add, Nat.add_sub_cancel' h1] at this
  rw [this]
  rfl

theorem usize_mapped0 {d : DataMem} {a : BitVec 64} {n i : Nat} (hu : UsizeAt d a n) (h2 : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome :=
  usize_mapped (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hu)
    (Nat.zero_le _) h2

section
variable [Host] {x : Ctx}

namespace Ctx.Ok
variable (h : x.Ok)
include h

theorem heapLive : ∀ b ∈ x.H x.m0.dmem, b ∈ x.σ0.live := fun b hb ↦ (h.heap b hb).1

omit [Host] h in
/-- **The job's regions are data memory** where the invariant holds. -/
theorem rs_mapped {d : DataMem} (hi : x.Inv d) {p : BitVec 64} (hp : InRegions x.rs p) :
    (d.get? p).isSome := by
  obtain ⟨r, hr, hin⟩ := hp
  obtain ⟨e, hi'⟩ := inRange_base hin
  rw [← e]
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, hwin, hvt, -, -⟩ := hi
  generalize (p - r.1).toNat = i at hi'
  simp only [HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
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
theorem rs_safe {p : BitVec 64} (hp : InRegions x.rs p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p := by
  refine ⟨h.rsJ p hp, (h.offRt p (.inl hp)).1, rs_mapped h.inv hp, fun b hb hin ↦ ?_,
    fun i hi hin ↦ (h.offRt p (.inl hp)).2.2 i hi (.inr hin)⟩
  obtain ⟨e, hi⟩ := inRange_base hin
  exact h.inv.2.2.2.2.2.2.2 b hb _ hi (by rw [e]; exact hp)

/-- **The workers' `SCRATCH` cells are `Safe`.** -/
theorem cell_safe {i : Nat} (hi : i < x.T) {p : BitVec 64}
    (hp : InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p := by
  refine ⟨fun hj ↦ (h.offRt p (.inr hj)).2.2 i hi (.inl hp), ((h.tls i hi).2.2.2.1 p hp).1, ?_,
    fun b hb hin ↦ ((h.heap b hb).2 p hin).2.2 i hi (.inl hp), fun j hj hin ↦ ?_⟩
  · obtain ⟨e, hi'⟩ := inRange_base hp
    rw [← e]
    exact (h.tls i hi).1.2.2.2.2.2.2.2.2.1 _ hi'
  · by_cases hij : i = j
    · subst hij; exact ((h.tls i hi).2.2.2.1 p hp).2 hin
    · exact (h.tls i hi).2.2.1 j hj hij p (.inl hp) (.inr hin)

/-- **The kept bytes are `Safe`.** -/
theorem keep_safe {p : BitVec 64} (hp : x.Keep p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p := by
  rcases hp with hp | ⟨i, hi, hp⟩
  · exact h.rs_safe hp
  · exact h.cell_safe hi hp

/-- The kept bytes are off `Stk`. -/
theorem keep_not_stk {p : BitVec 64} (hp : x.Keep p) : ¬ x.Stk p := fun hs ↦ by
  rcases hp with hp | ⟨i, hi, hp⟩
  · exact h.stkRs p hs hp
  · exact h.stkCell p hs i hi hp

omit [Host] h in
/-- **A `Safe` byte off `Stk` is none the loop may change** (`Wr`). -/
theorem not_wr {p : BitVec 64} (hs : Safe x.σ0 x.T x.lines x.m0 x.J x.H p) (hn : ¬ x.Stk p) : ¬ x.Wr p := by
  rintro (h1 | h1 | ⟨b, hb, hin⟩ | h1 | h1 | ⟨i, hi, h1⟩)
  · exact hn h1
  · exact hs.1 h1
  · exact hs.2.2.2.1 b hb hin
  · exact hs.2.1 h1
  · exact some_none hs.2.2.1 h1
  · exact hs.2.2.2.2 i hi h1

end Ctx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
