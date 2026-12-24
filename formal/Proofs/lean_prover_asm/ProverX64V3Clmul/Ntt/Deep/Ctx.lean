module

public import ProverX64V3Clmul.Ntt.Deep.Basic
public import ProverX64V3Clmul.Ntt.HandOver.Seq

/-!
# `DeepPass::in_place`'s closure: a claim and its model

`DCtx` is a call of the closure on a claim: the job's arguments (`DArgs`), the runtime, the stacks, the
workers' scratches, the sink's bytes `J`, the claim `c`, the runtime's state and the workers' lines at its
start and the machine `m0` there. `DCtx.Ok` is `DeepInPlaceSpec`'s hypotheses and the trampoline's
precondition on it (`JobPre`, the runtime's memory among `Fresh`).

The model:
- `j`: the sink's job, or with no sink `noJob` (no effect, `Same` equality), so that one accumulator (`Acc`)
  carries both; `Jx`, its bytes (`J` with a sink, none without);
- `body i`: task `i`'s effect (`deepTaskEff`), and `E t` the effects of the claim's tasks before `t`;
- `ReadyE t`: the sink's invariant and the blocks of the tasks from `t` on ready in `E t` (`deepReady`'s
  facts, the rows the entry's window's), the window's rows of those tasks the entry's, and the window off the
  heap's blocks.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.HandOver (Acc Safe SinkSpecR)

@[expose] public section

/-- No sink: a job with no effect, every block ready, `Same` equality. -/
def noJob : SinkJob :=
  ⟨fun _ ↦ True, fun _ _ ↦ False, fun _ _ _ _ ↦ True, fun _ _ d ↦ d, Eq, fun _ _ _ ↦ True, fun _ ↦ True⟩

/-- **A call of the closure on a claim.** -/
structure DCtx extends DArgs where
  rt : Runtime
  S : Nat
  Ss : Nat
  /-- The stack of `run_layers` (called `208` bytes below the entry's RSP) and of the runtime's calls
  (`__tls_get_addr`, `register`, `do_reserve_and_handle`, `memset`, called `160` bytes below it). -/
  Sr : Nat
  Sc : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  cell : BitVec 64
  J : BitVec 64 → Prop
  c : Claim
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  m0 : MachineData

namespace DCtx

variable (x : DCtx)

/-- The sink's job, or `noJob`. -/
def j : SinkJob := match x.sink with
  | some s => s.2
  | none => noJob

/-- The sink's bytes, none without a sink. -/
def Jx (q : BitVec 64) : Prop := x.sink.isSome ∧ x.J q

/-- A task's words: `num_ntts · 2^lt`. -/
def chunk : Nat := x.p.numNtts * 2 ^ x.lt

/-- The window's words. -/
def len : Nat := x.held * x.p.numNtts

/-- The window's first task in the domain. -/
def k0 : Nat := x.firstRow / 2 ^ x.lt

/-- Task `i`'s first row (the sink's `first`). -/
def first (i : Nat) : Nat := (x.k0 + i) * 2 ^ x.lt

/-- Task `i`'s rows, handed to the sink, from the window's words in `d`. -/
def rows (d : DataMem) (i : Nat) : List K :=
  deepRows x.p x.lt (x.k0 + i) (winBuf d x.w x.p.numNtts x.firstRow)

/-- Task `i`'s effect (`deepTaskEff`). -/
def body (i : Nat) (d : DataMem) : DataMem :=
  deepTaskEff x.p x.lt x.firstRow x.held x.w (x.sink.map (·.2)) x.defer i d

/-- The effects of the claim's tasks before `t`. -/
def E (t : Nat) : DataMem := (List.range' x.c.start (t - x.c.start)).foldl (fun d i ↦ x.body i d) x.m0.dmem

section
variable [Kraken.Labels]

/-- The job (`DeepInPlaceSpec`'s). -/
def job : Job := ⟨x.env, addrOf deepInPlaceVtableLabel, x.held / 2 ^ x.lt, vtEntry deepInPlaceVtableLabel⟩

/-- The job's bytes: the regions, the window and with a sink `J`. -/
def Jb (q : BitVec 64) : Prop := InRegions (x.rs ++ [x.win]) q ∨ (x.sink.isSome ∧ x.J q)

/-- The claims' readiness (`deepReady`). -/
def Ready : Claim → DataMem → Prop := deepReady x.p x.lt x.firstRow x.w (x.sink.map (·.2))

/-- Where the sink places the blocks it allocates. -/
def Fresh (q : BitVec 64) : Prop := ∀ s ∈ x.sink, s.2.Fresh q

end

/-- The window's words in `d` are `d'`'s. -/
def WinEq (d d' : DataMem) : Prop :=
  ∀ i < 8 * x.len, d.get? (x.w + BitVec.ofNat 64 i) = d'.get? (x.w + BitVec.ofNat 64 i)

/-- The window's rows of the tasks from `t` on in `d` are the entry's. -/
def WinFrom (t : Nat) (d : DataMem) : Prop :=
  ∀ i < 8 * x.len, t ≤ i / 8 / x.chunk →
    d.get? (x.w + BitVec.ofNat 64 i) = x.m0.dmem.get? (x.w + BitVec.ofNat 64 i)

/-- **The blocks of the tasks from `t` on ready in the effects before `t`**: the sink's invariant, each block
not done, fitting and with its `Pre` for the entry's rows; the window's rows from `t` on the entry's, its words
data memory and off the heap's blocks. -/
def ReadyE (t : Nat) : Prop :=
  x.j.Inv (x.E t) ∧ (∀ i, t ≤ i → i < x.c.stop →
    ¬ x.j.Done (x.E t) (x.first i) ∧ x.j.Fits x.lt (x.first i) (2 ^ x.lt * x.p.numNtts) (x.E t) ∧
      x.j.Pre (x.first i) (x.rows x.m0.dmem i) (x.E t)) ∧
    x.WinFrom t (x.E t) ∧ Mapped (x.E t) x.w (8 * x.len) ∧ ∀ i < 8 * x.len, ∀ b ∈ x.H (x.E t), ¬ InRange b.1 b.2 (x.w + BitVec.ofNat 64 i)

end DCtx

/-- **The claim's hypotheses**: `DeepInPlaceSpec`'s and the trampoline's precondition. -/
structure DCtx.Ok [Host] (x : DCtx) : Prop where
  nPos : 0 < x.p.numNtts
  dsLe : x.p.deepStart ≤ x.p.logD
  ltGe : x.p.logD - x.p.deepStart ≤ x.lt
  ltLe : x.lt ≤ x.p.logD
  logD : x.p.logD ≤ 63
  dvdFirst : 2 ^ x.lt ∣ x.firstRow
  dvdHeld : 2 ^ x.lt ∣ x.held
  fr : x.firstRow + x.held ≤ 2 ^ x.p.logD
  ss : x.Ss + 160 ≤ x.S
  sr : x.Sr + 208 ≤ x.S
  sc : x.Sc + 160 ≤ x.S
  dtp : ScratchDtpoff x.off
  cxa : CxaThreadAtexitLinked
  nw : ∀ r ∈ x.rs ++ [x.win], NoWrap r.1 r.2
  winApart : ∀ q, InRegions x.rs q → ¬ InRange x.win.1 x.win.2 q
  tables : ApartTables x.w (8 * (x.held * x.p.numNtts)) runLayersTables
  heapReads : HeapReads x.Jx x.H
  heapNone : x.sink = none → ∀ d, x.H d = []
  sinkCtx : ∀ s ∈ x.sink, SinkCallCtx x.rt x.Ss s.1 s.2 x.J x.H (x.rs ++ [x.win]) (InRange x.win.1 x.win.2) ∧
    s.2.SameWrite x.J x.H
  claim : ClaimOf x.T x.job.tasks x.c
  pre : JobPre x.rt x.S x.T x.tbs x.off x.job x.cell x.Inv x.Jb x.Ready x.H x.c x.σ0 x.lines x.m0
  fresh : ∀ p, RtMem x.σ0 x.T x.lines x.m0.dmem p → x.Fresh p

namespace DCtx

section
variable {x : DCtx}

theorem E_start : x.E x.c.start = x.m0.dmem := by simp [E]

theorem E_succ {t : Nat} (ht : x.c.start ≤ t) : x.E (t + 1) = x.body t (x.E t) := by
  unfold E
  rw [show t + 1 - x.c.start = t - x.c.start + 1 by omega, List.range'_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, show x.c.start + 1 * (t - x.c.start) = t by omega]

theorem E_stop : x.E x.c.stop = loopEff x.body x.c x.m0.dmem := rfl

/-- **Task `i`'s effect** on the job's terms: unless deferred the window's write, then the sink's effect
(none without a sink) on the task's rows of the memory before the task. -/
theorem body_eq (i : Nat) (d : DataMem) :
    x.body i d = x.j.eff (x.first i) (x.rows d i) (if x.defer then d else
      writeWin d x.w x.p.numNtts x.firstRow x.held
        (ownEff (deepOwn x.lt x.k0) (layers (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart
          (x.p.logD - x.p.deepStart)) i (winBuf d x.w x.p.numNtts x.firstRow))) := by
  unfold body deepTaskEff j
  cases x.sink <;> rfl

theorem jx_some {s : Sink × SinkJob} (hs : x.sink = some s) : x.Jx = x.J := by
  funext q; simp [Jx, hs]

theorem j_some {s : Sink × SinkJob} (hs : x.sink = some s) : x.j = s.2 := by
  simp [j, hs]

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
