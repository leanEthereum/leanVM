module

public import ProverX64V3Clmul.Ntt.Deep.Basic
public import ProverX64V3Clmul.Ntt.Transform.ValHoSeg
public import ProverX64V3Clmul.Ntt.Transform.ValDpRace

/-!
# The deep pass's dispatch in `transform`: its job's arguments and the kit's site facts

The deep segment (`c1022` to `c1158`, `dpK`) is a trampoline site (its inline path calls the trampoline, as the
transpose's and the gathered passes'), and its job is linearizable (`JobSpecInLive`, as the hand-over's). This file
fixes what the segment's parts share (`ValDpSeg`'s `Call.seg_dp` and its slices):

- `Call.dpArgs ev tb`: `DeepInPlaceSpec`'s arguments (`Deep.DArgs`) at `transform`'s deep site, the job's words in
  `transform`'s frame at `tpB` as the head's stores put them (`dpEnvW`: the environment at `128`, its two words at
  `176`, the captures' word at `152`, the view at `40`, the captures at `216`; their targets the first task `208`,
  the plan's copy `328` (the defer byte at its `80`), the task's words `568`, `log_d` `544`, `num_ntts` `552`,
  `deep_start` `560`, `outer` `192`, the sink's two words `296`, `log_task` `200`), the table at the entry's RSI
  with `TransformPre`'s buffers `ev`, `tb`; `log_task` the plan's (`Call.DpAt`'s ghost `156`); the defer flag and the
  sink exactly when the plan fuses rows (ghosts `157`, `159`). Its heap (`Call.dpH`) is the sink's with a sink and
  none without (`DeepInPlaceSpec`'s `sink = none → H = []`, lane A's Q1): with no sink the kit and `drain` get the
  empty heap and `transform`'s heap crosses the dispatch outside the kit (`Call.DoneAt.kit`, as the transpose's and
  the gathered passes').
- `Call.dpEff`, `Call.dpBase`, `Call.dpN`: the job's effect, `Same` after worker `0`'s cell, its task count, as
  `Deep.DArgs.eff`, `Deep.DArgs.base` and the job's `tasks` at `Call.dpArgs` (definitionally, for any `ev`, `tb`).
- `Call.dpBfD d`: the output's bytes at the head's data `d`: the window's words, and with a sink the hand-over's
  (`Call.hoBfD`: the sink's bytes, the heap, the workers' `SCRATCH` cells, `Fresh` off the runtime's and the
  dispatch's), with no sink the workers' `SCRATCH` cells (lane A's Q1: inside `Call.Wr` or the cells, for
  `Call.DoneAt.kit`).
- `Call.dpValK`: what the dispatch did, by the route (lane A's Q2): with a sink the linearizable one (`JobValLin`,
  `kit_drain_lin`, its own bytes in the kit's call's stack or the pool's counter, `Same` the sink's); with no sink
  the race-free one (`JobVal`, `kit_drain` with `DrainSpecRaceFree`, the empty heap, `Same` up to worker `0`'s cell
  `CellSame`, the claims `Call.dpEffS`: `ValDpRace`, which is `DeepInPlaceSpec`'s claim where the window is mapped,
  `Call.dpEff_eq`).
- `Call.DpHd g`: the caller's facts at the head: `transform`'s precondition, the kit's context `transform`'s, the
  runtime and the scratches chosen at the head (`Call.hoRt`) with `Call.DoneAt` and `Call.HeapAt`, the deep job's
  ghosts (`Call.DpAt`) and the cut's fact at `1022`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The deep job's `log_task`: the plan's (`Call.DpAt`'s ghost `156`). -/
abbrev dpLt : Nat := c.plan.logTask c.T

/-- The deep job's sink: `transform`'s with its job exactly when the plan fuses rows (ghost `157`). -/
abbrev dpSink : Option (Sink × SinkJob) := if c.plan.fusesRows then some (c.a.sink, c.j) else none

/-- The deep job's heap: the sink's with a sink, none without (provisional, lane A's Q1). -/
abbrev dpH : DataMem → List (BitVec 64 × Nat) := if c.plan.fusesRows then c.H else fun _ ↦ []

/-- **`DeepInPlaceSpec`'s arguments at `transform`'s deep site**, for `TransformPre`'s table buffers `ev`, `tb`. -/
def dpArgs (ev tb : BitVec 64) : Deep.DArgs where
  p := c.plan
  lt := c.dpLt
  firstRow := c.a.firstRow
  held := c.a.windowRows
  defer := c.plan.fusesRows
  env := c.tpB + BitVec.ofNat 64 128
  e := c.tpB + BitVec.ofNat 64 176
  clp := c.tpB + BitVec.ofNat 64 152
  cl := c.tpB + BitVec.ofNat 64 216
  view := c.tpB + BitVec.ofNat 64 40
  w := c.a.w
  ntt := reg c.m0 .rsi
  ev := ev
  tb := tb
  a0 := c.tpB + BitVec.ofNat 64 208
  a1 := c.tpB + BitVec.ofNat 64 328
  a2 := c.tpB + BitVec.ofNat 64 568
  a4 := c.tpB + BitVec.ofNat 64 544
  a5 := c.tpB + BitVec.ofNat 64 552
  a6 := c.tpB + BitVec.ofNat 64 560
  a7 := c.tpB + BitVec.ofNat 64 192
  a8 := c.tpB + BitVec.ofNat 64 296
  a9 := c.tpB + BitVec.ofNat 64 200
  sink := c.dpSink
  H := c.dpH

/-- The deep job's tasks, `held / 2^log_task` (`Deep.DArgs.job`'s). -/
abbrev dpN : Nat := c.a.windowRows / 2 ^ c.dpLt

/-- The deep job's claims' effect (`Deep.DArgs.eff`). -/
abbrev dpEff : Claim → DataMem → DataMem :=
  loopEff (deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w (c.dpSink.map (·.2)) c.plan.fusesRows)

/-- The deep job's `Same` after worker `0`'s cell (`Deep.DArgs.base`). -/
abbrev dpBase : DataMem → DataMem → Prop := match c.dpSink with | some s => s.2.Same | none => Eq

/-- The workers' `SCRATCH` cells (the job's thread-local memory). -/
abbrev dpFree (q : BitVec 64) : Prop := ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q

end Call

section
variable [Host] (c : Call)

/-- The window's words. -/
abbrev Call.dpWin (q : BitVec 64) : Prop := InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q

/-- **The deep dispatch's output's bytes at the head's data** `d`: the window's words, and with a sink the
hand-over's (`Call.hoBfD`), with no sink the workers' `SCRATCH` cells. -/
noncomputable def Call.dpBfD (d : MachineData) (q : BitVec 64) : Prop :=
  c.dpWin q ∨ if c.plan.fusesRows then c.hoBfD d q else c.dpFree q

/-- **What the deep dispatch did** (the site's `Val`): with a sink `JobValLin` for the deep job, its own bytes in the
kit's call's stack or the pool's counter; with no sink `JobVal` of the claims `Call.dpEffS` on the window's words and
the cells, the empty heap, `Same` up to worker `0`'s cell, the claims keeping the live blocks. -/
def Call.dpValK (σ : RtState) (l : Nat → BitVec 64 × Nat) (σ' : RtState) (l' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  if c.plan.fusesRows then
    JobValLin c.T c.dpN c.dpEff c.dpBase
      (fun _ q ↦ dpK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.dpFree c.sc.tbs
      c.sc.off c.H σ l σ' l' m m'
  else
    JobVal c.T c.dpN c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off) (fun q ↦ c.dpWin q ∨ c.dpFree q) c.dpFree
      c.sc.tbs c.sc.off (fun _ ↦ []) True σ l σ' l' m m'

/-- **The caller's facts at the deep dispatch's head**, at the cut's ghosts `g`: `transform`'s precondition, the
kit's context `transform`'s, the runtime and the scratches the chosen ones (`Call.hoRt`) with the dispatches' facts
and the job's heap, the deep job's ghosts and the cut's fact at `1022`. -/
def Call.DpHd (g : Nat → BitVec 64) (kc : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (d : MachineData) : Prop :=
  Pre c ∧ (∃ w0, kc = c.kctx w0) ∧ (σc, lines) = c.hoRt d ∧ c.DoneAt [] σc lines d ∧ c.HeapAt σc lines d ∧
    c.DpAt g ∧ fact c c.pm 1022 g d

end

end

end ProverX64V3Clmul.Ntt.Transform
