module

public import ProverX64V3Clmul.Ntt.Transform.ValCore
public import ProverAsm.Contract.Commit.Equiv

/-!
# The window's final rows from the model's

`DoneAt.post` takes the window holding `Call.final`: the codeword's rows, or, when the plan fuses rows,
their state before the deep layers. The model's `transform` (`transform_eq`) states the window as the layers
from `start` on the source's replicas: all of them (`C`), or those before `deep_start` (`G`), as it defers.
`Call.winAt_final`: a window holding `G` when the plan fuses rows and `C` otherwise, on a lane-major
message, holds `Call.final` (`transformLanes_C`, `transformLanes_G`). `Call.winAt_final_of_transform`: a
window holding the model's buffer, for a model that defers exactly when the plan fuses rows, does.
`Call.transform_defer`: with layers before `deep_start`, the model defers exactly when the plan fuses rows
(`defer` and the sink set).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Ntt

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The model's source buffer of `transform`'s lane-major message, on the window's words `f`. -/
abbrev srcBuf (f : Buf) : Buf :=
  Source.buf (.lanes c.a.msg.toArray c.a.nLanes) (2 ^ (c.a.N - c.a.start)) c.a.firstRow c.a.numNtts f

/-- The layers `start, …, log_d - 1` on the source (`transform_eq`'s `C`). -/
abbrev modelC (f : Buf) : Buf :=
  layers (AdditiveNtt.standard c.a.N).twiddle c.a.N c.a.start (c.a.N - c.a.start) (c.srcBuf f)

/-- The layers `start, …, deep_start - 1` on the source (`transform_eq`'s `G`). -/
abbrev modelG (f : Buf) : Buf :=
  layers (AdditiveNtt.standard c.a.N).twiddle c.a.N c.a.start (c.plan.deepStart - c.a.start) (c.srcBuf f)

end Call

section
variable [Kraken.Labels] {c : Call}

/-- **The window holds `Call.final`** if it holds the layers before `deep_start` when the plan fuses rows,
and all the layers otherwise, on the lane-major message. -/
theorem Call.winAt_final (h : Pre c) {f : Buf} {d : DataMem}
    (hw : c.WinAt (fun q l ↦ if c.plan.fusesRows then c.modelG f q l else c.modelC f q l) d) :
    c.WinAt c.final d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, hN, -, -, hlast, -⟩ := h.pre
  intro r hr l hl
  have hq : c.a.firstRow + r < 2 ^ c.a.N := by omega
  have := hw r hr l hl
  unfold Call.final
  rcases Bool.eq_false_or_eq_true c.plan.fusesRows with hf | hf <;>
    simp only [hf, ↓reduceIte, Bool.false_eq_true] at this ⊢
  · rwa [Call.modelG, Call.srcBuf, ProverAsm.Contract.Commit.Equiv.transformLanes_G c.a.N c.a.start c.plan.deepStart
      c.a.firstRow c.a.numNtts (Plan.start_le_deepStart _ _ _ _) (Plan.deepStart_le _ _ _ _ hsN) hN c.a.msg.toArray
      c.a.nLanes f _ l hq, List.toList_toArray] at this
  · rwa [Call.modelC, Call.srcBuf, ProverAsm.Contract.Commit.Equiv.transformLanes_C c.a.N c.a.start c.a.firstRow
      c.a.numNtts hsN hN c.a.msg.toArray c.a.nLanes f _ l hq, List.toList_toArray] at this

/-- **The window holds `Call.final`** if it holds the model's buffer after `transform` (`transform_eq`) on a
pool of `transform`'s threads, the lane-major message, the sink set and `defer` (`true`, as `transform`
constant-folds it), for a plan with layers before `deep_start`: the model defers exactly when the plan fuses
rows. -/
theorem Call.winAt_final_of_transform (h : Pre c) (pool : Pool) (hT : pool.threads = c.T) (st : DeepState)
    {d : DataMem} (hn : 0 < c.a.numNtts) (hf : 2 ^ (c.a.N - c.a.start) ∣ c.a.firstRow)
    (hh : 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows)
    (hwin : (c.a.firstRow = 0 ∧ c.a.windowRows = 2 ^ c.a.N) ∨
      ∃ msg n, Source.lanes c.a.msg.toArray c.a.nLanes = .lanes msg n ∧
        (Plan.new pool.threads c.a.N c.a.numNtts c.a.start).readsLanes = true)
    (hlt : 2 ^ (Plan.new pool.threads c.a.N c.a.numNtts c.a.start).logTask pool.threads ∣ c.a.firstRow ∧
      2 ^ (Plan.new pool.threads c.a.N c.a.numNtts c.a.start).logTask pool.threads ∣ c.a.windowRows)
    (hds : c.a.start < c.plan.deepStart)
    (hw : c.WinAt (transform pool c.a.N c.a.numNtts c.a.firstRow c.a.windowRows c.a.start
      (.lanes c.a.msg.toArray c.a.nLanes) true true st).2.2.1 d) :
    c.WinAt c.final d := by
  have hs : c.a.start ≤ c.a.N := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, -⟩ := h.pre
    exact hsN
  obtain ⟨-, hdf, hm, -⟩ := transform_eq pool c.a.N c.a.numNtts c.a.firstRow c.a.windowRows c.a.start
    (.lanes c.a.msg.toArray c.a.nLanes) true true st hn hs hf hh hwin hlt
  rw [hT] at hdf hm
  refine Call.winAt_final h (f := st.1) fun r hr l hl ↦ ?_
  have := hw r hr l hl
  rwa [hm _ _ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr _⟩ hl, hdf hds, Bool.true_and,
    Bool.true_and] at this

end

end

end ProverX64V3Clmul.Ntt.Transform
