module

public import LeanVM.Pcs.Zk.Step.M2Planted
public import LeanVM.Pcs.Zk.Step.Strategy

/-!
# The logged random oracles without the record of the planted leaves

`loggedBase` appends the leaves of each planted tree to its log, and they depend on the masks.
`quietBase` is `loggedBase` whose record of a planted tree does nothing, so the factorization of
the game as a strategy in an environment (`inRom_lazyGame`) applies to it.

* `quietLog`: a log without its `planted` events, and `quiet_run`: the logged run of a computation
  of the game, its log read through `quietLog`, is its run on `quietBase`.
* `M1On`: the bad event `M1` on a log with the planted leaves given apart, and `m1On_of_m1`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- Whether an event is the record of a planted tree. -/
def LazyEvent.isPlanted : LazyEvent → Bool
  | .planted _ => true
  | _ => false

/-- **A log without the records of the planted trees.** -/
def quietLog (log : List LazyEvent) : List LazyEvent := log.filter fun e ↦ !e.isPlanted

/-- The queries of `H` of a log, in order: the message of each input. -/
def hashedOf (log : List LazyEvent) : List Bytes :=
  log.filterMap fun
    | .hashed input => some (hMsg input)
    | _ => none

/-- A state of the logged random oracles without the records of the planted trees. -/
def quietState (s : RomCache × List LazyEvent) : RomCache × List LazyEvent := (s.1, quietLog s.2)

theorem quietLog_append (a b : List LazyEvent) : quietLog (a ++ b) = quietLog a ++ quietLog b :=
  List.filter_append ..

theorem quietLog_hashedEvent (t : HFSpec.Domain) : quietLog (hashedEvent t) = hashedEvent t := by
  rcases t with _ | _ | _ <;> rfl

/-- The queries of `H` of a log are those of the log without the planted trees. -/
theorem hashedOf_quietLog (log : List LazyEvent) : hashedOf (quietLog log) = hashedOf log := by
  induction log with
  | nil => rfl
  | cons e t ih => cases e <;> simp_all [hashedOf, quietLog, LazyEvent.isPlanted]

/-- **The two random oracles, logged, the planted trees not recorded**: `loggedBase` whose record
of a planted tree does nothing. -/
noncomputable def quietBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) where
  oracle := loggedBase.oracle
  program := loggedBase.program
  note _ := pure ()

/-- A query of the two random oracles, its log read through `quietLog`. -/
theorem quiet_oracle (t : HFSpec.Domain) (s : RomCache × List LazyEvent) :
    Prod.map id quietState <$> (loggedBase.oracle t).run s =
      (loggedBase.oracle t).run (quietState s) := by
  have h : ∀ s : RomCache × List LazyEvent, (loggedBase.oracle t).run s =
      (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1 := fun _ ↦ rfl
  rw [h, h, Functor.map_map]
  refine congrArg (· <$> _) (funext fun r ↦ ?_)
  simp only [Prod.map, id, quietState, quietLog_append, quietLog_hashedEvent]

/-- A call of the game in the logged run, its log read through `quietLog`, is the call on
`quietBase`. -/
theorem quiet_step (t : LSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    Prod.map id quietState <$> ((lazyImpl loggedBase t).run σ).run s =
      ((lazyImpl quietBase t).run σ).run (quietState s) := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · exact map_run_simulateQ_eq_of_query_map_eq loggedBase.oracle loggedBase.oracle quietState
      quiet_oracle _ s
  · show Prod.map id quietState <$> (pure (((), σ), (s.1.cacheQuery (.inl (hKey data))
        (digest320Equiv digest), s.2 ++ [.opened data])) : ProbComp _) =
      pure (((), σ), ((quietState s).1.cacheQuery (.inl (hKey data)) (digest320Equiv digest),
        (quietState s).2 ++ [.opened data]))
    rw [map_pure]
    simp [Prod.map, quietState, quietLog, LazyEvent.isPlanted]
  · show Prod.map id quietState <$> (pure (((), σ), (s.1, s.2 ++ [.planted leaves])) :
        ProbComp _) = pure (((), σ), quietState s)
    rw [map_pure]
    simp [Prod.map, quietState, quietLog, LazyEvent.isPlanted]

/-- **The logged run, its log read through `quietLog`, is the run on `quietBase`.** -/
theorem quiet_run {α : Type} (x : OracleComp LSpec α) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    Prod.map id quietState <$> ((simulateQ (lazyImpl loggedBase) x).run σ).run s =
      ((simulateQ (lazyImpl quietBase) x).run σ).run (quietState s) := by
  induction x using OracleComp.inductionOn generalizing σ s with
  | pure a => simp [Prod.map]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind, ih]
    rw [← quiet_step, bind_map_left]
    rfl

/-! ## The bad event, the planted leaves given apart -/

/-- **Bad event `M1` on a log, for given leaves**: `H` is queried at the input of the hash for
the bytes of one of the leaves, and not after that leaf was opened. -/
def M1On (leaves : List Bytes) (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed (hKey data) :: after ∧
    LazyEvent.opened data ∉ before ∧ data ∈ leaves

/-- **`M1` on a log is `M1On` on the log without the planted trees**, for any leaves that hold
the planted ones. -/
theorem m1On_of_m1 {log : List LazyEvent} {leaves : List Bytes}
    (hleaves : ∀ data ∈ M2.planted log, data ∈ leaves) (h : M1 log) :
    M1On leaves (quietLog log) := by
  obtain ⟨data, before, after, rfl, hopen, event, hevent, hdata⟩ := h
  refine ⟨data, quietLog before, quietLog after, ?_, ?_, ?_⟩
  · simp [quietLog, LazyEvent.isPlanted]
  · exact fun hmem ↦ hopen (List.mem_of_mem_filter hmem)
  · exact hleaves data (List.mem_flatMap.2 ⟨event, hevent, hdata⟩)

end LeanPcs.Zk

end
