module

public import LeanSphincs.Proof.LazyRun.Expose
public import LeanSphincs.Proof.LazyRun.PreparedRun

@[expose] public section

/-! The routes of the final bound start from the seed-free win of an internalized adversary: the stopped
prepared experiment from exposed knowledge. The small route exposes the chain values at and above every
prepared word, the large and heavy routes expose the value of every FORS leaf. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Eager Short Concrete
open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce HiddenGraph Internalize GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
/-- The stopped prepared experiment from the fixed knowledge and a list of exposed coordinates, which may
depend on the prepared words. -/
theorem seedFree_le_stopped (adversary : Adversary) (q : Nat)
    (cs : (OtsKey → Option (Counter × Encoding)) → List Coordinate) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q}[Win x] ≤
      Pr{let x ← (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation keyOutput fixed highs remaining
        let known ← exposeR (cs prepared.1) (knownOf fixed)
        HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_expose (internalize adversary) q Win
    (fun keyOutput fixed highs remaining outsideTable =>
      cs (resultsOf (truncateHash keyOutput) (keyMessages (sampleData keyOutput fixed highs remaining))
        (outsideFn (splitMaterial keyOutput highs remaining fixed)
          (splitAnswers highs remaining fixed) outsideTable)))).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun keyOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  have hshort : OnlyShort (HiddenCost.erase (HiddenCost.trace
      (sampleProgram (internalize adversary) q keyOutput fixed highs remaining))) :=
    OnlyC.erase (OnlyC.trace (OnlyC.cap (OnlyC.costGame (truncateHash keyOutput)
      (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed))) adversary) q))
  unfold outsideFn
  rw [(evalDist_expose_prep (sampleModel keyOutput highs remaining) _ (truncateHash keyOutput)
      (keyMessages (sampleData keyOutput fixed highs remaining))
      (fun key => shortMessage_keyMessage _ _ _ _) _ hshort _
      cs).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun known => ?_
  rw [probEvent_stopOr_map]
  unfold HiddenOutside.stoppedExperiment
  refine probEvent_bind_congr₂ _ _ _ _ _ fun table => ?_
  have hprog : sampleProgram (internalize adversary) q keyOutput fixed highs remaining =
      (fun result => Option.map outcomeWins result.1) <$> richProgram (internalize adversary) q
        (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) :=
    cap_costGame_eq _ _ _ _
  rw [hprog, trace_map, erase_map, outside_stopped_map, probEvent_stopOr_map]
  have hevent : (HiddenReveal.StopOr ((Win ∘ Prod.fst) ∘ fun result :
      ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) × QueryCache HashSpec =>
        ((Option.map outcomeWins result.1.1.1, result.1.2), result.2))) =
      HiddenReveal.StopOr RichWin := by
    funext result
    rcases result with _ | ⟨⟨⟨outcome, reveals⟩, entries⟩, cache⟩
    · rfl
    · rcases outcome with _ | value <;> simp [HiddenReveal.StopOr, Win, RichWin]
  rw [hevent]

/-! ### The values of the FORS leaves -/

/-- The value coordinate of every FORS leaf. -/
noncomputable def forsValueList : List Coordinate :=
  (Finset.univ.filter fun c : Coordinate => ∃ index κ leaf, c = .fors index κ leaf 1).toList

theorem mem_forsValueList {c : Coordinate} :
    c ∈ forsValueList ↔ ∃ index κ leaf, c = .fors index κ leaf 1 := by
  simp [forsValueList]

/-- The knowledge of the large and heavy routes: the fixed knowledge is kept, and the known coordinates
are the fixed ones and the values of the FORS leaves. -/
theorem forsValues_known_support (fixed : HiddenGraph.Table) (k : HiddenReveal.Knowledge Coordinate)
    (hk : k ∈ support (exposeR forsValueList (knownOf fixed))) :
    (∀ c v, knownOf fixed c = some v → k c = some v) ∧
      (∀ c, k c ≠ none ↔ KnownCoordinate c ∨ ∃ index κ leaf, c = .fors index κ leaf 1) := by
  obtain ⟨h1, h2⟩ := exposeR_known_all _ _ k hk
  refine ⟨h1, fun c => ?_⟩
  rw [h2 c, knownOf_ne_none_iff, mem_forsValueList]

end leanSphincs.Security.HiddenBridge

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination
open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-! ### From the stopped experiment to the interpreted run -/

/-- The stopped experiment of one prepared sample is bounded by the interpreted run followed by the
completion, for any event `ev` that bounds it table by table on the comparison with a fixed table. -/
theorem stopped_le_interp (adversary : Adversary) (q : ℕ)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (cache : QueryCache HashSpec)
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (ev : (Coordinate → Digest) →
      ((Option HiddenBridge.Outcome × List Coordinate) × List (HiddenCost.Entry HashInput)) × State → Prop)
    (htable : ∀ table, Agrees known table →
      Pr{let x ← HiddenOutside.stopped (sampleModel keyOutput highs remaining) table
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          known cache}[(HiddenReveal.StopOr RichWin) x] ≤
        Pr{let r ←
          fixedRun (sampleModel keyOutput highs remaining) table
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start cache known)}[ev table r]) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known cache}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ←
        interp tg cache (sampleModel keyOutput highs remaining)
          (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
            (internalize adversary)) q (DebtState.start cache known) >>=
          fun result => (fun table => (table, result)) <$> completion result.2.known}[ev x.1
            (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2)] := by
  unfold HiddenOutside.stoppedExperiment
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' table, Pr{let x ← completion known}[x = table] *
        Pr{let r ← (fixedRun (sampleModel keyOutput highs remaining) table
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start cache known))}[ev table r] := by
        refine tsum_le_tsum fun table => ?_
        by_cases htab : table ∈ support (completion known)
        · exact mul_le_mul_right (htable table (HiddenRows.knownAgrees_of_mem_completion htab)) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) htab, zero_mul, zero_mul]
    _ = Pr{let x ← (withTable (fun table => fixedRun (sampleModel keyOutput highs remaining) table
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start cache known)) known)}[ev x.1 x.2] := by
        unfold withTable
        rw [OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun table => ?_
        rw [prEvent_map]
    _ = Pr{let x ← (lazyRun (sampleModel keyOutput highs remaining)
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start cache known) >>= fun result =>
              (fun table => (table, result)) <$> completion result.2.known)}[ev x.1 x.2] :=
        (withTable_fixedRun _ _ _).prEvent_eq _
    _ = _ := by
        unfold richProgram
        rw [lazyRun_wrapped tg cache, bind_map_left, OracleComp.prEvent_bind_eq_tsum,
          OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun out => ?_
        rw [prEvent_map, prEvent_map]

/-- From the stopped experiment with the value of every FORS leaf exposed to a hit or a cover of the
interpreted run: every pair row is exposed from the start, so the comparison shows no pair hit. -/
theorem stopped_le_interp_values (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR forsValueList (knownOf fixed)))
    (hhit : ∀ table, tableExtending (knownOf fixed) table = table →
      ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
        (CorrectGuess table s ∨ CacheMatch.Bad (TargetAssignment.targets (truncateHash keyOutput)
          (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) →
        Hit tg prepared.2 table s) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ←
        interp tg prepared.2 (sampleModel keyOutput highs remaining)
          (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
            (internalize adversary)) q (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$> completion result.2.known}[Hit tg prepared.2 x.1 x.2.2 ∨
          CoverOf (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) x.2] := by
  obtain ⟨hknownOf, hknown⟩ := forsValues_known_support fixed known hk
  have hexposed : PairsExposed (sampleModel keyOutput highs remaining) known := by
    intro bytes p hpair
    rw [sampleModel_pair] at hpair
    obtain ⟨index, κ, nd, a, b, -, rfl⟩ := pairRow_some hpair
    exact ⟨(hknown _).2 (Or.inr ⟨_, _, _, rfl⟩), (hknown _).2 (Or.inr ⟨_, _, _, rfl⟩)⟩
  have htable : ∀ table, Agrees known table → tableExtending (knownOf fixed) table = table :=
    fun table hagree => (agrees_iff_extending _ table).1 fun c v hc => hagree c v (hknownOf c v hc)
  refine le_trans (stopped_le_interp adversary q keyOutput fixed highs remaining prepared.2 tg known
    (fun table r => CorrectGuess table r.2 ∨
      badFor keyOutput fixed highs remaining prepared.1 table (r.1, r.2.cache)) fun table hagree => ?_)
    (prEvent_mono_of_support _ _ _ fun x hx hp => ?_)
  · refine le_trans (le_trans (prEvent_mono_of_support _ _ _ fun r hr hwin => ?_)
      (stopped_le_fixedRun (sampleModel keyOutput highs remaining) table _
        (fun v => badFor keyOutput fixed highs remaining prepared.1 table v)
        (DebtState.start prepared.2 known) hagree))
      (prEvent_mono_of_support _ _ _ fun _ _ h => h.imp_right fun h => h.elim (fun h => absurd hexposed h.2) id)
    rcases r with _ | ⟨⟨⟨res, reveals⟩, entries⟩, cacheF⟩
    · trivial
    · obtain ⟨outcome, hres, hw⟩ := hwin
      simp only at hres
      subst hres
      exact (win_implies_bad hb adversary q hq keyOutput fixed highs remaining prepared hprepared table
        (htable table hagree) known (fun c v hc => (hknown c).1 (by rw [hc]; exact Option.some_ne_none v))
        outcome reveals entries cacheF hr hw).imp_right fun h => ⟨outcome, rfl, h⟩
  · rw [mem_support_bind_iff] at hx
    obtain ⟨out, hout, hx⟩ := hx
    rw [support_map] at hx
    obtain ⟨table, htab, rfl⟩ := hx
    have hext := interp_extends tg prepared.2 _ _ q _ out hout
    have hag : Agrees out.2.known table := HiddenRows.knownAgrees_of_mem_completion htab
    exact (or_assoc.2 hp).imp (hhit table (htable table fun c v hc => hag c v (hext.2.1 c v hc)) out.2 hext.1 hag) id

end leanSphincs.Security.ForsPotential
