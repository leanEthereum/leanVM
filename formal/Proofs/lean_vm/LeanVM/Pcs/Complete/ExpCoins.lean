module

public import LeanVM.Pcs.Complete.Honest
public import Security.LeanPcsCompleteness
public import LeanVM.Pcs.Complete.ExpReplay

/-!
# The honest prover's coins fit

Every value a sampler of the honest prover can return (`AllOut`) fits the shapes the honest side
checks (`CommitCoinsFit`, `ProveCoinsFit`); a coin computation lifted into the model and run against
the lazily sampled permutation leaves the edges and returns such a value.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover (LaneRandomness SwitchRandomness)
open OracleComp OracleSpec Common
open LeanPcs (draws sampleLaneRandomness)

/-- **Every value the coin computation can return satisfies `P`.** -/
def AllOut {α : Type} (P : α → Prop) : Rpm.Coins α → Prop
  | .pure a => P a
  | .query _ k => ∀ i, AllOut P (k i)

namespace AllOut

variable {α β : Type}

theorem mono {P Q : α → Prop} (h : ∀ a, P a → Q a) : ∀ {c : Rpm.Coins α}, AllOut P c → AllOut Q c
  | .pure a, hc => h a hc
  | .query _ _, hc => fun i ↦ mono h (hc i)

theorem pure' {P : α → Prop} {a : α} (h : P a) : AllOut P (pure a : Rpm.Coins α) := h

theorem bind {P : α → Prop} {Q : β → Prop} {f : α → Rpm.Coins β} :
    ∀ {c : Rpm.Coins α}, AllOut P c → (∀ a, P a → AllOut Q (f a)) → AllOut Q (c >>= f)
  | .pure a, hc, hf => hf a hc
  | .query _ _, hc, hf => fun i ↦ bind (hc i) hf

theorem map {P : β → Prop} (f : α → β) {c : Rpm.Coins α} (hc : AllOut (fun a ↦ P (f a)) c) :
    AllOut P (f <$> c) := by
  rw [map_eq_bind_pure_comp]
  exact hc.bind fun a ha ↦ pure' ha

end AllOut


section Samplers

variable {A : Type}

theorem allOut_draws {P : A → Prop} {draw : Rpm.Coins A} (h : AllOut P draw) :
    ∀ count : ℕ, AllOut (fun l : List A ↦ l.length = count ∧ ∀ x ∈ l, P x) (draws count draw)
  | 0 => by
    simp only [draws, List.replicate_zero, List.mapM_nil]
    exact AllOut.pure' ⟨rfl, by simp⟩
  | count + 1 => by
    simp only [draws, List.replicate_succ, List.mapM_cons]
    refine AllOut.bind (P := P) h fun x hx ↦ ?_
    refine AllOut.bind (P := fun l : List A ↦ l.length = count ∧ ∀ x ∈ l, P x)
      (allOut_draws h count) fun xs hxs ↦ ?_
    exact AllOut.pure' ⟨by simp [hxs.1], by simpa [hx] using hxs.2⟩

theorem length_filterMap_getElem (u : ℕ) :
    ∀ cells : List (List A), (∀ c ∈ cells, u < c.length) →
      (cells.filterMap (fun c ↦ c[u]?)).length = cells.length
  | [], _ => rfl
  | c :: cells, h => by
    have hc := h c List.mem_cons_self
    simp only [List.filterMap_cons, List.getElem?_eq_getElem hc, List.length_cons]
    rw [length_filterMap_getElem u cells fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')]

theorem allOut_sampleLaneRandomness (level : Level) {draw : Rpm.Coins A}
    (h : AllOut (fun _ ↦ True) draw) :
    AllOut (fun r : LaneRandomness A ↦ r.Fits level) (sampleLaneRandomness level draw) := by
  unfold sampleLaneRandomness
  refine AllOut.bind (P := fun l : List (List A) ↦
      l.length = level.seedLen ∧ ∀ x ∈ l, x.length = 2 ^ level.fold)
    ((allOut_draws (allOut_draws h (2 ^ level.fold)) level.seedLen).mono fun l hl ↦
      ⟨hl.1, fun x hx ↦ (hl.2 x hx).1⟩) fun cells hcells ↦ ?_
  refine AllOut.bind (P := fun l : List (List A) ↦
      l.length = level.fold + 1 ∧ ∀ x ∈ l, x.length = level.maskLen)
    ((allOut_draws (allOut_draws h level.maskLen) (level.fold + 1)).mono fun l hl ↦
      ⟨hl.1, fun x hx ↦ (hl.2 x hx).1⟩) fun sigma hsigma ↦ ?_
  refine AllOut.pure' ⟨by simp, fun s hs ↦ ?_, hsigma.1, hsigma.2⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
  have hu' := List.mem_range.1 hu
  rw [length_filterMap_getElem u cells fun c hc ↦ by rw [hcells.2 c hc]; exact hu', hcells.1]

end Samplers


theorem allOut_true {α : Type} : ∀ c : Rpm.Coins α, AllOut (fun _ ↦ True) c
  | .pure _ => trivial
  | .query _ k => fun i ↦ allOut_true (k i)

theorem allOut_mapM {α β : Type} {R : α → β → Prop} {f : α → Rpm.Coins β} :
    ∀ l : List α, (∀ x ∈ l, AllOut (R x) (f x)) → AllOut (List.Forall₂ R l) (l.mapM f)
  | [], _ => by
    rw [List.mapM_nil]
    exact AllOut.pure' List.Forall₂.nil
  | x :: l, h => by
    rw [List.mapM_cons]
    refine AllOut.bind (h x List.mem_cons_self) fun y hy ↦ ?_
    refine AllOut.bind (allOut_mapM l fun x' hx' ↦ h x' (List.mem_cons_of_mem _ hx')) fun ys hys ↦ ?_
    exact AllOut.pure' (List.Forall₂.cons hy hys)

theorem allOut_commitCoins (shape : Shape) : AllOut (CommitCoinsFit shape) (sampleCommitRandomness shape) := by
  unfold sampleCommitRandomness
  split
  · rename_i first rest hl
    refine (allOut_sampleLaneRandomness first (allOut_true _)).mono fun r hr levels first' hl' hh ↦ ?_
    rw [hl] at hl'
    obtain rfl := Option.some.inj hl'
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact hr
  · rename_i hn
    refine AllOut.pure' fun levels first' hl' hh ↦ ?_
    exfalso
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      cases levels with
      | nil => simp at hh
      | cons a l => exact ⟨a, l, rfl⟩
    exact hn first rest hl'

theorem allOut_proveCoins (shape : Shape) : AllOut (ProveCoinsFit shape) (sampleProveRandomness shape) := by
  unfold sampleProveRandomness
  rcases hl : ladder shape.n shape.logInvRate with _ | levels
  · exact (allOut_true _).mono fun _ _ levels' hl' ↦ by simp [hl] at hl'
  · simp only [Option.getD_some]
    refine (allOut_mapM (R := fun (p : (Level × Level) × ℕ) (c : SwitchRandomness) ↦
        c.pad.length = p.1.1.padLen ∧ c.nextRandomness.Fits p.1.2 ∧
          c.baseCaseMask.length = if p.2 + 2 = levels.length then p.1.2.laneLen else 0) _ ?_).mono
      fun coins hc levels' hl' ↦ ?_
    · rintro ⟨⟨level, next⟩, i⟩ _
      refine AllOut.bind (P := fun l : List E ↦ l.length = level.padLen ∧ ∀ x ∈ l, True)
        (allOut_draws (allOut_true _) _) fun pad hpad ↦ ?_
      refine AllOut.bind (P := fun r : LaneRandomness E ↦ r.Fits next)
        (allOut_sampleLaneRandomness next (allOut_true _)) fun nr hnr ↦ ?_
      by_cases hi : i + 2 = levels.length
      · simp only [hi, ite_true]
        refine AllOut.bind (P := fun l : List E ↦ l.length = next.laneLen ∧ ∀ x ∈ l, True)
          (allOut_draws (allOut_true _) _) fun mask hmask ↦ ?_
        exact AllOut.pure' ⟨hpad.1, hnr, hmask.1⟩
      · simp only [hi, ite_false]
        exact AllOut.bind (P := fun l : List E ↦ l = []) (AllOut.pure' rfl) fun mask hm ↦
          AllOut.pure' ⟨hpad.1, hnr, by simp [hm]⟩
    · rw [hl] at hl'
      obtain rfl := Option.some.inj hl'
      exact hc

/-- **Coins in the model** leave the edges and return a value that fits. -/
theorem lazy_coins {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Coins α}, AllOut P c →
      ∀ (E : PermutationEdges KeccakState) (r : α × PermutationEdges KeccakState),
        r ∈ support ((simulateQ lazyRandomPermutationOracles
          (Rpm.toOracleComp (Rpm.liftCoins c))).run E) → r.2 = E ∧ P r.1
  | .pure a, hc, E, r, hr => by
    have : Rpm.toOracleComp (Rpm.liftCoins (Rpm.Free.pure a : Rpm.Coins α)) = pure a := rfl
    rw [this] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨rfl, hc⟩
  | .query n k, hc, E, r, hr => by
    have : Rpm.toOracleComp (Rpm.liftCoins (Rpm.Free.query n k : Rpm.Coins α)) =
        liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
          Rpm.toOracleComp (Rpm.liftCoins (k u)) := rfl
    rw [this] at hr
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨s, hs, hr⟩ := hr
    have hs2 : s.2 = E := by
      simp only [lazyRandomPermutationOracles] at hs
      simp at hs
      obtain ⟨u, rfl⟩ := hs
      rfl
    rw [hs2] at hr
    exact lazy_coins (hc s.1) E r hr

end LeanPcs.Complete

end
