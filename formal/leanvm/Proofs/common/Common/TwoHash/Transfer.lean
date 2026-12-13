module

public import Common.TwoHash.Indifferentiability.Main
public import Common.TwoHash.Defs

@[expose] public section

/-! # Transfer: from the random-oracle model to the random-permutation model

`transfer` moves a game of honest parts and an adversary across, at the cost `indiffBound`. -/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## Games with an honest part and an adversary -/

def hEmbed : QueryImpl (unifSpec + roSpec Msg (List Dg))
    (OracleComp (dSpec Msg Dg (SpState Dg E C)))
  | .inl n => liftM ((dSpec Msg Dg (SpState Dg E C)).query (.inl n))
  | .inr m => liftM ((dSpec Msg Dg (SpState Dg E C)).query (.inr (.inl m)))

/-- A computation of the honest parts as a distinguisher computation that never queries `π`. -/
def liftH {α : Type} (X : OracleComp (unifSpec + roSpec Msg (List Dg)) α) :
    OracleComp (dSpec Msg Dg (SpState Dg E C)) α :=
  simulateQ (hEmbed (E := E) (C := C)) X

/-- The honest parts' hash in the random oracle model: `roOuts` at every hash query. -/
noncomputable def outsImpl : QueryImpl (unifSpec + roSpec Msg (List Dg))
    (OracleComp (unifSpec + roSpec Msg Dg))
  | .inl n => liftM ((unifSpec + roSpec Msg Dg).query (.inl n))
  | .inr m => roOuts P m

/-- A computation of the honest parts in the random oracle model. -/
noncomputable def romH {α : Type} (X : OracleComp (unifSpec + roSpec Msg (List Dg)) α) :
    OracleComp (unifSpec + roSpec Msg Dg) α :=
  simulateQ (outsImpl P) X

theorem run_idealImpl_liftH {α : Type} (X : OracleComp (unifSpec + roSpec Msg (List Dg)) α)
    (σ : SimState Dg E C) :
    (simulateQ (idealImpl P) (liftH (E := E) (C := C) X)).run σ = (·, σ) <$> romH P X := by
  unfold liftH romH
  induction X using OracleComp.inductionOn generalizing σ with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_query_bind]
    rcases t with n | m
    · simp only [hEmbed, outsImpl, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, idealImpl, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind, ih]
      simp [map_eq_bind_pure_comp]
      rfl
    · simp only [hEmbed, outsImpl, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, idealImpl, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind, ih]
      simp [map_eq_bind_pure_comp]

/-- The ROM adversary of an RPM adversary `A`: its permutation queries go to the simulator. -/
noncomputable def advS {α : Type} (A : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    OracleComp (unifSpec + roSpec Msg Dg) α :=
  (simulateQ (idealImpl P) A).run' (SimState.init iv)

noncomputable def romRun {α : Type} (X : OracleComp (unifSpec + roSpec Msg Dg) α) : ProbComp α :=
  (simulateQ (roSpec Msg Dg).romImpl X).run' ∅

/-- The RPM game: an honest part, the adversary, an honest part; only the adversary queries `π`. -/
def rpmGame {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg (List Dg)) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec Msg (List Dg)) δ) :
    OracleComp (dSpec Msg Dg (SpState Dg E C)) δ :=
  liftH (E := E) (C := C) pre >>= fun x ↦ A x >>= fun a ↦ liftH (E := E) (C := C) (post x a)

theorem idealGame_rpmGame {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg (List Dg)) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec Msg (List Dg)) δ) :
    idealGame P iv (rpmGame pre A post) =
      romRun (romH P pre >>= fun x ↦ advS P iv (A x) >>= fun a ↦ romH P (post x a)) := by
  simp only [idealGame, romRun, rpmGame, advS]
  congr 2
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_idealImpl_liftH,
    bind_map_left, map_bind, Functor.map_map]
  refine bind_congr fun x ↦ ?_
  simp

/-- TwoHash. If the hash and permutation calls of an RPM game cost at most `q` in all (a hash call
costs its padded length in blocks), every event has probabilities in the RPM and in the ROM against
`advS P iv A` within `indiffBound |S| |C| q`. -/
theorem transfer {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg (List Dg)) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec Msg (List Dg)) δ) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame pre A post) (queryCost (Dg := Dg) P) q) (p : δ → Prop) :
    Pr{let a ← realGame P iv (rpmGame pre A post)}[p a] ≤
        Pr{let a ← romRun (romH P pre >>= fun x ↦ advS P iv (A x) >>= fun a ↦
          romH P (post x a))}[p a] +
          indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q ∧
      Pr{let a ← romRun (romH P pre >>= fun x ↦ advS P iv (A x) >>= fun a ↦
          romH P (post x a))}[p a] ≤
        Pr{let a ← realGame P iv (rpmGame pre A post)}[p a] +
          indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q := by
  rw [← idealGame_rpmGame]
  exact indifferentiability P iv _ q hq p

/-! ## A logged simulator -/

section Logged

variable {ι' : Type} [DecidableEq ι'] {hs : OracleSpec.{0, 0} ι'}
  [∀ t : hs.Domain, SampleableType (hs.Range t)]
  (sim : QueryImpl (permutationOracleSpec (SpState Dg E C))
    (StateT (SimState Dg E C) (OracleComp (unifSpec + hs))))
  (base : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (StateT (SimState Dg E C) (OracleComp (unifSpec + hs))))

/-- `base` with its permutation queries answered by `sim` and logged with their answers. -/
noncomputable def logImpl : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (StateT (SimState Dg E C × List (PermutationQuery (SpState Dg E C) × SpState Dg E C))
      (OracleComp (unifSpec + hs)))
  | .inr (.inr q) => StateT.mk fun s ↦
      (fun z ↦ (z.1, (z.2, s.2 ++ [(q, z.1)]))) <$> (sim q).run s.1
  | t => StateT.mk fun s ↦ (fun z ↦ (z.1, (z.2, s.2))) <$> (base t).run s.1

theorem fst_mem_support_of_mem_support_rom {β : Type} {X : OracleComp (unifSpec + hs) β}
    {c : hs.QueryCache} {z : β × hs.QueryCache}
    (hz : z ∈ support ((simulateQ hs.romImpl X).run c)) : z.1 ∈ support X :=
  support_simulateQ_run'_subset hs.romImpl X c (by
    rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)

theorem snd_eq_of_mem_support_liftM {β : Type} (x : OracleComp (unifSpec + hs) β)
    (σ : SimState Dg E C) {z : β × SimState Dg E C}
    (hz : z ∈ support ((liftM x : StateT (SimState Dg E C) (OracleComp (unifSpec + hs)) β).run σ)) :
    z.2 = σ := by
  simp only [liftM, StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨_, -, rfl⟩ := hz
  rfl

/-- On every reachable state of the logged simulator, the simulator's state is the replay of the
transcript, when `sim` moves its state by `replayStep` and `base` keeps it. -/
theorem logImpl_state_eq_replay
    (hreplay : ∀ q σ z, z ∈ support ((sim q).run σ) → z.2 = replayStep σ (q, z.1))
    (hcoin : ∀ n σ z, z ∈ support ((base (.inl n)).run σ) → z.2 = σ)
    (hhash : ∀ m σ z, z ∈ support ((base (.inr (.inl m))).run σ) → z.2 = σ) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) {z}
    (hz : z ∈ support ((simulateQ (logImpl sim base) D).run (SimState.init iv, []))) :
    z.2.1 = replay iv z.2.2 := by
  refine simulateQ_run_preserves_inv_of_query (spec' := unifSpec + hs) (logImpl sim base)
    (fun s ↦ s.1 = replay iv s.2) (fun t s hinv w hw ↦ ?_) D _ rfl z hz
  have hkeep (h : ∀ u ∈ support ((base t).run s.1), u.2 = s.1)
      (hw : w ∈ support ((fun z ↦ (z.1, (z.2, s.2))) <$> (base t).run s.1)) :
      w.2.1 = replay iv w.2.2 := by
    rw [support_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact (h u hu).trans hinv
  rcases t with n | m | q
  · exact hkeep (hcoin n _) hw
  · exact hkeep (hhash m _) hw
  · simp only [logImpl, StateT.run_mk, support_map, Set.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hreplay q _ _ hu, hinv]
    rfl

/-- `logImpl_state_eq_replay` in the random oracle model, with an invariant `Good` of the
simulator's state and the cache that `sim` keeps. -/
theorem logImpl_reachable (Good : SimState Dg E C → hs.QueryCache → Prop)
    (hreplay : ∀ q σ z, z ∈ support ((sim q).run σ) → z.2 = replayStep σ (q, z.1))
    (hcoin : ∀ n σ z, z ∈ support ((base (.inl n)).run σ) → z.2 = σ)
    (hhash : ∀ m σ z, z ∈ support ((base (.inr (.inl m))).run σ) → z.2 = σ)
    (hmono : ∀ σ c c', Good σ c → c ≤ c' → Good σ c')
    (hsim : ∀ q σ c, Good σ c → ∀ w ∈ support ((simulateQ hs.romImpl ((sim q).run σ)).run c),
      Good w.1.2 w.2)
    (hinit : Good (SimState.init iv) ∅) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) {z}
    (hz : z ∈ support ((simulateQ (foldRO (logImpl sim base)) D).run
      (((SimState.init iv : SimState Dg E C), []), ∅))) :
    z.2.1.1 = replay iv z.2.1.2 ∧ Good z.2.1.1 z.2.2 := by
  refine simulateQ_run_preserves_inv_of_query (spec' := unifSpec) (foldRO (logImpl sim base))
    (fun s ↦ s.1.1 = replay iv s.1.2 ∧ Good s.1.1 s.2) (fun t s hinv w hw ↦ ?_) D _ ⟨rfl, hinit⟩
    z hz
  rw [foldRO_run] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have hkeep (h : ∀ u ∈ support ((simulateQ hs.romImpl ((base t).run s.1.1)).run s.2),
      u.1.2 = s.1.1) (hy : y ∈ support ((simulateQ hs.romImpl
        ((fun z ↦ (z.1, (z.2, s.1.2))) <$> (base t).run s.1.1)).run s.2)) :
      y.1.2.1 = replay iv y.1.2.2 ∧ Good y.1.2.1 y.2 := by
    rw [simulateQ_map, StateT.run_map, support_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu' := h u hu
    exact ⟨hu'.trans hinv.1,
      hmono u.1.2 s.2 u.2 (hu' ▸ hinv.2) (le_of_mem_support_run ((base t).run s.1.1) s.2 hu)⟩
  rcases t with n | m | q
  · exact hkeep (fun u hu ↦ hcoin n _ _ (fst_mem_support_of_mem_support_rom hu)) hy
  · exact hkeep (fun u hu ↦ hhash m _ _ (fst_mem_support_of_mem_support_rom hu)) hy
  · simp only [logImpl, StateT.run_mk, simulateQ_map, StateT.run_map, support_map,
      Set.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    refine ⟨?_, hsim q _ _ hinv.2 u hu⟩
    simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hreplay q _ _ (fst_mem_support_of_mem_support_rom hu), hinv.1]
    rfl

end Logged

end Setting

end Common.TwoHash
