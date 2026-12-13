module

public import LeanSphincs.Proof.Transfer.Indiff.Main
public import LeanSphincs.Proof.Transfer.Defs

@[expose] public section

/-! # Transfer: from the random-oracle model to the random-permutation model

`transfer` moves a game of honest parts and an adversary across, at the cost `indiffBound`. -/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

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

/-- Transfer. If the hash and permutation calls of an RPM game cost at most `q` in all (a hash call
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

end Setting

end leanSphincs.Transfer
