module

public import Common.TwoHash.Indifferentiability.Main

@[expose] public section

/-!
# Indifferentiability of the sponge with one output

The games of `Common.TwoHash.Indifferentiability.Games` for a sponge whose hash query outputs one digest, the
digest part of the state after the last block (`spongeWith`): a distinguisher `D` asks coins, the
hash `H m` and the permutation `π x`, `π⁻¹ y` (`dSpec`). In the real world (`realGame`) `π` is the
lazily sampled random permutation and `H` the sponge over it; in the ideal world (`idealGame`) `H`
is a lazily sampled random oracle and `π`, `π⁻¹` are answered by the simulator of Bertoni,
Daemen, Peeters and Van Assche (`simulator`, EUROCRYPT 2008, Section 4), which queries it.

The bound (`indifferentiability`) is the case of `Common.TwoHash.indifferentiability` where a
hash query outputs the digest of its own message only (`Padding.single`): `D` is a distinguisher
of those games that reads the head of each hash answer (`toSingle`), with the same costs and the
same output distribution in both worlds (`realGame_eq_single`, `idealGame_eq_single`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

/-- The cost of a distinguisher query: a hash query costs the number of blocks of its padded
message (the permutation calls the sponge makes), a permutation query costs one, a coin costs
nothing. -/
def queryCost {Msg Dg Blk St : Type} (P : Padding Msg Blk) :
    (dSpec Msg Dg St).Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => (P.pad m).length
  | .inr (.inr _) => 1

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-! ## The simulator and the ideal world -/

/-- The answer of the simulator at a fresh rooted node with path `β`: when `β` pads a message `m`,
the random oracle's digest `H m` completed by uniform bits; otherwise a uniform state. -/
noncomputable def rootedAnswer (P : Padding Msg (Dg × E)) [P.Lawful] (β : List (Dg × E)) :
    OracleComp (unifSpec + roSpec Msg Dg) (SpState Dg E C) :=
  match P.unpad β with
  | some m => do
    let d ← ((roSpec Msg Dg).query m : OracleComp (unifSpec + roSpec Msg Dg) Dg)
    let ec ← (liftM ($ᵗ (E × C)) : OracleComp (unifSpec + roSpec Msg Dg) (E × C))
    pure ((d, ec.1), ec.2)
  | none => liftM ($ᵗ (SpState Dg E C))

/-- **The simulator** (Bertoni et al., EUROCRYPT 2008): answers `π` and `π⁻¹` with oracle access
to the random oracle `H`. -/
noncomputable def simulator (P : Padding Msg (Dg × E)) [P.Lawful] :
    QueryImpl (permutationOracleSpec (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg)))
  | .forward x => StateT.mk fun σ ↦
      match forwardLookup σ.edges x with
      | some y => pure (y, σ)
      | none =>
        match chainOf σ.chains x with
        | some (s, β) => do
          let y ← rootedAnswer P (β ++ [blockTo s x])
          pure (y, ⟨(x, y) :: σ.edges, (y, β ++ [blockTo s x]) :: σ.chains⟩)
        | none => do
          let y ← (liftM ($ᵗ (SpState Dg E C)) : OracleComp (unifSpec + roSpec Msg Dg) _)
          pure (y, ⟨(x, y) :: σ.edges, σ.chains⟩)
  | .inverse y => StateT.mk fun σ ↦
      match inverseLookup σ.edges y with
      | some x => pure (x, σ)
      | none => do
        let x ← (liftM ($ᵗ (SpState Dg E C)) : OracleComp (unifSpec + roSpec Msg Dg) _)
        pure (x, ⟨(x, y) :: σ.edges, σ.chains⟩)

/-- The ideal world: coins forwarded, `H` the random oracle, `π` and `π⁻¹` the simulator. -/
noncomputable def idealImpl (P : Padding Msg (Dg × E)) [P.Lawful] :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg)))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + roSpec Msg Dg) _)
  | .inr (.inl m) => liftM ((roSpec Msg Dg).query m : OracleComp (unifSpec + roSpec Msg Dg) Dg)
  | .inr (.inr q) => simulator P q

/-- **The ideal world** run of a distinguisher: the simulator from its initial state, the random
oracle from the empty cache. -/
noncomputable def idealGame (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) : ProbComp α :=
  (simulateQ (roSpec Msg Dg).romImpl ((simulateQ (idealImpl P) D).run' (SimState.init iv))).run' ∅

variable (P : Padding Msg (Dg × E)) [P.Lawful]

/-- A coin of the ideal world. -/
theorem ideal_inl_run (n : ℕ) (σ : SimState Dg E C) (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl ((idealImpl P (.inl n)).run σ)).run c =
      (fun u ↦ ((u, σ), c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [idealImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind, roSim.run_liftM]
  simp

/-- A hash query of the ideal world. -/
theorem ideal_hash_run (m : Msg) (σ : SimState Dg E C) (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl ((idealImpl P (.inr (.inl m))).run σ)).run c =
      (fun w ↦ ((w.1, σ), w.2)) <$> roStep (hs := roSpec Msg Dg) m c := by
  simp only [idealImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind, TwoHash.ro_run_hq]
  simp

/-- The simulator's rooted answer for a padded message. -/
theorem rootedAnswer_run_some {β : List (Dg × E)} {m : Msg} (hm : P.unpad β = some m)
    (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl (rootedAnswer (C := C) P β)).run c =
      (roStep (hs := roSpec Msg Dg) m c >>= fun w ↦
        ($ᵗ (E × C)) >>= fun ec ↦ pure (((w.1, ec.1), ec.2), w.2)) := by
  simp only [rootedAnswer, hm]
  rw [simulateQ_bind, StateT.run_bind, TwoHash.ro_run_hq]
  simp [simulateQ_romImpl_liftM_run]

/-- The simulator's rooted answer for a path that pads no message. -/
theorem rootedAnswer_run_none {β : List (Dg × E)} (hm : P.unpad β = none)
    (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl (rootedAnswer (C := C) P β)).run c =
      (fun y ↦ (y, c)) <$> ($ᵗ (SpState Dg E C)) := by
  simp only [rootedAnswer, hm]
  exact simulateQ_romImpl_liftM_run _ _

end Setting

/-! ## A padding with one output -/

/-- A padding as one whose sponge outputs one digest, its message's. -/
def Padding.single {Msg Blk : Type} (P : Padding Msg Blk) : TwoHash.Padding Msg Blk :=
  ⟨P.pad, P.unpad, fun m ↦ [m]⟩

instance {Msg Blk : Type} (P : Padding Msg Blk) [P.Lawful] : P.single.Lawful where
  unpad_eq_some_iff := P.unpad_eq_some_iff
  pad_ne_nil := P.pad_ne_nil
  outs_prefix _ _ h := by
    obtain rfl := List.mem_singleton.mp h
    exact List.prefix_refl _

/-- A distinguisher of the one-output games as one of the several-output games: a hash answer is
read as its head, `d` for an empty list. -/
def toSingle {Msg Dg St : Type} (d : Dg) :
    QueryImpl (dSpec Msg Dg St) (OracleComp (TwoHash.dSpec Msg Dg St))
  | .inl n => liftM ((TwoHash.dSpec Msg Dg St).query (.inl n))
  | .inr (.inl m) => (fun ds ↦ ds.headD d) <$> liftM ((TwoHash.dSpec Msg Dg St).query (.inr (.inl m)))
  | .inr (.inr q) => liftM ((TwoHash.dSpec Msg Dg St).query (.inr (.inr q)))

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The state after the last of a nonempty list of blocks is the last state the absorption
collects. -/
theorem getD_absorbStates {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : SpState Dg E C → m (SpState Dg E C)) {bs : List (Dg × E)} (hbs : bs ≠ [])
    (s d : SpState Dg E C) :
    (fun st ↦ st.getD (bs.length - 1) d) <$> TwoHash.absorbStates π s bs = absorbAll π s bs := by
  induction bs generalizing s with
  | nil => exact absurd rfl hbs
  | cons B bs ih =>
    simp only [TwoHash.absorbStates, absorbAll_cons, map_bind]
    refine bind_congr fun y ↦ ?_
    cases bs with
    | nil => simp [TwoHash.absorbStates]
    | cons B' bs => simp [← ih (List.cons_ne_nil _ _) y]

/-- The sponge with one output is the head of the sponge of `P.single`. -/
theorem spongeWith_single {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : SpState Dg E C → m (SpState Dg E C)) (msg : Msg) (d : Dg) :
    (fun ds ↦ ds.headD d) <$> TwoHash.spongeWith P.single iv π msg = spongeWith P iv π msg := by
  simp only [TwoHash.spongeWith, spongeWith, TwoHash.readOuts, Functor.map_map]
  rw [← getD_absorbStates π (P.pad_ne_nil msg) iv iv, Functor.map_map]
  rfl

/-- **The real world is the real world of `P.single`**, for the distinguisher reading heads. -/
theorem realGame_eq_single {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    realGame P iv D = TwoHash.realGame P.single iv (simulateQ (toSingle iv.out) D) := by
  rw [realGame, TwoHash.realGame, QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := realImpl P iv)]
  rintro (n | m | q)
  · simp [toSingle, TwoHash.realImpl, realImpl]
  · simp only [toSingle, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact spongeWith_single P iv _ m _
  · simp [toSingle, TwoHash.realImpl, realImpl]

/-- The simulator is the simulator of `P.single`. -/
theorem simulator_eq_single :
    TwoHash.simulator (C := C) P.single = simulator P := rfl

/-- **The ideal world is the ideal world of `P.single`**, for the distinguisher reading heads. -/
theorem idealGame_eq_single {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    idealGame P iv D = TwoHash.idealGame P.single iv (simulateQ (toSingle iv.out) D) := by
  rw [idealGame, TwoHash.idealGame, QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := idealImpl P)]
  rintro (n | m | q)
  · simp [toSingle, TwoHash.idealImpl, idealImpl]
  · simp [toSingle, TwoHash.idealImpl, idealImpl, TwoHash.roOuts, TwoHash.roAll, Padding.single]
  · simp [toSingle, TwoHash.idealImpl, idealImpl, simulator_eq_single]

/-- Reading heads keeps the cost. -/
theorem isWeightBound_toSingle {α : Type} (d : Dg)
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) (q : ℕ)
    (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) :
    QueryCostAtMost (simulateQ (toSingle d) D) (TwoHash.queryCost (Dg := Dg) P.single) q := by
  induction D using OracleComp.inductionOn generalizing q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hD
    obtain ⟨ht, hk⟩ := hD
    rw [simulateQ_query_bind]
    have h1 : QueryCostAtMost (toSingle d t) (TwoHash.queryCost (Dg := Dg) P.single)
        (queryCost (Dg := Dg) P t) := by
      rcases t with n | m | q'
      · exact isWeightBound_query (spec := TwoHash.dSpec Msg Dg (SpState Dg E C)) _ (.inl n)
      · exact isWeightBound_map _
          (isWeightBound_query (spec := TwoHash.dSpec Msg Dg (SpState Dg E C)) _ (.inr (.inl m)))
      · exact isWeightBound_query (spec := TwoHash.dSpec Msg Dg (SpState Dg E C)) _ (.inr (.inr q'))
    have := h1.bind fun u ↦ ih u (q - queryCost (Dg := Dg) P t) (hk u)
    rwa [Nat.add_sub_cancel' ht] at this

/-- **Indifferentiability of the sponge.** For a distinguisher `D` making at most `q` permutation
calls in all (its own and the sponge's: `queryCost`), every event `p` of its output has
probabilities in the real world (`H = sponge^π`, `π`, `π⁻¹` for a random permutation `π`) and the
ideal world (`H` a random oracle, `π` and `π⁻¹` answered by the simulator) within
`indiffBound |S| |C| q = q² / |S| + (q (2q + 1) + q (q + 1)) / |C|`. -/
theorem indifferentiability {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) (p : α → Prop) :
    Pr{let a ← realGame P iv D}[p a] ≤ Pr{let a ← idealGame P iv D}[p a] +
        indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q ∧
      Pr{let a ← idealGame P iv D}[p a] ≤ Pr{let a ← realGame P iv D}[p a] +
        indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q := by
  rw [realGame_eq_single, idealGame_eq_single]
  exact TwoHash.indifferentiability P.single iv _ q (isWeightBound_toSingle P iv.out D q hD) p

end Setting

end Common
end
