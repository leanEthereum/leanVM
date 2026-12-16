module

public import LeanVM.Pcs.Zk.Steps.CoinsCommute

/-!
# The prover's coins drawn late, on any random oracles

`commit_coins_commute` of `CoinsCommute.lean`, for the Merkle-lazy game run on any base of
random oracles in which a coin reads and writes no state (`CoinFree`): the game that draws the
prover's coins where the real world draws them and the game that draws them after the seed have
one law, with the last state (`lazyEqOn_lazyGame`). The logged oracles are such a base
(`coinFree_loggedBase`), so the bit and the log have one law (`lazyWorldLogged_evalDistEq`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

section Base

variable {τ : Type} (base : RomBase (StateT τ ProbComp))

/-- **Two computations of the Merkle-lazy game with one law** in the run on `base`, from any
states. -/
def LazyEqOn {α : Type} (a b : OracleComp LSpec α) : Prop :=
  ∀ s t, ((simulateQ (lazyImpl base) a).run s).run t =ᵈ
    ((simulateQ (lazyImpl base) b).run s).run t

/-- **A coin reads and writes no state** of the run on `base`. -/
def CoinFree : Prop :=
  ∀ {α : Type} (c : Rpm.Coins α),
    StateFree (simulateQ (lazyImpl base) (lazyOps.lift (Rpm.liftCoins c))) c.toProbComp

variable {base}

namespace LazyEqOn

variable {α β γ : Type}

/-- A computation has its own law. -/
theorem refl (a : OracleComp LSpec α) : LazyEqOn base a a := fun _ _ ↦ EvalDistEq.rfl

/-- One law, in a chain. -/
theorem trans {a b c : OracleComp LSpec α} (h : LazyEqOn base a b) (h' : LazyEqOn base b c) :
    LazyEqOn base a c :=
  fun s t ↦ (h s t).trans (h' s t)

/-- Binds of computations and continuations with one law have one law. -/
theorem bind {a b : OracleComp LSpec α} {f g : α → OracleComp LSpec β} (h : LazyEqOn base a b)
    (hfg : ∀ x, LazyEqOn base (f x) (g x)) : LazyEqOn base (a >>= f) (b >>= g) := fun s t ↦ by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h s t).bind fun q ↦ hfg q.1.1 q.1.2 q.2

/-- Continuations with one law after a common computation. -/
theorem bind_right (a : OracleComp LSpec α) {f g : α → OracleComp LSpec β}
    (hfg : ∀ x, LazyEqOn base (f x) (g x)) : LazyEqOn base (a >>= f) (a >>= g) :=
  (refl a).bind hfg

/-- **Coins commute** with any computation that does not read them. -/
theorem coins_comm (hfree : CoinFree base) (c : Rpm.Coins α) (y : OracleComp LSpec β)
    (k : α → β → OracleComp LSpec γ) :
    LazyEqOn base (lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ y >>= fun b ↦ k a b)
      (y >>= fun b ↦ lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ k a b) := fun s t ↦ by
  simp only [simulateQ_bind]
  exact (hfree c).bind_comm _ _ s t

/-- **Coins not read** can be dropped. -/
theorem coins_const (hfree : CoinFree base) (c : Rpm.Coins α) (y : OracleComp LSpec β) :
    LazyEqOn base (lazyOps.lift (Rpm.liftCoins c) >>= fun _ ↦ y) y := fun s t ↦ by
  simp only [simulateQ_bind]
  exact (hfree c).bind_const _ s t

/-- Coins commute with two computations in a row that do not read them. -/
theorem coins_comm₂ {δ : Type} (hfree : CoinFree base) (c : Rpm.Coins α) (y : OracleComp LSpec β)
    (z : β → OracleComp LSpec δ) (k : α → β → δ → OracleComp LSpec γ) :
    LazyEqOn base
      (lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ y >>= fun b ↦ z b >>= fun d ↦ k a b d)
      (y >>= fun b ↦ z b >>= fun d ↦ lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ k a b d) :=
  (coins_comm hfree c y _).trans (bind_right y fun b ↦ coins_comm hfree c (z b) _)

end LazyEqOn

/-- **The opening draws the prover's coins late with the same law**, on a base in which a coin
reads no state. -/
theorem lazyEqOn_lazyProve (hfree : CoinFree base) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) :
    LazyEqOn base (lazyOps.lift (Rpm.liftCoins (sampleCommitRandomness shape)) >>= fun r ↦
        lazyProve lazyOps shape commitment claim firstLevels (some r) usedWords)
      (lazyProve lazyOps shape commitment claim firstLevels none usedWords) := by
  unfold lazyProve
  simp only [Option.mapM_some, Option.mapM_none, lift_liftCoins_proverCoins, map_bind, map_pure,
    bind_assoc, pure_bind]
  generalize ladder shape.n shape.logInvRate = L
  rcases L with _ | _ | ⟨first, rest⟩
  · exact (LazyEqOn.bind_right _ fun _ ↦ LazyEqOn.coins_const hfree _ _).trans
      (LazyEqOn.coins_const hfree _ _)
  · exact (LazyEqOn.bind_right _ fun _ ↦ LazyEqOn.coins_const hfree _ _).trans
      (LazyEqOn.coins_const hfree _ _)
  · exact (LazyEqOn.bind_right _ fun _ ↦ LazyEqOn.coins_comm₂ hfree _ _ _ _).trans
      (LazyEqOn.coins_comm₂ hfree _ _ _ _)

/-- **The game draws the prover's coins late with the same law**, on a base in which a coin reads
no state. -/
theorem lazyEqOn_lazyGame (hfree : CoinFree base) (distinguisher : ZeroKnowledgeDistinguisher) :
    LazyEqOn base (lazyGame false realPick distinguisher)
      (lazyGame true realPick distinguisher) := by
  unfold lazyGame lazyWorldWith
  refine LazyEqOn.bind_right _ fun choice ↦ ?_
  by_cases h : choice.shape.Valid
  · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_map_left, pure_bind]
    refine (LazyEqOn.coins_comm₂ hfree _ _ _ _).trans
      (LazyEqOn.bind_right _ fun _ ↦ LazyEqOn.bind_right _ fun _ ↦ ?_)
    refine (LazyEqOn.coins_comm hfree _ _ _).trans (LazyEqOn.bind_right _ fun _ ↦ ?_)
    rw [← bind_assoc]
    exact (lazyEqOn_lazyProve hfree _ _ _ _ _).bind fun _ ↦ LazyEqOn.refl _
  · simp only [h, ↓reduceIte]
    exact LazyEqOn.refl _

end Base

/-- A coin reads and writes no state of the logged run. -/
theorem coinFree_loggedBase : CoinFree loggedBase := by
  intro α c
  have h1 : lazyOps.lift (Rpm.liftCoins c) = c.interp fun n ↦ askL (.coin n) := by
    simp only [lazyOps, Rpm.liftCoins]
    rw [Rpm.Free.map_interp _ (fun x ↦ x.interp askL) (fun _ ↦ rfl)
      (fun x f ↦ Rpm.Free.interp_bind askL x f) c]
    simp only [Rpm.Free.interp_ask]
  rw [h1, Rpm.Free.map_interp _ (fun x ↦ simulateQ (lazyImpl loggedBase) x)
    (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f) c]
  refine StateFree.interp c fun n s t ↦ ?_
  have hu : (RpmVcv.HFS.romImpl (.inl n)).run t.1 =
      (fun u ↦ (u, t.1)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
    simpa using unifFwdImpl.simulateQ_run (hashSpec := RpmVcv.HFS)
      (unifSpec.query n : ProbComp (Fin (n + 1))) t.1
  have hq : simulateQ loggedBase.oracle
      (liftM (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) :
        OracleComp RpmVcv.HFSpec (Fin (n + 1))) = loggedBase.oracle (.inl n) := by
    rw [← OracleComp.liftComp_eq_liftM,
      QueryImpl.simulateQ_liftComp_left_eq_of_apply loggedBase.oracle
        (fun m ↦ loggedBase.oracle (.inl m)) (fun _ ↦ rfl)]
    simp
  have hrun : (loggedBase.oracle (.inl n)).run t =
      (fun r ↦ (r.1, (r.2, t.2 ++ hashedEvent (.inl n)))) <$>
        (RpmVcv.HFS.romImpl (.inl n)).run t.1 := rfl
  simp only [askL, lazyImpl, toRSpec, Common.advImpl2, simulateQ_query, OracleQuery.cont_query,
    OracleQuery.input_query, id_map, StateT.run_mk, StateT.run_monadLift, monadLift_self,
    bind_pure_comp, simulateQ_map, hq, hrun, hu, Functor.map_map, hashedEvent, List.append_nil,
    StateT.run_map]
  rfl

/-- **The Merkle-lazy world with its log draws the prover's coins late with the same law**: the
bit and the log of `lazyWorldLogged` are those of the game that draws the coins of `commit` and of
`prove` together in `prove`. -/
theorem lazyWorldLogged_evalDistEq (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorldLogged distinguisher =ᵈ
      (fun r ↦ (r.1.1, r.2.2)) <$>
        ((simulateQ (lazyImpl loggedBase) (lazyGame true realPick distinguisher)).run'
          (Common.SimState.init Common.KState.zero)).run (∅, []) := by
  have h := (lazyEqOn_lazyGame coinFree_loggedBase distinguisher
    (Common.SimState.init Common.KState.zero) (∅, [])).map
      fun r ↦ ((r.1.1.1, r.2.2) : Bool × List LazyEvent)
  simpa only [lazyWorldLogged, StateT.run'_eq, StateT.run_map, Functor.map_map] using h

end LeanPcs.Zk

end
