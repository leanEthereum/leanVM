module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# From `H2` to `H2'`: the prover's coins drawn late

`commit_coins_commute_proved`: the Merkle-lazy world draws the prover's coins where the real world
draws them (`hybrid2`) or together, after the out-of-domain points and the seed (`hybrid2'`), with
one law. In the random-oracle run a coin reads and writes no state (`coins_stateFree`), and a draw
that reads and writes no state commutes with any computation that does not read it
(`StateFree.bind_comm`) and can be dropped when unread (`StateFree.bind_const`). The Merkle-lazy
commitment reads no coin of the prover, so the draws move past it, the distinguisher's point, the
out-of-domain points and the seed (`lazyEq_lazyGame`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Draws that read no state -/

section StateFree

variable {σ τ α β γ : Type}

/-- **A draw that reads and writes no state**: run from any states, `x` returns a draw of `p` and
leaves the states as they were. -/
def StateFree (x : StateT σ (StateT τ ProbComp) α) (p : ProbComp α) : Prop :=
  ∀ s t, (x.run s).run t = (fun a ↦ ((a, s), t)) <$> p

/-- **A draw that reads no state commutes** with any computation that does not read it. -/
theorem StateFree.bind_comm {x : StateT σ (StateT τ ProbComp) α} {p : ProbComp α}
    (hx : StateFree x p) (y : StateT σ (StateT τ ProbComp) β)
    (k : α → β → StateT σ (StateT τ ProbComp) γ) (s : σ) (t : τ) :
    ((x >>= fun a ↦ y >>= fun b ↦ k a b).run s).run t =ᵈ
      ((y >>= fun b ↦ x >>= fun a ↦ k a b).run s).run t := by
  unfold StateFree at hx
  simp only [StateT.run_bind, hx, bind_map_left]
  exact EvalDistEq.bind_bind_swap p ((y.run s).run t) fun a q ↦ ((k a q.1.1).run q.1.2).run q.2

/-- **A draw that reads no state and is not read** can be dropped. -/
theorem StateFree.bind_const {x : StateT σ (StateT τ ProbComp) α} {p : ProbComp α}
    (hx : StateFree x p) (y : StateT σ (StateT τ ProbComp) β) (s : σ) (t : τ) :
    ((x >>= fun _ ↦ y).run s).run t =ᵈ (y.run s).run t := by
  unfold StateFree at hx
  simp only [StateT.run_bind, hx, bind_map_left]
  exact EvalDistEq.bind_const p _

/-- A value is a draw that reads no state. -/
theorem StateFree.pure (a : α) :
    StateFree (Pure.pure a : StateT σ (StateT τ ProbComp) α) (Pure.pure a) := by
  intro s t
  simp

/-- Draws that read no state, one after the other, read no state. -/
theorem StateFree.bind {x : StateT σ (StateT τ ProbComp) α} {p : ProbComp α}
    (hx : StateFree x p) {f : α → StateT σ (StateT τ ProbComp) β} {q : α → ProbComp β}
    (hf : ∀ a, StateFree (f a) (q a)) : StateFree (x >>= f) (p >>= q) := by
  unfold StateFree at hx hf
  intro s t
  simp only [StateT.run_bind, hx, hf, bind_map_left, map_bind]

/-- A coin computation whose coins read no state reads no state. -/
theorem StateFree.interp (c : Rpm.Coins α)
    {g : (n : Nat) → StateT σ (StateT τ ProbComp) (Fin (n + 1))}
    (hg : ∀ n, StateFree (g n) $[0..n]) : StateFree (c.interp g) c.toProbComp := by
  induction c with
  | pure a => exact StateFree.pure a
  | query n k ih => exact (hg n).bind ih

end StateFree

/-! ## The random-oracle run of the Merkle-lazy game -/

/-- **Two computations of the Merkle-lazy game with one law** in the random-oracle run
(`lazyImpl plainBase`), from any states. -/
def LazyEq {α : Type} (a b : OracleComp LSpec α) : Prop :=
  ∀ s t, ((simulateQ (lazyImpl plainBase) a).run s).run t =ᵈ
    ((simulateQ (lazyImpl plainBase) b).run s).run t

/-- The coins of the statement's model, asked in the Merkle-lazy game, read and write no state of
the random-oracle run. -/
theorem coins_stateFree {α : Type} (c : Rpm.Coins α) :
    StateFree (simulateQ (lazyImpl plainBase) (lazyOps.lift (Rpm.liftCoins c))) c.toProbComp := by
  have h1 : lazyOps.lift (Rpm.liftCoins c) = c.interp fun n ↦ askL (.coin n) := by
    simp only [lazyOps, Rpm.liftCoins]
    rw [Rpm.Free.map_interp _ (fun x ↦ x.interp askL) (fun _ ↦ rfl)
      (fun x f ↦ Rpm.Free.interp_bind askL x f) c]
    simp only [Rpm.Free.interp_ask]
  rw [h1, Rpm.Free.map_interp _ (fun x ↦ simulateQ (lazyImpl plainBase) x)
    (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f) c]
  refine StateFree.interp c fun n s t ↦ ?_
  have hu : (unifFwdImpl RpmVcv.HFS n).run t =
      (fun u ↦ (u, t)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
    simpa using unifFwdImpl.simulateQ_run (hashSpec := RpmVcv.HFS)
      (unifSpec.query n : ProbComp (Fin (n + 1))) t
  simp [askL, lazyImpl, plainBase, toRSpec, Common.advImpl2, hu]
  rfl

namespace LazyEq

variable {α β γ : Type}

/-- A computation has its own law. -/
theorem refl (a : OracleComp LSpec α) : LazyEq a a := fun _ _ ↦ EvalDistEq.rfl

/-- One law, either way. -/
theorem symm {a b : OracleComp LSpec α} (h : LazyEq a b) : LazyEq b a := fun s t ↦ (h s t).symm

/-- One law, in a chain. -/
theorem trans {a b c : OracleComp LSpec α} (h : LazyEq a b) (h' : LazyEq b c) : LazyEq a c :=
  fun s t ↦ (h s t).trans (h' s t)

/-- Binds of computations and continuations with one law have one law. -/
theorem bind {a b : OracleComp LSpec α} {f g : α → OracleComp LSpec β} (h : LazyEq a b)
    (hfg : ∀ x, LazyEq (f x) (g x)) : LazyEq (a >>= f) (b >>= g) := fun s t ↦ by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h s t).bind fun q ↦ hfg q.1.1 q.1.2 q.2

/-- Continuations with one law after a common computation. -/
theorem bind_right (a : OracleComp LSpec α) {f g : α → OracleComp LSpec β}
    (hfg : ∀ x, LazyEq (f x) (g x)) : LazyEq (a >>= f) (a >>= g) :=
  (refl a).bind hfg

/-- **Coins commute** with any computation that does not read them. -/
theorem coins_comm (c : Rpm.Coins α) (y : OracleComp LSpec β)
    (k : α → β → OracleComp LSpec γ) :
    LazyEq (lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ y >>= fun b ↦ k a b)
      (y >>= fun b ↦ lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ k a b) := fun s t ↦ by
  simp only [simulateQ_bind]
  exact (coins_stateFree c).bind_comm _ _ s t

/-- **Coins not read** can be dropped. -/
theorem coins_const (c : Rpm.Coins α) (y : OracleComp LSpec β) :
    LazyEq (lazyOps.lift (Rpm.liftCoins c) >>= fun _ ↦ y) y := fun s t ↦ by
  simp only [simulateQ_bind]
  exact (coins_stateFree c).bind_const _ s t

/-- Coins commute with two computations in a row that do not read them. -/
theorem coins_comm₂ {δ : Type} (c : Rpm.Coins α) (y : OracleComp LSpec β)
    (z : β → OracleComp LSpec δ) (k : α → β → δ → OracleComp LSpec γ) :
    LazyEq (lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ y >>= fun b ↦ z b >>= fun d ↦ k a b d)
      (y >>= fun b ↦ z b >>= fun d ↦ lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ k a b d) :=
  (coins_comm c y _).trans (bind_right y fun b ↦ coins_comm c (z b) _)

end LazyEq

/-- Coins drawn in sequence, asked in the Merkle-lazy game, are asked in sequence. -/
theorem lift_liftCoins_bind {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β) :
    lazyOps.lift (Rpm.liftCoins (c >>= f)) =
      lazyOps.lift (Rpm.liftCoins c) >>= fun a ↦ lazyOps.lift (Rpm.liftCoins (f a)) := by
  simp only [lazyOps, Rpm.liftCoins]
  rw [show c >>= f = Rpm.Free.bind c f from rfl, Rpm.Free.interp_bind]
  exact Rpm.Free.interp_bind askL _ _

/-- Coins that draw nothing, asked in the Merkle-lazy game, return their value. -/
theorem lift_liftCoins_pure {α : Type} (a : α) :
    lazyOps.lift (Rpm.liftCoins (pure a)) = pure a := rfl

/-- The prover's coins are the coins of `commit`, then those of `prove`. -/
theorem lift_liftCoins_proverCoins (shape : Shape) :
    lazyOps.lift (Rpm.liftCoins (proverCoins shape)) =
      lazyOps.lift (Rpm.liftCoins (sampleCommitRandomness shape)) >>= fun r ↦
        lazyOps.lift (Rpm.liftCoins (sampleProveRandomness shape)) >>= fun c ↦ pure (r, c) := by
  simp only [proverCoins, lift_liftCoins_bind, lift_liftCoins_pure]

/-- **The opening draws the prover's coins late with the same law**: the coins of `commit` drawn
before the opening, and all of the prover's coins drawn after the seed. -/
theorem lazyEq_lazyProve (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (firstLevels : Array (Array Digest256))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) :
    LazyEq (lazyOps.lift (Rpm.liftCoins (sampleCommitRandomness shape)) >>= fun r ↦
        lazyProve lazyOps shape commitment claim firstLevels (some r) usedWords)
      (lazyProve lazyOps shape commitment claim firstLevels none usedWords) := by
  unfold lazyProve
  simp only [Option.mapM_some, Option.mapM_none, lift_liftCoins_proverCoins, map_bind, map_pure,
    bind_assoc, pure_bind]
  generalize ladder shape.n shape.logInvRate = L
  rcases L with _ | _ | ⟨first, rest⟩
  · exact (LazyEq.bind_right _ fun _ ↦ LazyEq.coins_const _ _).trans (LazyEq.coins_const _ _)
  · exact (LazyEq.bind_right _ fun _ ↦ LazyEq.coins_const _ _).trans (LazyEq.coins_const _ _)
  · exact (LazyEq.bind_right _ fun _ ↦ LazyEq.coins_comm₂ _ _ _ _).trans
      (LazyEq.coins_comm₂ _ _ _ _)

/-- **The game draws the prover's coins late with the same law**: the Merkle-lazy game with the
coins drawn where the real world draws them and with them drawn after the seed. -/
theorem lazyEq_lazyGame (distinguisher : ZeroKnowledgeDistinguisher) :
    LazyEq (lazyGame false realPick distinguisher) (lazyGame true realPick distinguisher) := by
  unfold lazyGame lazyWorldWith
  refine LazyEq.bind_right _ fun choice ↦ ?_
  by_cases h : choice.shape.Valid
  · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_map_left, pure_bind]
    refine (LazyEq.coins_comm₂ _ _ _ _).trans
      (LazyEq.bind_right _ fun _ ↦ LazyEq.bind_right _ fun _ ↦ ?_)
    refine (LazyEq.coins_comm _ _ _).trans (LazyEq.bind_right _ fun _ ↦ ?_)
    rw [← bind_assoc]
    exact (lazyEq_lazyProve _ _ _ _ _).bind fun _ ↦ LazyEq.refl _
  · simp only [h, ↓reduceIte]
    exact LazyEq.refl _

/-- **From `H2` to `H2'`** (`commit_coins_commute`): the Merkle-lazy commitment does not read the
coins of `commit`, and the out-of-domain points and the seed read no coin of the prover, so
drawing the prover's coins after them changes nothing. -/
theorem commit_coins_commute_proved (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2 distinguisher}[b = true] =
      Pr{let b ← hybrid2' realPick distinguisher}[b = true] := by
  refine EvalDistEq.prEvent_eq ?_ _
  have h := (lazyEq_lazyGame distinguisher (Common.SimState.init Common.KState.zero) ∅).map
    fun r ↦ r.1.1.1
  simpa only [hybrid2, hybrid2', lazyWorld, runRom, StateT.run'_eq, StateT.run_map,
    Functor.map_map] using h

end LeanPcs.Zk

end
