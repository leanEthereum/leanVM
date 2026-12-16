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
  sorry

/-- **A draw that reads no state and is not read** can be dropped. -/
theorem StateFree.bind_const {x : StateT σ (StateT τ ProbComp) α} {p : ProbComp α}
    (hx : StateFree x p) (y : StateT σ (StateT τ ProbComp) β) (s : σ) (t : τ) :
    ((x >>= fun _ ↦ y).run s).run t =ᵈ (y.run s).run t := by
  sorry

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
  sorry

/-- **The game draws the prover's coins late with the same law**: the Merkle-lazy game with the
coins drawn where the real world draws them and with them drawn after the seed. -/
theorem lazyEq_lazyGame (distinguisher : ZeroKnowledgeDistinguisher) :
    LazyEq (lazyGame false realPick distinguisher) (lazyGame true realPick distinguisher) := by
  sorry

/-- **From `H2` to `H2'`** (`commit_coins_commute`): the Merkle-lazy commitment does not read the
coins of `commit`, and the out-of-domain points and the seed read no coin of the prover, so
drawing the prover's coins after them changes nothing. -/
theorem commit_coins_commute_proved (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2 distinguisher}[b = true] =
      Pr{let b ← hybrid2' realPick distinguisher}[b = true] := by
  sorry

end LeanPcs.Zk

end
