/-
  LeanVM.Guest.B1.Opening.LoopFrames

  A guarded loop helper's iterations at their frames, and its bound from its termination.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Guest.B1.Main.FramesP
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits

/-!
# A `mul_range` loop's iterations

A loop helper's body is a flat block `A`, then its conditional call on the guard `x·g + N_v` and
the next counter `x·g`.

* `loop_bound`: a call of it at `x` that holds in the program's relation, of finite depth, ends:
  `N_v = x·g^(m + 1)` for some `m`;
* `loopV_frames`: under a call relation unfolding at `V`, when the loop is called at `1` with the
  bound `N_v = g^N`, its iterations `j < N` hold at the frames `V f (g^j :: N_v :: rest) []`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- **A guarded loop ends**: a call at `x` holding at some depth has `N_v = x·g^(m + 1)`. -/
theorem loop_bound {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {A : List Stmt} {c : ℕ}
    {args : List Core.V} (hb : fn.body = A ⧺ [.callIf (.n c) f args, .ret []]) (hA : FlatC A)
    {Nv : E} {rest : List E}
    (hc : ∀ (C : CallRel) (τ : Val) (x : E), fn.params.map τ = x :: Nv :: rest →
      BlockOkC C rd τ A → τ (.n c) = x * gen + Nv ∧ args.map τ = x * gen :: Nv :: rest) :
    ∀ (d : ℕ) (x : E), P.relN rd d f (x :: Nv :: rest) [] → ∃ m : ℕ, x * gen ^ (m + 1) = Nv := by
  intro d
  induction d with
  | zero => intro x h; exact h.elim
  | succ d ih =>
    intro x h
    obtain ⟨fn', hf', τ, hp, hh⟩ := h
    rw [hf] at hf'
    cases hf'
    rw [hb, holdsList_append, holdsList_flatC hA] at hh
    obtain ⟨hall, h2⟩ := hh
    simp only [Stmt.HoldsList, Stmt.Holds] at h2
    obtain ⟨e1, e2⟩ := hc _ τ x hp hall
    by_cases h0 : τ (.n c) = 0
    · rw [e1] at h0
      exact ⟨0, by rw [Nat.zero_add, pow_one]; exact e_add_eq_zero_iff.mp h0⟩
    · have hnext := h2.2.1 h0
      rw [e2] at hnext
      obtain ⟨m, hm⟩ := ih _ hnext
      exact ⟨m + 1, by rw [pow_succ', ← mul_assoc]; exact hm⟩

/-- **A guarded loop's iterations hold at their frames**: under a call relation unfolding at `V`,
when the loop is called at `1` with the bound `N_v = g^N`, its iterations `j < N` hold at the
frames `V f (g^j :: N_v :: rest) []`. -/
theorem loopV_frames {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V) {f : FnId} {fn : Fn}
    (hf : P.find? f = some fn) {A : List Stmt} {c : ℕ} {args : List Core.V}
    (hb : fn.body = A ⧺ [.callIf (.n c) f args, .ret []]) (hA : FlatC A) {Nv : E}
    {rest : List E}
    (hc : ∀ (τ : Val) (x : E), fn.params.map τ = x :: Nv :: rest → BlockOkC C rd τ A →
      τ (.n c) = x * gen + Nv ∧ args.map τ = x * gen :: Nv :: rest)
    {N : ℕ} (hN : Nv = gen ^ N) (hNo : N < ordG) (h0 : 0 < N → C f (1 :: Nv :: rest) []) :
    ∀ j < N, fn.params.map (V f (gen ^ j :: Nv :: rest) []) = gen ^ j :: Nv :: rest ∧
      BlockOkC C rd (V f (gen ^ j :: Nv :: rest) []) A := by
  have unf : ∀ j, C f (gen ^ j :: Nv :: rest) [] →
      fn.params.map (V f (gen ^ j :: Nv :: rest) []) = gen ^ j :: Nv :: rest ∧
      BlockOkC C rd (V f (gen ^ j :: Nv :: rest) []) A ∧
      (V f (gen ^ j :: Nv :: rest) [] (.n c) ≠ 0 →
        C f (args.map (V f (gen ^ j :: Nv :: rest) [])) []) := by
    intro j hC
    obtain ⟨fn', hf', hp, hh⟩ := hU _ _ _ hC
    rw [hf] at hf'
    cases hf'
    rw [hb, holdsList_append, holdsList_flatC hA] at hh
    obtain ⟨hall, h⟩ := hh
    simp only [Stmt.HoldsList, Stmt.Holds] at h
    exact ⟨hp, hall, h.2.1⟩
  have calls : ∀ j < N, C f (gen ^ j :: Nv :: rest) [] := by
    intro j hj
    induction j with
    | zero => rw [pow_zero]; exact h0 hj
    | succ j ih =>
      obtain ⟨hp, hall, hcall⟩ := unf j (ih (by omega))
      obtain ⟨e1, e2⟩ := hc _ _ hp hall
      have := hcall (by
        rw [e1, hN, ← pow_succ]
        intro h
        have := gen_pow_inj (lt_trans (show j + 1 < N by omega) hNo) hNo (e_add_eq_zero_iff.mp h)
        omega)
      rwa [e2, ← pow_succ] at this
  intro j hj
  obtain ⟨hp, hall, -⟩ := unf j (calls j hj)
  exact ⟨hp, hall⟩

/-- A power of `g` is one with an exponent below its order. -/
theorem gen_pow_mod_ordG (m : ℕ) : gen ^ m = gen ^ (m % ordG) := by
  conv_lhs => rw [← Nat.div_add_mod m ordG, pow_add, pow_mul, gen_pow_ordG, one_pow, one_mul]

end
end LeanVM.Guest.B1
