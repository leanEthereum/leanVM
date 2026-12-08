/-
  LeanVM.Guest.B1.Sig.LxComplete

  A segment linked in pieces completes from any valuation of its commands' names.
-/

module

public import LeanVM.Guest.B1.Sig.LxLink
public import LeanVM.Guest.B1.Sig.Frame

/-!
# A linked segment, complete

`Map.chain_completes`: a segment linked in pieces (`Map.Chain`) whose values are numbered below
`hi` completes on `lo ..< hi` from a valuation `σ` (`Completes`), when some valuation `ρ` of the
names satisfies its commands and the core values below `lo` the segment reads take their terms'
words under `ρ` (the names of the values before the segment being their words): the segment's
values take their terms' words (`Map.sig`).
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Sig

@[expose] public section

variable {X : Type} [DecidableEq X] {C : CallRel} {rd : Reader} {m : Map X}

/-- **A linked segment completes**: from `σ`, the valuation that gives the values `lo ..< hi`
their terms' words under `ρ` and keeps the others, under which the segment holds before any true
continuation. -/
theorem Map.chain_completes {Ks : List Nat} {P : List (List Stmt)} {Q : List (List (Cmd X))}
    (hc : m.Chain Ks P Q) {lo hi : Nat} (hnb : NumBelow hi (Stmt.valsList P.flatten)) {σ : Val}
    {ρ : X → E} (hlo : ∀ k < lo, m.sig ρ (.n k) = σ (.n k)) (hsat : Cmd.SatList rd ρ Q.flatten) :
    Completes C rd lo hi P.flatten σ (fun σ' => ∀ k, lo ≤ k → k < hi → σ' (.n k) = m.sig ρ (.n k)) := by
  classical
  let σ' : Val := fun v => if ∃ k, lo ≤ k ∧ k < hi ∧ v = .n k then m.sig ρ v else σ v
  have hin : ∀ k, lo ≤ k → k < hi → σ' (.n k) = m.sig ρ (.n k) := fun k h1 h2 => by
    simp only [σ']
    rw [ite_eq_left ⟨k, h1, h2, rfl⟩]
  refine ⟨σ', fun v hv => ?_, hin, fun next kret hn => ?_⟩
  · simp only [σ']
    rw [ite_eq_right]
    rintro ⟨k, h1, h2, rfl⟩
    exact hv k h1 h2 rfl
  · refine (holdsList_frame hnb (fun k hk => ?_) next kret).mp (Map.chain_bwd _ _ _ _ hc hsat hn)
    by_cases h : lo ≤ k
    · exact (hin k h hk).symm
    · have : σ' (.n k) = σ (.n k) := by
        simp only [σ']
        rw [ite_eq_right]
        rintro ⟨j, h1, -, e⟩
        cases e
        exact h h1
      rw [this]
      exact hlo k (by omega)

end
end LeanVM.Guest.Ref
