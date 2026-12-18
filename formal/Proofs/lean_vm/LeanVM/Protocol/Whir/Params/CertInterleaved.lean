/-
  LeanVM.Protocol.Whir.Params.CertInterleaved

  The fold of interleaved words of a checked certificate's code: one exceptional set of at most
  `excHi` challenges, whatever the number of lanes.
-/

module

public import LeanVM.Protocol.Whir.Params.Cert
public import LeanVM.Protocol.ToArkLib.Whir.FoldInterleaved

/-!
# The fold of a certificate's interleaved code

* `Cert.exists_pair_interleaved`: **the fold of a checked certificate's code, per agreement set.**
  `Cert.lineExact` holds over every field, so `exists_pair_of_lineExact_interleaved` applies at the
  threshold `thrHi`, which exceeds the degree (`Cert.D_lt_thrHi`).
-/

namespace LeanVM.Protocol.Whir.Params.Cert

open Polynomial

@[expose] public section

/-- **The fold of a checked certificate's code, per agreement set**: outside at most `excHi`
challenges, whatever the number of lanes, a tuple of degree below `2^κ` agreeing with the fold
`(1 − s) f + s g` on a set of at least `thrHi` columns is the fold of a pair of degree below `2^κ`
agreeing with `(f, g)` on that set. -/
theorem exists_pair_interleaved {c : Cert} (h : c.OK) {F ρ : Type*} [Field F] [Fintype ρ]
    (domain : Fin c.n ↪ F) (f g : ρ → Fin c.n → F) :
    ∃ ex : Finset F, ex.card ≤ c.excHi ∧ ∀ s ∉ ex, ∀ (P : ρ → F[X]) (S : Finset (Fin c.n)),
      c.thrHi ≤ S.card → (∀ u, (P u).degree < (2 ^ c.κ : ℕ)) →
      (∀ u, ∀ x ∈ S, (P u).eval (domain x) = (1 - s) * f u x + s * g u x) →
      ∃ P₀ P₁ : ρ → F[X], (∀ u, (P₀ u).degree < (2 ^ c.κ : ℕ)) ∧
        (∀ u, (P₁ u).degree < (2 ^ c.κ : ℕ)) ∧
        (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (domain x) = f u x ∧ (P₁ u).eval (domain x) = g u x := by
  have hk : 2 ^ c.κ ≤ c.thrHi := by
    have := D_lt_thrHi h
    have := Nat.two_pow_pos c.κ
    simp only [D] at *
    omega
  obtain ⟨ex, hex, hgood⟩ := exists_pair_of_lineExact_interleaved domain hk
    (fun _ _ _ domain' ↦ c.lineExact h domain') f g
  exact ⟨ex, by simpa using hex, hgood⟩

end
end LeanVM.Protocol.Whir.Params.Cert
