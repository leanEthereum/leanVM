/-
  LeanVM.Guest.B1.Digest.ChainRef

  A `KECCAK` chain continuing a state, as commands of a reference function, and its relation.
-/

module

public import LeanVM.Guest.B1.Digest.Chain

/-!
# A continued chain, as commands

`keccak_cells(cells, out, state=tok)` and `keccak_cells(cells, out, final=0)` lower as
`LeanVM.Guest.Ref.sponge` lowers a fresh hash (`emit_keccak_message`), but the first block continues
the state the token `tok` names, and a chain without padding writes the next token. `chainC t0 tk P
B final out` is that chain of `B` blocks over the padded cells `P`: block `b` reads its nine cells
from `17b / 2`, the first the token `t0` (`none`: fresh, its ninth cell), a later one its
predecessor's third written cell `tk (b + 1)`; the blocks before the last write `tk b, tk (b + 1),
tk (b + 2)`, the last `out`.

* `chainC_chainR`: its commands hold a `ChainR` of the words;
* `chainC_of_chainR`: a `ChainR` gives its commands, for words of the token names chosen from it.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {X : Type} {rd : Reader}

/-- **A chain of `B` `KECCAK`s over the padded cells `P`, as commands**, continuing the token `t0`
(`none`: fresh), the token run named `tk`, the last block writing `out`. -/
def chainC (t0 : Option (Tm X)) (tk : ℕ → Tm X) (P : List (Tm X)) (B : ℕ) (final : Bool)
    (out : List (Tm X)) : List (Cmd X) :=
  unroll 0 B fun b =>
    [.keccak (spongeMsgs P b)
      (if b = 0 then t0.getD ((spongeMsgs P b).getD 8 (.const 0)) else tk (b + 1))
      (if b + 1 = B then out else [tk b, tk (b + 1), tk (b + 2)]) 0
      (chainFlags t0.isSome final out.length B b)]

private theorem eval_getD8 (ρ : X → E) (P : List (Tm X)) :
    ((spongeMsgs P 0).getD 8 (.const 0)).eval ρ = (P.map (Tm.eval ρ)).getD 8 0 := by
  simp [spongeMsgs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[8]? <;> rfl

private theorem tok_eval (ρ : X → E) (t0 : Option (Tm X)) (tk : ℕ → Tm X) (P : List (Tm X))
    (ws : ℕ → List E) (hws : ∀ j, (ws j).getD 2 0 = (tk (j + 2)).eval ρ) (k : ℕ) :
    Tm.eval ρ (if k = 0 then t0.getD ((spongeMsgs P k).getD 8 (.const 0)) else tk (k + 1)) =
      chainTok (t0.map (Tm.eval ρ)) (P.map (Tm.eval ρ)) ws k := by
  rcases k with _ | j
  · cases t0 with
    | none => simp only [ite_true, Option.getD_none, Option.map_none, chainTok]; exact eval_getD8 ρ P
    | some t => simp [chainTok]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, chainTok]
    rw [hws]

/-- **A continued chain's commands hold its `ChainR`.** -/
theorem chainC_chainR {t0 : Option (Tm X)} {tk : ℕ → Tm X} {P : List (Tm X)} {B : ℕ}
    {final : Bool} {out : List (Tm X)} {ρ : X → E} (h : Cmd.SatList rd ρ (chainC t0 tk P B final out)) :
    ChainR rd (t0.map (Tm.eval ρ)) (P.map (Tm.eval ρ)) B final (out.map (Tm.eval ρ)) := by
  simp only [chainC, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords] at h
  refine ⟨fun b => [(tk b).eval ρ, (tk (b + 1)).eval ρ, (tk (b + 2)).eval ρ], fun k hk => ?_⟩
  obtain ⟨-, -, hR⟩ := h k (Nat.zero_le k) hk
  rw [spongeMsgs_eval, tok_eval ρ t0 tk P
    (fun b => [(tk b).eval ρ, (tk (b + 1)).eval ρ, (tk (b + 2)).eval ρ]) (fun j => by simp) k,
    apply_ite (List.map (Tm.eval ρ))] at hR
  simpa [KeccakR, Option.isSome_map] using hR

/-- **A `ChainR` gives a continued chain's commands**: for words `f` of its token names chosen from
the chain's, a valuation taking the token, the cells and the output to the chain's words satisfies
them. -/
theorem chainC_of_chainR {t0 : Option (Tm X)} {tk : ℕ → Tm X} {P : List (Tm X)} {B : ℕ}
    {final : Bool} {out : List (Tm X)} {t0' : Option E} {Pw os : List E}
    (h : ChainR rd t0' Pw B final os) (ho : os.length ≤ 3) :
    ∃ f : ℕ → E, ∀ ρ : X → E, t0.map (Tm.eval ρ) = t0' → P.map (Tm.eval ρ) = Pw →
      out.map (Tm.eval ρ) = os → (∀ j, (tk j).eval ρ = f j) →
        Cmd.SatList rd ρ (chainC t0 tk P B final out) := by
  obtain ⟨ws, hw⟩ := h
  refine ⟨fun j => if 2 ≤ j then (ws (j - 2)).getD 2 0 else 0, fun ρ ht hP hos hf => ?_⟩
  simp only [chainC, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords]
  intro k _ hk
  refine ⟨by simp [spongeMsgs], ?_, ?_⟩
  · split
    · rw [← hos] at ho; simpa using ho
    · simp
  rw [spongeMsgs_eval, tok_eval ρ t0 tk P ws (fun j => by simp [hf]) k, hP, ht]
  have hl : out.length = os.length := by rw [← hos, List.length_map]
  have hs : t0.isSome = t0'.isSome := by rw [← ht, Option.isSome_map]
  rw [hs, hl]
  rcases hw k hk with hfree | ⟨p, hp, hK⟩
  · exact Or.inl hfree
  refine Or.inr ⟨p, hp, ?_⟩
  by_cases hlast : k + 1 = B
  · rw [ite_eq_left hlast, hos]
    rwa [ite_eq_left hlast] at hK
  · rw [ite_eq_right hlast]
    rw [ite_eq_right hlast] at hK
    exact keccakAt_congr_outs hK rfl (by simp [chainFlags, hlast]) (by simp [chainFlags, hlast])
      (by simp [hf])

end
end LeanVM.Guest.B1.Digest
