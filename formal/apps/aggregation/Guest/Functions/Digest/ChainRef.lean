/-
  Guest.Functions.Digest.ChainRef

  A `KECCAK` chain continuing a state, as commands of a reference function, and its relation.
-/

module

public import Guest.Functions.Digest.Chain
import Mathlib.Data.List.GetD

/-!
# A continued chain, as commands

`keccak_cells(cells, out, state=st)` and `keccak_cells(cells, out, final=0)` lower as
`LeanVM.Guest.Ref.sponge` lowers a fresh hash (`emit_keccak_message`), but the first block
continues the thirteen cells `st` (`state=`), each of its nine rate cells added to its message
cell, and a chain without padding writes its state's thirteen cells. `chainC st tk P B final out`
is that chain of `B` blocks over the padded cells `P` (`st` empty: fresh): block `b`'s read cells
`chainIns`, the states' cells named `tk` (block `b`'s cell `c` is `tk (13 b + c)`), the last block
writing `out`.

* `chainC_chainR`: its commands hold a `ChainR` of the words;
* `chainC_of_chainR`: a `ChainR` gives its commands, for words of the state names chosen from it.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

@[expose] public section

variable {X : Type} {rd : Reader}

/-- Block `b`'s seventeen read cells over the padded cells `P`: the message cells from `17b / 2` in
the rate, added to the cells `st` for the first block (none: fresh) and to the state block `b - 1`
wrote for a later one, then the two zero value slots. -/
def chainIns (st : List (Tm X)) (tk : ℕ → Tm X) (P : List (Tm X)) (b : ℕ) : List (Tm X) :=
  (List.range 13).map (fun c =>
    let m : Tm X := if c < 9 then P.getD (17 * b / 2 + c) (.const 0) else .const 0
    if b = 0 then (if st.isEmpty then m else spongeAdd (st.getD c (.const 0)) m)
    else spongeAdd (tk (13 * (b - 1) + c)) m) ++ List.replicate 4 (.const 0)

/-- **A chain of `B` `KECCAK`s over the padded cells `P`, as commands**, continuing the cells
`st` (none: fresh), the states' cells named `tk`, the last block writing `out`. -/
def chainC (st : List (Tm X)) (tk : ℕ → Tm X) (P : List (Tm X)) (B : ℕ) (final : Bool)
    (out : List (Tm X)) : List (Cmd X) :=
  unroll 0 B fun b =>
    [.keccak (chainIns st tk P b) (if b + 1 = B then out else spongeState tk b)
      (chainFlags final out.length B b)]

private theorem eval_getD' (ρ : X → E) (P : List (Tm X)) (i : ℕ) :
    (P.getD i (.const 0)).eval ρ = (P.map (Tm.eval ρ)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl

private theorem eval_spongeAdd' (ρ : X → E) (st t : Tm X) :
    (spongeAdd st t).eval ρ = st.eval ρ + t.eval ρ := by
  unfold spongeAdd
  split
  · split
    · subst_vars; simp [Tm.eval]
    · rfl
  · rfl

/-- The chain's read cells, evaluated, are `blockIns` of the words, its states' words the cells
it names. -/
theorem chainIns_eval (ρ : X → E) (st : List (Tm X)) (tk : ℕ → Tm X) (P : List (Tm X)) (b : ℕ) :
    (chainIns st tk P b).map (Tm.eval ρ) =
      blockIns (st.map (Tm.eval ρ)) (P.map (Tm.eval ρ)) (fun j => (spongeState tk j).map (Tm.eval ρ)) b := by
  simp only [chainIns, blockIns, List.map_append, List.map_map, List.map_replicate]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun c hc => ?_) rfl
  rw [List.mem_range] at hc
  simp only [Function.comp_apply, prevCell]
  have hm : Tm.eval ρ (if c < 9 then P.getD (17 * b / 2 + c) (.const 0) else .const 0) =
      if c < 9 then (P.map (Tm.eval ρ)).getD (17 * b / 2 + c) 0 else 0 := by
    split
    · exact eval_getD' ρ P _
    · rfl
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte]
    cases st with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte, List.map_nil, List.getD_nil, zero_add]; exact hm
    | cons t st =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, eval_spongeAdd', hm, eval_getD']
  · simp only [hb, ↓reduceIte, eval_spongeAdd', hm]
    simp [spongeState, List.getD_eq_getElem?_getD, List.getElem?_range hc]

/-- **A continued chain's commands hold its `ChainR`.** -/
theorem chainC_chainR {st : List (Tm X)} {tk : ℕ → Tm X} {P : List (Tm X)} {B : ℕ}
    {final : Bool} {out : List (Tm X)} {ρ : X → E} (h : Cmd.SatList rd ρ (chainC st tk P B final out)) :
    ChainR (st.map (Tm.eval ρ)) (P.map (Tm.eval ρ)) B final (out.map (Tm.eval ρ)) := by
  simp only [chainC, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat] at h
  refine ⟨fun b => (spongeState tk b).map (Tm.eval ρ), fun k hk => ?_⟩
  have := h k (Nat.zero_le k) hk
  rw [chainIns_eval, apply_ite (List.map (Tm.eval ρ))] at this
  rw [List.length_map]
  exact this

/-- **A `ChainR` gives a continued chain's commands**: for words `f` of its state names chosen from
the chain's, a valuation taking the initial cells, the cells and the output to the chain's words
satisfies them. -/
theorem chainC_of_chainR {st : List (Tm X)} {tk : ℕ → Tm X} {P : List (Tm X)} {B : ℕ}
    {final : Bool} {out : List (Tm X)} {init Pw os : List E} (h : ChainR init Pw B final os) :
    ∃ f : ℕ → E, ∀ ρ : X → E, st.map (Tm.eval ρ) = init → P.map (Tm.eval ρ) = Pw →
      out.map (Tm.eval ρ) = os → (∀ j, (tk j).eval ρ = f j) →
        Cmd.SatList rd ρ (chainC st tk P B final out) := by
  obtain ⟨ws, hw⟩ := h
  refine ⟨fun j => (ws (j / 13)).getD (j % 13) 0, fun ρ ht hP hos hf => ?_⟩
  simp only [chainC, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat]
  intro k _ hk
  have hws : ∀ b, b + 1 < B → (spongeState tk b).map (Tm.eval ρ) = ws b := by
    intro b hb
    obtain ⟨-, hl13, -⟩ := hw b (by omega)
    rw [ite_eq_right (by omega)] at hl13
    have h13 : (ws b).length = 13 := by rw [hl13]; simp [keccakOutCount, KeccakFlagBits.written, chainFlags]; omega
    refine List.ext_getElem (by simp [spongeState, h13]) fun i h1 h2 => ?_
    have hi : i < 13 := by simpa [spongeState] using h1
    simp only [spongeState, List.getElem_map, List.getElem_range, hf]
    rw [show (13 * b + i) / 13 = b by omega, show (13 * b + i) % 13 = i by omega,
      List.getD_eq_getElem _ _ (by omega)]
  have hins : (chainIns st tk P k).map (Tm.eval ρ) = blockIns init Pw ws k := by
    rw [chainIns_eval, ht, hP]
    exact blockIns_congr fun hk0 => hws _ (by omega)
  have hout : (if k + 1 = B then out else spongeState tk k).map (Tm.eval ρ) =
      if k + 1 = B then os else ws k := by
    split
    · exact hos
    · exact hws k (by omega)
  rw [hins, hout, show out.length = os.length by rw [← hos, List.length_map]]
  exact hw k hk

end
end LeanVM.Guest.Functions.Digest
