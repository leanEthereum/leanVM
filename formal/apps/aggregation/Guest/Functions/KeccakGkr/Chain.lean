/-
  Guest.Functions.KeccakGkr.Chain

  The states a chain of permutations writes from a state, and the blocks a message's
  permutations take.
-/

module

public import Guest.Functions.FiatShamir.Templates

/-!
# Chains of permutations

An honest run's permutations write the cells of the states the Spec's sponge reaches, which a
completeness proof gives its oracle:

* `chainOuts S Ps`: the states a chain's permutations write from `S`, the `k`-th taking the
  scalars `Ps[k]`; `chainLast S Ps`: the last of them, `S` for none.
* `msgChunks ps`: the blocks a message's permutations take, each full block of four with more
  after it, then the rest; `chainLast_msgChunks`: the last state is the message absorbed, then
  permuted.
* `pair2`, `tri3`: the scalars of a round reading two or three stream words.
* `overlay L w`: the words `L` gives by position, before the oracle `w` (`lkp`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript
open Common Common.Parameters

@[expose] public section

/-! ## Chains -/

/-- **The states a chain's permutations write** from `S`, the `k`-th taking the scalars `Ps[k]`. -/
def chainOuts (S : KeccakState) : List (List (E × ℕ)) → List KeccakState
  | [] => []
  | P :: Ps => (⟨S, P⟩ : Fs).perm :: chainOuts (⟨S, P⟩ : Fs).perm Ps

theorem chainOuts_length (S : KeccakState) : ∀ Ps, (chainOuts S Ps).length = Ps.length
  | [] => rfl
  | _ :: Ps => by simp [chainOuts, chainOuts_length _ Ps]

/-- The state after a chain: its last output, `S` for none. -/
def chainLast (S : KeccakState) (Ps : List (List (E × ℕ))) : KeccakState := (chainOuts S Ps).getLastD S

theorem chainOuts_append (S : KeccakState) : ∀ (A B : List (List (E × ℕ))),
    chainOuts S (A ++ B) = chainOuts S A ++ chainOuts (chainLast S A) B
  | [], B => rfl
  | P :: A, B => by
    have e : chainLast S (P :: A) = chainLast (⟨S, P⟩ : Fs).perm A := List.getLastD_cons ..
    rw [List.cons_append, chainOuts, chainOuts, chainOuts_append _ A B, e, List.cons_append]

theorem chainOuts_take (S : KeccakState) : ∀ (A : List (List (E × ℕ))) (n : ℕ),
    chainOuts S (A.take n) = (chainOuts S A).take n
  | [], _ => by simp [chainOuts]
  | _ :: _, 0 => rfl
  | P :: A, n + 1 => by
    rw [List.take_succ_cons, chainOuts, chainOuts, List.take_succ_cons, chainOuts_take _ A n]

/-! ## Messages -/

/-- **The blocks a message's permutations take**: each full block of four with more after it, then the rest. -/
def msgChunks {α : Type} : List α → List (List α)
  | a :: b :: e :: f :: g :: rest => [a, b, e, f] :: msgChunks (g :: rest)
  | ps => [ps]

theorem msgChunks_map {α β : Type} (f : α → β) : ∀ l : List α,
    msgChunks (l.map f) = (msgChunks l).map (·.map f)
  | a :: b :: e :: f' :: g :: rest => by
    simp only [List.map_cons, msgChunks]
    rw [← List.map_cons, msgChunks_map f (g :: rest)]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => rfl

/-- A full block with more after it is permuted before the rest is absorbed. -/
theorem absorbPairs_block (S : KeccakState) (a b e f g : E × ℕ) (rest : List (E × ℕ)) :
    (⟨S, []⟩ : Fs).absorbPairs (a :: b :: e :: f :: g :: rest) =
      (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).absorbPairs (g :: rest) := by
  have h4 : (⟨S, []⟩ : Fs).absorbPairs [a, b, e, f] = ⟨S, [a, b, e, f]⟩ := by
    rw [Fs.absorbPairs_short _ _ (by simp), List.nil_append]
  rw [show a :: b :: e :: f :: g :: rest = [a, b, e, f] ++ g :: rest from rfl, Fs.absorbPairs, List.foldl_append]
  change ((⟨S, []⟩ : Fs).absorbPairs [a, b, e, f]).absorbPairs (g :: rest) = _
  rw [h4]
  have h5 : (⟨S, [a, b, e, f]⟩ : Fs).absorb g.1 g.2 = (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).absorb g.1 g.2 := by
    unfold Fs.absorb
    have e1 : (⟨S, [a, b, e, f]⟩ : Fs).pend.length = rateScalars := rfl
    have e2 : ¬ (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).pend.length = rateScalars := by simp [rateScalars]
    simp only [e1, e2, ↓reduceIte]
    rfl
  simp only [Fs.absorbPairs, List.foldl_cons, h5]

/-- **The last state of a message's chain** is the message absorbed, then permuted. -/
theorem chainLast_msgChunks : ∀ (S : KeccakState) (ps : List (E × ℕ)),
    chainLast S (msgChunks ps) = ((⟨S, []⟩ : Fs).absorbPairs ps).perm
  | S, a :: b :: e :: f :: g :: rest => by
    rw [absorbPairs_block, ← chainLast_msgChunks _ (g :: rest)]
    simp only [chainLast, msgChunks, chainOuts]
    rw [List.getLastD_cons]
  | S, [] | S, [_] | S, [_, _] | S, [_, _, _] | S, [_, _, _, _] => by
    rw [Fs.absorbPairs_short _ _ (by simp), List.nil_append]
    rfl

theorem absorbAll_pairs (s : Fs) (xs : List E) (t : ℕ) : s.absorbAll xs t = s.absorbPairs (xs.map (·, t)) := by
  simp only [Fs.absorbAll, Fs.absorbPairs, List.foldl_map]

theorem absorbPairs_append (s : Fs) (A B : List (E × ℕ)) :
    s.absorbPairs (A ++ B) = (s.absorbPairs A).absorbPairs B := by
  simp only [Fs.absorbPairs, List.foldl_append]

/-! ## Rounds of a squeeze each -/

/-- The scalars of a round reading `g₁`, `g₂`. -/
def pair2 (m : E × E) : List (E × ℕ) := [(m.1, dsObserve), (m.2, dsObserve)]

/-- The scalars of a round reading `c₀`, `c₂`, `c₃`. -/
def tri3 (m : E × E × E) : List (E × ℕ) := [(m.1, dsObserve), (m.2.1, dsObserve), (m.2.2, dsObserve)]

/-! ## Words by position -/

/-- The word a list gives at position `i`: its first entry's. -/
def lkp (L : List (ℕ × E)) (i : ℕ) : Option E := (L.find? (·.1 == i)).map (·.2)

/-- **A list of words by position, before a default oracle.** -/
def overlay (L : List (ℕ × E)) (w : ℕ → E) (i : ℕ) : E := (lkp L i).getD (w i)

theorem lkp_append (A B : List (ℕ × E)) (i : ℕ) : lkp (A ++ B) i = (lkp A i).or (lkp B i) := by
  simp only [lkp, List.find?_append]
  cases A.find? (·.1 == i) <;> rfl

theorem lkp_none {L : List (ℕ × E)} {i : ℕ} (h : i ∉ L.map (·.1)) : lkp L i = none := by
  simp only [lkp, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro x hx he
  exact h (List.mem_map.mpr ⟨x, hx, he⟩)

theorem lkp_zip : ∀ {ks : List ℕ} {vs : List E}, ks.Nodup → ks.length = vs.length →
    ∀ k (h : k < ks.length), lkp (ks.zip vs) ks[k] = vs[k]?
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | a :: ks, v :: vs, hn, hl, 0, _ => by simp [lkp]
  | a :: ks, v :: vs, hn, hl, k + 1, h => by
    have hk : k < ks.length := by simpa using h
    have hne : (a == ks[k]) = false := beq_eq_false_iff_ne.mpr fun he => (List.nodup_cons.mp hn).1 (he ▸ List.getElem_mem _)
    have := lkp_zip (List.nodup_cons.mp hn).2 (by simpa using hl) k hk
    simp only [lkp, List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, List.getElem?_cons_succ,
      hne] at this ⊢
    exact this

end
end LeanVM.Guest.Functions.VerifySub
