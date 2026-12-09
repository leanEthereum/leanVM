/-
  LeanVM.Protocol.Compile.Rom.Chain

  Without failure, a duplex's permutation input is first logged after the entry whose answer the
  sponge holds.
-/

module

public import LeanVM.Protocol.Compile.Rom.Extract

/-!
# One link of the replay's chain

A permutation input carries the capacity of the state the sponge holds, the answer of the
permutation before it, when at most four scalars wait. Without failure, a permutation entry whose
answer's capacity an input carries comes before the input's entry (`lt_of_cap`), so a duplex's input
is first logged past the entry whose answer the sponge holds (`chain_step`, `duplex_chain`).
`EndToEnd.Sound.ReplayUpTo` chains these links along a replay.

* `OutAt ℓ i u`: `u` is the answer of the permutation entry `i`.
* `FirstAt ℓ j x`: the entry `j` is the first to answer `x`.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/-- The state `u` is the answer of the permutation entry `i` of the log. -/
def OutAt (ℓ : Log) (i : ℕ) (u : KeccakState) : Prop :=
  ∃ (hi : i < ℓ.length) (x : KeccakState), ℓ[i] = .inr (x, u)

/-- The entry `j` of the log is the first to answer the permutation input `x`. -/
def FirstAt (ℓ : Log) (j : ℕ) (x : KeccakState) : Prop :=
  ∃ (hj : j < ℓ.length) (v : KeccakState), ℓ[j] = .inr (x, v) ∧ lookF (ℓ.take j) x = none

/-- A first answer at `j` is the log's answer in every prefix past `j`. -/
theorem FirstAt.lookF_take {ℓ : Log} {j : ℕ} {x : KeccakState} (h : FirstAt ℓ j x) {m : ℕ}
    (hm : j < m) : lookF (ℓ.take m) x = lookF ℓ x := by
  obtain ⟨hj, v, hej, hn⟩ := h
  have h1 : lookF ℓ x = some v := (lookF_eq_some_iff ℓ x v).mpr ⟨j, hj, hej, hn⟩
  rw [h1, lookF_eq_some_iff]
  exact ⟨j, by simp; omega, by simpa using hej, by rwa [List.take_take, min_eq_left hm.le]⟩

variable {X : Type} {σ : Seeds X} {ℓ : Log}

/-- **One link of the chain**: without failure, an input carrying the capacity of the answer of
the entry `i` is first answered past `i`. -/
theorem chain_step (hf : ¬ Fail σ ℓ) {i : ℕ} {u t v : KeccakState} (hu : OutAt ℓ i u)
    (hc : capOf t = capOf u) (ht : lookF ℓ t = some v) :
    ∃ j, i < j ∧ FirstAt ℓ j t ∧ OutAt ℓ j v := by
  obtain ⟨j, hj, hej, hn⟩ := (lookF_eq_some_iff ℓ t v).mp ht
  obtain ⟨hi, x, hei⟩ := hu
  exact ⟨j, lt_of_cap hf hi hj hei hej hc, ⟨hj, v, hej, hn⟩, ⟨hj, t, hej⟩⟩

theorem duplex_chain (hf : ¬ Fail σ ℓ) {i : ℕ} {sp sp' : Sponge} (hs : OutAt ℓ i sp.state)
    (hp : sp.pending.length ≤ 4) (h : duplex (m := Option) (lookF ℓ) sp = some sp') :
    ∃ j, i < j ∧ FirstAt ℓ j (duplexInput sp) ∧ OutAt ℓ j sp'.state := by
  simp only [duplex, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨st, hst, rfl⟩ := h
  exact chain_step hf hs (capOf_duplexInput sp hp) hst

end
end LeanVM.Protocol.Compile.Rom
