/-
  LeanVM.Guest.B1.Tables.Perms

  A sponge permutation's output run, read cell by cell: its first cell, its state cells, and a
  permutation continuing it or loading its state through a pointer.
-/

module

public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Common.Sponge
import LeanVM.Guest.B1.Common.Run

/-!
# Output runs

`vRun_drop8`: the cells `8 .. 12` of a run from `b`; `runOf_challenge`: a run's first two cells
give its state's challenge (`challenge_from_state`); `perm_next`: a permutation reading a run's cells `8 .. 12` writes a run of the
sponge's next state; `perm_ptr`: the same from five words loaded through a pointer.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The five cells from `8` of an output run. -/
theorem vRun_drop8 (b : ℕ) : (vRun b 13).drop 8 = vRun (b + 8) 5 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [vRun, Nat.add_assoc]

/-- An output run's first two cells. -/
theorem runOf_cells01 {σ : Val} {b : ℕ} {S : KeccakState} (h : RunOf σ (vRun b 13) S) :
    σ (.n b) = cellsOfState S false 0 ∧ σ (.n (b + 1)) = cellsOfState S false 1 :=
  ⟨by simpa [vRun] using h 0 (by omega), by simpa [vRun] using h 1 (by omega)⟩

/-- **An output run's challenge** (`challenge_from_state` on its first two cells): its state's. -/
theorem runOf_challenge {σ : Val} {b c : ℕ} {S : KeccakState} (h : RunOf σ (vRun b 13) S)
    (hc : ChallengeOk σ (.n b) (.n (b + 1)) c) : σ (.n (c + 2)) = challengeOf S :=
  challengeT_value hc (runOf_cells01 h).1 (runOf_cells01 h).2

/-- What a sponge permutation's atom (`permA ins (vRun o 13) z`) gives: its output run holds the
cells of `permOf` of the thirteen words it reads. -/
def PermHolds (σ : Val) (ins : List V) (o : ℕ) : Prop :=
  ∀ c : Fin 13, σ ((vRun o 13)[c.val]'(by simp)) = cellsOfState (permOf (ins.map σ)) false c

/-- The atom's fact, from a block holding it. -/
theorem permHolds_of {rd : Reader} {σ : Val} {C : CallRel} {ins : List V} {o z : ℕ}
    (hi : ins.length = 13) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ [permA ins (vRun o 13) z] next kret) : PermHolds σ ins o ∧ next := by
  simp only [permA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨hk, hn⟩ := h
  rw [holds_keccak_fs (by simp [hi, zeroSlots]) (by simp)] at hk
  refine ⟨fun c ↦ ?_, hn⟩
  rw [hk.2.2 c, List.map_append, permOf_append (by rw [List.length_map, hi])]

/-- **A permutation continuing an output run**: on the rate of the scalars `pend` waiting and the
cells `8 .. 12` of a run of `S`, its output run is a run of the sponge's next state. -/
theorem perm_next_of {σ : Val} {rate : List V} {o b : ℕ} {S : KeccakState} {pend : List (E × ℕ)}
    (hrate : rate.map σ = rateOf pend) (hS : RunOf σ (vRun b 13) S)
    (hk : PermHolds σ (rate ++ vRun (b + 8) 5) o) : RunOf σ (vRun o 13) (⟨S, pend⟩ : Fs).perm := by
  refine permA_carried (by simp) ?_ hk
  rw [List.map_append, hrate, ← vRun_drop8, hS.cap_eq (by simp)]

/-- **A permutation from a pointer**: on the rate of the scalars `pend` waiting and the five words
loaded through a pointer naming `S`, its output run is a run of the sponge's next state. -/
theorem perm_ptr_of {rd : Reader} {σ : Val} {rate : List V} {o c : ℕ} {p : V} {S : KeccakState}
    {pend : List (E × ℕ)} (hrate : rate.map σ = rateOf pend) (hp : PtrOf rd (σ p) S)
    (hl : StLoadOk rd σ p c) (hk : PermHolds σ (rate ++ vRun c 5) o) :
    RunOf σ (vRun o 13) (⟨S, pend⟩ : Fs).perm := by
  refine permA_carried (by simp) ?_ hk
  rw [List.map_append, hrate, stLoadT_capOf hl hp]

/-- **The words a sponge permutation's atom reads are `KECCAK` cells**: their top limbs are zero. -/
theorem permLimbs_of {rd : Reader} {σ : Val} {C : CallRel} {ins : List V} {o z : ℕ}
    (hi : ins.length = 13) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ [permA ins (vRun o 13) z] next kret) :
    ∀ v ∈ ins, (σ v).limb 2 = 0 := by
  simp only [permA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨hk, -⟩ := h
  rw [holds_keccak_fs (by simp [hi, zeroSlots]) (by simp)] at hk
  intro v hv
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
  have := hk.1 ⟨i, by omega⟩
  rwa [List.getElem_append_left hi'] at this

/-- `perm_next_of` from a block holding the atom, the rate's words given its cells' zero top
limbs. -/
theorem perm_next {rd : Reader} {σ : Val} {C : CallRel} {rate : List V} {o b z : ℕ}
    {S : KeccakState} {pend : List (E × ℕ)} (hr : rate.length = 8)
    (hrate : (∀ v ∈ rate, (σ v).limb 2 = 0) → rate.map σ = rateOf pend)
    (hS : RunOf σ (vRun b 13) S) (hk : ∃ kret, Stmt.HoldsList C rd σ [permA (rate ++ vRun (b + 8) 5)
      (vRun o 13) z] True kret) : RunOf σ (vRun o 13) (⟨S, pend⟩ : Fs).perm := by
  obtain ⟨_, hk⟩ := hk
  have hz := permLimbs_of (by simp [hr]) hk
  exact perm_next_of (hrate fun v hv ↦ hz v (List.mem_append_left _ hv)) hS
    (permHolds_of (by simp [hr]) hk).1

/-- `perm_ptr_of` from a block holding the atom, the rate's words given its cells' zero top
limbs. -/
theorem perm_ptr {rd : Reader} {σ : Val} {C : CallRel} {rate : List V} {o c z : ℕ} {p : V}
    {S : KeccakState} {pend : List (E × ℕ)} (hr : rate.length = 8)
    (hrate : (∀ v ∈ rate, (σ v).limb 2 = 0) → rate.map σ = rateOf pend)
    (hp : PtrOf rd (σ p) S) (hl : StLoadOk rd σ p c)
    (hk : ∃ kret, Stmt.HoldsList C rd σ [permA (rate ++ vRun c 5) (vRun o 13) z] True kret) :
    RunOf σ (vRun o 13) (⟨S, pend⟩ : Fs).perm := by
  obtain ⟨_, hk⟩ := hk
  have hz := permLimbs_of (by simp [hr]) hk
  exact perm_ptr_of (hrate fun v hv ↦ hz v (List.mem_append_left _ hv)) hp hl
    (permHolds_of (by simp [hr]) hk).1

end
end LeanVM.Guest.B1.Tables
