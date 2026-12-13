/-
  Guest.Functions.Tables.Perms

  A sponge permutation's output run, read cell by cell: its first cell, its state cells, and a
  permutation continuing it or loading its state through a pointer.
-/

module

public import Guest.Functions.FiatShamir.Templates
public import Guest.Functions.Common.Sponge
import Guest.Functions.Common.Run

/-!
# Output runs

`vRun_drop8`: the cells `8 .. 12` of a run from `b`; `runOf_cell0`: a run's first cell is its
state's challenge; `perm_next`: a permutation reading a run's cells `8 .. 12` writes a run of the
sponge's next state; `perm_ptr`: the same from five words loaded through a pointer.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.KeccakHash Common.Transcript
open Common Common.Parameters

@[expose] public section

/-- The five cells from `8` of an output run. -/
theorem vRun_drop8 (b : ℕ) : (vRun b 13).drop 8 = vRun (b + 8) 5 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [vRun, Nat.add_assoc]

/-- An output run's first cell is its state's challenge. -/
theorem runOf_cell0 {σ : Val} {b : ℕ} {S : KeccakState} (h : RunOf σ (vRun b 13) S) :
    σ (.n b) = challengeOf S := by
  have e := h 0 (by omega)
  rw [show (⟨0, by omega⟩ : Fin 13) = 0 from rfl, cellsOfState_zero] at e
  simpa [vRun] using e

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
  rw [hk.2 c, List.map_append, permOf_append (by rw [List.length_map, hi])]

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

/-- `perm_next_of` from a block holding the atom. -/
theorem perm_next {rd : Reader} {σ : Val} {C : CallRel} {rate : List V} {o b z : ℕ}
    {S : KeccakState} {pend : List (E × ℕ)} (hr : rate.length = 8) (hrate : rate.map σ = rateOf pend)
    (hS : RunOf σ (vRun b 13) S) (hk : ∃ kret, Stmt.HoldsList C rd σ [permA (rate ++ vRun (b + 8) 5)
      (vRun o 13) z] True kret) : RunOf σ (vRun o 13) (⟨S, pend⟩ : Fs).perm := by
  obtain ⟨_, hk⟩ := hk
  exact perm_next_of hrate hS (permHolds_of (by simp [hr]) hk).1

/-- `perm_ptr_of` from a block holding the atom. -/
theorem perm_ptr {rd : Reader} {σ : Val} {C : CallRel} {rate : List V} {o c z : ℕ} {p : V}
    {S : KeccakState} {pend : List (E × ℕ)} (hr : rate.length = 8) (hrate : rate.map σ = rateOf pend)
    (hp : PtrOf rd (σ p) S) (hl : StLoadOk rd σ p c)
    (hk : ∃ kret, Stmt.HoldsList C rd σ [permA (rate ++ vRun c 5) (vRun o 13) z] True kret) :
    RunOf σ (vRun o 13) (⟨S, pend⟩ : Fs).perm := by
  obtain ⟨_, hk⟩ := hk
  exact perm_ptr_of hrate hp hl (permHolds_of (by simp [hr]) hk).1

end
end LeanVM.Guest.Functions.Tables
