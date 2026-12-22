/-
  LeanVM.Guest.B1.Digest.RecRef

  A chain record: the thirteen cells of a sponge state in memory, as commands and as a meaning.
-/

module

public import LeanVM.Guest.B1.Digest.ChainRef
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Ref.Link
import Mathlib.Data.List.GetD

/-!
# Chain records

A claim list's hash carries its sponge state between frames through heap records of
`KECCAK_STATE` cells, from the zero state (`zero_state`): a frame reads the record before it
(`state=st[0:KECCAK_STATE]`), and writes the state its last block wrote into the next one.

* `RecAt rd p ws`: the record at `p` holds the thirteen words `ws`;
* `zeroRec`: the zero state's thirteen words, which `zero_state` writes (`zeroLoads`);
* `RecState rd p S`: the record at `p` holds the cells of the state `S` (`stateCells`);
* `recLoads st p o`: the record's cells read from offset `o` into the names `st c` (or a written
  state's names stored there), `recTms st` those names; `recLoads_iff` is their meaning.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The record at `p` holds the state words `ws`**: `KECCAK_STATE` words from `p`. -/
def RecAt (rd : Reader) (p : E) (ws : List E) : Prop := ws.length = keccakState ∧ ReadsAt rd p ws

/-- A record holds one state. -/
theorem RecAt.unique {rd : Reader} {p : E} {ws ws' : List E} (h : RecAt rd p ws) (h' : RecAt rd p ws') :
    ws = ws' :=
  readsAt_unique h.2 h'.2 (h.1.trans h'.1.symm)

/-- **The record at `p` holds the state `S`**: its cells in the even layout. -/
def RecState (rd : Reader) (p : E) (S : KeccakState) : Prop := RecAt rd p (stateCells S)

/-- Thirteen words holding the state `S` are its cells. -/
theorem InitR.eq_stateCells {ws : List E} {S : KeccakState} (hl : ws.length = keccakState)
    (h : InitR ws S) : ws = Digest.stateCells S := by
  refine List.ext_getElem (by rw [hl, length_stateCells]) fun i h1 h2 => ?_
  have hi : i < 13 := by rw [length_stateCells] at h2; exact h2
  have := h ⟨i, hi⟩
  rw [List.getD_eq_getElem _ _ h1] at this
  rw [this]
  simp only [Digest.stateCells, List.getElem_ofFn]

/-- A record holding `S` continues `S`. -/
theorem RecState.initR {rd : Reader} {p : E} {S : KeccakState} {ws : List E} (hS : RecState rd p S)
    (h : RecAt rd p ws) : InitR ws S := by
  rw [h.unique hS]
  exact InitR.stateCells S

/-- The zero state's thirteen words. -/
abbrev zeroRec : List E := List.replicate keccakState 0

/-- Thirteen zero words hold the zero state. -/
theorem InitR.zeroRec : InitR zeroRec zeroState := fun c => by
  rw [cellsOfState_zero]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show c.val < keccakState from c.isLt,
    ite_true, Option.getD_some]

variable {X : Type} {rd : Reader}

/-- The thirteen names `st c` of a state. -/
def recTms (st : ℕ → X) : List (Tm X) := (List.range keccakState).map fun c => .v (st c)

/-- A record's cells through `p` from offset `o`, as the names `st c`: read, or stored. -/
def recLoads (st : ℕ → X) (p : Tm X) (o : ℕ) : List (Cmd X) :=
  unroll 0 keccakState fun c => [.load (.v (st c)) p (o + c)]

theorem recTms_eval (ρ : X → E) (st : ℕ → X) :
    (recTms st).map (Tm.eval ρ) = (List.range keccakState).map fun c => ρ (st c) := by
  simp [recTms, Tm.eval]

/-- **A record's loads**: the record at `p · g^o` holds the names' words. -/
theorem recLoads_iff (ρ : X → E) (st : ℕ → X) (p : Tm X) (o : ℕ) :
    Cmd.SatList rd ρ (recLoads st p o) ↔ RecAt rd (p.eval ρ * gen ^ o) ((recTms st).map (Tm.eval ρ)) := by
  rw [recLoads, Cmd.satList_unroll, RecAt, recTms_eval]
  simp only [List.length_map, List.length_range, true_and, ReadsAt, List.getElem_map,
    List.getElem_range, loadHolds_mul_gen_pow, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    Tm.eval, Nat.zero_le, true_implies]

/-- A record's words, as the names' words. -/
theorem recTms_of {ρ : X → E} {st : ℕ → X} {ws : List E} (hl : ws.length = keccakState)
    (h : ∀ c, ρ (st c) = ws.getD c 0) : (recTms st).map (Tm.eval ρ) = ws := by
  rw [recTms_eval]
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- `assert_in_k` on entry `j`'s last cell, named `cell`, at a leanPCS statement's cells: the padding check of
`child_claims` and `child_claims_mono`. No command at another entry size. -/
def padCmds (cell : ℕ → X) (nc j : ℕ) : List (Cmd X) :=
  if nc = pcsCells then [.inK (.v (cell (nc * j + (nc - 1)))) (.v (cell (nc * j + (nc - 1))))] else []

/-- **The padding check**: the entry's last cell is in `K`. -/
theorem padCmds_iff (ρ : X → E) (cell : ℕ → X) (nc j : ℕ) :
    Cmd.SatList rd ρ (padCmds cell nc j) ↔ (nc = pcsCells → IsInK (ρ (cell (nc * j + (nc - 1))))) := by
  unfold padCmds
  split
  · rename_i h
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, and_self, h, forall_const]
  · rename_i h
    simp only [Cmd.satList_nil, h, false_imp_iff]

/-- The padding check calls no function. -/
theorem padCmds_callsOk {C : CallRel} (cell : ℕ → X) (nc j : ℕ) : Cmd.CallsOk C rd (padCmds cell nc j) := by
  unfold padCmds
  split
  · exact ⟨trivial, trivial⟩
  · trivial

/-- A record at `p · g^0` is the record at `p`. -/
theorem recAt_zero {p : E} {ws : List E} : RecAt rd (p * gen ^ 0) ws ↔ RecAt rd p ws := by
  rw [pow_zero, mul_one]

/-- `zero_state(chain)`: the record's cells written zero. -/
def zeroLoads (p : Tm X) : List (Cmd X) :=
  unroll 0 keccakState fun c => [.load (.const 0) p c]

/-- **`zero_state`'s loads**: the record at `p` holds the zero state. -/
theorem zeroLoads_iff (ρ : X → E) (p : Tm X) : Cmd.SatList rd ρ (zeroLoads p) ↔ RecAt rd (p.eval ρ) zeroRec := by
  rw [zeroLoads, Cmd.satList_unroll, RecAt]
  simp only [List.length_replicate, true_and, ReadsAt, List.getElem_replicate, Cmd.satList_cons,
    Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, Nat.zero_le, true_implies]

end
end LeanVM.Guest.B1.Digest
