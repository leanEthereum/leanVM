/-
  Rv64mc.Proof.Hash.KeccakF.Rounds

  `keccak_f`'s state after `k` of the `24` rounds left (`stAt`): its length (`length_stAt`), a round from `k` to
  `k - 1` (`stAt_pred`), the input at `24` and `Model.keccakFRust` at `0` (`stAt_24`, `stAt_0`); and the round
  constants' copy in the frame (`RCAt`).

  ## Main definitions

  * `stAt`, `RCAt`

  ## Main results

  * `length_foldl_round`, `length_stAt`, `stAt_pred`, `stAt_24`, `stAt_0`
-/

import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Proof.Hash.KeccakF.Round

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT

/-- The state with `k` of the `24` rounds left. -/
def stAt (ws : List Word) (k : Nat) : List Word := (Model.keccakRCRust.take (24 - k)).foldl Model.keccakRoundRust ws

attribute [local irreducible] Model.keccakRoundRust in
theorem length_foldl_round (rcs : List Word) {a : List Word} (ha : a.length = 25) :
    (rcs.foldl Model.keccakRoundRust a).length = 25 := by
  induction rcs generalizing a with
  | nil => exact ha
  | cons rc rcs ih => rw [List.foldl_cons]; exact ih (length_round ha rc)

theorem length_stAt {ws : List Word} (h : ws.length = 25) (k : Nat) : (stAt ws k).length = 25 :=
  length_foldl_round _ h

attribute [local irreducible] Model.keccakRoundRust in
/-- A round from `k` rounds left to `k - 1`. -/
theorem stAt_pred (ws : List Word) {k : Nat} (h0 : 0 < k) (h24 : k ≤ 24) :
    stAt ws (k - 1) = Model.keccakRoundRust (stAt ws k) (Model.keccakRCRust.getD (24 - k) 0) := by
  have e : 24 - (k - 1) = (24 - k) + 1 := by omega
  have hl : (24 - k) < Model.keccakRCRust.length := by simp only [Model.keccakRCRust, List.length_cons]; omega
  unfold stAt
  rw [e, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.toList_some, List.foldl_cons, List.foldl_nil, Option.getD_some]

theorem stAt_24 (ws : List Word) : stAt ws 24 = ws := rfl

theorem stAt_0 (ws : List Word) : stAt ws 0 = Model.keccakFRust ws := rfl

/-- The round constants' copy at `sp + 0xa0`. -/
def RCAt (top : Word) (M : MachineState) : Prop :=
  ∀ c < 24, M.getMem (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)) = Model.keccakRCRust.getD c 0

end Rv64mc.Proof.Hash.KeccakF
