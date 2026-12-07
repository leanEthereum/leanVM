/-
  Rv64mc.Proof.Whir.Mem

  What `rv_auto` leaves of a function that writes a caller's object (an `sret` slot, `Spec.Whir.SretOut`): its
  own stack slots and the words of an owned object are apart (`owned_ne_slot`), so loads pass the other's stores;
  a store into the owned slot keeps the frame with that `out` and the static data (`sret_store`); and the frame of
  the function's own stores and calls, weakened to that `out` (`frame_own`).
-/

import Rv64mc.Core.Repr
import Rv64mc.Tactic.Frame

/-- **Loads of an owned object past the function's own stack stores**: every `(N.setMem (top + c) v).getMem a` with
    `a` a word of the object `ho` names rewritten to `N.getMem a`, in the goal and every hypothesis. -/
macro "owned_loads" ho:term:max hnx:term:max hstk:term:max : tactic => `(tactic|
  simp (disch := first
    | (apply Rv64mc.Proof.Whir.slot_ne; decide)
    | (apply Rv64mc.Proof.Whir.owned_ne_slot' $ho $hnx _ $hstk <;>
        first | decide | (simp only [BitVec.toNat_ofNat]; omega))
    | (apply Rv64mc.Proof.Whir.owned_ne_slot0' $ho $hnx _ $hstk <;>
        first | decide | (simp only [BitVec.toNat_ofNat]; omega)))
    only [RiscvZkvm.Rv64.MachineState.getMem_setMem_ne] at *)

/-- **An object below the stack is kept by the function's own stack stores**: `Keeps m M a n` for `M` a chain of
    stores into the stack from `m`, from `hb : a.toNat + n ≤ env.stackLimit.toNat` and the stack bound `hstk`. -/
macro "keeps_stack" hb:term:max hstk:term:max : tactic => `(tactic| (
  repeat (refine Rv64mc.Keeps.trans ?_ (Rv64mc.Proof.Whir.keeps_slot $hb ?_))
  · exact Rv64mc.Proof.Whir.keeps_refl
  all_goals exact Rv64mc.Proof.Whir.slot_ge' $hstk (by simp only [BitVec.toNat_ofNat]; omega)))

/-- **A live object stays live across the function's own stack stores.** -/
macro "live_stack" hl:term:max hstk:term:max : tactic => `(tactic| (
  repeat (refine Rv64mc.Proof.Whir.live_setMem_stack ?_ ?_)
  · exact $hl
  all_goals exact Rv64mc.Proof.Whir.slot_ge' $hstk (by simp only [BitVec.toNat_ofNat]; omega)))

/-- **An owned object is kept by the function's own stack stores**: `Keeps m M a n` for `M` a chain of stores into
    the stack from `m`. -/
macro "keeps_stack_owned" ho:term:max hnx:term:max hstk:term:max : tactic => `(tactic| (
  repeat (refine Rv64mc.Keeps.trans ?_ (Rv64mc.Proof.Whir.keeps_slot_owned $ho $hnx $hstk ?_ ?_))
  · exact Rv64mc.Proof.Whir.keeps_refl
  all_goals first | decide | (simp only [BitVec.toNat_ofNat]; omega)))

namespace Rv64mc.Proof.Whir

open RiscvZkvm.Rv64

variable {env : Env}

/-- A prefix of an `E` slice. -/
theorem EListAt.take {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) (k : Nat) :
    EListAt m a (es.take k) :=
  ⟨by have := h.1; simp only [List.length_take]; have : min k es.length ≤ es.length := Nat.min_le_right _ _;
      simp only [Gen.Layouts.E.byteSize] at *; omega,
    fun j hj => by
      simp only [List.length_take] at hj
      simpa using h.2 j (by omega)⟩

end Rv64mc.Proof.Whir

/-- **The frame of the function's own stack stores**: `env.Frame top Tactic.F m M` for `M` a chain of stores into
    the stack from `m`. -/
macro "frame_stack" hnx:term:max hstk:term:max : tactic => `(tactic| (
  repeat (refine Rv64mc.Tactic.frame_store ?_ ?_ ?_)
  · exact Rv64mc.Tactic.frame_refl $hnx
  all_goals first
    | exact Rv64mc.Proof.Whir.slot_ge' $hstk (by simp only [BitVec.toNat_ofNat]; omega)
    | exact Rv64mc.Proof.Whir.slot_lt' $hstk (by simp only [BitVec.toNat_ofNat]; omega) (by decide)))
