/-
  Rv64mc.Proof.MainW.PhBase

  What the parts `S93W`, `SPhW`, `SPeW` share: the public input's bytes (`HdW`'s second half, at `sp + 0x98`) kept by
  a memory that keeps their four doublewords (`hdW_keep`) or by a store elsewhere (`hdW_store`), and
  `try_allocate_in`'s `Ok` as the executor states it, for no bytes (`ta_zero`) or some (`ta_pos`).

  ## Main results

  * `hdW_keep`, `hdW_store`, `ta_zero`, `ta_pos`
-/

import Rv64mc.Proof.MainW.Content

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
  LeanVM.Protocol.Compile

variable {env : Env}

/-- **`HdW` kept** by a memory that keeps the public input's `32` bytes at `sp + 0x98`. -/
theorem hdW_keep {top : Word} {M0 M X : MachineState} {bc : List K} {pi : Digest}
    (h : HdW env top M0 M bc pi) (ht : 416 ≤ top.toNat)
    (hal : top.toNat % 16 = 0)
    (hk : ∀ c : Word, top.toNat - 264 ≤ c.toNat → c.toNat < top.toNat - 232 → X.getMem c = M.getMem c) :
    HdW env top M0 X bc pi := by
  obtain ⟨h1, hl, hb⟩ := h
  have ea : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨h1, hl, hb.keep fun k hk' => getByte_congr (hk _ ?_ ?_)⟩ <;>
  · rw [hl] at hk'
    simp only [Layouts.Digest.byteSize] at hk'
    rw [toNat_alignToDword, toNat_add_ofNat (a := top + 18446744073709551352#64) (k := k) (by rw [ea]; omega), ea]
    omega

/-- **`HdW` kept by a store** apart from the public input's `32` bytes. -/
theorem hdW_store {top : Word} {M0 X : MachineState} {bc : List K} {pi : Digest} {b v : Word}
    (h : HdW env top M0 X bc pi) (ht : 416 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hb : b.toNat + 8 ≤ top.toNat - 264 ∨ top.toNat - 232 ≤ b.toNat) :
    HdW env top M0 (X.setMem b v) bc pi :=
  hdW_keep h ht hal fun _ h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- `try_allocate_in`'s `Ok` for no elements: capacity `0`, the dangling pointer `8`. -/
theorem ta_zero {B X : MachineState} {o c s : Word}
    (hp : X.getMem (taTagAt o) = 0#64 → c.toNat * s.toNat < 2 ^ 63 ∧
      ((c.toNat * s.toNat = 0 ∧ X.getMem (taCapAt o) = 0#64 ∧ X.getMem (taPtrAt o) = 8#64) ∨
        (c.toNat * s.toNat ≠ 0 ∧ X.getMem (taCapAt o) = c ∧
          env.Fresh B X (X.getMem (taPtrAt o)) (c.toNat * s.toNat) ∧ (X.getMem (taPtrAt o)).toNat % 8 = 0)))
    (ht : X.getMem o = 0#64) (hc : c = 0#64) : X.getMem (o + 8#64) = 0#64 ∧ X.getMem (o + 16#64) = 8#64 := by
  rcases (hp ht).2 with ⟨-, h1, h2⟩ | ⟨h0, -⟩
  · exact ⟨h1, h2⟩
  · subst hc; simp at h0

/-- `try_allocate_in`'s `Ok` for `c ≠ 0` elements of `s ≠ 0` bytes: capacity `c`, a fresh aligned block. -/
theorem ta_pos {B X : MachineState} {o c s : Word}
    (hp : X.getMem (taTagAt o) = 0#64 → c.toNat * s.toNat < 2 ^ 63 ∧
      ((c.toNat * s.toNat = 0 ∧ X.getMem (taCapAt o) = 0#64 ∧ X.getMem (taPtrAt o) = 8#64) ∨
        (c.toNat * s.toNat ≠ 0 ∧ X.getMem (taCapAt o) = c ∧
          env.Fresh B X (X.getMem (taPtrAt o)) (c.toNat * s.toNat) ∧ (X.getMem (taPtrAt o)).toNat % 8 = 0)))
    (ht : X.getMem o = 0#64) (hc : c ≠ 0#64) (hs : s.toNat ≠ 0) :
    X.getMem (o + 8#64) = c ∧ c.toNat * s.toNat < 2 ^ 63 ∧ (env.next B).toNat ≤ (X.getMem (o + 16#64)).toNat ∧
      (X.getMem (o + 16#64)).toNat + c.toNat * s.toNat ≤ (env.next X).toNat ∧ (X.getMem (o + 16#64)).toNat % 8 = 0 := by
  obtain ⟨hlt, h⟩ := hp ht
  rcases h with ⟨h0, -⟩ | ⟨-, h1, ⟨f1, f2⟩, h3⟩
  · have : c.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    exact absurd h0 (Nat.mul_ne_zero this hs)
  · exact ⟨h1, hlt, f1, f2, h3⟩

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.hdW_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.hdW_keep

/-- info: 'Rv64mc.Proof.MainW.hdW_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.hdW_store

/-- info: 'Rv64mc.Proof.MainW.ta_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.ta_zero

/-- info: 'Rv64mc.Proof.MainW.ta_pos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.ta_pos
