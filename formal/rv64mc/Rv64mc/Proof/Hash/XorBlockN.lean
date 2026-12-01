/-
  Rv64mc.Proof.Hash.XorBlockN

  `verifier::hash::xor_block` keeps its corrected contract and `NEXT` (`Spec.Hash.XorBlock.specRN`): `XorBlock`'s
  proof, whose 18 stores (the saved `s0` below the stack pointer, the 17 lanes of the owned state) are apart from
  `NEXT`'s address, so `NEXT` is read through them unchanged (`Env.next_setMem_ne`, `Env.next_setMem_stack`).

  ## Main results

  * `ok_sealed`, `ok`
-/

import Rv64mc.Proof.Hash.XorBlock
import Rv64mc.Proof.Runtime.KeepsNext
import Rv64mc.Tactic.Sym
import Rv64mc.Tactic.Heap

namespace Rv64mc.Proof.Hash.XorBlockN

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash Rv64mc.Spec.Hash.XorBlock
open Rv64mc.Gen.Verifier.Hash.XorBlock (Link tmpl)

/-- `XorBlock.Post` with `NEXT` kept, sealed from the executor's closer. -/
@[irreducible] def SPost (env : Env) (ws : List Word) (bs : List (BitVec 8)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  WithNext env (XorBlock.Post ws bs) regs m r' m'

-- the default recursion depth is too small for the block's byte loads
set_option maxRecDepth 2000 in
set_option rv_sym.heap true in
/-- `xor_block` to `SPost`: `rv_auto` to the return, whose frame, static data and lanes are closed here. -/
theorem ok_sealed (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 16 ≤ need) (ws : List Word) (bs : List (BitVec 8)) :
    Holds env p i need (PreR env ws bs) (SPost env ws bs) XorBlock.Out := by
  rv_auto hp stop [859]
  have hlim : env.stackLimit.toNat ≤ top.toNat := Nat.le_trans (Nat.le_add_right _ _) hpre_3
  have hO : env.Owned m top (regs .x10) stateBytes := ⟨hpre_2 ▸ hpre_8, hpre_9⟩
  have hin : ∀ c : Word, c.toNat + 8 ≤ stateBytes → InRange (regs .x10) stateBytes (regs .x10 + c) :=
    fun c hc => by
      simp only [stateBytes] at hc hpre_9 ⊢; unfold InRange; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have hin0 : InRange (regs .x10) stateBytes (regs .x10) := ⟨BitVec.le_refl _, by simp [stateBytes]⟩
  have hout : ∀ a, InRange (regs .x10) stateBytes a →
      a ≠ env.nextAddr ∧ (a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat) :=
    fun a ha => ⟨hO.not_next hpre_5 hlim ha, hO.not_static hpre_5 hlim ha⟩
  have hslo : env.stackLimit.toNat ≤ (top + 18446744073709551608#64).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hshi : (top + 18446744073709551608#64).toNat < top.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Tactic.step_ret hp (by rfl) rfl rfl (hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩, ?_, ?_, ?_⟩)
  · iterate 17 refine Tactic.frame_out ?_ ?_ (hout _ ?_).1
    refine Tactic.frame_slot (Env.Frame.refl hpre_5) hslo hshi
    all_goals first | exact hin0 | exact hin _ (by decide)
  · iterate 17 refine Tactic.static_store ?_ (hout _ ?_).2
    refine Env.static_setMem_stack hpre_4 hslo
    all_goals first | exact hin0 | exact hin _ (by decide)
  · unfold SPost WithNext
    refine ⟨?_, ?_⟩
    rotate_left
    · iterate 17 (refine (Env.next_setMem_ne (hout _ ?_).1).trans ?_; rotate_left)
      refine Env.next_setMem_stack hslo
      all_goals first | exact hin0 | exact hin _ (by decide)
    unfold XorBlock.Post
    refine ⟨by rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, hpre_6]; simpa [stateBytes] using hpre_9,
      fun k hk => ?_⟩
    rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, hpre_6] at hk
    have hw : ∀ k (h : k < 25), m.getMem (regs .x10 + BitVec.ofNat 64 (8 * k)) = ws[k]'(hpre_6 ▸ h) :=
      fun k h => hpre_7.2 k _
    have hb : ∀ k (h : k < 136), m.getByte (regs .x11 + BitVec.ofNat 64 k) = bs[k]'(hpre_10 ▸ h) :=
      fun k h => hpre_11.2 k _
    rw [Proof.Hash.XorBlockLanes.getElem_xorBlockRust _ _ (by omega)]
    have hwk := hw k hk
    simp only [rate] at hpre_10
    by_cases h17 : k < 17
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h17), Proof.Hash.XorBlockLanes.take_drop_eight _ _ (by omega), hwk.symm,
        (hb (8 * k) (by omega)).symm, (hb (8 * k + 1) (by omega)).symm, (hb (8 * k + 2) (by omega)).symm,
        (hb (8 * k + 3) (by omega)).symm, (hb (8 * k + 4) (by omega)).symm, (hb (8 * k + 5) (by omega)).symm,
        (hb (8 * k + 6) (by omega)).symm, (hb (8 * k + 7) (by omega)).symm]
      clear hw hb hwk
      interval_cases k
      all_goals
        simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero]
        rv_mem
        rw [Proof.Hash.XorBlockLanes.asm8]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h17), hwk.symm]
      clear hw hb hwk
      interval_cases k
      all_goals
        simp only [Nat.reduceMul]
        rv_mem
        rfl

/-- **`xor_block` keeps its corrected contract and `NEXT`.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 16 ≤ need) : specRN env p i need := fun ws bs =>
  Holds.mono (ok_sealed env p i L hp hn ws bs) (fun _ _ h => h) (fun _ _ _ _ _ h => by unfold SPost at h; exact h)
    fun _ _ _ _ h => h

end Rv64mc.Proof.Hash.XorBlockN

/-- info: 'Rv64mc.Proof.Hash.XorBlockN.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Hash.XorBlockN.ok
