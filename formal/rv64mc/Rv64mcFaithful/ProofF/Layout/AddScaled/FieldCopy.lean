/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.FieldCopy

  **Copied from track F, flagged for reconciliation**: `ProofF/Shared/Lemmas/FieldBlocks.lean` (`reduce64`,
  `reduce_eq_reduce64`, `hi128_clmul_shr63`, `shr_shr_zero`, `eMul_eq_halves`, `eMul_eq_halves'`, the tactic
  `field_norm`) and `keepAbove` (`ProofF/Shared/Lemmas/Exec.lean`), on `formal/rv64mc-faithful-wf1` (`88747d58a`),
  not yet in this wave's base. Verbatim but for the namespace (`Rv64mc.ProofF.Layout.AddScaled.FC`, so that the
  merge sees no clash) and the tactic's name (`field_normL`). At the merge the lead deletes this module and
  points `Update.lean` at the shared ones.
-/

import Rv64mc.Proof.Field.U128
import Rv64mc.CoreH.HoldsT

namespace Rv64mc.ProofF.Layout.AddScaled.FC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field

/-- **`Model.reduce` on a product's low and high words.** -/
def reduce64 (l h : BitVec 64) : BitVec 64 :=
  let v := h ^^^ ((h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60))
  l ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)

theorem reduce_eq_reduce64 (p : BitVec 128) : Model.reduce p = reduce64 (lo128 p) (hi128 p) := rfl

/-- **A carry-less product's high word has its top bit clear.** -/
theorem hi128_clmul_shr63 (a b : BitVec 64) : hi128 (Model.clmul a b) >>> 63 = 0#64 := by
  rw [Model.clmul, hi128_join, ← BitVec.shiftRight_add]
  exact BitVec.ushiftRight_eq_zero (by decide)

/-- Two right shifts past the width. -/
theorem shr_shr_zero (x : BitVec 64) {a b : Nat} (h : 64 ≤ a + b) : x >>> a >>> b = 0#64 := by
  rw [← BitVec.shiftRight_add]
  exact BitVec.ushiftRight_eq_zero h

/-- **`Model.eMul` on the words of its three carry-less products.** -/
theorem eMul_eq_halves (a b : Model.Limbs) : Model.eMul a b =
    (reduce64 (lo128 (Model.clmul a.1 b.1) ^^^ lo128 (Model.clmul a.2 b.2))
        (hi128 (Model.clmul a.1 b.1) ^^^ hi128 (Model.clmul a.2 b.2)),
      reduce64 (lo128 (Model.clmul (a.1 ^^^ a.2) (b.1 ^^^ b.2)) ^^^ lo128 (Model.clmul a.1 b.1) ^^^
          lo128 (Model.clmul a.2 b.2) ^^^ lo128 (Model.clmul a.2 b.2) <<< 1)
        (hi128 (Model.clmul (a.1 ^^^ a.2) (b.1 ^^^ b.2)) ^^^ hi128 (Model.clmul a.1 b.1) ^^^
          hi128 (Model.clmul a.2 b.2) ^^^
            (hi128 (Model.clmul a.2 b.2) <<< 1 ||| lo128 (Model.clmul a.2 b.2) >>> 63))) := by
  simp only [Model.eMul, reduce_eq_reduce64, lo128_xor, hi128_xor, lo128_shl1, hi128_shl1]

/-- **`Model.eMul` with its middle product's operands summed the other way round**, as `pow` computes them. -/
theorem eMul_eq_halves' (a b : Model.Limbs) : Model.eMul a b =
    (reduce64 (lo128 (Model.clmul a.1 b.1) ^^^ lo128 (Model.clmul a.2 b.2))
        (hi128 (Model.clmul a.1 b.1) ^^^ hi128 (Model.clmul a.2 b.2)),
      reduce64 (lo128 (Model.clmul (a.2 ^^^ a.1) (b.2 ^^^ b.1)) ^^^ lo128 (Model.clmul a.1 b.1) ^^^
          lo128 (Model.clmul a.2 b.2) ^^^ lo128 (Model.clmul a.2 b.2) <<< 1)
        (hi128 (Model.clmul (a.2 ^^^ a.1) (b.2 ^^^ b.1)) ^^^ hi128 (Model.clmul a.1 b.1) ^^^
          hi128 (Model.clmul a.2 b.2) ^^^
            (hi128 (Model.clmul a.2 b.2) <<< 1 ||| lo128 (Model.clmul a.2 b.2) >>> 63))) := by
  rw [eMul_eq_halves, BitVec.xor_comm a.2, BitVec.xor_comm b.2]

/-- **`field_norm`**: `reduce64` unfolded, the shifts distributed over `^^^` and `|||`, the terms that are zero
(a product's high word's top bit, two right shifts past the width) dropped; then `ac_rfl` compares the code's value
with the Model's. -/
macro "field_normL" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  simp only [reduce64, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_or_distrib, hi128_clmul_shr63, shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 61 by decide), shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
    BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or]))

/-- **A callee writing only its stack keeps every word at and above its entry `sp`**, as a conjunct of its post. -/
theorem keepAbove {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) Stop) :
    HoldsTH env p f need Pre
      (fun regs m r' m' => Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) Stop :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, fun a hle => hf a fun hw => by
      rcases hw with ⟨-, hlt⟩ | hw
      · exact absurd hle (by rw [BitVec.le_def]; omega)
      · exact hw⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

end Rv64mc.ProofF.Layout.AddScaled.FC
