/-
  Rv64mcFaithful.ProofF.Layout.FieldPending

  **Track F's helpers for inlined field arithmetic, pending reconciliation** (`WFcommon.md` 7). Copies, in this
  namespace, of `Rv64mcFaithful/ProofF/Shared/Lemmas/FieldBlocks.lean` and `Shared/Lemmas/Exec.lean` as they stood on
  track F's branch `formal/rv64mc-faithful-wf1` on 2026-12-02 (introduced at `88747d58a`; `eMul_eq_halves'` and
  `stackW_sub` from F's later commits on that branch), which wave B1's base does not have. The lemmas are textually
  F's; the tactic is renamed `field_norm_b1` so that both can be imported together; `frameW_of` is kept here although
  F has since dropped it. At the merge the lead deletes this module and re-points its users (`Table::constraints`'s
  and `Form::evaluate`'s proofs) to track F's.

  ## Main definitions

  * `reduce64`, the tactic `field_norm_b1`

  ## Main results

  * `reduce_eq_reduce64`, `hi128_clmul_shr63`, `shr_shr_zero`, `eMul_eq_halves`
  * `getMem_data`, `total_upd`, `keepAbove`, `frameW_of`, `stackW_mono`, `stackW_sub`
-/

import Rv64mc.Proof.Field.U128
import Rv64mc.CoreH.HoldsT

namespace Rv64mc.ProofF.Layout.Pending

open Rv64mc.Spec.Field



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
macro "field_norm_b1" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  simp only [reduce64, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_or_distrib, hi128_clmul_shr63, shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 61 by decide), shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
    BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or]))


open RiscvZkvm.Rv64 Lprog Lprog.RiscV



/-- **A word of `env.data`** where `env.Static` holds. -/
theorem getMem_data {env : EnvH} {a v : Word} (hq : (a, v) ∈ env.data) {M : MachineState} (hs : env.Static M) :
    M.getMem a = v :=
  env.static_data M hs _ hq

/-- **A register named by an equal value**: a run from `R` is one from `R` with `r` written its value. -/
theorem total_upd {p : Lprog (Op Reg) Reg} {Q : State rvIsa → Prop} {fr : Frame} {rest : List Frame}
    {R : Reg → Word} {M : MachineState} (r : Reg) {v : Word} (h : R r = v)
    (hk : rvIsa.Total p stmtCtx (WinOk p) Q ⟨fr :: rest, updReg R r v, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨fr :: rest, R, M⟩ := by
  have e : updReg R r v = R := funext fun r' => by
    by_cases hr : r' = r
    · subst hr; simp [updReg_apply, h]
    · simp [updReg_apply, hr]
  rwa [e] at hk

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

/-- **A frame as the executor leaves it**, folded. -/
theorem frameW_of {W : Word → Prop} {m m' : MachineState} (h : ∀ a, ¬ W a → m'.getMem a = m.getMem a) :
    FrameW W m m' := h

/-- **A callee's stack is in the caller's write set**, its entry `sp` below the caller's. -/
theorem stackW_mono {env : EnvH} {t t' : Word} {out : Word → Prop} (h : t'.toNat ≤ t.toNat) :
    ∀ a, StackW env t' out a → StackW env t out a := by
  rintro a (⟨h1, h2⟩ | h1)
  · exact .inl ⟨h1, by omega⟩
  · exact .inr h1

/-- **A callee's stack at `t - k` is in the caller's write set**, `c` the word `-k` (its `toNat` checked by `rfl`,
never by `simp` on the literal). -/
theorem stackW_sub {env : EnvH} {t c : Word} {out : Word → Prop} (k : Nat) (hc : c.toNat + k = 2 ^ 64)
    (hk : k ≤ t.toNat) : ∀ a, StackW env (t + c) out a → StackW env t out a :=
  stackW_mono (by rw [BitVec.toNat_add]; omega)

end Rv64mc.ProofF.Layout.Pending
