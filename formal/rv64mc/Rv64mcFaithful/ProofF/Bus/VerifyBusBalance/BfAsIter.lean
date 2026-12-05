/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsIter

  **Part B34 of `verify_bus_balance`, one iteration of its loop** (wave B2), labels 3034 to 3152 and 3155: scalar `i`
  of the point folded into `padding_weight`'s low part, `(1 + bit(rows, i)) p_i + (1 + bit(rows, i) + p_i) low` (five
  `clmul` calls, the two products' reductions), then the loop's head at `i + 1` or, past `log_rows`, `Pw`.

  ## Main results

  * `iter_lo`, `iter_hi`, `iter_mix`: the code's limbs of an iteration's sum of products
  * `Vx.as_iter`: one iteration from `Lh i`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsPre

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The frame words an iteration writes. -/
def Wi (c : Nat) : Prop := 0x1c0 ≤ c ∧ c < 0x200

instance : DecidablePred Wi := fun _ => by unfold Wi; infer_instance

theorem xor_cancel (a b : Word) : a ^^^ (b ^^^ a) = b := by
  rw [BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

set_option hygiene false in
/-- A register's equation after an iteration: the five products' spills read back, the scalars generalized. -/
macro "as_slots" : tactic => `(tactic| (
  rv_mem
  try simp only [hret5_14 _ (nS' _ a1c0), hret5_14 _ (nS' _ a1c8), hret5_14 _ (nS' _ a1d0), hret5_14 _ (nS' _ a1d8),
    hret5_14 _ (nS' _ a1e0), hret5_14 _ (nS' _ a1e8), hret5_14 _ (nS' _ a1f0), hret5_14 _ (nS' _ a1f8)]
  try simp only [hret4_14 _ (nS' _ a1c0), hret4_14 _ (nS' _ a1c8), hret4_14 _ (nS' _ a1d0), hret4_14 _ (nS' _ a1d8),
    hret4_14 _ (nS' _ a1e0), hret4_14 _ (nS' _ a1e8), hret4_14 _ (nS' _ a1f0), hret4_14 _ (nS' _ a1f8)]
  try simp only [hret3_14 _ (nS' _ a1c0), hret3_14 _ (nS' _ a1c8), hret3_14 _ (nS' _ a1d0), hret3_14 _ (nS' _ a1d8),
    hret3_14 _ (nS' _ a1e0), hret3_14 _ (nS' _ a1e8), hret3_14 _ (nS' _ a1f0), hret3_14 _ (nS' _ a1f8)]
  try rv_mem
  try simp only [hret2_14 _ (nS' _ a1c0), hret2_14 _ (nS' _ a1c8), hret2_14 _ (nS' _ a1d0), hret2_14 _ (nS' _ a1d8),
    hret2_14 _ (nS' _ a1e0), hret2_14 _ (nS' _ a1e8), hret2_14 _ (nS' _ a1f0), hret2_14 _ (nS' _ a1f8)]
  try rv_mem
  rw [hstep]
  generalize (regs .x12 >>> (regs .x19 &&& 63#64).toNat ^^^ 18446744073709551615#64) &&& 1#64 = c
  generalize m.getMem (regs .x18 + 18446744073709551608#64) = a0
  generalize m.getMem (regs .x18) = a1
  generalize regs .x21 = l0
  generalize regs .x23 = l1))

/-- An iteration's sum of products against the code's value: both products by halves, reduced, normalized. -/
macro "as_field" : tactic => `(tactic| (
  rw [Model.eAdd, eMul_eq_halves' (_, 0#64), eMul_eq_halves]
  have e0 : lo128 (0#128) = 0#64 := rfl
  have e1 : hi128 (0#128) = 0#64 := rfl
  simp only [clmul_zero_left, e0, e1, BitVec.zero_xor, BitVec.xor_zero, BitVec.zero_shiftLeft,
    BitVec.zero_ushiftRight, BitVec.or_zero, BitVec.zero_or]
  field_norm
  ac_rfl))

/-- The low limb of an iteration's sum of products, as the code computes it. -/
theorem iter_lo (c a0 a1 l0 l1 : Word) :
    (hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0)) <<< 1 ^^^
                (lo128 (Model.clmul a1 l1) ^^^ lo128 (Model.clmul c a0) ^^^ lo128 (Model.clmul (c ^^^ a0) l0)) ^^^
              ((hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0)) <<<
                  3 ^^^
                (hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0)) <<<
                  4) ^^^
            ((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
                (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) <<<
              1 ^^^
          (((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
                (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) <<<
              3 ^^^
            ((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
                (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) <<<
              4) ^^^
        (hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0) ^^^
          ((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
              (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
            (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)))) =
      (Model.eAdd (Model.eMul (c, 0#64) (a0, a1)) (Model.eMul (c ^^^ a0, a1) (l0, l1))).1 := by
  as_field

/-- The high limb of an iteration's sum of products, as the code computes it. -/
theorem iter_hi (c a0 a1 l0 l1 : Word) :
    ((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                      (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                    (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) <<<
                  1 ^^^
                (lo128 (Model.clmul c (a1 ^^^ a0)) ^^^ lo128 (Model.clmul c a0)) ^^^
              (((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                      (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                    (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) <<<
                  3 ^^^
                ((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                      (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                    (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) <<<
                  4) ^^^
            (lo128 (Model.clmul a1 l1) <<< 1 ^^^ lo128 (Model.clmul (c ^^^ a0) l0) ^^^
                lo128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
              lo128 (Model.clmul a1 l1)) ^^^
          ((((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                    61 ^^^
                  hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
                (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                    60 ^^^
                  ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                      hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) <<<
              1 ^^^
            (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                    61 ^^^
                  hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
                (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                    60 ^^^
                  ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                      hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) <<<
              3) ^^^
        ((((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                    61 ^^^
                  hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
                (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                    60 ^^^
                  ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                      hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) <<<
              4 ^^^
            ((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
              (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) ^^^
          (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                    hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                61 ^^^
              hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
            (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                    hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                60 ^^^
              ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                  hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)))))) =
      (Model.eAdd (Model.eMul (c, 0#64) (a0, a1)) (Model.eMul (c ^^^ a0, a1) (l0, l1))).2 := by
  as_field

/-- The two limbs' sum of an iteration's sum of products, as the code computes it. -/
theorem iter_mix (c a0 a1 l0 l1 : Word) :
    ((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                        (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                      (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) <<<
                    1 ^^^
                  (lo128 (Model.clmul c (a1 ^^^ a0)) ^^^ lo128 (Model.clmul c a0)) ^^^
                (((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                        (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                      (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) <<<
                    3 ^^^
                  ((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                        (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                      (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) <<<
                    4) ^^^
              (lo128 (Model.clmul a1 l1) <<< 1 ^^^ lo128 (Model.clmul (c ^^^ a0) l0) ^^^
                  lo128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                lo128 (Model.clmul a1 l1)) ^^^
            ((((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                          hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                        (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                      61 ^^^
                    hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
                  (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                          hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                        (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                      60 ^^^
                    ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) <<<
                1 ^^^
              (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                          hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                        (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                      61 ^^^
                    hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
                  (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                          hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                        (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                      60 ^^^
                    ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) <<<
                3) ^^^
          ((((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                          hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                        (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                      61 ^^^
                    hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
                  (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                          hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                        (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                      60 ^^^
                    ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                        hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                      (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) <<<
                4 ^^^
              ((hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 61 ^^^
                  (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0)) >>> 60 ^^^
                (hi128 (Model.clmul c (a1 ^^^ a0)) ^^^ hi128 (Model.clmul c a0))) ^^^
            (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                      hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                  61 ^^^
                hi128 (Model.clmul a1 l1) <<< 1 >>> 63 ^^^
              (((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                      hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) >>>
                  60 ^^^
                ((hi128 (Model.clmul a1 l1) <<< 1 ||| lo128 (Model.clmul a1 l1) >>> 63) ^^^
                    hi128 (Model.clmul (c ^^^ a0 ^^^ a1) (l0 ^^^ l1)) ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)))))) ^^^
        ((hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0)) <<< 1 ^^^
                  (lo128 (Model.clmul a1 l1) ^^^ lo128 (Model.clmul c a0) ^^^ lo128 (Model.clmul (c ^^^ a0) l0)) ^^^
                ((hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0)) <<<
                    3 ^^^
                  (hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0)) <<<
                    4) ^^^
              ((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) <<<
                1 ^^^
            (((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) <<<
                3 ^^^
              ((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                    (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
                  (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))) <<<
                4) ^^^
          (hi128 (Model.clmul c a0) >>> 60 ^^^ hi128 (Model.clmul c a0) >>> 61 ^^^ hi128 (Model.clmul c a0) ^^^
            ((hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 60 ^^^
                (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0)) >>> 61 ^^^
              (hi128 (Model.clmul a1 l1) ^^^ hi128 (Model.clmul (c ^^^ a0) l0))))) =
      (Model.eAdd (Model.eMul (c, 0#64) (a0, a1)) (Model.eMul (c ^^^ a0, a1) (l0, l1))).2 ^^^
        (Model.eAdd (Model.eMul (c, 0#64) (a0, a1)) (Model.eMul (c ^^^ a0, a1) (l0, l1))).1 := by
  as_field

-- one executor run: the five `clmul` calls and the loop's two exits
set_option maxHeartbeats 490000 in
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 3034 to 3152 and 3155**: one iteration from `Lh n`, to `Lh (n + 1)` at 3034 or to `Pw` at 3156. -/
theorem Vx.as_iter (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC : Nat}
    (hC : ClmulC env p L.clmul.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {b : BusBlock} {fj : List (List Form)} {pr : E} :
    ∀ n live regs m, Lh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts
      S j b fj pr n →
      (∀ live' regs' m', Lh env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0
        fp1 k fs ts S j b fj pr (n + 1) → Run p i Q ret top rest m0 6068 regs' m') →
      (∀ live' regs' m', Pw env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1
        k fs ts S j b fj pr → Run p i Q ret top rest m0 6312 regs' m') →
      Run p i Q ret top rest m0 6068 regs m := by
  intro n live regs m h hkL hkP hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  obtain ⟨R, hCo⟩ := h.core
  have hR : regs .x2 = top + 18446744073709550128#64 := h.sp.trans V.sp_eq
  have hd := h.bd
  have hn : n < B.mid.pt.length := by have := h.idx.2; have := hd.blk_rows; omega
  obtain ⟨τ, g, hA, -, -⟩ := hCo.allocator
  have hown : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live := fun x hx =>
    hCo.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have hbp : ∀ x ∈ bp, x ∈ live := fun x hx => hown x (sideOwn_sub_loopOwn x (by
    simp [sideOwn, bpOwn, clOwn, hx]))
  have pw := pt_word hCo.rest hbp hA hw hn
  have e18m : regs .x18 + 18446744073709551608#64 = m.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * n) := by
    rw [h.ptr, BitVec.add_assoc, show (8#64 : Word) + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]
  have hr : (m.getMem (regs .x18 + 18446744073709551608#64), m.getMem (regs .x18)) = Model.limbs B.mid.pt[n] := by
    rw [e18m, h.ptr]; exact pw.1
  have hcb : (regs .x12 >>> (regs .x19 &&& 63#64).toNat ^^^ 18446744073709551615#64) &&& 1#64 =
      (BitVec.ofNat 64 b.rows >>> (n % 64) ^^^ 18446744073709551615#64) &&& 1#64 := by
    rw [h.rows.1, h.idx.1, and63]
  have hstep : Model.limbs (lowTo B.mid.pt b.rows (n + 1)) = Model.eAdd
      (Model.eMul ((regs .x12 >>> (regs .x19 &&& 63#64).toNat ^^^ 18446744073709551615#64) &&& 1#64, 0#64)
        (m.getMem (regs .x18 + 18446744073709551608#64), m.getMem (regs .x18)))
      (Model.eMul (((regs .x12 >>> (regs .x19 &&& 63#64).toNat ^^^ 18446744073709551615#64) &&& 1#64) ^^^
        m.getMem (regs .x18 + 18446744073709551608#64), m.getMem (regs .x18)) (regs .x21, regs .x23)) := by
    rw [lowTo_succ _ _ hn, step_limbs, hcb, ← h.low, ← hr]
  have nS : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → ¬ StackW env (spOf R0) (fun _ => False) x := fun x hx hw' => by
    rcases hw' with ⟨-, h'⟩ | h'
    · omega
    · exact h'
  have nS' : ∀ x : Word, (spOf R0).toNat ≤ x.toNat →
      ¬ StackW env (top + 18446744073709550128#64) (fun _ => False) x := fun x hx => by rw [← V.sp_eq]; exact nS x hx
  have hge : ∀ c, c < 0x5d0 → (spOf R0).toNat ≤ (spOf R0 + BitVec.ofNat 64 c).toNat := fun c hc => by
    rw [V.frame_toNat hc]; omega
  have aS : ∀ (a : Word) c, c < 0x5d0 → a = spOf R0 + BitVec.ofNat 64 c → (spOf R0).toNat ≤ a.toNat :=
    fun a c hc e => e ▸ hge c hc
  have a1c0 := aS (top + 18446744073709550576#64) 0x1c0 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1c8 := aS (top + 18446744073709550584#64) 0x1c8 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1d0 := aS (top + 18446744073709550592#64) 0x1d0 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1d8 := aS (top + 18446744073709550600#64) 0x1d8 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1e0 := aS (top + 18446744073709550608#64) 0x1e0 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1e8 := aS (top + 18446744073709550616#64) 0x1e8 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1f0 := aS (top + 18446744073709550624#64) 0x1f0 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have a1f8 := aS (top + 18446744073709550632#64) 0x1f8 (by decide) (by rw [V.sp_eq, BitVec.add_assoc]; rfl)
  have hk3 := hd.model.2.1
  have hlens := chkd_lens hd.model.1.1
  have hfn := shp_blocksTo (l := l) (pt := B.mid.pt) (k := k) (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1)
    (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S := S) (bl := sideBlocks l k)
    (shp_sidesTo hd.model.1.2.2.2).1 (j + 1)
  have sc := shp_caps hfn (shp_capsTo l k (j + 1))
  have hbf : ∀ x ∈ bfb, x ∈ live := fun x hx =>
    hCo.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  have fS : ∀ A B : MachineState, FrameW (StackW env (top + 18446744073709550128#64) fun _ => False) A B →
      FrameW (fun x => StackW env (spOf R0) (fun _ => False) x ∨ FSb R0 Wi x) A B := fun A B h => by
    rw [V.sp_eq]; exact h.mono fun _ h => .inl h
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6068, 6312] with [hL, hnC] using [hC]
  all_goals subst hP
  all_goals try first
    | (rw [e18m]; exact pw.2.1) | (rw [h.ptr]; exact pw.2.2.2.1) | (rw [hspc]; have := V.stk; omega)
    | exact V.static hCo.fr.frame
  -- the memory after the iteration: the callees' stacks and the words `Wi`
  all_goals
    have hb2 := hret2_14
    have hb3 := hret3_14
    simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at hb2 hb3 hc
    have f5 : FrameW (fun x => StackW env (spOf R0) (fun _ => False) x ∨ FSb R0 Wi x) m m5 := by
      refine FrameW.trans (FrameW.trans (FrameW.trans ?_ hb3 fun _ h => .inl h) (fS _ _ hret4_14) fun _ h => h)
        (fS _ _ hret5_14) fun _ h => h
      repeat refine FrameW.setMem ?_ (.inr (Vx.blk_fsw V (by decide) (by decide)))
      refine FrameW.trans ?_ hb2 fun _ h => .inl h
      repeat refine FrameW.setMem ?_ (.inr (Vx.blk_fsw V (by decide) (by decide)))
      exact fS _ _ hret1_14
    have fk : ∀ c, c < 0x5d0 → ¬ Wi c → m5.getMem (spOf R0 + BitVec.ofNat 64 c) =
        m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hn => f5 _ fun h' => h'.elim (nS _ (hge c hc))
      fun ⟨c', hw', _, he⟩ => hn (by rw [V.frame_toNat hc] at he; rwa [show c = c' by omega])
    have ag : Agr R0 live Wi m m5 := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _)
      (f5.mono fun x hx => hx.elim (fun h => .inl (h.elim .inl False.elim)) .inr)
    have hcore := Vx.core_keep V hCo (Nat.le_refl _) f5 (fun c h => .inl ⟨by have := h.1; omega, h.2⟩) hk3
      (by rw [hlens.1]) (by rw [hlens.2.1]) sc.1 sc.2 hCo.fr.sp rfl rfl
    have hcd5 : m5.code = m0.code := by
      simp only [hret5_18, hret4_18, hret3_18, hret2_18, hret1_18, MachineState.code_setMem]; exact hcd
    have hbw : Bw l R0 m5 bfb B fp0 fp1 k S j b pr := ⟨by rw [fk 0x190 (by decide) (by decide)]; exact h.bw.blk,
      by rw [fk 0x198 (by decide) (by decide), fk 0x188 (by decide) (by decide)]; exact h.bw.part,
      by rw [fk 0x1a8 (by decide) (by decide), fk 0x1a0 (by decide) (by decide)]; exact h.bw.sel,
      form_keep h.bw.form.1 (ag.hk (c := 0x520) (by decide) (by decide)) (ag.blk hbf),
      by rw [fk 0x520 (by decide) (by decide)]; exact h.bw.form.2⟩
    rw [fk 0x1b8 (by decide) (by decide), h.words.1, h.idx.1] at hc
  · refine total_upd .x21 (v := (Model.limbs (lowTo B.mid.pt b.rows (n + 1))).1) ?_ ?_
    · as_slots
      exact iter_lo c a0 a1 l0 l1
    refine total_upd .x23 (v := (Model.limbs (lowTo B.mid.pt b.rows (n + 1))).2) ?_ ?_
    · as_slots
      exact iter_hi c a0 a1 l0 l1
    have hn1 : n + 1 < b.logRows := by
      have := h.idx.2
      refine lt_of_le_of_ne this fun e => hc ?_
      rw [← e, BitVec.ofNat_add]
    refine hkL live _ m5 ⟨⟨R, hcore⟩, hd, hbw, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, hn1⟩, ?_, ?_, ?_⟩ hcd5
    all_goals try simp (disch := decide) only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2,
      Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x18, Tactic.rf_get_x19, Vx.blk_top V, Nat.reducePow,
      Nat.reduceSub, BitVec.add_zero]
    · rw [fk 0x1b8 (by decide) (by decide)]; exact h.words.1
    · rw [fk 0x1b0 (by decide) (by decide)]; exact h.words.2.1
    · rw [fk 0x180 (by decide) (by decide)]; exact h.words.2.2
    · rw [h.idx.1]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    · rw [fk 0x2e0 (by decide) (by decide), h.ptr, Nat.mul_succ, BitVec.ofNat_add]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rfl
    · exact ⟨by rw [fk 0x1b0 (by decide) (by decide)]; exact h.words.2.1,
        by rw [fk 0x1b8 (by decide) (by decide)]; exact h.words.1⟩
  · obtain ⟨-, -, -, b24, -, b40, -⟩ := Vx.bb_word V hCo.fr.frame hw hk3 hd.block
    have hn1 : n + 1 = b.logRows := by
      have := congrArg BitVec.toNat hc
      have := h.idx.2
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at *
      omega
    refine total_upd .x22 (v := (Model.limbs (lowTo B.mid.pt b.rows (n + 1))).2 ^^^
      (Model.limbs (lowTo B.mid.pt b.rows (n + 1))).1) ?_ ?_
    · as_slots
      exact iter_mix c a0 a1 l0 l1
    refine total_upd .x21 (v := (Model.limbs (lowTo B.mid.pt b.rows (n + 1))).1) ?_ ?_
    · as_slots
      exact iter_lo c a0 a1 l0 l1
    refine hkP live _ m5 (pw_mk hcore hd hbw ?_ ⟨?_, ?_⟩ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩) hcd5
    all_goals simp (disch := decide) only [updReg_apply, reduceCtorEq, ite_false, ite_true, Tactic.rf_get_x2,
      Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      Tactic.rf_get_x26, Tactic.rf_get_x27, Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero]
    · exact hcore.sd.alloc_slots.1
    · exact hcore.sd.alloc_slots.2
    · rw [xor_cancel, ← hn1]
    · rw [fk 0x180 (by decide) (by decide)]; exact h.words.2.2
    · rw [fk 0x180 (by decide) (by decide), h.words.2.2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt b40]
      omega
    · rw [fk 0x1b0 (by decide) (by decide)]; exact h.words.2.1
    · rw [fk 0x1b8 (by decide) (by decide)]; exact h.words.1

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Bf.Vx.as_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.as_iter

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
