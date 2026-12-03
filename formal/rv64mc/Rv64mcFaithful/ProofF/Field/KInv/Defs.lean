/-
  Rv64mcFaithful.ProofF.Field.KInv.Defs

  **The cut predicate of `K::inv`'s proof** and the Itoh-Tsujii chain's values. The faithful image's `K::inv` builds
  `spread`'s masks in callee-saved registers at its prologue, inlines every square (`KInvBlocks`) and calls `clmul`
  for every product, reducing it inline. The proof is cut at seven program counters (`KInv.lean`'s map); at each, the
  state is `Cut` with the values of `s0`, `s1`, `a0`, `a1`, `a2` as parameters, and each part's theorem quantifies
  the ones its cut does not fix.

  ## Main definitions

  * `t2`, `t3`, `t6`, `t12`, `t24`, `t48`, `t60`, `t63`: `Model.kInv`'s chain, `t k = a ^ (2 ^ k - 1)`
  * `Cut`: the stack pointer, the masks, five value registers, the frame, the static data and the prologue's saved
    words

  ## Main results

  * `kInv_eq_t63`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field

namespace Rv64mc.ProofF.Field.KInv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field
open Model (baseMul kSq)

/-- `t2 = a ^ 3`. -/
def t2 (a : Word) : Word := baseMul (kSq a 1) a
/-- `t3 = a ^ 7`. -/
def t3 (a : Word) : Word := baseMul (kSq (t2 a) 1) a
/-- `t6 = a ^ (2 ^ 6 - 1)`. -/
def t6 (a : Word) : Word := baseMul (kSq (t3 a) 3) (t3 a)
/-- `t12`. -/
def t12 (a : Word) : Word := baseMul (kSq (t6 a) 6) (t6 a)
/-- `t24`. -/
def t24 (a : Word) : Word := baseMul (kSq (t12 a) 12) (t12 a)
/-- `t48`. -/
def t48 (a : Word) : Word := baseMul (kSq (t24 a) 24) (t24 a)
/-- `t60`. -/
def t60 (a : Word) : Word := baseMul (kSq (t48 a) 12) (t12 a)
/-- `t63`. -/
def t63 (a : Word) : Word := baseMul (kSq (t60 a) 3) (t3 a)

/-- **`Model.kInv` is the last square of the chain.** -/
theorem kInv_eq_t63 (a : Word) : Model.kInv a = kSq (t63 a) 1 := rfl

/-- **A loop's counter decremented** (`addiw a, a, -1`) from `k` squares left. -/
theorem dec_eq {k : Nat} (h1 : 0 < k) (h2 : k ≤ 24) :
    (UnOp.sext Width.b4).eval (BitVec.ofNat 64 k + 18446744073709551615#64) = BitVec.ofNat 64 (k - 1) := by
  interval_cases k <;> rfl

/-- **A loop's exit**: the decremented counter is zero exactly at the last square. -/
theorem dec_zero {k : Nat} (h1 : 0 < k) (h2 : k ≤ 24) :
    (UnOp.sext Width.b4).eval (BitVec.ofNat 64 k + 18446744073709551615#64) = 0#64 ↔ k = 1 := by
  interval_cases k <;> decide

/-- **A cut**: the stack pointer `top - 80`, `s0`, `s1`, `a0`, `a1`, `a2` holding `v8`, `v9`, `v10`, `v11`, `v12`,
the masks in `s2` to `s7`, `s8` to `s11` as at the entry, the frame, the static data, the code, and the words from
the stack pointer up: the prologue's nine saved registers. -/
def Cut (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (v8 v9 v10 v11 v12 : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffffb0#64 ∧ R .x8 = v8 ∧ R .x9 = v9 ∧ R .x10 = v10 ∧ R .x11 = v11 ∧ R .x12 = v12 ∧
    R .x18 = 0x5555555555555555#64 ∧ R .x19 = 0x3333333333333333#64 ∧ R .x20 = 0x0f0f0f0f0f0f0f0f#64 ∧
    R .x21 = 0x00ff00ff00ff00ff#64 ∧ R .x22 = 0x0000ffff0000ffff#64 ∧ R .x23 = 0xffffffff#64 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code ∧
    ∀ a, top + 0xffffffffffffffb0#64 ≤ a → M.getMem a =
      (((((((((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
        (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
        (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
        (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
        (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).getMem a

end Rv64mc.ProofF.Field.KInv
