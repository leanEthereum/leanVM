/-
  Rv64mc.Spec.Runtime.InputStack

  `Input::digest`'s contract with its frame corrected (`InputDigestSpecS`): `DigestPost`'s last conjunct keeps every
  byte outside the result and the reader, the function's own stack included, but the template saves `ra` and five
  callee-saved registers in a 48-byte frame below its entry's stack pointer (template steps 0 to 6) and leaves them
  there, as `keccak_hash` does (`Table/DigestScratch.lean`). `InputDigestPostS` keeps the bytes apart from that
  stack (`OffStack`). The precondition adds the reader at or above the stack pointer: `DigestPre` puts it only at or
  above the stack's limit, so it could lie in the 48 bytes the prologue overwrites before `Input::word` reads it
  (steps 11 to 23; `InputDigestT.DigestPreT` has it; `main` 50 and 222 pass `sp + 0x48` of its frame). The contract
  as it was implies the corrected one.

  ## Main definitions

  * `InputDigestPostS`, `InputDigestSpecS`

  ## Main results

  * `inputDigestSpecS_of_spec`
-/

import Rv64mc.Spec.Runtime.Input
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `DigestPost` with its frame apart from the stack below the entry's stack pointer. -/
def InputDigestPostS (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  let q := m.getMem (inputPtrAt (regs .x11))
  let l := m.getMem (inputLenAt (regs .x11))
  4 ≤ l.toNat ∧
    (∀ k, k < Layouts.Digest.byteSize → m'.getByte (regs .x10 + BitVec.ofNat 64 k) =
      extractByte (m.getMem (q + BitVec.ofNat 64 (8 * (k / 8)))) (k % 8)) ∧
    m'.getMem (inputPtrAt (regs .x11)) = q + 32#64 ∧ m'.getMem (inputLenAt (regs .x11)) = l - 4#64 ∧
    ∀ b, ¬ InRange (regs .x10) Layouts.Digest.byteSize b → ¬ InRange (regs .x11) Layouts.Input.byteSize b →
      OffStack env (regs .x2) b 1 → m'.getByte b = m.getByte b

/-- **The contract of `Input::digest`, its frame apart from its stack.** -/
def InputDigestSpecS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (fun regs m => DigestPre env regs m ∧ (regs .x2).toNat ≤ (regs .x11).toNat)
    (InputDigestPostS env) DigestOut

theorem inputDigestSpecS_of_spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : InputDigestSpec env p i need) : InputDigestSpecS env p i need :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1.1, hpre.2.2.2.2.2⟩
      fun r' m' ⟨ha, hf, hs, h1, h2, h3, h4, h5⟩ =>
      hk r' m' ⟨ha, hf, hs, h1, h2, h3, h4, fun b hb hb' _ => h5 b hb hb'⟩

end Rv64mc.Spec.Runtime
