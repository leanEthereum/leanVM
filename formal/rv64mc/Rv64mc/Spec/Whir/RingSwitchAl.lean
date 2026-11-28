/-
  Rv64mc.Spec.Whir.RingSwitchAl

  `ring_coefficients`' contract as compiled (`Spec.Whir.RingSwitch.coefficientsSpecR`) with `g` 8-byte aligned unless
  empty. The image copies `g` into the powers' block with `memcpy`, byte by byte, and reads the copy back by
  doublewords; a doubleword at an unaligned address is not made of the bytes `memcpy` copies (`getByte` reads the
  aligned doubleword containing the byte), so where `g` is unaligned, `CoefficientsPreR`'s `ESlice` of `g` does not
  determine the powers and `coefficientsSpecR` does not hold (argued, not refuted by a run). Its one caller,
  `ring_switch`, passes `g` as the challenges' buffer plus `0x80` (template labels 35 to 40), a vector's buffer,
  8-byte aligned.

  ## Main definitions

  * `CoefficientsPreAl`, `coefficientsSpecAl`
-/

import Rv64mc.Spec.Whir.RingSwitchR

namespace Rv64mc.Spec.Whir.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- `CoefficientsPreR` with `g` (at `a2`) 8-byte aligned unless empty. -/
def CoefficientsPreAl (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  CoefficientsPreR env f g regs m ∧ (g.length = 0 ∨ (regs .x12).toNat % 8 = 0)

/-- **The contract of `ring_coefficients` as compiled, `g` aligned**, function `i` of `p` with `need` bytes of
    stack. -/
def coefficientsSpecAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g, Holds env p i need (CoefficientsPreAl env f g) (CoefficientsPost env f g) (SretOut Layouts.Vec.byteSize)

end Rv64mc.Spec.Whir.RingSwitch
