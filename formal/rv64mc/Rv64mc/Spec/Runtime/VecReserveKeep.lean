/-
  Rv64mc.Spec.Runtime.VecReserveKeep

  `Vec<T>::reserve`'s contract with what it keeps when it does not grow (`ReserveSpecK`). `ReservePost` says only
  that the header is kept when the spare capacity holds `additional`; its frame (`Env.Frame`) still lets the call
  move `NEXT` and write every doubleword it would allocate. `reserve` returns at once in that case (template step 5),
  so the memory is unchanged. A caller whose own contract keeps bytes from `NEXT` up (`hash_leaf`'s
  `Spec.Merkle.DigestPostA`) needs that. It implies `ReserveSpec`.

  ## Main definitions

  * `ReservePostK`, `ReserveSpecK`

  ## Main results

  * `reserveSpec_of_specK`
-/

import Rv64mc.Spec.Runtime.VecReserve

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `ReservePost`, and the memory unchanged when the spare capacity holds `additional`. -/
def ReservePostK (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ReservePost env size regs m r' m' ∧
    ((regs .x11).toNat ≤ (vecCap m (regs .x10)).toNat - (vecLen m (regs .x10)).toNat → m' = m)

/-- **The contract of `Vec<T>::reserve`, keeping the memory when it does not grow.** -/
def ReserveSpecK (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (ReservePre env align size) (ReservePostK env size) GrowOut

theorem reserveSpec_of_specK {env : Env} {align size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ReserveSpecK env align size p i need) : ReserveSpec env align size p i need :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, hq.1⟩

end Rv64mc.Spec.Runtime
