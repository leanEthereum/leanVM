/-
  Rv64mc.Spec.Runtime.VecReserveAligned

  The growth chain's partial contracts with the new block's alignment. `Grown` (`RawVec.lean`) gives the grown
  block's bytes but not where it starts; a caller that reads the elements back as doublewords (`next_scalars`, with
  `EListAt`) needs the new pointer a multiple of 8 (`GrownWords.Grown.word`). The binary gives it: every grow ends in
  `finish_grow`, which allocates through `alloc`, whose `AllocPost` returns a multiple of 8. Each contract here is
  the first one's with that one conjunct more where the block is new, and implies it (`*_of_A`).

  ## Main definitions

  * `FinishGrowSpecA`, `GrownA`, `GrowAmortizedPostA`, `GrowAmortizedSpecA`, `DoReserveSpecA`, `ReservePostA`,
    `ReserveSpecA`

  ## Main results

  * `FinishGrowSpecA.spec`, `GrowAmortizedSpecA.spec`, `DoReserveSpecA.spec`, `ReserveSpecA.spec`
-/

import Rv64mc.Spec.Runtime.VecReserve

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **`finish_grow`'s contract with the new block aligned**: on `Ok`, the block's pointer a multiple of 8. -/
def FinishGrowSpecA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (FinishGrowPre env)
    (fun regs m r' m' => FinishGrowPost env regs m r' m' ∧
      (m'.getMem (fgTagAt (regs .x10)) = BitVec.ofNat 64 Layouts.ResultBlockTryReserve.Ok.tag →
        (m'.getMem (fgPtrAt (regs .x10))).toNat % 8 = 0))
    FinishGrowOut

/-- **The buffer at `a` grew to an aligned block**: `Grown`, the new pointer a multiple of 8. -/
def GrownA (env : Env) (m m' : MachineState) (a : Word) (need size : Nat) : Prop :=
  Grown env m m' a need size ∧ (m'.getMem (rvPtrAt a)).toNat % 8 = 0

/-- `grow_amortized`'s postcondition with the new block aligned. -/
def GrowAmortizedPostA (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  r' .x10 = BitVec.ofNat 64 Layouts.ResultUnitTryReserve.Ok.tag →
    GrownA env m m' (regs .x10) ((regs .x11).toNat + (regs .x12).toNat) (regs .x14).toNat

/-- **`grow_amortized`'s contract with the new block aligned.** -/
def GrowAmortizedSpecA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (fun regs m => GrowPre env (regs .x13).toNat (regs .x14).toNat regs m) (GrowAmortizedPostA env)
    GrowOut

/-- **`do_reserve_and_handle`'s contract with the new block aligned.** -/
def DoReserveSpecA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (fun regs m => GrowPre env (regs .x13).toNat (regs .x14).toNat regs m)
    (fun regs m _ m' => GrownA env m m' (regs .x10) ((regs .x11).toNat + (regs .x12).toNat) (regs .x14).toNat)
    GrowOut

/-- `reserve`'s postcondition with the new block aligned when it grew. -/
def ReservePostA (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ReservePost env size regs m r' m' ∧
    (¬ (regs .x11).toNat ≤ (vecCap m (regs .x10)).toNat - (vecLen m (regs .x10)).toNat →
      (vecPtr m' (regs .x10)).toNat % 8 = 0)

/-- **The contract of `Vec<T>::reserve` with the grown block aligned**, `T` of `size` bytes aligned to `align`. -/
def ReserveSpecA (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (ReservePre env align size) (ReservePostA env size) GrowOut

theorem FinishGrowSpecA.spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : FinishGrowSpecA env p i need) : FinishGrowSpec env p i need :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, hq.1⟩

theorem GrowAmortizedSpecA.spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : GrowAmortizedSpecA env p i need) : GrowAmortizedSpec env p i need :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, fun e => (hq e).1⟩

theorem DoReserveSpecA.spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : DoReserveSpecA env p i need) : DoReserveSpec env p i need :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, hq.1⟩

theorem ReserveSpecA.spec {env : Env} {align size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ReserveSpecA env align size p i need) : ReserveSpec env align size p i need :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, hq.1⟩

end Rv64mc.Spec.Runtime
