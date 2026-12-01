/-
  Rv64mc.Spec.Whir.LanesOf

  The contract of `verify_whir`'s closure `lanes_of(row: &[K]) -> Vec<E>` (`whir.rs`), as compiled
  (`verify_whir::<verify_stacked_opening::{closure#1}>::{closure#0}`): `sret` in `a0`, the level it captures in `a1`,
  the row's words as a pointer and a length in `a2`, `a3`; a fresh `Vec` (`Spec.Multilinear.FreshVecE`) of
  `Model.lanesOfRust`'s values (at level `0` the words reversed, each an `E` with high word `0`; else `ext_row`'s).
  Its one caller is `verify_whir`'s closure 1 (template step 730: the slot at `sp + 0x1e8`, the level from `x18`, the
  row loaded from an opening).
-/

import Rv64mc.Spec.Whir.ExtRow

namespace Rv64mc.Spec.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

def Pre (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) Layouts.Vec.byteSize ∧ SliceArgs WordsAt m (regs .x12) (regs .x13) ws ∧
    env.Live m (regs .x12) (Layouts.K.byteSize * ws.length)

def Post (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Spec.Multilinear.FreshVecE env m m' (regs .x10) (Model.lanesOfRust (regs .x11).toNat ws)

/-- **The contract of `lanes_of`**, function `i` of `p` with `need` bytes of stack, for every row of words. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, Holds env p i need (Pre env ws) (Post env ws) (SretOut Layouts.Vec.byteSize)

end Rv64mc.Spec.Whir.LanesOf
