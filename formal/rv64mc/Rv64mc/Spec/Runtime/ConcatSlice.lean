/-
  Rv64mc.Spec.Runtime.ConcatSlice

  The values of `<[&[E]] as Concat<E>>::concat` (`[a, b, ...].concat()` on slices of `E`), as compiled: `sret` in
  `a0`, the slices' array in `a1` (each slice a pointer and a length, 16 bytes), their number in `a2`; the result a
  fresh `Vec` (`Spec.Multilinear.FreshVecE`) of the slices' elements in order (`List.flatten`, the Rust's `concat`).

  Each slice's elements are `E`s (`EListAt`) and, unless the slice is empty, 8-byte aligned and a caller's object
  (`Env.Owned`: allocated before the call, or in a frame at or above its stack pointer). The alignment is needed:
  the copy is `memcpy`'s, by bytes, which `MachineState.getByte` reads from the aligned doubleword around them, so
  they do not determine the words `EListAt` reads at an unaligned slice's keys. The safety half of the precondition
  is `ConcatSliceET.PreT`'s.

  ## Main definitions

  * `Slice`, `Pre`, `Post`
-/

import Rv64mc.Spec.Multilinear.Basic
import Rv64mc.Spec.Runtime.Vec

namespace Rv64mc.Spec.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- Slice `k` of the array at `a` holds `xs`: its pointer and length; unless empty, aligned and a caller's object. -/
def Slice (env : Env) (m : MachineState) (sp a : Word) (k : Nat) (xs : List E) : Prop :=
  SliceArgs EListAt m (m.getMem (a + BitVec.ofNat 64 (16 * k))) (m.getMem (a + BitVec.ofNat 64 (16 * k + 8)))
      (xs.map Model.limbs) ∧
    (xs = [] ∨ ((m.getMem (a + BitVec.ofNat 64 (16 * k))).toNat % 8 = 0 ∧
      env.Owned m sp (m.getMem (a + BitVec.ofNat 64 (16 * k))) (16 * xs.length)))

/-- The slices `xss`, one per entry of the array. -/
def Pre (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) : Prop :=
  xss.length = (regs .x12).toNat ∧ ∀ k (h : k < xss.length), Slice env m (regs .x2) (regs .x11) k xss[k]

/-- A fresh `Vec` of the slices' elements in order. -/
def Post (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.FreshVecE env m m' (regs .x10) xss.flatten

end Rv64mc.Spec.Runtime.ConcatSlice
