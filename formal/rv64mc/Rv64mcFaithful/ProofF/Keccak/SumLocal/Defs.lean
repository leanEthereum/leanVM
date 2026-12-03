/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Defs

  **The contract of `E::sum` over `verify_layer`'s closure 3** (`Rv64mc.GenF.Verifier.Field.E.
  SumMapZipChunksEIterEVerifyLayerClosure3`, 136 instructions, a 160-byte frame, calling `dot` once and `clmul`
  three times per pair, no allocator): step 4's
  `E::sum(claim.weights.chunks(64).zip(&eq_lane).map(|(lane, &e)| e * dot(&eq_z, lane)))`, `Model.atLocalRust`.

  **The argument** (`MapAt`): `a0` points at the `Map`, 64 bytes, on the caller's stack or in the heap: the `Chunks`
  (the weights' pointer at `+0`, their length at `+8`, the chunk size `64` at `+16`), the `Iter` over `eq_lane` (its
  pointer at `+24`; its end at `+32`, which the function does not read), the `Zip`'s index `0` at `+40` and length
  `min(⌈|ws| / 64⌉, |ls|)` at `+48` (what `Zip::new` stores), and the closure's `&eq_z` at `+56`, a `Vec<E>` header
  whose pointer (`+8`) and length (`+16`) give `eq_z`. The three slices are `ESliceH` at the caller's `sp`: their
  elements, 8-aligned, and, unless empty, in a window and outside the callee's stack (so that `dot`, below, reads
  them as its own `ESliceH`). The `Map` and the header are 8-aligned, in a window and outside the callee's stack (the
  prologue's stores do not reach them). The offsets are core's `Map<Zip<Chunks, Iter>, F>` as the image lays it out
  (the loads read them; `GenF.Layouts` has no entry for core's iterators).

  **The post, two-sided** (`WFcommon.md` section 3): a return implies `Model.atLocalRust ws zs ls = some v`, with
  `v`'s limbs in `a0`, `a1`; the stop is `assert_eq!`'s in `dot`, exactly where the Model is `none` (a chunk of a
  length other than `|zs|`): `a0 = 2 ∧ atLocalRust = none`. It writes only its stack.

  ## Main definitions

  * `MapAt`, `SumLocalPost`, `SumLocalStop`, `SumLocalC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Keccak.SumLocal.Model

namespace Rv64mc.ProofF.Keccak.SumLocal

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-- **The `Map` at `a`** of `ws.chunks(64).zip(ls)` and the closure's `&eq_z` (`zs`), read by a callee whose stack
pointer is `sp`. -/
def MapAt (env : EnvH) (sp a : Word) (ws zs ls : List E) (m : MachineState) : Prop :=
  a.toNat % 8 = 0 ∧ inWindow a 64 = true ∧ (a.toNat + 64 ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) ∧
    ESliceH env sp (m.getMem a) (m.getMem (a + 8#64)) ws m ∧ m.getMem (a + 16#64) = 64#64 ∧
    ESliceH env sp (m.getMem (a + 24#64)) (BitVec.ofNat 64 ls.length) ls m ∧
    m.getMem (a + 40#64) = 0#64 ∧
    m.getMem (a + 48#64) = BitVec.ofNat 64 (min ((ws.length + 63) / 64) ls.length) ∧
    (m.getMem (a + 56#64)).toNat % 8 = 0 ∧ inWindow (m.getMem (a + 56#64)) 24 = true ∧
    ((m.getMem (a + 56#64)).toNat + 24 ≤ env.stackLimit.toNat ∨ sp.toNat ≤ (m.getMem (a + 56#64)).toNat) ∧
    ESliceH env sp (m.getMem (m.getMem (a + 56#64) + 8#64)) (m.getMem (m.getMem (a + 56#64) + 16#64)) zs m

/-- **The sum, two-sided**: a return implies the Model's value, its limbs in `a0`, `a1`. -/
def SumLocalPost (ws zs ls : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  ∃ v, Model.atLocalRust ws zs ls = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2

/-- **The exact stop**: `dot`'s `assert_eq!`, only where the Model fails. -/
def SumLocalStop (ws zs ls : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ Model.atLocalRust ws zs ls = none

/-- **`E::sum` over `verify_layer`'s closure 3**: from the `Map` at `a0` (`MapAt`), it returns
`Model.atLocalRust ws zs ls`'s limbs where that has a value (`SumLocalPost`) and stops with `a0 = 2` exactly where it
has none (`SumLocalStop`); it writes only its stack. -/
def SumLocalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws zs ls, HoldsTH env p i need (fun regs m => MapAt env (regs .x2) (regs .x10) ws zs ls m)
    (SumLocalPost ws zs ls) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) (SumLocalStop ws zs ls)

end Rv64mc.ProofF.Keccak.SumLocal
