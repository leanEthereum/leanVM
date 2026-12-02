/-
  Rv64mcFaithful.ProofF.Keccak.Callees

  **Track K's copies of the cross-track contracts its wave K1 calls, flagged for reconciliation** (`waves.md` 2.3,
  `WFcommon.md` section 7): tracks F and T freeze them in their own branches, which are not on wave K1's base. Each
  definition here is the owner's current statement verbatim, in track K's namespace, so that K1's theorems take it
  as a named hypothesis; the commit that last changed each:

  * `ClmulC`, `DotStop`: F1, `ed4b1d0c9` (`Shared/Contracts/{Field,Multilinear}.lean`);
  * `DotPost`, `DotC`: F1, `2768d7a34` (two-sided);
  * `EListAtH`, `ESliceH`: F1, `b9be43ce5` (review of F1: over `GenF.Layouts.E`, no alignment asked of an empty
    slice); unchanged at `formal/rv64mc-faithful-wf2`;
  * `MemsetGH`: T1, `346e62c79` (`Mem/Defs.lean`), unchanged at `formal/rv64mc-faithful-wt1`.

  At the merge the lead replaces each by the owner's (`Shared.Contracts.X`, `Mem.MemsetGH`) and deletes this module;
  the statements are identical, so no proof changes.

  ## Main definitions

  * `ClmulC`, `EListAtH`, `ESliceH`, `DotPost`, `DotStop`, `DotC`, `MemsetGH`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Spec.Field.EMul
import Rv64mc.Spec.Multilinear.Dot
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.Keccak.Callees

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.BytecodeNew (DstOk)

/-- **`clmul(a, b)`** (F1's `Shared.Contracts.ClmulC`, verbatim): the carry-less product `Model.clmul a b`, low word
in `a0`, high word in `a1`; it writes only its stack and never stops. -/
def ClmulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) Clmul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`es` from `ptr`** (F1's `Shared.Contracts.EListAtH`, verbatim): element `k`'s limbs at `ptr + 16 k` (`EAtH`,
over `GenF.Layouts.E`), the slice's end below `2^64`. -/
def EListAtH (m : MachineState) (ptr : Word) (es : List (Word × Word)) : Prop :=
  ptr.toNat + GenF.Layouts.E.byteSize * es.length < 2 ^ 64 ∧
    ∀ k (h : k < es.length), EAtH m (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) es[k]

/-- **A slice `&[E]` at `(ptr, len)`** (F1's `Shared.Contracts.ESliceH`, verbatim) for a callee whose stack pointer
is `sp`: `len` the length of `xs`, `xs`'s limbs from `ptr` (`EListAtH`), and a nonempty slice's pointer 8-aligned
and its bytes in a window and outside the callee's stack. An empty slice asks nothing of its pointer. -/
def ESliceH (env : EnvH) (sp ptr len : Word) (xs : List E) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 xs.length ∧ EListAtH m ptr (xs.map Model.limbs) ∧
    (xs = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (GenF.Layouts.E.byteSize * xs.length) = true ∧
      (ptr.toNat + GenF.Layouts.E.byteSize * xs.length ≤ env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat)))

/-- **`dot`'s result, two-sided** (F1's, verbatim): a return implies the Model succeeded, with the returned limbs. -/
def DotPost (xs ys : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  ∃ v, Model.dotRust xs ys = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2

/-- `dot`'s stop (F1's, verbatim): `assert_eq!`'s panic, only where the Model fails (the lengths differ). -/
def DotStop (xs ys : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ Model.dotRust xs ys = none

/-- **`dot(left, right)`** (F1's `Shared.Contracts.DotC`, verbatim). -/
def DotC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsTH env p i need
    (fun regs m => ESliceH env (regs .x2) (regs .x10) (regs .x11) xs m ∧
      ESliceH env (regs .x2) (regs .x12) (regs .x13) ys m)
    (DotPost xs ys) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) (DotStop xs ys)

/-- **`memset(dst, c, n)`, general** (T1's `Mem.MemsetGH`, verbatim): the `n` bytes from `dst` are `c`'s low byte,
every other byte outside its stack kept; it writes its stack and the doublewords from `dst` rounded down to
`dst + n`, and never stops. Its argument: `dst` in the heap or the caller's stack. -/
def MemsetGH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => DstOk env (regs .x2) (regs .x10) (regs .x12).toNat)
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = (regs .x11).truncate 8) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)

end Rv64mc.ProofF.Keccak.Callees
