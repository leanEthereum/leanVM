/-
  Rv64mc.Proof.Bus.GkrBV.Defs

  What the second no-abort proof of `verify_gkr_grand_products` (`GkrBV`) shares. It is `GkrB`'s proof with one more
  conjunct in the postcondition: unless `Err`, the values (the result's second vector, its length at `+ 56`) hold
  `N_TREES = 3` elements (`ValLen`), what `verify_bus_balance`'s side loop needs for its bounds check on
  `tree_values[side]`.

  The values reach the `Ok` only from the entry's `[shared, shared, count]` or from the last layer's collect of
  `multilinear_eval` over the children. A layer's children are three unless a `next_scalars` call failed; then the
  shunt's residual holds the error, whose first word is never `usize::MAX` (`ResOkS`, from the shunt's third
  contract), and the residual check after the children takes the error path. So after the children, `k = 3` or the
  residual is an error (`DInvB`). Likewise the values are `k = 3` unless a `multilinear_eval` failed, which the
  residual check after the values catches (`ResOkE`); so after the values, `x23 = 3` (`TInvB`), and the `Ok`'s
  stores store it (`OInvB`).

  The proof reuses `GkrB`'s definitions and lemmas by name (this namespace opens `GkrB`); the names it redefines here
  (`SsW`, `SeW`, `DInvB`, `TInvB`, `FInvB`, `OInvB`) are `GkrB`'s with the conjunct added, and the parts that read
  them are restated in this namespace under their `GkrB` names.

  ## Main definitions

  * `ResOkS`, `ResOkE`, `SsW`, `SeW`: the two shunts' contracts with their residual's error stated
  * `ValLen`, `PostBV`, `specBV`, `DInvB`, `TInvB`, `FInvB`, `OInvB`
-/

import Rv64mc.Proof.Bus.GkrB.Fin

namespace Rv64mc.Proof.Bus.GkrBV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM Out PreT PostT ResOk HInv SInv DInv GInv TInv FInv OInv)
open Rv64mc.Proof.Bus.GkrB

/-! ### The shunts' residuals -/

/-- **The children's shunt's residual** (index 171): where the shunt returns `None` (`usize::MAX` in the slot) with
    the range not exhausted, `next_scalars` failed and the residual (at the shunt's fifth word) holds its error,
    whose first word is not `usize::MAX`, `Result<(), VerifierError>`'s `Ok` niche. -/
def ResOkS (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = 18446744073709551615#64 → m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) →
    m'.getMem (m.getMem (regs .x11 + 32#64)) ≠ 18446744073709551615#64

/-- **The values' shunt's residual** (index 172): where the shunt returns `None` (tag `0`) with the slice not
    exhausted, `multilinear_eval` failed and the residual (at the shunt's fourth word) holds its error, whose first
    word is not `usize::MAX`. -/
def ResOkE (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = 0#64 → m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) →
    m'.getMem (m.getMem (regs .x11 + 24#64)) ≠ 18446744073709551615#64

/-- The children's shunt with no abort, its vector's length bounded and its residual's error stated, with its heap
    use, under the slot apart from the residual. -/
def SsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => ShuntScalarsB.PreB env regs m ∧ Apart (regs .x10) 24 (m.getMem (regs .x11 + 32#64)) 16)
    (fun regs m r' m' => (ShuntScalarsBL.PostBL env regs m r' m' ∧ ResOkS regs m m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + ShuntScalarsB.shuntBudget regs m)
    ShuntScalarsT.OutT

/-- The values' shunt over `multilinear_eval` with no abort and its residual's error stated, with its heap use. -/
def SeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.ShuntEvalB.PreB env)
    (fun regs m r' m' => (Multilinear.ShuntEvalT.PostT regs m r' m' ∧ ResOkE regs m m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.ShuntEvalB.shBudget regs m)
    Multilinear.ShuntEvalT.OutT

/-! ### The contract -/

/-- **The values' length**: unless the result holds `Err`, the values (the result's second vector, its length at
    `+ 56`) of `3` elements. -/
def ValLen (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 → (m'.getMem (regs .x10 + 56#64)).toNat = 3

/-- The postcondition: `GkrB.PostB` and `ValLen`. -/
def PostBV (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ ValLen regs m'

/-- **`verify_gkr_grand_products` with no abort and its values' length**: `GkrB.PreB` to `PostBV`, writing at most
    `GkrT.Out`. -/
def specBV (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostBV env) Out

/-- **The children collected** (instruction 202): `GkrB.DInvB`, and three children or the residual (at `sp + 0xf8`)
    an error. -/
def DInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  GkrB.DInvB env ret top regs m N0 layer k R M ∧
    (k = 3 ∨ M.getMem (top + 18446744073709551448#64) ≠ 18446744073709551615#64)

/-- **The values collected** (instruction 378): `GkrB.TInvB`, and three values (`x23`). -/
def TInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  GkrB.TInvB env ret top regs m N0 layer R M ∧ (R .x23).toNat = 3

/-- **The epilogue** (instruction 39): `GkrB.FInvB` and `ValLen`. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  GkrB.FInvB env ret top regs m R M ∧ ValLen regs M

/-- **The `Ok`'s stores** (instruction 407): `GkrB.OInvB`, and three values (`x23`). -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  GkrB.OInvB env ret top regs m R M ∧ (R .x23).toNat = 3

end Rv64mc.Proof.Bus.GkrBV
