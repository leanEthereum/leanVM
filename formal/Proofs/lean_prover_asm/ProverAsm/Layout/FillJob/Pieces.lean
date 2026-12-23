module

public import ProverAsm.Layout.FillJob.Kit
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure22
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2

/-!
# The fills' trampolines: where each block closure's piece starts and ends

Each of the five `FillCtx::runs` trampolines inlines its table's block closure between two of its directives
(`FillBlockSpec`'s `hd` and `tl`): `hd` the guard's `subq` (`start - 32 t`) after the padding's copy and the store
of `32 t`, `tl` the label the guard's `jbe` and the closure both reach, the streaming's head. Both are **indices into
the ingested `code`**, not lines of the `.s` file: the ingestion drops `.Lfunc_begin`, the `.Ltmp` labels no
instruction refers to and the alignment directives that pad zero bytes (`Bridge/RustcIngest/Core.lean`), and renames
`.LBB<n>_<b>` to `.L<Fn>_<b>`.

`hd_pin` and `tl_pin` check each pair against the code: the directive after `hd` is the guard's `jbe` to the label
at `tl`.
-/

namespace ProverAsm.Contract.Layout.FillPieces

open NativeRustcX64

@[expose] public section

/-- The directive at `i` of `code` is a conditional jump to `l`. -/
def jccTo (code : List Directive) (i : Nat) (l : Label) : Bool :=
  match code[i]? with
  | some (.instr (.regular _ _ (.jcc _ l'))) => l' == l
  | _ => false

/-- The directive at `i` of `code` is the label `l`. -/
def labelAt (code : List Directive) (i : Nat) (l : Label) : Bool :=
  code[i]? == some (.label l)

/-- `SetTable`'s trampoline (`Closure0Closure22`): `hd` the guard's `subq %rbx, %rax`, `tl` `.LBB448_58`. -/
def setHd : Nat := 65
def setTl : Nat := 434

/-- `DerefTable`'s trampoline (`Closure0Closure23`): `hd` the guard's `subq %rbx, %rax`, `tl` `.LBB442_104`. -/
def derefHd : Nat := 67
def derefTl : Nat := 732

/-- `JumpTable`'s trampoline (`Closure2Closure2`): `hd` the guard's `subq %r14, %rcx`, `tl` `.LBB426_115`. -/
def jumpHd : Nat := 69
def jumpTl : Nat := 804

/-- `KeccakTable`'s trampoline (`Closure0Closure2`): `hd` the guard's `subq %r15, %rcx`, `tl` `.LBB420_229`. -/
def keccakHd : Nat := 82
def keccakTl : Nat := 2481

end

public section

theorem set_pin : (jccTo ProverX64V3Clmul.Witness.Closure0Closure22.code (setHd + 1) ".LClosure0Closure22_58" &&
    labelAt ProverX64V3Clmul.Witness.Closure0Closure22.code setTl ".LClosure0Closure22_58") = true := by decide +kernel

theorem deref_pin : (jccTo ProverX64V3Clmul.Witness.Closure0Closure23.code (derefHd + 1) ".LClosure0Closure23_104" &&
    labelAt ProverX64V3Clmul.Witness.Closure0Closure23.code derefTl ".LClosure0Closure23_104") = true := by decide +kernel

theorem jump_pin : (jccTo ProverX64V3Clmul.Witness.Closure2Closure2.code (jumpHd + 1) ".LClosure2Closure2_115" &&
    labelAt ProverX64V3Clmul.Witness.Closure2Closure2.code jumpTl ".LClosure2Closure2_115") = true := by decide +kernel

theorem keccak_pin : (jccTo ProverX64V3Clmul.Witness.Closure0Closure2.code (keccakHd + 1) ".LClosure0Closure2_229" &&
    labelAt ProverX64V3Clmul.Witness.Closure0Closure2.code keccakTl ".LClosure0Closure2_229") = true := by decide +kernel

end

end ProverAsm.Contract.Layout.FillPieces
