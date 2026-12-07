module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The fold's symbolic start states (x86-64)

The states the executor runs the fold's blocks from: the frame (`Run.frameState`) with the
registers each block reads. At the loop head `b62` (`headS`): RBX the level `z` (bounded by `32`),
RAX a copy of it, R13 the path's node `z` (`pathSym`, an indexed pointer into the frame), R12
hasher A, R15 hasher B, RBP `P`'s address. Between the calls (`hashS`): R12, R15, RBP.
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustcX64.Sym

@[expose] public section

/-- R13 at level `z` (RBX): the path's node `z`, at `3836 + 16 z`. -/
def pathSym : Sym := .bin .add .W64 (.ptr 0 3836) (.bin .mul .W64 (.reg .rbx) (.lit 16))

/-- `b62`'s bit test: bit `z` (RBX) of the leaf index (R14) is `0`. -/
def bitC : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.lit 1) (.reg .rbx)) (.reg .r14)) (.lit 0)

/-- The path's node `z`'s index in the path, `16 z`. -/
def idxS : Sym := .bin .mul .W64 (.reg .rbx) (.lit 16)
/-- The path's node `z`'s low word. -/
def sibLo : Sym := .loadx 0 3836 idxS 8
/-- The path's node `z`'s high word. -/
def sibHi : Sym := .loadx 0 3844 idxS 8

/-- `z + 1`. -/
def z1S : Sym := .bin .add .W64 (.reg .rbx) (.lit 1)

/-- The node address's index `(e >> z) >> 1`, as `b62` stores it. -/
def adrLoS : Sym := .bin .shr .W32 (.bin .shr .W64 (.reg .r14) (.reg .rbx)) (.lit 1)
/-- The node address's level, its low 16 bits. -/
def adrLvS : Sym := .un .trunc .W16 z1S
/-- The node address's level, its third byte. -/
def adrHiS : Sym := .un .trunc .W8 (.bin .shr .W32 (.un .trunc .W32 z1S) (.lit 16))

/-- R12 hasher A, R15 hasher B, RBP `P`'s address. -/
def kHash : List (Reg64 × Sym) := [(.r12, .ptr 0 1776), (.r15, .ptr 0 280), (.rbp, .ptr 0 96)]

/-- The loop head `b62` at level `z` (RBX, below `32`). -/
def headS : SState :=
  Run.frameState ((.rax, .reg .rbx) :: (.r13, pathSym) :: kHash) [] [(.reg .rbx, 32)]

/-- Between the level's calls. -/
def hashS : SState := Run.frameState kHash

/-- The loop's test `b68` and the comparison `b69`. -/
def tailS : SState := Run.frameState []

end

end NativeRustcX64.XmssVerifyProof.Fold
