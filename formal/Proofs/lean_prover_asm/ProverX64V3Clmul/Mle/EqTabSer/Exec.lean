module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqTableSerial
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqTableSerial

/-!
# `eq_table_serial`'s walks (x86-64)

`MultilinearEqTableSerial.code`: the six pushes and `push %rax` (a frame of 56 bytes), `n & 63`
checked below `59` (else `capacity_overflow`), `malloc(24 << n)` through its GOT slot, the result
checked nonzero (else `handle_error`), `fill_eq_doubling(r, n, buf, 1 << n)`, then the `Vec`
`(1 << n, buf, 1 << n)` stored at RDI and the epilogue.

Every walk runs in the frame's environment: region 0 the 72 bytes from 64 below the entry's RSP
(the return address of a call at offset 0, the pushes at 8 to 56, the entry's return address at
64).
- `wEntry` from the entry, region 1 `malloc`'s GOT slot (read-only, its word `malloc`'s address):
  to the call of `malloc` (back at directive 21), or to directive 13, where `wCap` calls
  `capacity_overflow`;
- `wAlloc` from directive 21: to the call of `fill_eq_doubling` (back at 31), or to directive 43,
  where `wErr` calls `handle_error`;
- `wExit` from directive 31, region 1 the `Vec`: its stores, the epilogue and `ret`.
-/

namespace ProverX64V3Clmul.Mle.EqTabSer

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearEqTableSerial

@[expose] public section

/-- At the entry: region 0 the frame, RSP its offset 64; region 1 `malloc`'s GOT slot. -/
def entryS : SState :=
  (initRo [1] [72, 8] [(.rsp, .ptr 0 64)]
    (aliases := [(.label "malloc@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "malloc")

/-- After `malloc`: RSP the frame's offset 8. -/
def allocS : SState := init [72] [(.rsp, .ptr 0 8)]

/-- After `fill_eq_doubling`: region 1 the `Vec` at RBX. -/
def exitS : SState := init [72, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- Before a call of a stop entry: region 0 the return slot, RSP its end. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- `n & 63`, as the entry computes it. -/
def nS : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 63)

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [13] 0 entryS
sym_walk wCap := run code (jumpTable code) [] 13 stopS
sym_walk wAlloc := run code (jumpTable code) [43] 21 allocS
sym_walk wErr := run code (jumpTable code) [] 43 stopS
sym_walk wExit := run code (jumpTable code) [] 31 exitS

@[expose] public section

/-- The entry's writes: the return address of the call of `malloc`, then the pushes. -/
def entryWrites : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .reg .r12⟩,
    ⟨0, 32, 8, .reg .r13⟩, ⟨0, 40, 8, .reg .r14⟩, ⟨0, 48, 8, .reg .r15⟩, ⟨0, 56, 8, .reg .rbp⟩]

/-- `malloc`'s size: `24 << (n & 63)`. -/
def sizeS : Sym := .bin .shl .W64 (.lit 24) nS

/-- The `Vec`'s stores: `(1 << n, buf, 1 << n)`. -/
def vecWrites : List Write :=
  [⟨1, 16, 8, .reg .r13⟩, ⟨1, 8, 8, .reg .r12⟩, ⟨1, 0, 8, .reg .r13⟩]

/-- The callee-saved register pushed at the frame's offset `16 + 8 j`, `j < 5`, or at `56`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

end

public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)

theorem entryMalloc : wEntry.S0.mem = entryWrites ∧ wEntry.S0.reg .rsp = some (.ptr 0 0) ∧
    wEntry.S0.reg .rdi = some sizeS ∧ wEntry.S0.reg .rbx = some (.reg .rdi) ∧
    wEntry.S0.reg .rbp = some nS ∧ wEntry.S0.reg .r14 = some (.reg .rdx) ∧
    wEntry.S0.reg .r15 = some (.reg .rsi) := by
  decide +kernel

theorem allocFill : wAlloc.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wAlloc.S1.reg .rsp = some (.ptr 0 0) ∧
    wAlloc.S1.reg .rdi = some (.reg .r15) ∧ wAlloc.S1.reg .rsi = some (.reg .r14) ∧
    wAlloc.S1.reg .rdx = some (.reg .rax) ∧
    wAlloc.S1.reg .rcx = some (.bin .shl .W64 (.lit 1) (.reg .rbp)) ∧
    wAlloc.S1.reg .r12 = some (.reg .rax) ∧
    wAlloc.S1.reg .r13 = some (.bin .shl .W64 (.lit 1) (.reg .rbp)) ∧
    keepsAll wAlloc.S1 [.rbx, .rbp, .r14, .r15] = true := by
  decide +kernel

theorem entryCap : wEntry.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem allocErr : wAlloc.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem entryWrites_in : ∀ w ∈ entryWrites, w.r = 0 ∧ w.off + w.n ≤ 64 := by decide

theorem entryWrites_pushed : ∀ j < 6, ∀ t < 8,
    findWrite 0 (16 + 8 * j + t) entryWrites = some (.reg (pushedAt j), t) := by
  decide

theorem vecWrites_in : ∀ w ∈ vecWrites, w.r = 1 ∧ w.off + w.n ≤ 24 := by decide

theorem vecWrites_find : ∀ t < 8, findWrite 1 (0 + t) vecWrites = some (.reg .r13, t) ∧
    findWrite 1 (8 + t) vecWrites = some (.reg .r12, t) ∧
    findWrite 1 (16 + t) vecWrites = some (.reg .r13, t) := by
  decide

theorem exitRet : wExit.S0.mem = vecWrites ∧ wExit.S0.reg .rsp = some (.ptr 0 72) ∧
    ∀ j < 6, wExit.S0.reg (pushedAt j) = some (.load 0 (16 + 8 * j) 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Mle.EqTabSer
