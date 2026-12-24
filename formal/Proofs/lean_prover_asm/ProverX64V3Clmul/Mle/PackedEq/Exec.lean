module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq

/-!
# `packed_eq`'s walks (x86-64)

`MultilinearPackedEq.code`: five pushes and `sub $16, %rsp` (a frame of 56 bytes),
`malloc(24 << n)` through its GOT slot, the result checked nonzero (else `handle_error`),
`fill_eq_table(r, n, buf, 1 << n)`, then `W = (1 << n) >> 3`: for `W = 0` the pointer `64`, else
`posix_memalign(&slot, 64, 192 W)` (failure to `handle_error`) and the packing loop; the `Vec`
`(W, p, W)` stored at R14, the pops and the tail call of `free(buf)`.

Every walk but the loop's runs in the frame's environment: region 0 the 72 bytes from 64 below the
entry's RSP (the return address of a call at offset 0, the slot `posix_memalign` writes at 16, the
pushes at 24 to 56, the entry's return address at 64).
- `wEntry` from the entry, region 1 `malloc`'s GOT slot: to the call of `malloc` (back at 14);
- `wAlloc` from 14: to the call of `fill_eq_table` (back at 24), or to directive 93, where `wErr`
  calls `handle_error`;
- `wFill` from 24, region 1 `posix_memalign`'s GOT slot: for `W = 0` to directive 80 (the exit), else
  to the call of `posix_memalign` (back at 34);
- `wPost` from 34: to directive 97, where `wErr2` calls `handle_error`, or to the loop's head 48;
- `wLoop` from 48, region 0 the 192 bytes of `buf` at `RBX + RCX`, region 1 the 192 bytes of `p` at
  `RAX + RCX` (32-aligned): one block of eight weights packed, back to 48 or on to 80;
- `wExit` from 80, region 1 the `Vec` at R14, region 2 `free`'s GOT slot: its stores, the pops and
  the jump to `free`.
-/

namespace ProverX64V3Clmul.Mle.PackedEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearPackedEq

@[expose] public section

/-- At the entry: region 0 the frame, RSP its offset 64; region 1 `malloc`'s GOT slot. -/
def entryS : SState :=
  (initRo [1] [72, 8] [(.rsp, .ptr 0 64)]
    (aliases := [(.label "malloc@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "malloc")

/-- After `malloc`, or after `posix_memalign`: RSP the frame's offset 8. -/
def allocS : SState := init [72] [(.rsp, .ptr 0 8)]

/-- After `fill_eq_table`: RSP the frame's offset 8; region 1 `posix_memalign`'s GOT slot. -/
def fillS : SState :=
  (initRo [1] [72, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "posix_memalign@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8
      (.label "posix_memalign")

/-- Before a call of a stop entry: region 0 the return slot, RSP its end. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- At the exit: RSP the frame's offset 8; region 1 the `Vec` at R14; region 2 `free`'s GOT slot. -/
def exitS : SState :=
  (initRo [2] [72, 24, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
    (aliases := [(.label "free@GOTPCREL", 2, 0)])).withKnownBytes 2 0 8 (.label "free")

/-- At the loop's head: region 0 the block of `buf` at `RBX + RCX`, region 1 the block of `p` at
`RAX + RCX`, 32-aligned. -/
def loopS : SState :=
  init [192, 192] [] (bounds := [alignFact 1 32])
    (aliases := [(.bin .add .W64 (.reg .rbx) (.reg .rcx), 0, 0),
      (.bin .add .W64 (.reg .rax) (.reg .rcx), 1, 0)])

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [] 0 entryS
sym_walk wAlloc := run code (jumpTable code) [93] 14 allocS
sym_walk wErr := run code (jumpTable code) [] 93 stopS
sym_walk wFill := run code (jumpTable code) [80] 24 fillS
sym_walk wPost := run code (jumpTable code) [97, 48] 34 allocS
sym_walk wErr2 := run code (jumpTable code) [] 97 stopS
sym_walk wLoop := run code (jumpTable code) [48, 80] 48 loopS
sym_walk wExit := run code (jumpTable code) [] 80 exitS

@[expose] public section

/-- `malloc`'s size: `24 << n`. -/
def sizeS : Sym := .bin .shl .W64 (.lit 24) (.reg .rdx)

/-- The entry's writes: the return address of the call of `malloc`, then the pushes. -/
def entryWrites : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 24, 8, .reg .rbx⟩, ⟨0, 32, 8, .reg .r12⟩, ⟨0, 40, 8, .reg .r13⟩,
    ⟨0, 48, 8, .reg .r14⟩, ⟨0, 56, 8, .reg .r15⟩]

/-- The callee-saved register pushed at the frame's offset `24 + 8 j`, `j < 5`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | _ => .r15

/-- The blocks: `W = (1 << n) >> 3`, R15 after `fill_eq_table`. -/
def wS : Sym := .bin .shr .W64 (.reg .r15) (.lit 3)

/-- `posix_memalign`'s size `192 W`, as `(W << 6) + 2 (W << 6)`. -/
def bytesS : Sym :=
  .bin .add .W64 (.bin .shl .W64 wS (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 wS (.lit 6)) (.lit 2))

/-- The writes before `posix_memalign`: the slot zeroed, the return address. -/
def fillWrites : List Write := [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .lit 0⟩]

/-- A word of `buf`'s block as the blend leaves it: its low and high halves joined. -/
def blendS (o : Nat) : Sym :=
  .bin .or .W64 (.un .trunc .W32 (.load 0 o 8))
    (.bin .shl .W64 (.bin .shr .W64 (.load 0 o 8) (.lit 32)) (.lit 32))

/-- Where word `q` of a `Weights8`'s arrays comes from in the block of eight entries: `lo[q]`,
`hi[q]` word `q % 2` of entry `2 (q / 2)`, `2 (q / 2) + 1`; `c2[q]` word 2 of entry `q`. -/
def loOff (q : Nat) : Nat := 24 * (2 * (q / 2)) + 8 * (q % 2)
def hiOff (q : Nat) : Nat := 24 * (2 * (q / 2) + 1) + 8 * (q % 2)
def c2Off (q : Nat) : Nat := 24 * q + 16

/-- The loop's stores. -/
def packWrites : List Write :=
  [⟨1, 184, 8, .load 0 184 8⟩, ⟨1, 176, 8, .load 0 160 8⟩, ⟨1, 168, 8, .load 0 136 8⟩,
    ⟨1, 160, 8, .load 0 112 8⟩, ⟨1, 152, 8, .load 0 88 8⟩, ⟨1, 144, 8, .load 0 64 8⟩,
    ⟨1, 136, 8, .load 0 40 8⟩, ⟨1, 128, 8, .load 0 16 8⟩,
    ⟨1, 120, 8, blendS 176⟩, ⟨1, 112, 8, blendS 168⟩, ⟨1, 104, 8, blendS 128⟩,
    ⟨1, 96, 8, blendS 120⟩, ⟨1, 88, 8, blendS 80⟩, ⟨1, 80, 8, blendS 72⟩, ⟨1, 72, 8, blendS 32⟩,
    ⟨1, 64, 8, blendS 24⟩, ⟨1, 56, 8, blendS 152⟩, ⟨1, 48, 8, blendS 144⟩,
    ⟨1, 40, 8, blendS 104⟩, ⟨1, 32, 8, blendS 96⟩, ⟨1, 24, 8, blendS 56⟩, ⟨1, 16, 8, blendS 48⟩,
    ⟨1, 8, 8, blendS 8⟩, ⟨1, 0, 8, blendS 0⟩]

/-- The loop's next offset `RCX + 192`. -/
def rcxS : Sym := .bin .add .W64 (.lit 192) (.reg .rcx)

/-- The `Vec`'s stores: `(W, p, W)`. -/
def vecWrites : List Write :=
  [⟨1, 16, 8, .reg .r15⟩, ⟨1, 8, 8, .reg .rax⟩, ⟨1, 0, 8, .reg .r15⟩]

end

public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)

theorem entryMalloc : wEntry.S0.mem = entryWrites ∧ wEntry.S0.reg .rsp = some (.ptr 0 0) ∧
    wEntry.S0.reg .rdi = some sizeS ∧ wEntry.S0.reg .r12 = some (.reg .rdx) ∧
    wEntry.S0.reg .r13 = some (.reg .rsi) ∧ wEntry.S0.reg .r14 = some (.reg .rdi) ∧
    keepsAll wEntry.S0 [.rbp] = true := by
  decide +kernel

theorem allocFill : wAlloc.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wAlloc.S1.reg .rsp = some (.ptr 0 0) ∧
    wAlloc.S1.reg .rdi = some (.reg .r13) ∧ wAlloc.S1.reg .rsi = some (.reg .r12) ∧
    wAlloc.S1.reg .rdx = some (.reg .rax) ∧
    wAlloc.S1.reg .rcx = some (.bin .shl .W64 (.lit 1) (.reg .r12)) ∧
    wAlloc.S1.reg .rbx = some (.reg .rax) ∧
    wAlloc.S1.reg .r15 = some (.bin .shl .W64 (.lit 1) (.reg .r12)) ∧
    keepsAll wAlloc.S1 [.rbp, .r12, .r13, .r14] = true := by
  decide +kernel

theorem allocErr : wAlloc.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem fillNone : wFill.S0.mem = [] ∧ wFill.S0.reg .rsp = some (.ptr 0 8) ∧
    wFill.S0.reg .rax = some (.lit 64) ∧ wFill.S0.reg .r15 = some wS ∧
    keepsAll wFill.S0 [.rbx, .rbp, .r14] = true := by
  decide +kernel

theorem fillCall : wFill.S1.mem = fillWrites ∧ wFill.S1.reg .rsp = some (.ptr 0 0) ∧
    wFill.S1.reg .rdi = some (.ptr 0 16) ∧ wFill.S1.reg .rsi = some (.lit 64) ∧
    wFill.S1.reg .rdx = some bytesS ∧ wFill.S1.reg .r12 = some bytesS ∧
    wFill.S1.reg .r15 = some wS ∧ keepsAll wFill.S1 [.rbx, .rbp, .r14] = true := by
  decide +kernel

theorem postErr : wPost.S0.reg .rsp = some (.ptr 0 8) ∧ wPost.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem postLoop : wPost.S2.mem = [] ∧ wPost.S2.reg .rsp = some (.ptr 0 8) ∧
    wPost.S2.reg .rax = some (.load 0 16 8) ∧ wPost.S2.reg .rcx = some (.lit 0) ∧
    keepsAll wPost.S2 [.rbx, .rbp, .r12, .r14, .r15] = true := by
  decide +kernel

theorem loopStep : wLoop.S0.mem = packWrites ∧
    wLoop.S0.reg .rcx = some rcxS ∧ keepsAll wLoop.S0 [.rax, .rbx, .rsp, .rbp, .r12, .r14, .r15] = true := by
  decide +kernel

theorem packWrites_in : ∀ w ∈ packWrites, w.r = 1 ∧ w.off + w.n ≤ 192 := by decide

theorem packWrites_find : ∀ q < 8, ∀ t < 8,
    findWrite 1 (8 * q + t) packWrites = some (blendS (loOff q), t) ∧
    findWrite 1 (64 + 8 * q + t) packWrites = some (blendS (hiOff q), t) ∧
    findWrite 1 (128 + 8 * q + t) packWrites = some (.load 0 (c2Off q) 8, t) := by
  decide

theorem exitFree : wExit.S0.mem = vecWrites ∧ wExit.S0.reg .rsp = some (.ptr 0 64) ∧
    wExit.S0.reg .rdi = some (.reg .rbx) ∧ keepsAll wExit.S0 [.rbp] = true ∧
    ∀ j < 5, wExit.S0.reg (pushedAt j) = some (.load 0 (24 + 8 * j) 8) := by
  decide +kernel

theorem entryWrites_in : ∀ w ∈ entryWrites, w.r = 0 ∧ w.off + w.n ≤ 64 := by decide

theorem entryWrites_pushed : ∀ j < 5, ∀ t < 8,
    findWrite 0 (24 + 8 * j + t) entryWrites = some (.reg (pushedAt j), t) := by
  decide

theorem fillWrites_in : ∀ w ∈ fillWrites, w.r = 0 ∧ (w.off = 0 ∨ w.off = 16) ∧ w.n = 8 := by decide

theorem vecWrites_in : ∀ w ∈ vecWrites, w.r = 1 ∧ w.off + w.n ≤ 24 := by decide

theorem vecWrites_find : ∀ t < 8, findWrite 1 (0 + t) vecWrites = some (.reg .r15, t) ∧
    findWrite 1 (8 + t) vecWrites = some (.reg .rax, t) ∧
    findWrite 1 (16 + t) vecWrites = some (.reg .r15, t) := by
  decide

end

end ProverX64V3Clmul.Mle.PackedEq
