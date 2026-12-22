module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul

/-!
# `verifier::field::clmul`'s cut

`clmul(a, b)` of the pinned assembly (`ProverX64V3Clmul.Verifier.FieldClmul.code`): no branch, no
call, no memory written but its pushes. The entry cut has the frame (the six pushes, 48 bytes below
the return address) and the thirteen constants `.LCPI1155_*` as read-only label regions (regions 1
to 13, base ghosts 18 to 30) with their words, the three `vmovdqa` reads aligned (`alignW`).

One walk from the entry to `ret` runs out of memory (over 10 GB): the `vpshufb`s with a register
mask (the nibble tables of the bit reversal) make each byte a 16-way choice, and the products
multiply those. The walks need cuts after the reversal (`xmm1` the reversed operands, named as
ghosts) and after the vector products, before they can be added.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FieldClmul

set_option Elab.async false

@[expose] public section

/-- The constants: their labels and sizes. -/
def labs : List (Label × Nat) := [
    (".LCPI1155_0", 16),
    (".LCPI1155_1", 16),
    (".LCPI1155_2", 16),
    (".LCPI1155_3", 16),
    (".LCPI1155_4", 32),
    (".LCPI1155_5", 32),
    (".LCPI1155_6", 32),
    (".LCPI1155_7", 32),
    (".LCPI1155_8", 32),
    (".LCPI1155_9", 32),
    (".LCPI1155_10", 32),
    (".LCPI1155_11", 8),
    (".LCPI1155_12", 32)]

/-- The constants' words. -/
def labW : List Write := [
    ⟨1, 0, 8, .lit 0x1020304050607⟩,
    ⟨1, 8, 8, .lit 0x8090a0b0c0d0e0f⟩,
    ⟨2, 0, 8, .lit 0xf0f0f0f0f0f0f0f⟩,
    ⟨2, 8, 8, .lit 0xf0f0f0f0f0f0f0f⟩,
    ⟨3, 0, 8, .lit 0xe060a020c0408000⟩,
    ⟨3, 8, 8, .lit 0xf070b030d0509010⟩,
    ⟨4, 0, 8, .lit 0xe060a020c040800⟩,
    ⟨4, 8, 8, .lit 0xf070b030d050901⟩,
    ⟨5, 0, 8, .lit 0x2222222222222222⟩,
    ⟨5, 8, 8, .lit 0x2222222222222222⟩,
    ⟨5, 16, 8, .lit 0x2222222222222222⟩,
    ⟨5, 24, 8, .lit 0x1111111111111111⟩,
    ⟨6, 0, 8, .lit 0x1111111111111111⟩,
    ⟨6, 8, 8, .lit 0x1111111111111111⟩,
    ⟨6, 16, 8, .lit 0x1111111111111111⟩,
    ⟨6, 24, 8, .lit 0x4444444444444444⟩,
    ⟨7, 0, 8, .lit 0x2222222222222222⟩,
    ⟨7, 8, 8, .lit 0x1111111111111111⟩,
    ⟨7, 16, 8, .lit 0x4444444444444444⟩,
    ⟨7, 24, 8, .lit 0x2222222222222222⟩,
    ⟨8, 0, 8, .lit 0x4444444444444444⟩,
    ⟨8, 8, 8, .lit 0x4444444444444444⟩,
    ⟨8, 16, 8, .lit 0x1111111111111111⟩,
    ⟨8, 24, 8, .lit 0x4444444444444444⟩,
    ⟨9, 0, 8, .lit 0x4444444444444444⟩,
    ⟨9, 8, 8, .lit 0x2222222222222222⟩,
    ⟨9, 16, 8, .lit 0x8888888888888888⟩,
    ⟨9, 24, 8, .lit 0x1111111111111111⟩,
    ⟨10, 0, 8, .lit 0x1111111111111111⟩,
    ⟨10, 8, 8, .lit 0x8888888888888888⟩,
    ⟨10, 16, 8, .lit 0x2222222222222222⟩,
    ⟨10, 24, 8, .lit 0x8888888888888888⟩,
    ⟨11, 0, 8, .lit 0x8888888888888888⟩,
    ⟨11, 8, 8, .lit 0x4444444444444444⟩,
    ⟨11, 16, 8, .lit 0x4444444444444444⟩,
    ⟨11, 24, 8, .lit 0x2222222222222222⟩,
    ⟨12, 0, 8, .lit 0x8888888888888888⟩,
    ⟨13, 0, 8, .lit 0x2222222222222222⟩,
    ⟨13, 8, 8, .lit 0x1111111111111111⟩,
    ⟨13, 16, 8, .lit 0x4444444444444444⟩,
    ⟨13, 24, 8, .lit 0x8888888888888888⟩]

/-- The constants `vmovdqa` loads, `.LCPI1155_1` to `_3` (regions 2 to 4), are 16-byte aligned. -/
def alignW : List (Sym × Nat) := [alignFactAt 2 0 16, alignFactAt 3 0 16, alignFactAt 4 0 16]

/-- The entry: the frame and the constants. -/
def entry : Cut2 := { Cut2.entry 48 [] labs labW 0 ((List.range 13).map (1 + ·)) with bounds := alignW }

end

end ProverAsm.Bus.X64.LayoutTables.Clmul
