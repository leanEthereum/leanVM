module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverAsm.Statement.Bus.Layout
public import Bridge.ProverAsm.Statement.Tables
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `gkr::prove_products_with`'s cuts

`prove_products_with(leaves, ps)` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Bus.GkrProveProductsWith.code` (10442 directives; the walks use its literal
`jumpTargets`):

- the frame (region 0): RBP and five callee-saved registers pushed, 48 bytes below the return
  address; RBP the frame pointer at offset 40;
- the three `Leaves` at RSI (region 1, read-only, ghost 4): 288 bytes;
- the runtime's GOT slots it calls through (`gots`, regions 2 to 7, ghosts 18 to 23), label regions
  of the entry;
- the constants and statics the body reads RIP-relative (`consts`: `productsRodata`'s first eleven,
  `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT`), read-only label regions, each aligned as `tableAlign`
  says, the eleven constants' bytes as words (`constW`): at the entry regions 8 to 21 (ghosts 24 to
  37), from `f` on regions 10 to 23 (ghosts 400 to 413), after the local area and the return slot and
  before a cut's own regions (from 24);
- `andq $-64, %rsp; subq $3072, %rsp` (directives 8, 9): a 64-aligned local area (region 8, ghost
  24, new at `f`, its base the realigned RSP), and the 8 bytes below it, the callees' return slot
  (region 9, ghost 25, the alias `ptr 8 (-8)`).

The cuts, by the Rust (`gkr.rs:835–941`), each block of cuts in its own module:

- `E`: `entry` (0), `f` (10, after the realignment); then the assertion over the three `Leaves`
  and the clones of their `ones` (directives 11 to 295);
- `BL`: the three inlined `build_layers` (from `.LBB384_35`, directive 310);
- `R`, `LH`, `BIN`, `Q`, `RL`, `CH`, `RET`: the roots, the layer loop's head, the binary layer,
  the quaternary layer's setup, the round loop, the children, the result.

Ghosts: the fixed ones (2, 3, 4, 5 the entry's RCX, RDX, RSI, RDI; 16 the return address); 17 the frame's base; 4 the `Leaves`; 18 to 23 the GOT slots; 24 the local area's base, 25 the return slot's;
400 to 413 the constants.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The runtime's functions the body calls through their GOT slots, in `runtimeSyms`' order. -/
def gots : List Label := ["malloc", "realloc", "posix_memalign", "free", "memcpy", "syscall"]

/-- The constants the body reads RIP-relative: the labels and sizes of `productsRodata`'s first
eleven (`.LCPI384_0` to `.LCPI384_8`, `oneLabel`, `.Lanon.fa7b….153`); then the statics its inlined
dispatches read, at the sizes they read (the padding is never read, and may be unmapped):
`TOPOLOGY`'s 20 bytes, `POOL`'s 12, `GLOBAL_PANIC_COUNT`'s 8. -/
def consts : List (Label × Nat) :=
  (ProverAsm.Statement.Bus.productsRodata.take 11).map (fun t => (t.1, t.2.length)) ++
    [(ProverAsm.Runtime.topologyLabel, ProverX64V3Clmul.Runtime.topoBytes),
      (ProverAsm.Runtime.poolLabel, ProverX64V3Clmul.Runtime.poolStaticBytes),
      (ProverAsm.Runtime.globalPanicCountLabel, 8)]

/-- The constants' regions from `f` on: ghosts 400 on. -/
def constRs : List (Nat × Nat) := consts.mapIdx fun j c => (400 + j, c.2)

/-- The constants' labels, from region `r0`. -/
def constLabs (r0 : Nat) : List (Label × Nat) := consts.mapIdx fun j c => (c.1, r0 + j)

/-- The constants' regions, from region `r0`: read-only. -/
def constRo (r0 : Nat) : List Nat := (List.range consts.length).map (r0 + ·)

/-- The little-endian word of the 8 bytes from `o` of `bs`. -/
def wordAt8 (bs : List UInt8) (o : Nat) : Nat := ((List.range 8).map fun i => (bs.getD (o + i) 0).toNat * 256 ^ i).sum

/-- The eleven constants' bytes as words, from region `r0`. -/
def constW (r0 : Nat) : List Write :=
  ((ProverAsm.Statement.Bus.productsRodata.take 11).mapIdx fun j t =>
    (List.range (t.2.length / 8)).map fun i => (⟨r0 + j, 8 * i, 8, .lit (wordAt8 t.2 (8 * i))⟩ : Write)).flatten

/-- The constants' alignment, from region `r0` (`tableAlign`). -/
def constAl (r0 : Nat) : List (Sym × Nat) := consts.mapIdx fun j c => alignFact (r0 + j) (ProverAsm.Statement.tableAlign c.1)

/-- The entry: the frame (48 bytes), the three `Leaves` (region 1), the GOT slots (regions 2 to 7)
and the constants (regions 8 to 21). -/
def entry : Cut2 :=
  Cut2.entry 48 [(4, 288)] (gotLabs gots ++ consts) (gotWords 1 gots ++ constW 8) 0 (gotRo 1 6 ++ constRo 8)
    (constAl 8)

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 1 gots

/-- The GOT slots' label regions. -/
def labs : List (Label × Nat) := gots.mapIdx fun j l => (gotLabel l, 2 + j)

/-- The regions every cut from `f` on has: the frame, the `Leaves`, the GOT slots, the local area
(region 8, ghost 24) and the callees' return slot below it (region 9, ghost 25). -/
def baseRs : List (Nat × Nat) :=
  [(17, 56), (4, 288), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8), (23, 8), (24, 3072), (25, 8)]

/-- The read-only regions: the `Leaves` and the GOT slots. -/
def roRs : List Nat := [1, 2, 3, 4, 5, 6, 7]

/-- The local area's alignment. -/
def alignB : List (Sym × Nat) := [alignFact 8 64, alignFact 8 32, alignFact 8 16]

/-- After the realignment (directive 10): RSP the local area's base; its walk's `malloc` returns to
49. -/
def f : Cut2 where
  i := 10
  ret := 49
  rs := baseRs ++ constRs
  regs := [(.rsp, .ptr 8 0), (.rbp, .ptr 0 40), (.rdi, .var 5), (.rsi, .ptr 1 0), (.rdx, .var 3)]
  words := pushW ++ gotW ++ constW 10
  labels := labs ++ constLabs 10
  aliases := [(.ptr 8 (-8), 9, 0)]
  bounds := alignB ++ constAl 10
  ro := roRs ++ constRo 10
  born := [8, 9]
  dirty := [(0, 0, 48)]

/-- The cuts' directives. -/
def cuts : List Nat := [10]

end

end ProverAsm.Bus.X64.Products
