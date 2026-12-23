module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
public import ProverX64V3Clmul.Shim.ProgramNew.Contract

/-!
# `Program::new`'s cuts: the frame, the regions, the ghosts and the phases' boundaries

`<isa::program::Program>::new(out, compiled)` (`ProverX64V3Clmul.Isa.ProgramNew.code`, 2723 directives,
`.Lfunc_begin188` of the pinned assembly). Every walk of the function states its cuts over the layout
below; the boundary cuts between the phases are defined here, a phase's inner cuts in its own module.

**The frame** (region `0`, base ghost `17`): the six pushes and `subq $488`, then the return slot of
the calls: `fsz = 544` bytes below the return address, RSP `8` above the base past the prologue, so
the frame's offset of `X(%rsp)` is `X + 8` (`slot`).

**The regions** of every cut (`baseRs`):

| region | base ghost | bytes | what |
| --- | --- | --- | --- |
| 0 | 17 | 552 | the frame and the return address |
| 1 | 5 (RDI) | 216 | `out`, the `Result<Program, VerifierError>` |
| 2 | 4 (RSI) | 128 | `compiled`, the `CompiledProgram` (read-only) |
| 3–7 | 18–22 | 8 each | the GOT slots of `calloc`, `malloc`, `free`, `memcpy`, `memmove` (read-only) |
| 8 | 23 | 56 | `g_pow`'s `TABLES` (written only by its initializer) |
| 9, 10 | 24, 25 | 24 each | the jump tables `.LJTI188_0`, `.LJTI188_1` (read-only) |

A phase's own regions follow, from `11`.

**The ghosts**: `0` to `16` the entry's registers and return address, `17` the frame's base, `18` to
`25` the label regions' bases; from `30`, the function's values:

| ghost | value | frame slot |
| --- | --- | --- |
| 30 | `n`, the instructions' count (`prog.len`) | `224(%rsp)` until the IV |
| 31 | the stacked bytecode's buffer | `152(%rsp)` |
| 32 | `pc`, the instruction being encoded | `%r13` in the encode loop |
| 33 | `prog`'s buffer | |
| 34 | `48 (n - pc)`, the instructions' bytes left | `%r9`, `88(%rsp)` |
| 35 | the instruction's address, `prog`'s buffer plus `48 pc` (region 11) | `%rcx` |
| 36 | the stacked bytecode's capacity, `16 n` or `0` for `n = 0` | `232(%rsp)` |
| 40 | `16 n`, the stacked bytecode's length | `8(%rsp)` |
| 41 … 55 | `3n, 13n, 5n, 9n, 7n, 8n, 6n`, buffer `+ 24 n`, `11n, 10n, 14n, 12n, 2n, 4n, 128n` | `encW` |

**The phases** and their boundary cuts (directive, label):

- P0 (`Entry`): `entry` (0) to the first instruction's arm, or `err`;
- P1, the encode loop: `arm j` at the `j`th arm of `.LJTI188_0` (`.LBB188_19`, `_27`, `_34`, `_39`,
  `_46`, `_53`), the instruction `pc`'s tag `j`, to the next instruction's arm, `valid0`, or `err87`
  (a `KECCAK` whose flags no word encodes);
- P2, the check (`is_valid_encoding_of_a_leanisa_program`): `valid0` (`.LBB188_90`) to `iv` or `err`;
- P3, the IV: `iv` (`.LBB188_134`) to `chunk`;
- P4, the blocks: `chunk` (`.LBB188_137`) to the next `chunk` or `fin`;
- P5, the result: `fin` (`.LBB188_325`) to the return;
- P9, the failures: `err` (`.LBB188_132`) and `err87` (`.LBB188_87`) to the return.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The frame and the regions -/

/-- The frame: the six pushes, 488 bytes of locals and the calls' return slot. -/
abbrev fsz : Nat := 544

/-- The frame's offset of the local at `X(%rsp)`, past the prologue. -/
abbrev slot (X : Nat) : Nat := X + 8

/-- The C functions `Program::new` calls through their GOT slots. -/
def gotSyms : List Label := ["calloc", "malloc", "free", "memcpy", "memmove"]

/-- The label regions: the GOT slots, `TABLES`, the two jump tables. -/
def labs : List (Label × Nat) :=
  gotLabs gotSyms ++ [(ProverAsm.Statement.Build.X64.gPowTablesLabel, 56), (".LJTI188_0", 24),
    (".LJTI188_1", 24)]

/-- The label regions' indices. -/
def labsIdx : List (Label × Nat) := labs.mapIdx fun j q ↦ (q.1, 3 + j)

/-- The jump tables' words: entry `j` of table `t` (region `r`) the offset of its target. -/
def jtWords : List Write :=
  (jumpTables.zip [9, 10]).flatMap fun (t, r) ↦
    t.2.mapIdx fun j l ↦ ⟨r, 4 * j, 4, .bin .sub .W64 (.label l) (.label t.1)⟩

/-- The read-only regions: `compiled`, the GOT slots, the jump tables. -/
def roBase : List Nat := [2, 3, 4, 5, 6, 7, 9, 10]

/-- **The entry**: the frame, `out` (RDI), `compiled` (RSI), the label regions; `calloc` returns to
directive `37`. -/
def entry : Cut2 :=
  Cut2.entry fsz [(Reg64.rdi.idx, 216), (Reg64.rsi.idx, 128)] labs
    (gotWords 2 gotSyms ++ jtWords) (label_3Offset + 9) roBase

/-- The regions of every cut past the entry. -/
def baseRs : List (Nat × Nat) :=
  [(17, fsz + 8), (Reg64.rdi.idx, 216), (Reg64.rsi.idx, 128), (18, 8), (19, 8), (20, 8), (21, 8),
    (22, 8), (23, 56), (24, 24), (25, 24)]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 544, 8, .var 16⟩, ⟨0, 536, 8, .var Reg64.rbp.idx⟩, ⟨0, 528, 8, .var Reg64.r15.idx⟩,
    ⟨0, 520, 8, .var Reg64.r14.idx⟩, ⟨0, 512, 8, .var Reg64.r13.idx⟩, ⟨0, 504, 8, .var Reg64.r12.idx⟩,
    ⟨0, 496, 8, .var Reg64.rbx.idx⟩]

/-- The words of every cut past the prologue: the pushes, the GOT slots, the jump tables. -/
def baseW : List Write := pushW ++ gotWords 2 gotSyms ++ jtWords

/-- A word of the frame: the local at `X(%rsp)` holding `v`. -/
def slotW (X : Nat) (v : Sym) : Write := ⟨0, slot X, 8, v⟩

/-- `out` and `compiled`, kept at `296(%rsp)` and `192(%rsp)`. -/
def argsW : List Write := [slotW 296 (.ptr 1 0), slotW 192 (.ptr 2 0)]

/-- What every cut past the prologue may have written: the frame and `TABLES`. -/
def dirty0 : List (Nat × Nat × Nat) := [(0, 0, fsz), (8, 0, 56)]

/-- A cut past the prologue at directive `i`: the base regions and the cut's own `extra` (from region
`11`), the base words and `words`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (extra : List (Nat × Nat) := [])
    (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) (ro : List Nat := [])
    (dirty : List (Nat × Nat × Nat) := []) (born : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := baseRs ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  words := baseW ++ argsW ++ words
  aliases := aliases
  bounds := bounds
  dirty := dirty0 ++ dirty
  born := born
  labels := labsIdx
  ro := roBase ++ ro

/-! ## The encode loop's words -/

/-- The words `.LBB188_7` stores before the encode loop: the multiples of `n` the stores index by,
the stacked bytecode's buffer, length and capacity, and its byte count. -/
def encW : List Write :=
  [slotW 8 (.var 40), slotW 24 (.var 41), slotW 40 (.var 42), slotW 48 (.var 43), slotW 56 (.var 44),
    slotW 72 (.var 45), slotW 80 (.var 46), slotW 120 (.var 47), slotW 128 (.var 48),
    slotW 136 (.var 49), slotW 152 (.var 31), slotW 160 (.var 50), slotW 168 (.var 51),
    slotW 208 (.var 52), slotW 216 (.var 53), slotW 224 (.var 30), slotW 232 (.var 36),
    slotW 288 (.var 54), slotW 408 (.var 55)]

/-- The multiples of `n` the ghosts `40` to `55` hold, in order (ghost `48` the buffer plus `24 n`,
apart). -/
def encMult : List Nat := [16, 3, 13, 5, 9, 7, 8, 6, 0, 11, 10, 14, 12, 2, 4, 128]

/-! ## The boundary cuts -/

/-- The arms of `.LJTI188_0`, in the tag's order. -/
def armAt : List Nat :=
  [label_19Offset, label_27Offset, label_34Offset, label_39Offset,
    label_46Offset, label_53Offset]

/-- **At the arm of the instruction `pc`** (P1's start and end): RCX the instruction (region `11`,
48 bytes, base ghost `35`, read-only), R15 the next one's address, R13 `pc`, R9 `48 (n - pc)`. -/
def arm (j : Nat) : Cut2 :=
  mk (armAt.getD j 0) [(.rcx, .ptr 11 0), (.r15, .ptr 11 48), (.r13, .var 32), (.r9, .var 34)] encW
    (extra := [(35, 48)]) (ro := [11])

/-- **The encode loop's end** (`.LBB188_90`, P2's start): RBP `3 n`. -/
def valid0 : Cut2 := mk label_90Offset [(.rbp, .var 41)] encW

/-- **A `KECCAK` whose flags no word encodes** (`.LBB188_87`). -/
def err87 : Cut2 := mk label_87Offset [] encW

/-- **The failure** (`.LBB188_132`): the stacked bytecode's buffer and capacity; `drop_glue`'s call
returns to directive `859`. -/
def err : Cut2 :=
  mk label_132Offset [] [slotW 152 (.var 31), slotW 232 (.var 36)] (ret := label_132Offset + 6)

/-- **The IV** (`.LBB188_134`, P3's start): the stacked bytecode checked. -/
def iv : Cut2 := mk label_134Offset [] encW

/-- The IV's four words at `456(%rsp)` (ghosts `60` to `63`). -/
def ivW : List Write := (List.range 4).map fun j ↦ slotW (456 + 8 * j) (.var (60 + j))

/-- The words of the blocks' loop: the stacked bytecode's buffer, length and capacity, the IV, and
`bytecode.blocks`' capacity, buffer and length (ghosts `64`, `65`, `66`). -/
def chunkW : List Write :=
  [slotW 8 (.var 40), slotW 152 (.var 31), slotW 232 (.var 36), slotW 224 (.var 64),
    slotW 104 (.var 65), slotW 96 (.var 66)] ++ ivW

/-- **A block of the stacked bytecode** (`.LBB188_137`, P4's start and end): R13 the words left
(ghost `67`), RBP the next word's address (ghost `68`). -/
def chunk : Cut2 := mk label_137Offset [(.r13, .var 67), (.rbp, .var 68)] chunkW

/-- **The result** (`.LBB188_325`, P5's start). -/
def fin : Cut2 := mk label_325Offset [] chunkW

end

end ProverX64V3Clmul.Shim.ProgramNew
