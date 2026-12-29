module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# The memory image's closure: its cuts

The cut proof of `build::{closure#5}::{closure#2}` (`Closure5Closure2.code`), the memory image's
`for_each_chunk` closure, runs on these cuts (`Cut2`). The regions, common to all from `c50` on
(`rsB`):

- `0`, the frame (ghost `17`, 488 bytes): the 8 bytes where a call pushes its return address, the
  424 bytes from RSP after the prologue, the six pushed callee-saved registers and the return
  address; frame offset `o` of the code is region offset `o + 8`;
- `1`, the environment (ghost `5`, RDI at the entry, 32 bytes);
- `2`, `3`, the label regions: `memcpy`'s GOT slot (ghost `18`) and `Cell::UNWRITTEN` (ghost `19`);
- `4` the page log's byte (ghost `21`), `5` the pair `(&page_log, &gpow)` (ghost `22`), `6` the
  columns' addresses (ghost `23`), `7` the memory (ghost `24`), `8` `gpow`'s `Vec` (ghost `25`,
  from the line's head on).

A cut may add region `9` (ghost `26`): the page's slot in the pages' buffer (`c61`), the cell
(`cL j`, `cM j`), or the 64 bytes of a column's line that a non-temporal copy writes (`cN c`); and
region `10` (ghost `27`), `gpow`'s word of the cell's count (`cM j`).

The other ghosts: `28` the block, `29` the block's page (`0` for none), `30` the frame word `8`
(`F + 160 - 8192·t`), `31` to `35` the frame words `64` to `96`, `36` to `38` the frame words `16`
to `32`, `39` the line's RBX (`1024·t + 8·L + 7`), `40` its RBP (`-64·L`), `41` and `42` a cut's
own values, `43` the frame word `56`, `44` to `49` the copies' callee-saved registers, `50 + 8c + j`
the line buffer's word of cell `j`, column `c` (frame offset `160 + 64c + 8j`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)

@[expose] public section

/-! ## Directives -/

/-- Cell `j`'s load (`.LBB329_13`, `_28`, …, `_52`): RDI the cell. -/
def lAt (j : Nat) : Nat := [136, 162, 188, 214, 240, 266, 292, 317].getD j 0

/-- After cell `j`'s bound check: its words read, `gpow`'s word loaded. -/
def mAt (j : Nat) : Nat := lAt j + 5

/-- After column `c`'s first `memcpy`. -/
def r1At (c : Nat) : Nat := [355, 406, 455, 504].getD c 0

/-- Column `c`'s non-temporal copy of a whole line. -/
def nAt (c : Nat) : Nat := [363, 414, 463, 512].getD c 0

/-- Column `c`'s tail copy. -/
def tAt (c : Nat) : Nat := [369, 420, 469, 83].getD c 0

/-- After column `c`'s second `memcpy`. -/
def r2At (c : Nat) : Nat := [389, 439, 488, 101].getD c 0

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [50, 61, 113, 38, 519] ++ (List.range 8).map lAt ++ (List.range 8).map mAt ++
    (List.range 4).map r1At ++ (List.range 4).map nAt ++ (List.range 4).map tAt ++ (List.range 4).map r2At

/-! ## Regions and words -/

/-- The regions from `c50` on (`9`, `gpow`'s, from the line's head on). -/
def rsB : List (Nat × Nat) :=
  [(17, 488), (5, 32), (18, 8), (19, 32), (21, 1), (22, 16), (23, 32), (24, 32), (25, 24)]

/-- The read-only regions. -/
def roB : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The label regions: `memcpy`'s GOT slot and `Cell::UNWRITTEN`. -/
def labs : List (Label × Nat) := [("memcpy@GOTPCREL", 2), (unwrittenCellLabel, 3)]

/-- The pushed registers and the return address, in the entry frame. -/
def savedWords : List Write :=
  [⟨0, 480, 8, .var 16⟩, ⟨0, 472, 8, .var 7⟩, ⟨0, 464, 8, .var 15⟩, ⟨0, 456, 8, .var 14⟩,
    ⟨0, 448, 8, .var 13⟩, ⟨0, 440, 8, .var 12⟩, ⟨0, 432, 8, .var 1⟩]

/-- `memcpy`'s GOT slot and `Cell::UNWRITTEN`'s 32 zero bytes. -/
def labWords : List Write :=
  [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .lit 0⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩,
    ⟨3, 24, 8, .lit 0⟩]

/-- A frame word: frame offset `o`, ghost `j`. -/
def fw (o j : Nat) : Write := ⟨0, o + 8, 8, .var j⟩

/-- The frame words a block reads: the columns' addresses (`48`), the block's words (`64` to
`96`), the page log's, the memory's and the pair's addresses, the claim's end. -/
def blockWords : List Write :=
  [fw 48 23, fw 64 31, fw 72 32, fw 80 33, fw 88 34, fw 96 35, fw 104 21, fw 112 24, fw 120 3,
    fw 136 22]

/-- The frame words a line reads besides: the block (`128`), its page (`144`), the frame word `8`
and the line's words (`16` to `32`). -/
def lineWords : List Write :=
  blockWords ++ [fw 8 30, fw 128 28, fw 144 29, fw 16 36, fw 24 37, fw 32 38]

/-- The line buffer's word of cell `j`, column `c`. -/
def bufWord (c j : Nat) : Write := fw (160 + 64 * c + 8 * j) (50 + 8 * c + j)

/-- The line buffer's words of the cells below `j`. -/
def bufWords (j : Nat) : List Write :=
  (List.range 4).flatMap fun c ↦ (List.range j).map (bufWord c)

/-- The frame words of the copies besides: RBP's (`40`), the word `56` and the line's RBX (`152`). -/
def copyWords : List Write := lineWords ++ bufWords 8 ++ [fw 40 40, fw 56 43, fw 152 39]

/-- The aliases from the line's head on: the ghosts of the addresses the frame holds, the page log's
and `gpow`'s addresses in the pair, `gpow`'s `Vec` as RAX. -/
def aliasesB : List (Sym × Nat × Int) :=
  [(.var 21, 4, 0), (.var 22, 5, 0), (.var 23, 6, 0), (.var 24, 7, 0), (.load 5 0 8, 4, 0),
    (.load 5 8 8, 8, 0)]

/-- The common fields of the cuts from `c50` on. -/
def base (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) (dirty : List (Nat × Nat × Nat) := [])
    (born : List Nat := []) (ro : List Nat := roB) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := savedWords ++ labWords ++ words
  aliases := al
  bounds := bounds
  dirty := [(0, 0, 480)] ++ dirty
  labels := labs
  ro := ro
  born := born
  ret := ret

/-! ## The cuts -/

/-- The entry: the frame (region 0, RSP at `480`, the return address above it), the environment
(region 1, RDI), the label regions. -/
def entry : Cut2 :=
  Cut2.entry 480 [(5, 32)] [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)] labWords 0 [1, 2, 3]

/-- **A block's head** (directive `50`): RSI the block, RCX the frame word `8`, R9 the pair, R10
`Cell::UNWRITTEN`. -/
def c50 : Cut2 :=
  base 50 (rsB.take 8) [(.rsi, .var 28), (.rcx, .var 30), (.r9, .var 22), (.r10, .label unwrittenCellLabel)]
    blockWords (al := aliasesB.take 4) (ro := [1, 2, 3, 4, 5, 6, 7])

/-- **A page in the pages' buffer** (directive `61`): RDX the memory, RCX the page's index (`41`),
RAX `1024·t` (`42`), region `8` the page's slot. -/
def c61 : Cut2 :=
  base 61 (rsB.take 8 ++ [(26, 8)])
    [(.rsi, .var 28), (.rcx, .var 41), (.rax, .var 42), (.rdx, .var 24), (.r9, .var 22),
      (.r10, .label unwrittenCellLabel)]
    (blockWords ++ [fw 8 30, fw 128 28]) (al := aliasesB.take 4 ++
      [(.bin .add .W64 (.load 7 8 8) (.bin .mul .W64 (.var 41) (.lit 8)), 8, 0)])
    (ro := [1, 2, 3, 4, 5, 6, 7, 8])

/-- The registers of a line: RBX, RBP, the pair, `Cell::UNWRITTEN`, the page. -/
def lineRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 39), (.rbp, .var 40), (.r9, .var 22), (.r10, .label unwrittenCellLabel), (.r11, .var 29)]

/-- **A line's head** (directive `113`). -/
def cLH : Cut2 := base 113 rsB lineRegs lineWords (al := aliasesB) (ret := 539)

/-- **Cell `j`'s load** (`lAt j`): RDI the cell (region `9`), RAX `gpow`'s `Vec`. -/
def cL (j : Nat) : Cut2 :=
  base (lAt j) (rsB ++ [(26, 28)]) ((.rdi, .ptr 9 0) :: lineRegs) (lineWords ++ bufWords j)
    (al := aliasesB ++ [(.reg .rax, 8, 0)]) (ro := roB ++ [9]) (ret := 539)

/-- **After cell `j`'s check** (`mAt j`): RCX its count (`41`), region `10` `gpow`'s word of it. -/
def cM (j : Nat) : Cut2 :=
  base (mAt j) (rsB ++ [(26, 28), (27, 8)]) ((.rdi, .ptr 9 0) :: (.rcx, .var 41) :: lineRegs)
    (lineWords ++ bufWords j)
    (al := aliasesB ++ [(.reg .rax, 8, 0),
      (.bin .add .W64 (.load 8 8 8) (.bin .mul .W64 (.var 41) (.lit 8)), 10, 0)])
    (ro := roB ++ [9, 10]) (ret := if j = 7 then r1At 0 else 539)

/-- The copies' callee-saved registers: RBX the column (`44`), RBP (`45`), R12 (`46`), R13 (`47`),
R14 (`48`), R15 (`49`). -/
def copyRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 44), (.rbp, .var 45), (.r12, .var 46), (.r13, .var 47), (.r14, .var 48),
    (.r15, .var 49)]

/-- **After column `c`'s first `memcpy`** (`r1At c`). -/
def cR1 (c : Nat) : Cut2 := base (r1At c) rsB copyRegs copyWords (al := aliasesB)

/-- The second store's address of column `c`'s non-temporal copy, `32` into region `9`: the
destination (`47` for column `0`, `48` for the others) plus the first `memcpy`'s count (`45`, `47`),
`0`, plus `32`, as the walk computes it. -/
def ntHi (c : Nat) : Sym :=
  if c = 0 then .bin .add .W64 (.var 47) (.bin .add .W64 (.var 45) (.lit 32))
  else .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 48) (.var 47))

/-- **Column `c`'s non-temporal copy** (`nAt c`): RCX the line's 64 bytes of the column, region `9`
(32-aligned, born: the columns are the closure's outer memory), reached when the first `memcpy` copied nothing (its
count `45` for column `0`, `47` for the
others, is `0`); the source at `41 + 42`, the line buffer (frame word `160`); RDX the frame word `8`.
Column `3`'s source base is RBP, the others' RSI. The second store's address is `ntHi c`. -/
def cN (c : Nat) : Cut2 :=
  base (nAt c) (rsB ++ [(26, 64)])
    ([(.rcx, .ptr 9 0), (.rbx, .var 44), (.r12, .var 46), (.r13, .var 47), (.r14, .var 48),
        (.r15, .var 49), (.rdx, .var 30), (.rax, .var 42)] ++
      if c = 3 then [(.rbp, .var 41)] else [(.rbp, .var 45), (.rsi, .var 41)])
    copyWords (al := aliasesB ++ [(.bin .add .W64 (.var 41) (.var 42), 0, 168), (ntHi c, 9, 32)])
    (born := [9]) (bounds := [alignFact 9 32])

/-- **Column `c`'s tail** (`tAt c`): RSI the line's RBP (frame word `40`) for columns `1` and `2`. -/
def cT (c : Nat) : Cut2 :=
  base (tAt c) rsB (copyRegs ++ [(.rdx, .var 30)] ++ if c = 1 ∨ c = 2 then [(.rsi, .var 41)] else [])
    copyWords (al := aliasesB) (ret := r2At c)

/-- **After column `c`'s second `memcpy`** (`r2At c`): for `c < 3`, the next column's first
`memcpy` returns to `r1At (c + 1)`. -/
def cR2 (c : Nat) : Cut2 := base (r2At c) rsB copyRegs copyWords (al := aliasesB) (ret := r1At (c + 1))

/-- **A block's end** (directive `38`): R9 the pair, R10 `Cell::UNWRITTEN`. -/
def c38 : Cut2 :=
  base 38 rsB [(.r9, .var 22), (.r10, .label unwrittenCellLabel)] (blockWords ++ [fw 8 30, fw 128 28])

/-- **The epilogue** (directive `519`). -/
def c519 : Cut2 := base 519 (rsB.take 4) [] [] (ro := [1, 2, 3])

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
