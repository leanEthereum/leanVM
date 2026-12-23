module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: its cuts

The task `fold_and_message_scalar::{closure#0}` of the pinned `x86v3clmul` tier, as the ingested
code `ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0.code`:

- the frame (region 0): six registers pushed, 48 bytes below the return address;
- the result at RDI (region 1, 96 bytes), the environment at RSI (region 2, eight words);
- `memcpy`'s GOT slot (3), the reduction table `.LCPI402_0` (4), the identity row `[1, 0, 0] × 4`
  (5, `.Lanon…153`) and `F192::ONE`'s first 16 bytes (6, `.Lanon…51`), label regions of the entry;
- `subq $3784, %rsp`: the local area (region 7, new at `f`, ghost 22), the callees' return slot
  below it (region 8, ghost 23); the stage, sixteen pairs of rows, at 712;
- the environment's objects (regions 9 to 16, ghosts 24 to 31): the pairs, the rows, the identity's
  runs' `Vec`, the rows' `Vec`, the challenge, the identity pairs' runs' `Vec`, the `SplitEq`'s two
  `Vec`s (48 bytes) and its `loBits` (the word at 72).

Ghosts: 0 to 16 the entry's registers and return address, 17 the frame, 18 to 21 the label regions,
22, 23 the local area and the return slot, 24 to 31 the environment's objects; 32 the task's last
pair (`stop`), 33 its rows' end (`endRow`), 60 the address of the rows' word (region 10's base), the
loops' from 34; the first search's runs' count 61 and buffer 62.

The stage is zero in the first search's cuts (`stageZ`); from the fold on it lies past region 7
(712 bytes), its contents in the cuts' facts, its rows' parts new regions where the code writes them.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

@[expose] public section

/-- `F192::ONE`'s label. -/
def oneL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- The identity row's label: `F192::ONE` four times. -/
def onesL : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.153"

/-- The entry's label regions: `memcpy`'s GOT slot, the reduction table, the identity row, `ONE`. -/
def elabs : List (Label × Nat) := gotLabs ["memcpy"] ++ [(".LCPI402_0", 32), (onesL, 96), (oneL, 24)]

/-- The reduction table's words. -/
def tblW : List Write :=
  [⟨4, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨4, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩,
    ⟨4, 16, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨4, 24, 8, .lit ProverAsm.Field.Lanes.tab1⟩]

/-- The label regions' words: the GOT slot's, the table's. -/
def gotW : List Write := gotWords 2 ["memcpy"] ++ tblW

/-- The entry: the frame, the result at RDI (96 bytes), the environment at RSI (64, read-only). -/
def entry : Cut2 := Cut2.entry 48 [(5, 96), (4, 64)] elabs gotW 0 [2, 3, 4, 5, 6]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The label regions. -/
def labs : List (Label × Nat) := [(gotLabel "memcpy", 3), (".LCPI402_0", 4), (onesL, 5), (oneL, 6)]

/-- The regions of every cut from `f` on: the entry's, the local area (ghost 22, `loc` bytes) and the
return slot (ghost 23), the environment's objects (ghosts 24 to 31). -/
def baseRs (loc : Nat) : List (Nat × Nat) :=
  [(17, 56), (5, 96), (4, 64), (18, 8), (19, 32), (20, 96), (21, 24), (22, loc), (23, 8),
    (24, 8), (25, 8), (26, 24), (27, 24), (28, 24), (29, 24), (30, 48), (31, 8)]

/-- The `SplitEq`'s `loBits`, as the code addresses it. -/
def loBitsAt : Sym := .bin .add .W64 (.load 2 48 8) (.lit 72)

/-- The environment's first seven words point to the regions 9 to 15, the `SplitEq`'s word 72 is
region 16. -/
def envAl : List (Sym × Nat × Int) :=
  (List.range 7).map (fun k => (.load 2 (8 * k) 8, 9 + k, 0)) ++ [(loBitsAt, 16, 0)]

/-- The read-only regions: the environment, the label regions, the environment's objects. -/
def roB : List Nat := [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16]

/-- The local area's alignment (16) and the table's (32). -/
def alignB : List (Sym × Nat) := [alignFact 7 16, alignFact 4 32, alignFact 4 16]

/-- The local area's words from `f` on: the environment's address at 16, the task at 24 (ghost 3),
the result's address at 136. -/
def locW : List Write := [⟨7, 16, 8, .ptr 2 0⟩, ⟨7, 24, 8, .var 3⟩, ⟨7, 136, 8, .ptr 1 0⟩]

/-- A cut from `f` on: `baseRs loc` and `rs` (regions 17 on, read-only but `wr`), RSP the local area
and `regs`, the pushed words, the label words, `locW` and `ws`. Dirty: the frame's pushed words, the
local area's 3784 bytes (past `loc` too: the stage, when the cut leaves it out of region 7, and the
written regions in it). -/
def mk (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write := [])
    (al : List (Sym × Nat × Int) := []) (wr : List Nat := []) (vregs : List (RegMm × List Sym) := [])
    (loc : Nat := 712) (ret : Nat := 0) (bs : List (Sym × Nat) := []) (dirtyRes : Bool := false) :
    Cut2 where
  i := i
  rs := baseRs loc ++ rs
  regs := (.rsp, .ptr 7 0) :: regs
  vregs := vregs
  words := pushW ++ gotW ++ locW ++ ws
  labels := labs
  aliases := (.ptr 7 (-8), 8, 0) :: envAl ++ al
  bounds := alignB ++ bs
  ro := roB ++ ((List.range rs.length).map (17 + ·)).filter (!wr.contains ·)
  born := [7, 8] ++ wr
  dirty := [(0, 0, 48), (7, 0, 3784)] ++ (if dirtyRes then [(1, 0, 96)] else [])
  ret := ret

/-- After the prologue (directive 8): RDI the result, RSI the environment, RDX the task. -/
def f : Cut2 :=
  { mk 8 [] [(.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 3)] (loc := 3784) with words := pushW ++ gotW }

/-! ## The first search: the identity's run of the task's first row -/

/-- `2 · first` (`32 · index`), the task's first row. -/
def row0 : Sym := .bin .shl .W64 (.var 3) (.lit 5)

/-- `first` (`16 · index`). -/
def first : Sym := .bin .shl .W64 (.var 3) (.lit 4)

/-- The task's words from the first search on: the last pair at 32 (ghost 32), the address of the
rows' word at 248 (ghost 60, region 10's base). -/
def taskW : List Write := [⟨7, 32, 8, .var 32⟩, ⟨7, 248, 8, .var 60⟩]

/-- The address at 248 is region 10's. -/
def taskAl : List (Sym × Nat × Int) := [(.var 60, 10, 0)]

/-- The stage, sixteen pairs of rows (3072 bytes at 712), zero: its 384 words. -/
def stageZ : List Write := (List.range 384).map fun i => ⟨7, 712 + 8 * i, 8, .lit 0⟩

/-- The first search's registers: RBP `2 · first`, R9 `first`, R10 the runs' count (ghost 61), R12
the rows' end (ghost 33), RAX the runs' buffer (62). -/
def s1Regs : List (Reg64 × Sym) :=
  [(.rbp, row0), (.r9, first), (.r10, .var 61), (.r12, .var 33), (.rax, .var 62)]

/-- The first search's probe (directive 70): RDX the base (ghost 34), RSI the half (35), RDI the
middle (36), RCX the size (37), R8 `16 mid` (38); the run probed (region 17, 16 bytes, ghost 39). -/
def p1 : Cut2 :=
  mk 70 [(39, 16)] (s1Regs ++ [(.rdx, .var 34), (.rsi, .var 35), (.rdi, .var 36), (.rcx, .var 37),
    (.r8, .var 38)]) (taskW ++ stageZ) (taskAl ++ [(.bin .add .W64 (.var 62) (.var 38), 17, 0)]) (loc := 3784)

/-- The first search's last probe (directive 78): RDI the base (ghost 36), RCX `16 base` (38). -/
def f1 : Cut2 :=
  mk 78 [(39, 16)] (s1Regs ++ [(.rdi, .var 36), (.rcx, .var 38)]) (taskW ++ stageZ)
    (taskAl ++ [(.bin .add .W64 (.var 62) (.var 38), 17, 0)]) (loc := 3784)

/-- The first search's end (directive 80): RDI the run's index (ghost 36). -/
def e1 : Cut2 := mk 80 [] (s1Regs ++ [(.rdi, .var 36)]) (taskW ++ stageZ) taskAl (loc := 3784)

/-! ## The fold: the task's rows, run by run, into the stage -/

/-- The table's words in YMM0. -/
def tblV : List (RegMm × List Sym) :=
  [(.mm0, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1, .lit ProverAsm.Field.Lanes.tab0,
    .lit ProverAsm.Field.Lanes.tab1])]

/-- The task's rows' count, `endRow - 2 · first`. -/
def nRows : Sym := .bin .sub .W64 (.var 33) row0

/-- The fold's words: `first` at 40, the stage's row pointer at 48 (ghost 45), the runs' end at 64
(ghost 46), `2 · first` at 80, the rows' count at 128, the rows' end at 320. -/
def foldW : List Write :=
  taskW ++ [⟨7, 40, 8, first⟩, ⟨7, 48, 8, .var 45⟩, ⟨7, 64, 8, .var 46⟩, ⟨7, 80, 8, row0⟩,
    ⟨7, 128, 8, nRows⟩, ⟨7, 320, 8, .var 33⟩]

/-- The fold's registers: RBX the stage less `96 · 2 first` (ghost 44), RDI the next run (43), R13
the run (42), R10 the rows' `Vec` (ghost 63), R11 the challenge (64), R15 the identity row. -/
def foldRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 44), (.rdi, .var 43), (.r13, .var 42), (.r10, .var 63), (.r11, .var 64),
    (.r15, .label onesL)]

/-- The fold's aliases: the rows' `Vec` (ghost 63) is region 12, the challenge (64) region 13. -/
def foldAl : List (Sym × Nat × Int) := taskAl ++ [(.var 63, 12, 0), (.var 64, 13, 0)]

/-- The fold's head (directive 117): RCX the row (ghost 40), RDX whether the run is taken (41), RBP
`2 · first`, R12 the rows' end. -/
def h : Cut2 :=
  mk 117 [] (foldRegs ++ [(.rcx, .var 40), (.rdx, .var 41), (.rbp, row0), (.r12, .var 33)]) foldW foldAl
    [] tblV

/-- The run read (directive 132): RAX the row (ghost 40), SIL set (RSI ghost 48); the run (region
17, 16 bytes, at R13). -/
def rr : Cut2 :=
  mk 132 [(42, 16)] (foldRegs.map (fun q => if q.1 == .r13 then (.r13, .ptr 17 0) else q) ++
    [(.rax, .var 40), (.rsi, .var 48), (.rbp, row0), (.r12, .var 33)]) foldW foldAl [] tblV

/-- The identity's rows (directive 174): RAX `96 ·` the row (ghost 49), RDX `96 ·` the segment's end
(50), RCX the segment's end (51); the row's element (region 17, 24 bytes, at RBX + RAX, written). -/
def on : Cut2 :=
  mk 174 [(52, 24)] (foldRegs ++ [(.rax, .var 49), (.rdx, .var 50), (.rcx, .var 51)])
    (foldW ++ [⟨7, 352, 8, .var 48⟩]) (foldAl ++ [(.bin .add .W64 (.var 44) (.var 49), 17, 0)]) [17] tblV

/-- The folded rows (directive 211): RSI the rows left (ghost 53), RAX `8 ·` the row (54), R14
`192 ·` the row `+ 96` (55), RBP the output `+ 64` (56), R8 the row's right half (57), RCX the
segment's end (51), RDX the rows' buffer (65), R9 their count (66); the output (region 17, 96 bytes,
written), the row's left half (18, 96) and right half (19, 96: the rows' or the identity row). -/
def fo : Cut2 :=
  mk 211 [(58, 96), (59, 96), (57, 96)]
    (foldRegs ++ [(.rsi, .var 53), (.rax, .var 54), (.r14, .var 55), (.rbp, .var 56), (.r8, .var 57),
      (.rcx, .var 51), (.rdx, .var 65), (.r9, .var 66)])
    (foldW ++ [⟨7, 352, 8, .var 48⟩])
    (foldAl ++ [(.var 56, 17, 64), (.bin .add .W64 (.var 65) (.var 55), 18, 96), (.var 57, 19, 0)]) [17] tblV

/-! ## The message part -/

/-- The message part's start (directive 332, `.LBB402_19`): the stage written (outside region 7, in
the cut's facts); `first` at 40, the rows' count at 128. -/
def ms : Cut2 := mk 332 [] [] (taskW ++ [⟨7, 40, 8, first⟩, ⟨7, 128, 8, nRows⟩]) taskAl

def cuts : List Nat := [8, 70, 78, 80, 117, 132, 174, 211, 332]
