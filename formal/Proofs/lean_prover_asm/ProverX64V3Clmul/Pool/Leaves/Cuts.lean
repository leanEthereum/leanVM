module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Bus.BuildLeavesClosure8Closure0

/-!
# `build_leaves`' trampoline: its cuts

The trampoline `BuildLeavesClosure8Closure0.code` (`parallel::for_each`'s closure of
`build_leaves`) runs a claim's tasks: per task `t` its rows a `CHUNK` at a time, per chunk the
group's blocks, per block `fill`, the products of four and sixteen (`products_into`), the padding
products set to `F192::ONE`, and the three stages copied into the side's levels by stream copies
(`memcpy` of a head, non-temporal stores, `memcpy` of a tail).

The frame (region 0, ghost 17) is the six pushes, the `64696` bytes below them and the callee's
return slot: `64760` bytes from `64752` below the return address, RSP at its offset `8` in the body;
a code offset `o(%rsp)` is region offset `o + 8`. The stages: `stage16` at `192`, `stage4` at
`3264`, `stage` at `15552`. Regions `1` the data word (ghost 5), `2` `memcpy`'s GOT slot (18), `3`
`F192::ONE` (19); `4` the captures (20), `5` the tasks' `Vec` (81), `6` task `t`'s entry (23),
`7`, `8`, `9` the groups', the columns' `Vec`s and the level pointers' table (82, 83, 27), `10` the
group's entry (30), `11` the block (85).

A region holds only bytes the job's invariant names (`LeavesJob.ReadsAt`), so that they are the
job's input bytes: a `Vec`'s region is its pointer and length (`8` bytes past its address), a
group entry's likewise, a block's its side, offset, `kappa` and rows (`24` bytes past its address).
An object's address is a ghost of its own (`21`, `25`, `26` the `Vec`s, `30`'s entry `geS`, `31` the
block), aliased below its region.

Ghosts: `22` the task, `24` its group, `28` the chunks left, `29` `z0`, `33` `len`, `34` the
task's rows, `32` the group's blocks' end, `40`, `41` `fill`'s slice, `42`, `43` the products of
four, `44` `live`, `46` the block's rows.

The cuts at the copies' loops of non-temporal stores (`nt1`, `nt2`, `nt3`) and at the paddings'
loops (`pad4`, `pad16`) are each loop's head on entry; the loops' iterations are run outside the
cuts (their stores' addresses move), and each loop's exit is the cut after it.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

@[expose] public section

/-- `F192::ONE`'s label. -/
def oneL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- The frame: the six pushes, `64696` bytes and the callee's return slot. -/
abbrev fsz : Nat := 64752

/-- `memcpy`'s GOT slot's word and `F192::ONE`'s. -/
def labW : List Write :=
  [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .lit 1⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩]

/-- The entry: the frame, the data word (RDI, 8 bytes), `memcpy`'s GOT slot, `F192::ONE`. -/
def entry : Cut2 :=
  Cut2.entry fsz [(5, 8)] [(gotLabel "memcpy", 8), (oneL, 24)] labW 0 [1, 2, 3]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, fsz, 8, .var 16⟩, ⟨0, fsz - 8, 8, .var 7⟩, ⟨0, fsz - 16, 8, .var 15⟩, ⟨0, fsz - 24, 8, .var 14⟩,
    ⟨0, fsz - 32, 8, .var 13⟩, ⟨0, fsz - 40, 8, .var 12⟩, ⟨0, fsz - 48, 8, .var 1⟩]

def labsAt : List (Label × Nat) := [(gotLabel "memcpy", 2), (oneL, 3)]

/-- The regions of every cut: the frame, the data word, `memcpy`'s slot, `F192::ONE`. -/
def rs4 : List (Nat × Nat) := [(17, fsz + 8), (5, 8), (18, 8), (19, 24)]

/-- The words every cut from the captures on knows: the pushes, the labels' words, `stop`, the
captures' address in the frame and in the data word. -/
def baseW : List Write := pushW ++ labW ++ [⟨0, 112, 8, .var 3⟩, ⟨0, 96, 8, .var 20⟩]

/-- `x + c`. -/
def addS (x : Sym) (c : Nat) : Sym := .bin .add .W64 x (.lit c)

/-- After the captures' address (directive `21`): region 4 the captures (ghost 20). -/
def k21 : Cut2 where
  i := 21
  rs := rs4 ++ [(20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rcx, .var 4)]
  words := baseW
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4]
  aliases := [(.var 20, 4, 0)]

/-- The words of the claim: and the tasks' `Vec` in the frame and in the captures. -/
def claimW : List Write := baseW ++ [⟨0, 104, 8, .var 21⟩]

/-- The regions of the claim: and the tasks' `Vec`'s pointer and length. -/
def rsK : List (Nat × Nat) := rs4 ++ [(20, 32), (81, 16)]

def claimAl : List (Sym × Nat × Int) := [(.var 20, 4, 0), (.var 21, 5, -8)]

/-- **Before the task loop** (directive `24`): RAX the tasks' `Vec` (ghost 21), region 5. -/
def k24 : Cut2 where
  i := 24
  rs := rsK
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.rcx, .var 4), (.r12, .ptr 0 192)]
  words := claimW
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5]
  aliases := claimAl

/-- The edge from `k21` to `k24`. -/
def σK : List (Nat × Sym) := [(21, .load 4 0 8), (81, addS (.load 4 0 8) 8)]

/-- Task `t`'s entry, as the code forms its address: the tasks' buffer plus `24 t`. -/
def teS (t : Sym) : Sym :=
  .bin .add .W64 (.load 5 0 8) (.bin .mul .W64 (.bin .add .W64 t (.bin .mul .W64 t (.lit 2))) (.lit 8))

/-- Group `g`'s entry, as the code forms its address. -/
def geS (g : Sym) : Sym :=
  .bin .add .W64 (.load 7 0 8) (.bin .mul .W64 (.bin .add .W64 g (.bin .mul .W64 g (.lit 2))) (.lit 8))

/-- The regions of a task. -/
def rsT : List (Nat × Nat) := rsK ++ [(23, 24)]

def taskAl : List (Sym × Nat × Int) := claimAl ++ [(teS (.var 22), 6, 0)]

/-- **The task loop's head** (directive `33`): RAX the tasks' `Vec`, RCX the task (ghost 22). -/
def head : Cut2 where
  i := 33
  rs := rsT
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.rcx, .var 22), (.r12, .ptr 0 192)]
  words := claimW
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6]
  aliases := taskAl

/-- The edge from `k24` to the first task: the claim's start. -/
def σH0 : List (Nat × Sym) := [(22, .var 4), (23, teS (.var 4))]

/-- **A task's end** (directive `26`): the task in the frame. -/
def tend : Cut2 where
  i := 26
  rs := rsK
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 0 192)]
  words := claimW ++ [⟨0, 120, 8, .var 22⟩]
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5]
  aliases := claimAl

/-- The edge from a task's end to the next task. -/
def σH : List (Nat × Sym) := [(22, addS (.var 22) 1), (23, teS (addS (.var 22) 1))]

/-- The regions of a chunk: and the groups' `Vec`, the columns', the level pointers' table. -/
def rsC : List (Nat × Nat) := rsT ++ [(82, 16), (83, 16), (27, 72)]

/-- A task's rows `stop - start` (its range nonempty). -/
def rowsD : Sym := .bin .sub .W64 (.load 6 16 8) (.load 6 8 8)

/-- A task's chunks, `⌈rows / 2048⌉`, as the code computes them. -/
def nchS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 rowsD (.lit 11)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 rowsD (.lit 2047)) (.lit 1)) (.lit 1) (.lit 0))

/-- The edge from the task loop's head to its first chunk. -/
def σC : List (Nat × Sym) :=
  [(24, .load 6 0 8), (25, .load 4 8 8), (82, addS (.load 4 8 8) 8), (26, .load 4 16 8),
    (83, addS (.load 4 16 8) 8), (27, .load 4 24 8), (28, nchS), (29, .load 6 8 8), (86, teS (.var 22))]

/-- A task's rows `stop - start`, `0` if negative, and `len = min rows 2048`. -/
def rowsE : Sym := .ite (.cmp .ult .W64 (.load 6 16 8) (.load 6 8 8)) (.lit 0) rowsD
def lenE : Sym := .ite (.cmp .ult .W64 rowsE (.lit 2048)) rowsE (.lit 2048)

/-- The edge from a chunk's head to its group. -/
def σG : List (Nat × Sym) := [(30, addS (geS (.var 24)) 8), (33, lenE), (34, rowsE)]

/-- The edge to the next chunk. -/
def σN : List (Nat × Sym) :=
  [(28, .bin .sub .W64 (.var 28) (.lit 1)), (29, .bin .add .W64 (.lit 2048) (.var 29))]

/-- The words of a chunk: the task, its entry (ghost 86, its region's base), its group, `z0`, the
captured addresses. -/
def chunkW : List Write :=
  claimW ++ [⟨0, 120, 8, .var 22⟩, ⟨0, 16, 8, .var 29⟩, ⟨0, 136, 8, .var 24⟩,
    ⟨0, 128, 8, .var 25⟩, ⟨0, 160, 8, .var 26⟩, ⟨0, 72, 8, .var 27⟩, ⟨0, 144, 8, .var 86⟩]

def chunkAl : List (Sym × Nat × Int) :=
  taskAl ++ [(.var 86, 6, 0), (.var 25, 7, -8), (.var 26, 8, -8), (.var 27, 9, 0)]

/-- **A chunk's head** (directive `70`): RSI the chunks left (ghost 28), RDI the group, RCX the
groups' `Vec`. -/
def chunk : Cut2 where
  i := 70
  rs := rsC
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 28), (.rdi, .var 24), (.rcx, .var 25), (.r12, .ptr 0 192)]
  words := chunkW
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  aliases := chunkAl

/-- The words of a chunk after its length: the chunks left, the task's rows (ghost 34), `len` (33). -/
def lenW : List Write := chunkW ++ [⟨0, 152, 8, .var 28⟩, ⟨0, 80, 8, .var 34⟩, ⟨0, 32, 8, .var 33⟩]

def grpAl : List (Sym × Nat × Int) := chunkAl ++ [(geS (.var 24), 10, -8)]

/-- **The group's entry** (directive `85`): region 10 (ghost 30). -/
def grp : Cut2 where
  i := 85
  rs := rsC ++ [(30, 16)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 24), (.rcx, .var 25), (.r12, .ptr 0 192)]
  words := lenW
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  aliases := grpAl

/-- `len / 4` and `len / 16` as the code computes them, from `len` (ghost 33). -/
def len4S : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 2)
def len16S : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 4)

/-- `24 x` as the code computes it (`lea (x, x, 2)` of `8 x`). -/
def m24 (x : Sym) : Sym := .bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 x (.lit 8)) (.lit 2))

/-- `24 x` of a 32-bit `x`, as the code computes it (`leal (, x, 8)` then `lea (x, x, 2)`). -/
def m24w (x : Sym) : Sym :=
  .bin .add .W64 (.un .trunc .W32 (.bin .mul .W64 x (.lit 8))) (.bin .mul .W64 (.un .trunc .W32 (.bin .mul .W64 x (.lit 8))) (.lit 2))

/-- The regions of a block: and the group's entry, the block. -/
def rsB : List (Nat × Nat) := rsC ++ [(30, 16), (85, 32)]

/-- The words of a block: the group's blocks' end (ghost 32), `len / 4`, `len / 16`, `24 len`,
`24 (len / 4)`, `24 (len / 16)`. -/
def blockW : List Write :=
  lenW ++ [⟨0, 168, 8, .var 32⟩, ⟨0, 48, 8, len4S⟩, ⟨0, 40, 8, len16S⟩, ⟨0, 88, 8, m24 (.var 33)⟩,
    ⟨0, 64, 8, m24 len4S⟩, ⟨0, 56, 8, m24w len16S⟩]

def blockAl : List (Sym × Nat × Int) := grpAl ++ [(.var 31, 11, -24)]

/-- A cut of a block. -/
def bcut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := []) (ret : Nat := 0)
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rsB
  regs := (.rsp, .ptr 0 8) :: regs
  words := blockW ++ words
  dirty := [(0, 0, fsz)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  aliases := blockAl
  bounds := bounds
  ret := ret

/-- **A block's head** (directive `127`): R14 the block (ghost 31). -/
def block : Cut2 := bcut 127 [(.r14, .var 31), (.r12, .ptr 0 192)] [] 137

/-- The block's pointer in the frame, from `fill`'s call on. -/
def blkW : List Write := [⟨0, 24, 8, .var 31⟩]

/-- **After `fill`** (directive `137`): RAX, RDX its slice (ghosts 40, 41). -/
def filled : Cut2 := bcut 137 [(.rax, .var 40), (.rdx, .var 41), (.r12, .ptr 0 192)] blkW 161

/-- The block's rows, side and offset. -/
def rowsS : Sym := .load 11 24 8
def sideS : Sym := .load 11 0 8
def offS : Sym := .load 11 8 8

/-- `live`: the block's rows past `z0`, to a multiple of `16`, at most `len`. -/
def liveOf (rb : Sym) : Sym :=
  let r : Sym := .bin .and .W64
    (.bin .add .W64 (.lit 15) (.ite (.not (.cmp .ult .W64 rb (.var 29))) (.bin .sub .W64 rb (.var 29))
      (.lit 0))) (.lit 18446744073709551600)
  .ite (.cmp .ult .W64 (.var 33) r) (.var 33) r

/-- The edge from the group to its first block, and from a block to the next. -/
def σB : List (Nat × Sym) :=
  [(31, .load 10 0 8), (85, addS (.load 10 0 8) 24),
    (32, .bin .add .W64 (.load 10 0 8) (.bin .mul .W64 (.load 10 8 8) (.lit 88)))]
def σB' : List (Nat × Sym) := [(31, addS (.var 31) 88), (85, addS (.var 31) 112)]

/-- The edge over the products of four: the block's rows, `live`. -/
def σP : List (Nat × Sym) := [(44, liveOf rowsS), (46, rowsS)]

/-- The registers of the products: the fill's slice (R13, RBX), the block's rows (R14, ghost 46). -/
def prodRegs : List (Reg64 × Sym) :=
  [(.r13, .var 40), (.rbx, .var 41), (.r14, .var 46), (.r12, .ptr 0 192)]

/-- **After the products of four** (directive `161`): RAX, RDX their slice (42, 43), RBP `live`
(44), R15 `live / 4`. -/
def prod1 : Cut2 :=
  bcut 161 (prodRegs ++ [(.rax, .var 42), (.rdx, .var 43), (.rbp, .var 44),
    (.r15, .bin .shr .W64 (.var 44) (.lit 2))]) blkW 169

/-- **After the products of sixteen** (directive `169`). -/
def prod2 : Cut2 :=
  bcut 169 (prodRegs ++ [(.rbp, .bin .shr .W64 (.var 44) (.lit 4)), (.r15, .bin .shr .W64 (.var 44) (.lit 2))]) blkW

/-- The registers of the paddings. -/
def padRegs : List (Reg64 × Sym) :=
  prodRegs ++ [(.rbp, .bin .shr .W64 (.var 44) (.lit 4)), (.r15, .bin .shr .W64 (.var 44) (.lit 2))]

/-- The products' `live` as the code recomputes it for the paddings: `min (min A rows) 2048`, `A`
the rows past `z0` to a multiple of `16`, `rows` the task's (ghost 34). -/
def live2S : Sym :=
  let A : Sym := .bin .and .W64 (.bin .add .W64 (.lit 15) (.ite (.not (.cmp .ult .W64 (.var 46) (.var 29)))
    (.bin .sub .W64 (.var 46) (.var 29)) (.lit 0))) (.lit 18446744073709551600)
  let X : Sym := .ite (.not (.cmp .ult .W64 A (.var 34))) (.var 34) A
  .ite (.not (.cmp .ult .W64 X (.lit 2048))) (.lit 2048) X

/-- The fours' padding's first slot, `24 (live / 4)`. -/
def pad4S : Sym :=
  let q : Sym := .bin .shl .W64 (.bin .shr .W32 live2S (.lit 2)) (.lit 3)
  .bin .add .W64 q (.bin .mul .W64 q (.lit 2))

/-- The sixteens' padding's first slot, `24 (live / 16)`. -/
def pad16S : Sym :=
  let q : Sym := .bin .and .W32 (.bin .shr .W32 live2S (.lit 1)) (.lit 18446744073709551608)
  .bin .add .W64 q (.bin .mul .W64 q (.lit 2))

/-- **The fours' padding loop** (directive `188`): RAX the slot's offset (ghost 48), RDX its end. -/
def pad4 : Cut2 := bcut 188 (padRegs ++ [(.rax, .var 48), (.rdx, m24 len4S)]) blkW

/-- **After the fours' padding** (directive `195`). -/
def ones4 : Cut2 := bcut 195 padRegs blkW

/-- The registers of the sixteens' padding: the fill's slice (R13, RBX); R14 is dead there. -/
def sixRegs : List (Reg64 × Sym) := [(.r13, .var 40), (.rbx, .var 41), (.r12, .ptr 0 192)]

/-- **The sixteens' padding loop** (directive `215`): RAX the slot's offset (ghost 49), RSI its end,
RDX the block. -/
def pad16 : Cut2 := bcut 215 (sixRegs ++ [(.rax, .var 49), (.rsi, m24w len16S), (.rdx, .var 31)]) blkW

/-- **After the sixteens' padding** (directive `222`): RDX the block. -/
def ones16 : Cut2 := bcut 222 (sixRegs ++ [(.rdx, .var 31)]) blkW

/-- A cut of a block's copies: the side's bound. -/
def ccut (i : Nat) (regs : List (Reg64 × Sym)) (ret : Nat := 0) (bd : List (Sym × Nat) := []) : Cut2 :=
  bcut i regs blkW ret ((sideS, 3) :: bd)

/-- **The side checked** (directive `229`, the load of the side's leaves' pointer): RAX the side (ghost 50),
RCX the level pointers' table, R14 the block's offset (ghost 51). -/
def side : Cut2 :=
  ccut 229 [(.rax, .var 50), (.rcx, .var 27), (.r14, .var 51), (.r13, .var 40), (.rbx, .var 41),
    (.r12, .ptr 0 192)] 250 [(.var 50, 3)]

/-- The edge to `side`: the block's offset. -/
def σS : List (Nat × Sym) := [(50, sideS), (51, offS)]

/-- The leaves' copy: its destination (RBX, ghost 53), what is left after the head (R12, 54), the
stage (R13), `at` (R14, 55), the head's bytes (R15, 56), the side's leaves (RBP, 57). -/
def c1Regs : List (Reg64 × Sym) :=
  [(.rbx, .var 53), (.r12, .var 54), (.r13, .var 40), (.r14, .var 55), (.r15, .var 56)]

/-- **After the leaves' head** (directive `250`). -/
def m1 : Cut2 := ccut 250 (c1Regs ++ [(.rbp, .var 57)])

/-- **The leaves' loop's head** (directive `269`): RAX its bytes (58), RBP its destination (59), RCX
its source past `32` (60), RDX `0`. -/
def nt1 : Cut2 := ccut 269 (c1Regs ++ [(.rax, .var 58), (.rbp, .var 59), (.rcx, .var 60), (.rdx, .lit 0)])

/-- **After the leaves' loop** (directive `280`): RAX its bytes (58). -/
def x1 : Cut2 := ccut 280 (c1Regs ++ [(.rax, .var 58)]) 290

/-- **After the leaves' tail** (directive `290`): RBX `memcpy`. -/
def m2 : Cut2 := ccut 290 [(.rbx, .label "memcpy"), (.r14, .var 55)] 313

/-- The fours' copy: its destination (RBX, 62), the head (R12, 63), what is left (R13, 64), the
side's fours (R15, 65). -/
def c2Regs : List (Reg64 × Sym) :=
  [(.rbx, .var 62), (.r12, .var 63), (.r13, .var 64), (.r14, .var 55), (.r15, .var 65)]

/-- **After the fours' head** (directive `313`). -/
def m3 : Cut2 := ccut 313 c2Regs

/-- **The fours' loop's head** (directive `335`): RAX its bytes (66), RCX its destination (67), RSI
it past `32` (68), RDX its source past `32` (69), RDI `0`. -/
def nt2 : Cut2 :=
  ccut 335 (c2Regs ++ [(.rax, .var 66), (.rcx, .var 67), (.rsi, .var 68), (.rdx, .var 69), (.rdi, .lit 0)])

/-- **After the fours' loop** (directive `345`): RAX its bytes (66). -/
def x2 : Cut2 := ccut 345 (c2Regs ++ [(.rax, .var 66)]) 356

/-- **After the fours' tail** (directive `356`). -/
def m4 : Cut2 := ccut 356 [(.rbx, .label "memcpy"), (.r14, .var 55)] 380

/-- The sixteens' copy after its head: its destination (RBX, 71), the head (RBP, 72), what is left
(R13, 73), the side's sixteens (R15, 74), the stage (R12). -/
def c3Regs : List (Reg64 × Sym) :=
  [(.rbx, .var 71), (.rbp, .var 72), (.r13, .var 73), (.r15, .var 74), (.r12, .ptr 0 192)]

/-- **After the sixteens' head** (directive `380`): and R14 `at`. -/
def m5 : Cut2 := ccut 380 (c3Regs ++ [(.r14, .var 55)])

/-- **The sixteens' loop's head** (directive `402`): RAX its bytes (75), RCX its destination (76),
RSI it past `32` (77), RDX its source past `32` (78), RDI `0`. -/
def nt3 : Cut2 :=
  ccut 402 (c3Regs ++ [(.rax, .var 75), (.rcx, .var 76), (.rsi, .var 77), (.rdx, .var 78), (.rdi, .lit 0)])

/-- **After the sixteens' loop** (directive `112`): RAX its bytes (75). -/
def x3 : Cut2 := ccut 112 (c3Regs ++ [(.rax, .var 75)]) 125

/-- **After the sixteens' tail** (directive `125`): R14 the next block. -/
def m6 : Cut2 := bcut 125 [(.r14, addS (.var 31) 88), (.r12, .ptr 0 192)] blkW


/-! ## The copies' numbers, as the code computes them -/

/-- `-64`, the mask of a 64-byte boundary, and `-8`. -/
abbrev mask64 : Nat := 18446744073709551552
abbrev mask8 : Nat := 18446744073709551608

/-- `min n a` as the code computes it. -/
def minS (n a : Sym) : Sym := .ite (.cmp .ult .W64 n a) n a

/-- The bytes from `D` up to its next 64-byte boundary, `((D + 56) & -64) - D` (the copies' heads). -/
def al1 (D : Sym) : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 D (.lit 56)) (.lit mask64)) D
def al2 (D : Sym) : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 56) D) (.lit mask64)) D

/-- The same from `D = S`, `S` the sum of `B` and `Q`: `((56 + S) & -64) - B - Q` (the loops'). -/
def alL (S B Q : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 56) S) (.lit mask64)) B) Q

/-- `24 t` as `(t + 2 t) · 8`. -/
def m24' (t : Sym) : Sym := .bin .mul .W64 (.bin .add .W64 t (.bin .mul .W64 t (.lit 2))) (.lit 8)

/-- Level `l`'s buffer of the block's side, from the level pointers' table. -/
def baseS (s : Sym) (o : Nat) : Sym := .loadx 9 o (.bin .mul .W64 s (.lit 8)) 8

/-- The copies' destinations: the side's level buffers at `24 pos`, `24 (pos / 4)`, `24 (pos / 16)`. -/
def dst1S : Sym := .bin .add .W64 (baseS (.var 50) 0) (m24' (.bin .add .W64 (.var 29) (.var 51)))
def dst2S : Sym := .bin .add .W64 (baseS sideS 24) (m24' (.bin .shr .W64 (.var 55) (.lit 2)))
def dst3S : Sym := .bin .add .W64 (baseS sideS 48) (m24' (.bin .shr .W64 (.var 55) (.lit 4)))

/-- The copies' sizes: `24 len`, `24 (len / 4)`, `24 (len / 16)`. -/
def n1S : Sym := m24 (.var 33)
def n2S : Sym := m24 len4S
def n3S : Sym := m24w len16S

/-- The heads' lengths. -/
def h1S : Sym := minS n1S (al1 dst1S)
def h2S : Sym := minS n2S (al2 dst2S)
def h3S : Sym := minS n3S (al2 dst3S)

/-- The loops' `24 (pos / 4^l)` from the position (ghost 55). -/
def q2S : Sym :=
  let q : Sym := .bin .and .W64 (.bin .add .W64 (.var 55) (.var 55)) (.lit mask8)
  .bin .add .W64 q (.bin .mul .W64 q (.lit 2))
def q3S : Sym :=
  let q : Sym := .bin .and .W64 (.bin .shr .W64 (.var 55) (.lit 1)) (.lit mask8)
  .bin .add .W64 q (.bin .mul .W64 q (.lit 2))

/-- The heads' lengths as the loops recompute them. -/
def hl1S : Sym := minS n1S (alL (.bin .add .W64 (m24 (.var 55)) (.var 57)) (.var 57) (m24 (.var 55)))
def hl2S : Sym := minS n2S (alL (.bin .add .W64 (.var 65) q2S) (.var 65) q2S)
def hl3S : Sym := minS n3S (alL (.bin .add .W64 (.var 74) q3S) (.var 74) q3S)

/-- A walk leaf's registers as ghosts: register `r`'s value as ghost `j`, for the edge to a cut
whose register `r` is `.var j`. -/
def σOf (S : SState) (rs : List (Reg64 × Nat)) : List (Nat × Sym) :=
  rs.map fun q => (q.2, (S.reg q.1).getD (.lit 0))

/-- The cuts the walks stop at: the cuts above and the heads of the panics' blocks
(`Leaves.Stops.stopSites`). -/
def cuts : List Nat :=
  [21, 24, 26, 33, 70, 85, 112, 125, 127, 137, 161, 169, 188, 195, 215, 222, 229, 250, 269, 280, 290,
    313, 335, 345, 356, 380, 402, 422, 425, 430, 439, 447, 451, 455, 464, 467]

end

end ProverX64V3Clmul.Pool.Leaves
