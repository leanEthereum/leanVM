module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

/-!
# `fold_scalar`'s window: its cuts

`fold_scalar::{closure#2}(env, base, dst, len)` of the pinned `x86v3clmul` tier, as the ingested
code `ProverX64V3Clmul.Bus.FoldScalarClosure2.code` (400 directives): the rows `base .. base + n`
(`len = 4 n`) folded and streamed to `dst`, eight scalars (two rows) a slot.

- the frame (region 0): six registers pushed and 392 bytes of locals, 440 bytes below the return
  address; the slot's stage at 96 (192 bytes), a row's at 296 (96 bytes);
- the environment at RDI (region 1, two words: the identity's runs' `Vec`, the row fold's
  environment), `memcpy`'s GOT slot (2), the constants `.LCPI398_0` to `_3` (3 to 6: `F192::ONE`
  four times as three vectors, and the reduction's nibbles), their words literal (`labW`);
- the runs' `Vec` (7) and the row fold's environment (8), new at `c0`, and the callees' return slot
  8 bytes below the frame (9, born); the rows' `Vec` (10) and the challenge (11), new at `h7`;
- a pointer the code loads is its load (`envC`, `envF`, `onesP`, `rowsV`, `chal`), which an alias
  places at its region; a cut's last region is the run or the row a walk from it reads (12).

The cuts, with their directives: `entry` (0); `c0` (11, after the environment's first load);
`s3` (21, the runs' binary search, `partition_point`) and `s4` (33, its last step); `j5` (38, the
search done); `h7` (74, a slot's head); `h8` (94, a half's head: the runs' iteration); `n22`
(109, the next run) and `pk` (125, the peeked run); `r18` (151, a row's fold) and `rw` (166, its
loads). `cuts` also lists the directives of the slot's store and stream copy (281 to 360, 55, 65),
where the walks stop.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes

@[expose] public section

/-- The constants' labels. -/
def cLabs : List (Label × Nat) :=
  [(".LCPI398_0", 32), (".LCPI398_1", 32), (".LCPI398_2", 32), (".LCPI398_3", 32)]

/-- The entry's label regions: `memcpy`'s GOT slot (region 2), the constants (3 to 6). -/
def labs : List (Label × Nat) := gotLabs ["memcpy"] ++ cLabs

/-- A constant's four words. -/
def cW (r : Nat) (ws : List Nat) : List Write := ws.mapIdx fun j w => ⟨r, 8 * j, 8, .lit w⟩

/-- The label regions' words: the GOT slot, `F192::ONE` four times, the nibbles twice. -/
def labW : List Write :=
  gotWords 1 ["memcpy"] ++ cW 3 [0, 1, 0, 0] ++ cW 4 [0, 0, 1, 0] ++ cW 5 [1, 0, 0, 1] ++
    cW 6 [tab0, tab1, tab0, tab1]

/-- The entry: the frame (440 bytes), the environment (16), the label regions. -/
def entry : Cut2 := Cut2.entry 440 [(Reg64.rdi.idx, 16)] labs labW 0 [1, 2, 3, 4, 5, 6]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 440, 8, .var 16⟩, ⟨0, 432, 8, .var 7⟩, ⟨0, 424, 8, .var 15⟩, ⟨0, 416, 8, .var 14⟩,
    ⟨0, 408, 8, .var 13⟩, ⟨0, 400, 8, .var 12⟩, ⟨0, 392, 8, .var 1⟩]

/-- The label regions, at their regions. -/
def labsAt : List (Label × Nat) := [(gotLabel "memcpy", 2), (".LCPI398_0", 3), (".LCPI398_1", 4),
  (".LCPI398_2", 5), (".LCPI398_3", 6)]

/-- The regions every cut from `c0` on has: the frame, the environment, the label regions, the
runs' `Vec` (ghost 23) and the row fold's environment (24). -/
def rs0 : List (Nat × Nat) := [(17, 448), (5, 16), (18, 8), (19, 32), (20, 32), (21, 32), (22, 32),
  (23, 24), (24, 16), (27, 8)]

/-- And from `j5` on: the rows' `Vec` (25) and the challenge (26). -/
def rs1 : List (Nat × Nat) := rs0 ++ [(25, 24), (26, 24)]

def ro0 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
def ro1 : List Nat := ro0 ++ [10, 11]

/-- The environment's words, as the code loads them. -/
def envC : Sym := .load 1 0 8
def envF : Sym := .load 1 8 8
def onesP : Sym := .load 7 8 8
def onesN : Sym := .load 7 16 8
def rowsV : Sym := .load 8 0 8
def chal : Sym := .load 8 8 8

/-- The pointers' aliases: the runs' `Vec`, the fold's environment; from `j5` the rows' `Vec` and
the challenge. -/
def al0 : List (Sym × Nat × Int) := [(envC, 7, 0), (envF, 8, 0), (.ptr 0 (-8), 9, 0)]
def al1 : List (Sym × Nat × Int) := al0 ++ [(rowsV, 10, 0), (chal, 11, 0)]

/-- After the environment's first load (directive 11): RDX the runs' `Vec`. -/
def c0 : Cut2 where
  i := 11
  rs := rs0
  regs := [(.rsp, .ptr 0 0), (.rbp, .var 4), (.rdx, envC), (.rdi, .ptr 1 0), (.rcx, .var 2)]
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW
  labels := labsAt
  aliases := al0
  ro := ro0
  born := [9]
  dirty := [(0, 0, 440)]

/-- The search's registers: RAX the runs (ghost 27), R10 their count (28), R11 the low end (29). -/
def sRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbp, .var 4), (.rax, onesP), (.r10, onesN), (.r11, .var 29), (.rdi, .ptr 1 0),
    (.rcx, .var 2)]

/-- The run the search's step reads: the low end plus half the size (R9, ghost 30). -/
def midAt : Sym :=
  .bin .add .W64 onesP (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.var 30) (.lit 1)) (.var 29)) (.lit 4))

/-- The search's head (directive 21): the run at `midAt` (region 9, ghost 31). -/
def s3 : Cut2 where
  i := 21
  rs := rs0 ++ [(31, 16)]
  regs := sRegs ++ [(.r9, .var 30)]
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW
  labels := labsAt
  aliases := al0 ++ [(midAt, 10, 0)]
  ro := ro0 ++ [10]
  born := [9]
  dirty := [(0, 0, 440)]

/-- The run at the low end. -/
def loAt : Sym := .bin .add .W64 onesP (.bin .shl .W64 (.var 29) (.lit 4))

/-- The search's last step (directive 33): the run at the low end (region 9, ghost 31). -/
def s4 : Cut2 where
  i := 33
  rs := rs0 ++ [(31, 16)]
  regs := sRegs
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW
  labels := labsAt
  aliases := al0 ++ [(loAt, 10, 0)]
  ro := ro0 ++ [10]
  born := [9]
  dirty := [(0, 0, 440)]

/-- The search done (directive 38): R11 the first run that ends past the base (ghost 29). -/
def j5 : Cut2 where
  i := 38
  rs := rs0
  regs := sRegs
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW
  labels := labsAt
  aliases := al0
  ro := ro0
  born := [9]
  dirty := [(0, 0, 440)]

/-- The constants' alignment. -/
def alignC : List (Sym × Nat) := [alignFact 3 32, alignFact 4 32, alignFact 5 32, alignFact 6 32]

/-- The words every cut of the loops keeps: the next slot's address at 48 (ghost 32), the fold's
environment at 56, the rows' end at 64, the scalars left at 80 (33), the runs' end at 88. -/
def loopW : List Write :=
  [⟨0, 48, 8, .var 32⟩, ⟨0, 56, 8, envF⟩, ⟨0, 64, 8, .bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)⟩,
    ⟨0, 88, 8, .bin .add .W64 (.bin .shl .W64 onesN (.lit 4)) onesP⟩]

/-- The rows' end. -/
def endS : Sym := .bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)

/-- The iteration's registers: RBX the run's flag (ghost 34; `2` none), R13 the row (35), R14 the
run's end (36), RBP the position (37), R15 the peek's state (38), R9 the peeked run (39), R11 the
next run's address (40), R12 and R8 the rows' `Vec` and the challenge once a run is out (41, 42). -/
def itRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .var 34), (.r13, .var 35), (.r14, .var 36), (.rbp, .var 37),
    (.r15, .var 38), (.r9, .var 39), (.r11, .var 40), (.r12, .var 41), (.r8, .var 42), (.rdx, endS),
    (.rsi, envF)]

/-- A slot's head (directive 74): RCX the scalars left (ghost 33). -/
def h7 : Cut2 where
  i := 74
  rs := rs1
  regs := itRegs ++ [(.rcx, .var 33)]
  words := pushW ++ loopW ++ labW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The slot's words: its address at 0 (ghost 43), its scalars at 72 (44), those left after it at
80 (33). -/
def slotW : List Write := [⟨0, 0, 8, .var 43⟩, ⟨0, 72, 8, .var 44⟩, ⟨0, 80, 8, .var 33⟩]

/-- A half's head (directive 94): R10 the slot's scalars left (ghost 45), RDI the stage's next half
(`ptr 0 (96 + 24 · (slot − left))`, ghost 46). -/
def h8 : Cut2 where
  i := 94
  rs := rs1
  regs := itRegs ++ [(.r10, .var 45), (.rdi, .var 46)]
  words := pushW ++ loopW ++ slotW ++ labW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The next run (directive 109). -/
def n22 : Cut2 where
  i := 109
  rs := rs1
  regs := itRegs ++ [(.r10, .var 45), (.rdi, .var 46)]
  words := pushW ++ loopW ++ slotW ++ labW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The peeked run (directive 125): R9 its address (region 11, ghost 47). -/
def pk : Cut2 where
  i := 125
  rs := rs1 ++ [(47, 16)]
  regs := itRegs.filter (·.1 != .r9) ++ [(.r9, .ptr 12 0), (.r10, .var 45), (.rdi, .var 46)]
  words := pushW ++ loopW ++ slotW ++ labW
  labels := labsAt
  aliases := al1
  ro := ro1 ++ [12]
  born := [9]
  dirty := [(0, 0, 440)]

/-- A row's fold (directive 151): RAX the half's scalars (ghost 48). -/
def r18 : Cut2 where
  i := 151
  rs := rs1
  regs := itRegs ++ [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48)]
  words := pushW ++ loopW ++ slotW ++ labW
  labels := labsAt
  aliases := al1 ++ [(.var 41, 10, 0), (.var 42, 11, 0)]
  bounds := alignC
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]
  ret := 387

/-- Eight times the row, as the code computes it, and three times that. -/
def r8S : Sym := .bin .mul .W64 (.var 35) (.lit 8)
def rdxS : Sym := .bin .add .W64 r8S (.bin .mul .W64 r8S (.lit 2))

/-- The row's eight scalars: `rows + 8 · rdx`. -/
def rowAt : Sym := .bin .add .W64 (.load 10 8 8) (.bin .mul .W64 rdxS (.lit 8))

/-- The row's loads (directive 166): its eight scalars (region 11, ghost 49). -/
def rw : Cut2 where
  i := 166
  rs := rs1 ++ [(49, 192)]
  regs := itRegs.filter (fun p => p.1 != .r8 && p.1 != .rsi && p.1 != .rdx) ++
    [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48), (.rcx, .load 10 8 8), (.rdx, rdxS), (.r8, r8S),
      (.rsi, .var 42)]
  words := pushW ++ loopW ++ slotW ++ labW
  labels := labsAt
  aliases := al1 ++ [(.var 41, 10, 0), (.var 42, 11, 0), (rowAt, 12, 0)]
  bounds := alignC
  ro := ro1 ++ [12]
  born := [9]
  dirty := [(0, 0, 440)]

/-- The cuts' directives. -/
def cuts : List Nat := [11, 21, 33, 38, 74, 94, 109, 125, 151, 166, 281, 304, 328, 348, 360, 55, 65]

end

end ProverAsm.Bus.X64.FoldWindow
