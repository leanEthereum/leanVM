module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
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
- the environment's words are known from `c0` on as pointers to their regions (`envW`; at the entry
  as their loads, `selfW`); a pointer loaded from another region is a ghost (the runs' buffer 112 and
  count 113, the rows' buffer 114), an edge's `σ` its load; a cut's last region is the run or the row a walk from it reads (12).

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

/-- The environment's two words, as their loads: what a walk from the entry reads there. -/
def selfW : List Write := [⟨1, 0, 8, .load 1 0 8⟩, ⟨1, 8, 8, .load 1 8 8⟩]

/-- The entry: the frame (440 bytes), the environment (16), the label regions. -/
def entry : Cut2 := Cut2.entry 440 [(Reg64.rdi.idx, 16)] labs (labW ++ selfW) 0 [1, 2, 3, 4, 5, 6]

/-- From `c0` on, the environment's words: the runs' `Vec` (region 7), the fold's environment (8). -/
def envW : List Write := [⟨1, 0, 8, .ptr 7 0⟩, ⟨1, 8, 8, .ptr 8 0⟩]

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

/-- The environment's words, as the code loads them: the edges' values of the ghosts that hold them. -/
def envC : Sym := .load 1 0 8
def envF : Sym := .load 1 8 8

/-- The runs' buffer (ghost 112) and count (113). -/
def onesP : Sym := .var 112
def onesN : Sym := .var 113

/-- The callees' return slot, 8 below the frame. -/
def al0 : List (Sym × Nat × Int) := [(.ptr 0 (-8), 9, 0)]
def al1 : List (Sym × Nat × Int) := al0

/-- After the environment's first load (directive 11): RDX the runs' `Vec`. -/
def c0 : Cut2 where
  i := 11
  rs := rs0
  regs := [(.rsp, .ptr 0 0), (.rbp, .var 4), (.rdx, .ptr 7 0), (.rdi, .ptr 1 0), (.rcx, .var 2)]
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW ++ envW
  labels := labsAt
  aliases := al0
  ro := ro0
  born := [9]
  dirty := [(0, 0, 440)]

/-- The search's registers: RAX the runs (ghost 27), R10 their count (28), R11 the low end (29). -/
def sRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbp, .var 4), (.rax, onesP), (.r10, onesN), (.r11, .var 29), (.rdi, .ptr 1 0),
    (.rcx, .var 2)]

/-- The run `lo + size / 2` of the runs at `p`. -/
def midT (p size lo : Sym) : Sym :=
  .bin .add .W64 p (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 size (.lit 1)) lo) (.lit 4))

/-- The run `lo` of the runs at `p`. -/
def loT (p lo : Sym) : Sym := .bin .add .W64 p (.bin .shl .W64 lo (.lit 4))

/-- The run the search's step reads: the low end plus half the size (R9, ghost 30). -/
def midAt : Sym := midT onesP (.var 30) (.var 29)

/-- The search's head (directive 21): the run at `midAt` (region 9, ghost 31). -/
def s3 : Cut2 where
  i := 21
  rs := rs0 ++ [(31, 16)]
  regs := sRegs ++ [(.r9, .var 30)]
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW ++ envW
  labels := labsAt
  aliases := al0 ++ [(midAt, 10, 0)]
  ro := ro0 ++ [10]
  born := [9]
  dirty := [(0, 0, 440)]

/-- The run at the low end. -/
def loAt : Sym := loT onesP (.var 29)

/-- The search's last step (directive 33): the run at the low end (region 9, ghost 31). -/
def s4 : Cut2 where
  i := 33
  rs := rs0 ++ [(31, 16)]
  regs := sRegs
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW ++ envW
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
  words := pushW ++ [⟨0, 48, 8, .var 3⟩] ++ labW ++ envW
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
  [⟨0, 48, 8, .var 32⟩, ⟨0, 56, 8, .ptr 8 0⟩, ⟨0, 64, 8, .bin .add .W64 (.var 4) (.bin .shr .W64 (.var 2) (.lit 2))⟩,
    ⟨0, 88, 8, .bin .add .W64 onesP (.bin .shl .W64 onesN (.lit 4))⟩]

/-- The rows' end. -/
def endS : Sym := .bin .add .W64 (.bin .shr .W64 (.var 2) (.lit 2)) (.var 4)

/-- The iteration's registers: RBX the run's flag (ghost 34; `2` none), R13 the row (35), R14 the
run's end (36), RBP the position (37), R15 the peek's state (38), R9 the peeked run (39), R11 the
next run's address (40), R12 and R8 the rows' `Vec` and the challenge once a run is out (41, 42). -/
def itRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .var 34), (.r13, .var 35), (.r14, .var 36), (.rbp, .var 37),
    (.r15, .var 38), (.r9, .var 39), (.r11, .var 40), (.r12, .var 41), (.r8, .var 42), (.rdx, endS),
    (.rsi, .ptr 8 0)]

/-- A slot's head (directive 74): RCX the scalars left (ghost 33). -/
def h7 : Cut2 where
  i := 74
  rs := rs1
  regs := itRegs ++ [(.rcx, .var 33)]
  words := pushW ++ loopW ++ labW ++ envW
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
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The next run (directive 109): RAX the half's scalars (ghost 48). -/
def n22 : Cut2 where
  i := 109
  rs := rs1
  regs := itRegs ++ [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48)]
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The peeked run (directive 125): R9 its address (region 12, ghost 47), RAX the half's scalars (48). -/
def pk : Cut2 where
  i := 125
  rs := rs1 ++ [(47, 16)]
  regs := itRegs.filter (·.1 != .r9) ++ [(.r9, .ptr 12 0), (.r10, .var 45), (.rdi, .var 46), (.rax, .var 48)]
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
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
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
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
def rowAt : Sym := .bin .add .W64 (.var 114) (.bin .mul .W64 rdxS (.lit 8))

/-- The row's address as the edge to `rw` gives it: the rows' buffer loaded from their `Vec`. -/
def rowAtL : Sym := .bin .add .W64 (.load 10 8 8) (.bin .mul .W64 rdxS (.lit 8))

/-- The row's loads (directive 166): its eight scalars (region 11, ghost 49). -/
def rw : Cut2 where
  i := 166
  rs := rs1 ++ [(49, 192)]
  regs := itRegs.filter (fun p => p.1 != .r8 && p.1 != .rsi && p.1 != .rdx) ++
    [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48), (.rcx, .var 114), (.rdx, rdxS), (.r8, r8S),
      (.rsi, .var 42)]
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
  labels := labsAt
  aliases := al1 ++ [(.var 41, 10, 0), (.var 42, 11, 0), (rowAt, 12, 0)]
  bounds := alignC
  ro := ro1 ++ [12]
  born := [9]
  dirty := [(0, 0, 440)]

/-! ## The row's fold

The row `v` (region 12, `v[k]` the words `3 k` to `3 k + 2`) folded as `v[c] + (v[c] + v[4 + c]) · r`:
two products (`c = 0, 1`, then `c = 2, 3`), each two elements of three limbs in the lanes 0 and 2
of three vectors, by Karatsuba's six carry-less products, then reduced. The cuts hold what the
reduction needs as ghosts; the row's first twelve words, which stay in YMM0, YMM2 and YMM1, are the
ghosts 115 to 126, and the challenge's limbs 127 to 129, which the edge from `rw` sets to their loads. -/

/-- The row's word `o`: ghost `115 + o`. -/
def rowG (o : Nat) : Sym := .var (115 + o)

/-- The vector register `r` holding the row's words `o` to `o + 3`. -/
def vrow (r : RegMm) (o : Nat) : RegMm × List Sym := (r, (List.range 4).map fun j => rowG (o + j))

/-- The challenge's limb `m`: ghost `127 + m`. -/
def chalG (m : Nat) : Sym := .var (127 + m)

/-- The challenge's limb `m` in the lanes 0 and 2. -/
def chalL (m : Nat) : List Sym := [chalG m, .lit 0, chalG m, .lit 0]

/-- The challenge's limbs `a` and `b` summed, in the lanes 0 and 2. -/
def chalX (a b : Nat) : List Sym :=
  [.bin .xor .W64 (chalG a) (chalG b), .lit 0, .bin .xor .W64 (chalG a) (chalG b), .lit 0]

/-- The registers while the row is folded: R8 the challenge. -/
def rowRegs : List (Reg64 × Sym) :=
  itRegs.filter (fun p => p.1 != .r8 && p.1 != .rsi && p.1 != .rdx) ++
    [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48), (.rcx, .var 114), (.rdx, rdxS), (.r8, .var 42),
      (.rsi, .var 42)]

/-- A cut of the row's fold at directive `i`, its vector registers `vr`. -/
def rowCut (i : Nat) (vr : List (RegMm × List Sym)) : Cut2 := { rw with i := i, regs := rowRegs, vregs := vr }

/-- The first product's unreduced coefficients (directive 204): `c0`, `c1`, `c2` in YMM13, YMM7 and
YMM11 (ghosts 50, 54, 58), the row, the challenge's limbs and their sums. -/
def q1 : Cut2 :=
  rowCut 204 [ProductsInto.Kernel.vg .mm13 50, ProductsInto.Kernel.vg .mm7 54,
    ProductsInto.Kernel.vg .mm11 58, vrow .mm0 0, vrow .mm2 4, vrow .mm1 8, (.mm4, chalL 0), (.mm5, chalL 1),
    (.mm6, chalL 2), (.mm8, chalX 1 0), (.mm9, chalX 2 0), (.mm10, chalX 2 1)]

/-- The second product's unreduced coefficients (directive 249): in YMM6, YMM8, YMM4 (ghosts 70,
74, 78); the first's reduced in YMM3 (limbs 0 and 1, ghosts 62) and YMM7 (limb 2, 66); the
reduction's nibbles in YMM15; the row. -/
def q2 : Cut2 :=
  rowCut 249 [ProductsInto.Kernel.vg .mm3 62, ProductsInto.Kernel.vg .mm7 66,
    ProductsInto.Kernel.vg .mm6 70, ProductsInto.Kernel.vg .mm8 74, ProductsInto.Kernel.vg .mm4 78,
    (.mm15, tabV4), vrow .mm0 0, vrow .mm2 4, vrow .mm1 8]

/-- Both products reduced (directive 268): the second's in YMM5 (ghosts 82) and YMM4 (86). -/
def p2 : Cut2 :=
  rowCut 268 [ProductsInto.Kernel.vg .mm3 62, ProductsInto.Kernel.vg .mm7 66,
    ProductsInto.Kernel.vg .mm5 82, ProductsInto.Kernel.vg .mm4 86, vrow .mm0 0, vrow .mm2 4, vrow .mm1 8]

/-- The registers from the row's store on: RBX the run's flag (ghost 102). -/
def stRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .var 102), (.r13, .var 35), (.r14, .var 36), (.rbp, .var 37), (.r15, .var 38),
    (.r9, .var 39), (.r11, .var 40), (.r12, .var 41), (.r8, .var 42)]

/-- The row's four scalars (directive 281), folded or the identity: YMM0, YMM2, YMM1 (ghosts 90, 94,
98); RAX the half's scalars (48); the panic of a half too short returns to 394. -/
def st : Cut2 where
  i := 281
  rs := rs1
  regs := stRegs ++ [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48)]
  vregs := [ProductsInto.Kernel.vg .mm0 90, ProductsInto.Kernel.vg .mm2 94, ProductsInto.Kernel.vg .mm1 98]
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
  labels := labsAt
  aliases := al1 ++ [(.var 41, 10, 0), (.var 42, 11, 0)]
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]
  ret := 394

/-- The row's scalars at the frame's 296: ghost `90 + i` at `296 + 8 i`. -/
def rowW : List Write := (List.range 12).map fun i => ⟨0, 296 + 8 * i, 8, .var (90 + i)⟩

/-- The row stored (directive 287): its scalars at the frame's 296 (`rowW`); `memcpy` returns to 304. -/
def st2 : Cut2 where
  i := 287
  rs := rs1
  regs := stRegs ++ [(.r10, .var 45), (.rdi, .var 46), (.rax, .var 48)]
  words := pushW ++ loopW ++ slotW ++ rowW ++ labW ++ envW
  labels := labsAt
  aliases := al1 ++ [(.var 41, 10, 0), (.var 42, 11, 0)]
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]
  ret := 304

/-- The registers the half's `memcpy` spills: the stage's next half at 8 (ghost 46), the slot's
scalars left at 16 (45), the peek's state at 24 (38), the challenge at 32 (42), the rows at 40
(41). -/
def spillW : List Write :=
  [⟨0, 8, 8, .var 46⟩, ⟨0, 16, 8, .var 45⟩, ⟨0, 24, 8, .var 38⟩, ⟨0, 32, 8, .var 42⟩, ⟨0, 40, 8, .var 41⟩]

/-- After the half's `memcpy` (directive 304): R12 the next run's address (ghost 40), R15 the peeked
run (39), R13 the next row (35). -/
def c304 : Cut2 where
  i := 304
  rs := rs1
  regs := [(.rsp, .ptr 0 0), (.rbx, .var 102), (.rbp, .var 37), (.r12, .var 40), (.r13, .var 35),
    (.r14, .var 36), (.r15, .var 39)]
  words := pushW ++ loopW ++ slotW ++ spillW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The slot's stream copy (directive 328); its head's `memcpy` returns to 348. -/
def c328 : Cut2 where
  i := 328
  rs := rs1
  regs := stRegs
  words := pushW ++ loopW ++ slotW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]
  ret := 348

/-- The registers the stream copy spills: the bytes after the head at 8 (ghost 104), then R9, R11,
R8, R12. -/
def copyW : List Write :=
  [⟨0, 8, 8, .var 104⟩, ⟨0, 16, 8, .var 39⟩, ⟨0, 24, 8, .var 40⟩, ⟨0, 32, 8, .var 42⟩, ⟨0, 40, 8, .var 41⟩]

/-- The callee-saved registers of the stream copy: R12 the head's bytes (ghost 103). -/
def copyRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .var 102), (.rbp, .var 37), (.r13, .var 35), (.r14, .var 36), (.r15, .var 38),
    (.r12, .var 103)]

/-- After the head's `memcpy` (directive 348). -/
def c348 : Cut2 where
  i := 348
  rs := rs1
  regs := copyRegs
  words := pushW ++ loopW ++ slotW ++ copyW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The stream copy's loop (directive 360): RDI the offset (ghost 107), RAX the streamed bytes (108),
RCX, RDX, RSI the destination after the head (109), the stage 32 bytes after it (110), the
destination 32 bytes after the head (111); the destination's 64 bytes at the offset (region 12,
born: the output) and the stage's (region 13, read-only); the frame read-only. -/
def c360 : Cut2 where
  i := 360
  rs := rs1 ++ [(105, 64), (106, 64)]
  regs := copyRegs ++ [(.r9, .var 104), (.rdi, .var 107), (.rax, .var 108), (.rcx, .var 109),
    (.rdx, .var 110), (.rsi, .var 111)]
  words := pushW ++ loopW ++ slotW ++ copyW ++ labW ++ envW
  labels := labsAt
  aliases := al1 ++ [(.bin .add .W64 (.var 109) (.var 107), 12, 0), (.bin .add .W64 (.var 111) (.var 107), 12, 32),
    (.bin .add .W64 (.var 110) (.var 107), 13, 32)]
  bounds := [alignFact 12 32]
  ro := 0 :: ro1 ++ [13]
  born := [9, 12]
  dirty := [(0, 0, 440)]

/-- The tail (directive 55): RAX the streamed bytes (ghost 108), R9 the bytes after the head
(104); the frame read-only from here to the slot's end; the tail's `memcpy` returns to 65. -/
def c55 : Cut2 where
  i := 55
  rs := rs1
  regs := copyRegs ++ [(.rax, .var 108), (.r9, .var 104)]
  words := pushW ++ loopW ++ slotW ++ copyW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := 0 :: ro1
  born := [9]
  dirty := [(0, 0, 440)]
  ret := 65

/-- After the tail's `memcpy` (directive 65). -/
def c65 : Cut2 where
  i := 65
  rs := rs1
  regs := copyRegs.take 6
  words := pushW ++ loopW ++ slotW ++ copyW ++ labW ++ envW
  labels := labsAt
  aliases := al1
  ro := 0 :: ro1
  born := [9]
  dirty := [(0, 0, 440)]

/-- The code's jump table (`jumpTable code`) as a literal, so that a walk's check does not compute it;
the walk checks each target. -/
def jt : List (Nat × Nat) := [(15, 38), (18, 33), (32, 21), (40, 371), (54, 74), (73, 371), (99, 317), (103, 151),
  (108, 324), (111, 324), (113, 121), (124, 133), (127, 138), (131, 144), (136, 144), (150, 104), (157, 281),
  (163, 381), (286, 388), (314, 94), (315, 328), (322, 109), (351, 55), (369, 360), (370, 55), (387, 394)]

/-- The cuts' directives. -/
def cuts : List Nat := [11, 21, 33, 38, 74, 94, 109, 125, 151, 166, 204, 249, 268, 281, 287, 304, 328, 348, 360,
  55, 65]

end

end ProverAsm.Bus.X64.FoldWindow
