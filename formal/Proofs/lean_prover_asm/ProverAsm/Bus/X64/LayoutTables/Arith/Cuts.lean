module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesArith
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesArith

/-!
# `flushes_arith`'s cuts

`verifier::layout::flushes_arith(opcode, multiply)` of the pinned assembly (`LayoutFlushesArith.code`). The frame
(region 0) is the six pushes, 632 bytes of locals and the callees' return slot: 688 bytes below the return address,
RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`. Regions 1 to 8 are read-only label regions:
`malloc`'s and `free`'s GOT slots, `E::ONE` (`.Lanon….51`), `.LCPI1191_0` (a `constant` leaf's first 32 bytes, 32-byte
aligned), `TOWER_LANES` (`.Lanon….253`, each lane's slice and its length) and its three slices (`.Lanon….250` to
`.252`). The blocks the code fills are the regions from 9 on, born. The result (RDI, 48 bytes), which only the exit
writes, is a region of the exit's cuts alone: the precondition does not place it apart from `TOWER_LANES`.

The main line, to the branch on `multiply` (`c8`): the three `cols` (`c1` to `c3`), `col(pc, 1)` (`c4`), `col(fp, 0)`
inline and `state_derived` (`c5`), the operands (a buffer, three `col`s and two `constant(E::ZERO)`s inline) and
`bytecode` (`c6`), the two `memory_cols`, their addresses `prod(fp, o, 0)` inline (`c7`, `c8`). Each `malloc`'s cut
(`mI`) and its null test's other side (`bI`).

Ghosts: 3, 4, 5 the entry's RDX (`multiply`), RSI (`opcode`), RDI (the result); 18 to 25 the label regions'
addresses; 31 to 39 the first `cols`' columns (`pc`, `fp`, `o_a`, `o_b`, `o_c`, `cnt_a`, `cnt_b`, `cnt_c`, `cnt_bc`),
40 to 42 `va`, 43 to 45 `vb`; 50 and 51 a one-term form's key buffer and leaf, 52 the operands' buffer, 53 and 54
the constants' leaves, 55 and 56 a two-column key.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (leafW formW formWr keyW htW minV maxV)

set_option Elab.async false

@[expose] public section

/-- `flushes_arith`'s constant. -/
abbrev lcpi : Label := ".LCPI1191_0"

/-- `TOWER_LANES`' slices' labels. -/
abbrev lane0 : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.250"
abbrev lane1 : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.251"
abbrev lane2 : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.252"

/-- The label regions: `malloc`'s and `free`'s GOT slots, `E::ONE`, `.LCPI1191_0`, `TOWER_LANES` and its slices. -/
def labs : List (Label × Nat) :=
  gotLabs ["malloc", "free"] ++ [(oneLabel, 24), (lcpi, 32), (towerLanesLabel, 48), (lane0, 48), (lane1, 80),
    (lane2, 64)]

/-- Eight-byte words `xs` from offset `0` of region `r`. -/
def litsW (r : Nat) (xs : List Nat) : List Write := xs.zipIdx.map fun (x, i) => ⟨r, 8 * i, 8, .lit x⟩

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 0 ["malloc", "free"] ++ litsW 3 [1, 0, 0] ++ litsW 4 [0, 0, 8, 0] ++
    [⟨5, 0, 8, .label lane0⟩, ⟨5, 8, 8, .lit 3⟩, ⟨5, 16, 8, .label lane1⟩, ⟨5, 24, 8, .lit 5⟩,
      ⟨5, 32, 8, .label lane2⟩, ⟨5, 40, 8, .lit 4⟩] ++
    litsW 6 [0, 0, 1, 2, 2, 1] ++ litsW 7 [0, 1, 1, 0, 1, 2, 2, 1, 2, 2] ++ litsW 8 [0, 2, 1, 1, 2, 0, 2, 2]

/-- `.LCPI1191_0` 32-byte aligned, which `vmovaps` reads. -/
def lcpiAligned : List (Sym × Nat) := [alignFactAt 4 0 32]

/-- The entry: the frame, the label regions; the first `cols` returns to 44. -/
def entry : Cut2 := Cut2.entry 688 [] labs labW 44 [1, 2, 3, 4, 5, 6, 7, 8]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 688, 8, .var 16⟩, ⟨0, 680, 8, .var 7⟩, ⟨0, 672, 8, .var 15⟩, ⟨0, 664, 8, .var 14⟩,
    ⟨0, 656, 8, .var 13⟩, ⟨0, 648, 8, .var 12⟩, ⟨0, 640, 8, .var 1⟩]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) :=
  [(gotLabel "malloc", 1), (gotLabel "free", 2), (oneLabel, 3), (lcpi, 4), (towerLanesLabel, 5), (lane0, 6),
    (lane1, 7), (lane2, 8)]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) :=
  [(17, 696), (18, 8), (19, 8), (20, 24), (21, 32), (22, 48), (23, 48), (24, 80), (25, 64)]

/-- A cut at `pc` with the registers `regs` besides RSP, the words `words` besides the pushes' and the label
regions', the blocks `bl` (base ghost, bytes; regions from 9 on, born); its walk's call returns to `ret`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW ++ words
  dirty := (0, 0, 688) :: bl.zipIdx.map fun (q, j) => (9 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 9 + j
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6, 7, 8]
  bounds := bounds

/-! ## The columns -/

/-- The words the entry's leaf keeps: `multiply` (the frame's 376, EDX), `opcode` (384), the result's address
(472). -/
def argW : List Write := [⟨0, 376, 4, .un .trunc .W32 (.var 3)⟩, ⟨0, 384, 8, .var 4⟩, ⟨0, 472, 8, .var 5⟩]

/-- The first `cols`' columns at the frame's 144 (ghosts 31 to 39). -/
def cols9W : List Write := (List.range 9).map fun i => ⟨0, 144 + 8 * i, 8, .var (31 + i)⟩

/-- After the first `cols`; the second returns to 72. -/
def c1 : Cut2 := mk 44 72 [(.r14, .label arithColumnsLabel)] (argW ++ cols9W)

/-- The columns the code keeps on the frame: `fp` (32), `o_c` (392), `cnt_a` (24), `cnt_b` (16), `cnt_c` (480). -/
def keptW : List Write :=
  [⟨0, 32, 8, .var 32⟩, ⟨0, 392, 8, .var 35⟩, ⟨0, 24, 8, .var 36⟩, ⟨0, 16, 8, .var 37⟩, ⟨0, 480, 8, .var 38⟩]

/-- The columns the code keeps in registers: `pc` (RBP), `o_a` (RBX), `o_b` (R15), `cnt_bc` (R12). -/
def regsK : List (Reg64 × Sym) := [(.rbp, .var 31), (.rbx, .var 33), (.r15, .var 34), (.r12, .var 39)]

/-- `va`'s three columns at the frame's 512 (ghosts 40 to 42). -/
def vaW : List Write := (List.range 3).map fun i => ⟨0, 512 + 8 * i, 8, .var (40 + i)⟩

/-- `vb`'s three columns at the frame's 536 (ghosts 43 to 45). -/
def vbW : List Write := (List.range 3).map fun i => ⟨0, 536 + 8 * i, 8, .var (43 + i)⟩

/-- After `cols(.., va)`; the third `cols` returns to 86. -/
def c2 : Cut2 := mk 72 86 (regsK ++ [(.r14, .label arithColumnsLabel)]) (argW ++ keptW ++ vaW)

/-- The words of the main line from `c3` on. -/
def mainW : List Write := argW ++ keptW ++ vaW ++ vbW

/-- After `cols(.., vb)`; `col(pc, 1)` returns to 96. -/
def c3 : Cut2 := mk 86 96 regsK mainW

/-! ## `col(pc, 1)`, `col(fp, 0)` and `state_derived` -/

/-- After `col(pc, 1)` into the frame's 144; `malloc(8)` returns to 98. -/
def c4 : Cut2 := mk 96 98 regsK mainW

/-- After `malloc(8)`, its result RAX (ghost 50); `handle_alloc_error` returns to 869. -/
def p1 : Cut2 := mk 98 869 (regsK ++ [(.rax, .var 50)]) mainW

/-- `col(fp, 0)`'s key buffer (region 9); `malloc(544)` returns to 105. -/
def n1 : Cut2 := mk 100 105 (regsK ++ [(.rax, .ptr 9 0)]) mainW [(50, 8)]

/-- After `malloc(544)`, its result RAX (ghost 51), the key `[fp]` in region 9 (R14), R13 `fp`;
`handle_alloc_error` returns to 874. -/
def p2 : Cut2 := mk 105 874 (regsK ++ [(.r14, .ptr 9 0), (.r13, .var 32), (.rax, .var 51)])
  (mainW ++ keyW 9 [.var 32]) [(50, 8)]

/-- `col(fp, 0)`'s leaf (region 10); `state_derived` returns to 124. -/
def n2 : Cut2 := mk 107 124 (regsK ++ [(.r14, .ptr 9 0), (.r13, .var 32), (.rax, .ptr 10 0)])
  (mainW ++ keyW 9 [.var 32]) [(50, 8), (51, 544)]

/-- The two forms `state_derived` takes, at the frame's 144 and 216, records; `state_derived` returns to 124. -/
def d5 : Cut2 := mk 118 124 (regsK ++ [(.r13, .var 32)]) mainW

/-! ## The operands and `bytecode` -/

/-- After `state_derived`; `malloc(120)` returns to 127. -/
def c5 : Cut2 := mk 124 127 regsK mainW

/-- After `malloc(120)`, its result RAX (ghost 52), R13 its size; `handle_alloc_error` returns to 864. -/
def p3 : Cut2 := mk 127 864 (regsK ++ [(.r13, .lit 120), (.rax, .var 52)]) mainW

/-- The operands' buffer (region 9); `malloc(8)` returns to 132. -/
def n3 : Cut2 := mk 129 132 (regsK ++ [(.r13, .lit 120), (.rax, .ptr 9 0)]) mainW [(52, 120)]

/-- The registers while the operands' buffer is filled: R14 the buffer. -/
def regsO : List (Reg64 × Sym) := regsK ++ [(.r14, .ptr 9 0)]

/-- The words while the operands are built, the forms at the frame's offsets `os` records: their height words `0`
(`htW`), which the leaf from `n11` copies into the buffer with the forms. -/
def opsW (os : List Nat) : List Write := mainW ++ htW os

/-- The operands' forms' offsets on the frame, in the operands' order: `col(o_a, 0)`, `col(o_b, 0)`, `col(o_c, 0)`,
the first constant. -/
def opsO : List Nat := [120, 40, 144, 216]

/-- A one-term form's key buffer `malloc(8)` returned, null or a block (ghost 50), `handle_alloc_error` back at
`he`. -/
def mK (pc he : Nat) (words : List Write) : Cut2 := mk pc he (regsO ++ [(.rax, .var 50)]) words [(52, 120)]

/-- The key buffer (region 10), the operands' buffer region 9; `malloc(544)` returns to `ret`. -/
def bK (pc ret : Nat) (words : List Write) : Cut2 :=
  mk pc ret (regsO ++ [(.rax, .ptr 10 0)]) words [(52, 120), (50, 8)]

/-- `malloc(544)` returned (ghost 51), the key `[x]` in region 10 (R13); `handle_alloc_error` back at `he`. -/
def mL (pc he : Nat) (words : List Write) (x : Sym) : Cut2 :=
  mk pc he (regsO ++ [(.r13, .ptr 10 0), (.rax, .var 51)]) (words ++ keyW 10 [x]) [(52, 120), (50, 8)]

/-- The leaf (region 11); the next `malloc` returns to `ret`. -/
def bL (pc ret : Nat) (words : List Write) (x : Sym) : Cut2 :=
  mk pc ret (regsO ++ [(.r13, .ptr 10 0), (.rax, .ptr 11 0)]) (words ++ keyW 10 [x]) [(52, 120), (50, 8), (51, 544)]

/-- The operands' first `i` forms records; the next `malloc` returns to `ret`. -/
def oF (pc ret i : Nat) : Cut2 := mk pc ret regsO (opsW (opsO.take i)) [(52, 120)]

def p4 : Cut2 := mK 132 879 mainW
def n4 : Cut2 := bK 134 138 mainW
def p5 : Cut2 := mL 138 884 mainW (.var 33)
def n5 : Cut2 := bL 140 0 mainW (.var 33)
/-- `col(o_a, 0)` a record at the frame's 120. -/
def o1 : Cut2 := oF 151 153 1
def p6 : Cut2 := mK 153 889 (opsW (opsO.take 1))
def n6 : Cut2 := bK 155 159 (opsW (opsO.take 1))
def p7 : Cut2 := mL 159 894 (opsW (opsO.take 1)) (.var 34)
def n7 : Cut2 := bL 161 0 (opsW (opsO.take 1)) (.var 34)
/-- `col(o_b, 0)` a record at the frame's 40. -/
def o2 : Cut2 := oF 172 174 2
def p8 : Cut2 := mK 174 899 (opsW (opsO.take 2))
def n8 : Cut2 := bK 176 181 (opsW (opsO.take 2))
def p9 : Cut2 := mL 181 904 (opsW (opsO.take 2)) (.var 35)
def n9 : Cut2 := bL 183 0 (opsW (opsO.take 2)) (.var 35)
/-- `col(o_c, 0)` a record at the frame's 144. -/
def o3 : Cut2 := oF 194 196 3

/-- A `constant(E::ZERO)`'s leaf `malloc(544)` returned (ghost `j`); `handle_alloc_error` back at `he`. -/
def mC (pc he j i : Nat) : Cut2 := mk pc he (regsO ++ [(.rax, .var j)]) (opsW (opsO.take i)) [(52, 120)]

/-- The constant's leaf (region 10). -/
def bC (pc ret j i : Nat) : Cut2 :=
  mk pc ret (regsO ++ [(.rax, .ptr 10 0)]) (opsW (opsO.take i)) [(52, 120), (j, 544)] lcpiAligned

def p10 : Cut2 := mC 196 909 53 3
def n10 : Cut2 := bC 198 0 53 3
/-- The first constant a record at the frame's 216. -/
def o4 : Cut2 := oF 207 210 4
def p11 : Cut2 := mC 210 914 54 4
def n11 : Cut2 := bC 212 0 54 4

/-- The operands' `Vec` at the frame's 560, a record; `bytecode` returns to 247. -/
def d11 : Cut2 := mk 240 247 regsK mainW

/-! ## The two `memory_cols` -/

/-- After `bytecode`; `malloc(16)` returns to 250. -/
def c6 : Cut2 := mk 247 250 regsK mainW

/-- The registers the main line keeps once `memory_cols`' first key is sorted (RBX the larger column) and its second
(R15 likewise). -/
def regsK1 : List (Reg64 × Sym) := [(.rbp, .var 31), (.r15, .var 34), (.r12, .var 39)]
def regsK2 : List (Reg64 × Sym) := [(.rbp, .var 31), (.r12, .var 39)]

/-- A two-column key's buffer `malloc(16)` returned (ghost 50), R13 its size; `handle_alloc_error` back at `he`. -/
def mK2 (pc he : Nat) (regs : List (Reg64 × Sym)) : Cut2 := mk pc he (regs ++ [(.r13, .lit 16), (.rax, .var 50)]) mainW

/-- The key's buffer (region 9). -/
def bK2 (pc ret : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  mk pc ret (regs ++ [(.r13, .lit 16), (.rax, .ptr 9 0)]) mainW [(50, 16)]

/-- The key `[x, y]` (ghosts 55, 56) in its buffer (R14). -/
def key2W : List Write := keyW 9 [.var 55, .var 56]

/-- `malloc(544)` returned (ghost 51). -/
def mL2 (pc he : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  mk pc he (regs ++ [(.r14, .ptr 9 0), (.rax, .var 51)]) (mainW ++ key2W) [(50, 16)]

/-- The leaf (region 10). -/
def bL2 (pc ret : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  mk pc ret (regs ++ [(.r14, .ptr 9 0), (.rax, .ptr 10 0)]) (mainW ++ key2W) [(50, 16), (51, 544)]

/-- The address's height word `0` at the frame's 224, which `memory_cols` reads. -/
def htA : List Write := [⟨0, 224, 8, .lit 0⟩]

def p12 : Cut2 := mK2 250 864 regsK
def n12 : Cut2 := bK2 252 262 regsK
def p13 : Cut2 := mL2 262 919 regsK1
def n13 : Cut2 := bL2 264 0 regsK1

/-- The address at the frame's 216, a record; `memory_cols` returns to 281. -/
def d13 : Cut2 := mk 275 281 regsK1 (mainW ++ htA)

/-- After the first `memory_cols`; `malloc(16)` returns to 284. -/
def c7 : Cut2 := mk 281 284 regsK1 mainW

def p14 : Cut2 := mK2 284 864 regsK1
def n14 : Cut2 := bK2 286 296 regsK1
def p15 : Cut2 := mL2 296 924 regsK2
def n15 : Cut2 := bL2 298 0 regsK2

/-- The address at the frame's 216, a record; `memory_cols` returns to 315. -/
def d15 : Cut2 := mk 309 315 regsK2 (mainW ++ htA)

/-- After the second `memory_cols`: the branch on `multiply`. -/
def c8 : Cut2 := mk 315 0 regsK2 mainW

/-! ## The branch without `multiply`

`col(va[i], 0) + col(vb[i], 0)` for each lane `i`: `col(va[i], 0)` built inline at the frame's 40 (its key's
buffer region 9, ghost 50, the column `va[i]` loaded into RBX before `malloc(8)`; its leaf region 10, ghost 51),
`col(vb[i], 0)` likewise at the frame's 144, `<Form as Add>::add` into the frame's 400, which the next leaf copies
to the frame's 216 (lane 0), 240 (lane 1) or, with the other two, to the result array at the frame's 40 (`f6`). -/

/-- After `malloc(8)` (ghost 50), the column `x` in RBX; `handle_alloc_error` back at `he`. -/
def qK (pc he x : Nat) : Cut2 := mk pc he [(.rbx, .var x), (.rax, .var 50)] mainW

/-- The key's buffer (region 9); `malloc(544)` returns to `ret`. -/
def bKB (pc ret x : Nat) : Cut2 := mk pc ret [(.rbx, .var x), (.rax, .ptr 9 0)] mainW [(50, 8)]

/-- After `malloc(544)` (ghost 51), the key `[x]` in region 9, its buffer in `kr`. -/
def qL (pc he : Nat) (kr : Reg64) (x : Nat) : Cut2 :=
  mk pc he [(kr, .ptr 9 0), (.rax, .var 51)] (mainW ++ keyW 9 [.var x]) [(50, 8)]

/-- The leaf (region 10); the walk ends at the next cut. -/
def bLB (pc : Nat) (kr : Reg64) (x : Nat) : Cut2 :=
  mk pc 0 [(kr, .ptr 9 0), (.rax, .ptr 10 0)] (mainW ++ keyW 9 [.var x]) [(50, 8), (51, 544)]

/-- A cut of the branch between calls, its call returning to `ret`. -/
def fB (pc ret : Nat) : Cut2 := mk pc ret [] mainW

/-- The frame offsets a sum's leaf stores with `vmovaps` (the assembly's `112`, `208` and `256(%rsp)`). -/
def frameOs : List Nat := [120, 216, 264]

/-- Those offsets 16-byte aligned: RSP, 8 into the frame, is. -/
def frameAl : List (Sym × Nat) := frameOs.map fun o => alignFactAt 0 o 16

/-- After `add`, the sum at the frame's 400; the walk ends at the next cut. -/
def sB (pc : Nat) : Cut2 := mk pc 0 [] mainW [] frameAl

/-- The branch's entry, `multiply` false; `malloc(8)` returns to 615. -/
def b0 : Cut2 := fB 611 615

def q1 : Cut2 := qK 615 940 40
def k1 : Cut2 := bKB 617 621 40
def q2 : Cut2 := qL 621 945 .r14 40
def l2 : Cut2 := bLB 623 .r14 40
/-- `col(va[0], 0)` a record at the frame's 40. -/
def f1 : Cut2 := fB 634 637
def q3 : Cut2 := qK 637 951 43
def k3 : Cut2 := bKB 639 643 43
def q4 : Cut2 := qL 643 956 .r14 43
def l4 : Cut2 := bLB 645 .r14 43
/-- `col(vb[0], 0)` a record at the frame's 144; `add` returns to 661. -/
def f2 : Cut2 := fB 656 661
/-- The sum at the frame's 400. -/
def s1 : Cut2 := sB 661
/-- The sum moved to the frame's 216; `malloc(8)` returns to 670. -/
def a1 : Cut2 := fB 667 670

def q5 : Cut2 := qK 670 962 41
def k5 : Cut2 := bKB 672 676 41
def q6 : Cut2 := qL 676 967 .r12 41
def l6 : Cut2 := bLB 678 .r12 41
def f3 : Cut2 := fB 689 692
def q7 : Cut2 := qK 692 973 44
def k7 : Cut2 := bKB 694 698 44
def q8 : Cut2 := qL 698 978 .r14 44
def l8 : Cut2 := bLB 700 .r14 44
def f4 : Cut2 := fB 711 716
def s2 : Cut2 := sB 716
/-- The second sum moved to the frame's 240. -/
def a2 : Cut2 := fB 722 725

def q9 : Cut2 := qK 725 984 42
def k9 : Cut2 := bKB 727 731 42
def q10 : Cut2 := qL 731 989 .r12 42
def l10 : Cut2 := bLB 733 .r12 42
def f5 : Cut2 := fB 744 747
def q11 : Cut2 := qK 747 995 45
def k11 : Cut2 := bKB 749 753 45
def q12 : Cut2 := qL 753 1000 .r14 45
def l12 : Cut2 := bLB 755 .r14 45
def f6 : Cut2 := fB 766 771
/-- The third sum at the frame's 400; the leaf moves the three sums to the frame's 40, 64 and 88. -/
def s3 : Cut2 := sB 771

/-! ## The multiply loop

For each lane `i` of `TOWER_LANES` and each of its terms `t`, `(j, k)` (`laneJK`): a key's buffer (`malloc(16)`,
region 9, ghost 50) and a leaf (`malloc(544)`, region 10, ghost 51) for `prod(va[j], vb[k], 0)`, built inline at the
frame's 64; `add_scaled(&acc, &prod)` with the accumulator at the frame's 40; the product's key buffer and leaf
freed. The accumulator lives in R15 (root), R13 (height) and RBP (length), which the code stores at the frame's 40
for the call and reloads after it (ghosts 60 to 62 from then on), at a lane's first term `Form::default()` (root
and length `0`). After a lane its sum goes to the frame's 144, 168 or 192; after the last, the three sums to the
frame's 40, 64 and 88 (`t0`). The loop's index and its lane's slice are words of the frame (`ctlW`), so that each
cut is one term's, and the index's bounds checks (`panic_bounds_check`) never taken. -/

/-- The words the tail reads: `fp` (32), `o_c` (392), `cnt_c` (480), the result's address (472). -/
def tailW : List Write := [⟨0, 32, 8, .var 32⟩, ⟨0, 392, 8, .var 35⟩, ⟨0, 480, 8, .var 38⟩, ⟨0, 472, 8, .var 5⟩]

/-- The words the multiply loop keeps: the tail's, `va`, `vb`. -/
def lpW : List Write := tailW ++ vaW ++ vbW

/-- Lane `i`'s slice's label and length. -/
def laneLab (i : Nat) : Label := [lane0, lane1, lane2].getD i lane0
def laneLen (i : Nat) : Nat := [3, 5, 4].getD i 0

/-- Lane `i`'s term `t`, `(j, k)`: `TOWER_LANES`' words. -/
def laneJK (i t : Nat) : Nat × Nat :=
  ([[(0, 0), (1, 2), (2, 1)], [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)], [(0, 2), (1, 1), (2, 0), (2, 2)]].getD i
    []).getD t (0, 0)

/-- Lane `i`'s entry of `TOWER_LANES` (RDX, then the frame's 488). -/
def entS (i : Nat) : Sym :=
  if i = 0 then .label towerLanesLabel else .bin .add .W64 (.label towerLanesLabel) (.lit (16 * i))

/-- The loop's words at lane `i`, term `t`: the lane (368), the term (376), its entry (488), its slice (496) and
length (504). -/
def ctlW (i t : Nat) : List Write :=
  [⟨0, 368, 8, .lit i⟩, ⟨0, 376, 8, .lit t⟩, ⟨0, 488, 8, entS i⟩, ⟨0, 496, 8, .label (laneLab i)⟩,
    ⟨0, 504, 8, .lit (laneLen i)⟩]

/-- The accumulator at the frame's 40 (ghosts 60 to 62). -/
def accW : List Write := [⟨0, 40, 8, .var 60⟩, ⟨0, 48, 8, .var 61⟩, ⟨0, 56, 8, .var 62⟩]

/-- The accumulator's length and height the loop saves at the frame's 16 and 24, and its words at 40, at term `t`:
at a lane's first, `Form::default()`'s length `0` alone. -/
def accSvW (t : Nat) : List Write :=
  if t = 0 then [⟨0, 16, 8, .lit 0⟩] else [⟨0, 16, 8, .var 62⟩, ⟨0, 24, 8, .var 61⟩] ++ accW

/-- The accumulator's root (R13 during a term). -/
def accR (t : Nat) : Sym := if t = 0 then .lit 0 else .var 60

/-- `malloc`'s and `free`'s addresses, in RBP and R12. -/
def rMal : List (Reg64 × Sym) := [(.rbp, .label "malloc"), (.r12, .label "free")]

/-- The words of a term's cuts until the call. -/
def wI (i t : Nat) : List Write := lpW ++ ctlW i t ++ accSvW t

/-- The term's columns `va[j]` (RBX) and `vb[k]` (R15). -/
def rJK (i t : Nat) : List (Reg64 × Sym) := [(.rbx, .var (40 + (laneJK i t).1)), (.r15, .var (43 + (laneJK i t).2))]

/-- After `malloc(16)` (ghost 50); `handle_alloc_error` returns to 846. -/
def mA (i t : Nat) : Cut2 := mk 381 846 (rMal ++ rJK i t ++ [(.r13, accR t), (.rax, .var 50)]) (wI i t)

/-- The key's buffer (region 9); `malloc(544)` returns to 392. -/
def kA (i t : Nat) : Cut2 := mk 383 392 (rMal ++ rJK i t ++ [(.r13, accR t), (.rax, .ptr 9 0)]) (wI i t) [(50, 16)]

/-- The key `[min, max]` (ghosts 55, 56); after `malloc(544)` (ghost 51), `handle_alloc_error` returns to 854. -/
def mB (i t : Nat) : Cut2 :=
  mk 392 854 (rMal ++ [(.r14, .ptr 9 0), (.r13, accR t), (.rax, .var 51)]) (wI i t ++ keyW 9 [.var 55, .var 56])
    [(50, 16)]

/-- The leaf (region 10); `add_scaled` returns to 413. -/
def kB (i t : Nat) : Cut2 :=
  mk 394 413 (rMal ++ [(.r14, .ptr 9 0), (.r13, accR t), (.rax, .ptr 10 0)]) (wI i t ++ keyW 9 [.var 55, .var 56])
    [(50, 16), (51, 544)]

/-- The product at the frame's 64: its form, its leaf (region 10), its key (region 9). -/
def prodW : List Write := formW 64 10 ++ leafW 10 9 2 ++ keyW 9 [.var 55, .var 56]

/-- After `add_scaled`, the sum at the frame's 40 (ghosts 60 to 62); `free` of the key returns to 443. -/
def aS (i t : Nat) : Cut2 := mk 413 443 [(.r12, .label "free")] (lpW ++ ctlW i t ++ accW ++ prodW) [(50, 16), (51, 544)]

/-- After `free` of the key: the leaf region 9 (R14), its parent `0`; the accumulator saved at the frame's 384, 24
and 16; `free` of the leaf returns to 357. -/
def fK (i t : Nat) : Cut2 :=
  mk 443 357 [(.r12, .label "free"), (.r14, .ptr 9 0), (.rbx, .lit 1)]
    (lpW ++ ctlW i t ++ accW ++ [⟨0, 384, 8, .var 60⟩, ⟨0, 24, 8, .var 61⟩, ⟨0, 16, 8, .var 62⟩, ⟨9, 0, 8, .lit 0⟩])
    [(51, 544)]

/-- After the term: the accumulator in R15, R13, RBP and at the frame's 40; the next `malloc(16)` returns to 381. -/
def nx (i t : Nat) : Cut2 :=
  mk 357 381 [(.r12, .label "free"), (.r15, .var 60), (.r13, .var 61), (.rbp, .var 62)] (lpW ++ ctlW i t ++ accW)

/-- Lane `i`'s head; its first `malloc(16)` returns to 381. -/
def lh (i : Nat) : Cut2 := mk 337 381 [(.rdx, entS i), (.r12, .label "free")] (lpW ++ [⟨0, 368, 8, .lit i⟩])

/-- The multiply loop's cut directives. -/
def cutsL : List Nat := [337, 357, 381, 383, 392, 394, 413, 443]

/-- The shared tail: the three forms of `memory`'s `values` at the frame's 40, 64 and 88; `malloc(16)` returns to
795. -/
def t0 : Cut2 := mk 790 795 [] tailW

/-- The branch's cut directives. -/
def cutsB : List Nat :=
  [611, 615, 617, 621, 623, 634, 637, 639, 643, 645, 656, 661, 667, 670, 672, 676, 678, 689, 692, 694, 698, 700, 711,
    716, 722, 725, 727, 731, 733, 744, 747, 749, 753, 755, 766, 771]

/-- The main line's cut directives. -/
def cutsM : List Nat :=
  [44, 72, 86, 96, 98, 100, 105, 107, 118, 124, 127, 129, 132, 134, 138, 140, 151, 153, 155, 159, 161, 172, 174, 176,
    181, 183, 194, 196, 198, 207, 210, 212, 240, 247, 250, 252, 262, 264, 275, 281, 284, 286, 296, 298, 309, 315]

end

end ProverAsm.Bus.X64.LayoutTables.Arith
