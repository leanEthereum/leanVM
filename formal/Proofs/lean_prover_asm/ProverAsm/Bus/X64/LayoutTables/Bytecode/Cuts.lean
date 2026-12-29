module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public meta import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesBytecode
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesBytecode

/-!
# `Flushes::bytecode`'s cuts

The frame (region 0) is the six pushes, 248 bytes of locals and the callees' return slot: 304 bytes below the return
address, RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`.

First part (`mk`): region 1 is the header of the `Vec` `operands` moved in (R8, 24 bytes, read-only), regions 2 to 7 the
label regions: the GOT slots of `malloc` and `free`, `.LCPI1182_0`, `E::GEN`, `E::ONE`, `SEP_BYTECODE`; the blocks that
the code fills are the regions from 8 on. The buffer of `vec![constant(gpow(opcode))]` (`b1`), `gpow(opcode)` by
squaring with the base at the frame's 8 and the accumulator at 88 (`lh`, `mr`, `sq`, `sr`), the constant's leaf (`e1`,
`e2`), the two vectors at 40 and 64 (`e3`), their `concat` into 136 (`c1`).

Second part (`mk2`): the label regions are regions 1 to 6, blocks from 7 on. The two vectors dropped (`c1` to `c4`),
`prefix = [constant(SEP_BYTECODE), col(pc, 0)]` at 40 and 64 (`d0` to `d8`), `col(count, 1)` at 208, the closure at 160,
the push row at 184 (`f1`, `f2`), `col(count, 0)` at 8 (`f3` to `f7`), the pull row at 232. Then the tail (`mkT`):
`pair`, the drops of `prefix` and of the suffix, the free of its buffer, the return.

Ghosts: 2 to 5 and 8 the entry's RCX (`opcode`), RDX (`count`), RSI (`pc`), RDI (the `Flushes`), R8 (`operands`); 18 to
23 the label regions; 24 to 26 the accumulator, 27 to 29 the base, 30 the counter; 31 to 33 `operands`' words; 34 to 36
a product, 37 to 39 a square; 40 to 42 the suffix's address, length and capacity; 43 the first vector's buffer; 50 to 56
the blocks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Arith (litsW)
open ProverAsm.Bus.X64.LayoutTables.Term (alignAt)

set_option Elab.async false

@[expose] public section

/-- `Flushes::bytecode`'s constants: the first 32 bytes of a `constant` leaf, `SEP_BYTECODE`. -/
abbrev lcpi : Label := ".LCPI1182_0"
abbrev sepLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.57"

/-- The label regions: the GOT slots, the constants. -/
def labs : List (Label × Nat) :=
  gotLabs ["malloc", "free"] ++ [(lcpi, 32), (genLabel, 24), (oneLabel, 24), (sepLabel, 24)]

/-- The label regions' words, the first label region the region `r`. -/
def labW (r : Nat) : List Write :=
  gotWords (r - 1) ["malloc", "free"] ++ litsW (r + 2) [0, 0, 8, 0] ++ litsW (r + 3) [2, 0, 0] ++
    litsW (r + 4) [1, 0, 0] ++ litsW (r + 5) [4, 0, 0]

/-- The label regions of a cut, the first the region `r`. -/
def labsAt (r : Nat) : List (Label × Nat) :=
  [(gotLabel "malloc", r), (gotLabel "free", r + 1), (lcpi, r + 2), (genLabel, r + 3), (oneLabel, r + 4),
    (sepLabel, r + 5)]

/-- The entry: the frame, `operands`' header, the label regions; `malloc` returns to 15. -/
def entry : Cut2 := Cut2.entry 304 [(8, 24)] labs (labW 2) 15 [1, 2, 3, 4, 5, 6, 7]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 304, 8, .var 16⟩, ⟨0, 296, 8, .var 7⟩, ⟨0, 288, 8, .var 15⟩, ⟨0, 280, 8, .var 14⟩, ⟨0, 272, 8, .var 13⟩,
    ⟨0, 264, 8, .var 12⟩, ⟨0, 256, 8, .var 1⟩]

/-- The label regions, as a cut's regions. -/
def rsL : List (Nat × Nat) := [(18, 8), (19, 8), (20, 32), (21, 24), (22, 24), (23, 24)]

/-- The regions of every cut of the first part, and of the second. -/
def rs0 : List (Nat × Nat) := (17, 312) :: (8, 24) :: rsL
def rs1 : List (Nat × Nat) := (17, 312) :: rsL

/-- A cut of the first part at `pc`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW 2 ++ words
  dirty := (0, 0, 304) :: bl.zipIdx.map fun (q, j) => (8 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 8 + j
  labels := labsAt 2
  ro := [1, 2, 3, 4, 5, 6, 7]
  bounds := bounds

/-- A cut of the second part at `pc`. -/
def mk2 (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs1 ++ bl
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW 1 ++ words
  dirty := (0, 0, 304) :: bl.zipIdx.map fun (q, j) => (7 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 7 + j
  labels := labsAt 1
  ro := [1, 2, 3, 4, 5, 6]
  bounds := bounds

/-! ## The buffer and `gpow(opcode)` -/

/-- After `malloc(24)`, its result RAX (ghost 50); `handle_alloc_error` returns to 210. -/
def m1 : Cut2 :=
  mk 15 210 [(.r13, .ptr 1 0), (.rbp, .var 2), (.r14, .var 3), (.rbx, .var 5), (.rax, .var 50)] [⟨0, 120, 8, .var 4⟩]

/-- The first vector's buffer (region 8). -/
def b1 : Cut2 :=
  mk 17 0 [(.r13, .ptr 1 0), (.rbp, .var 2), (.r14, .var 3), (.rbx, .var 5), (.rax, .ptr 8 0)] [⟨0, 120, 8, .var 4⟩]
    [(50, 24)] (alignAt [8, 88])

/-- The arguments saved: `pc`, `count`, the `Flushes`. -/
def argW : List Write := [⟨0, 120, 8, .var 4⟩, ⟨0, 128, 8, .var 3⟩, ⟨0, 112, 8, .var 5⟩]

/-- The accumulator and the base. -/
def accW : List Write := [⟨0, 88, 8, .var 24⟩, ⟨0, 96, 8, .var 25⟩, ⟨0, 104, 8, .var 26⟩]
def baseW : List Write := [⟨0, 8, 8, .var 27⟩, ⟨0, 16, 8, .var 28⟩, ⟨0, 24, 8, .var 29⟩]

/-- The loop's registers: the counter, the buffer, `operands`, the callees' result, the base, the accumulator. -/
def loopR : List (Reg64 × Sym) :=
  [(.rbp, .var 30), (.r12, .ptr 8 0), (.r13, .ptr 1 0), (.rbx, .ptr 0 40), (.r15, .ptr 0 8), (.r14, .ptr 0 88)]

/-- The loop's head; `mul` returns to 50. -/
def lh : Cut2 := mk 44 50 loopR (argW ++ accW ++ baseW) [(50, 24)]

/-- After `mul`, its result at the frame's 40 (ghosts 34 to 36). -/
def mr : Cut2 :=
  mk 50 0 loopR (argW ++ baseW ++ [⟨0, 40, 8, .var 34⟩, ⟨0, 48, 8, .var 35⟩, ⟨0, 56, 8, .var 36⟩]) [(50, 24)]
    (alignAt [88])

/-- Before `square`, which returns to 37. -/
def sq : Cut2 := mk 34 37 loopR (argW ++ accW ++ baseW) [(50, 24)]

/-- After `square`, its result at the frame's 40 (ghosts 37 to 39). -/
def sr : Cut2 :=
  mk 37 0 loopR (argW ++ accW ++ [⟨0, 40, 8, .var 37⟩, ⟨0, 48, 8, .var 38⟩, ⟨0, 56, 8, .var 39⟩]) [(50, 24)]
    (alignAt [8])

/-! ## The two vectors -/

/-- After the loop: the accumulator `gpow(opcode)`; `malloc(544)` returns to 58. -/
def e0 : Cut2 := mk 56 58 [(.r12, .ptr 8 0), (.r13, .ptr 1 0)] (argW ++ accW) [(50, 24)]

/-- After `malloc(544)`, its result RAX (ghost 51); `handle_alloc_error` returns to 215. -/
def e1 : Cut2 := mk 58 215 [(.r12, .ptr 8 0), (.r13, .ptr 1 0), (.rax, .var 51)] (argW ++ accW) [(50, 24)]

/-- The constant's leaf (region 9). -/
def e2 : Cut2 :=
  mk 60 0 [(.r12, .ptr 8 0), (.r13, .ptr 1 0), (.rax, .ptr 9 0)] (argW ++ accW) [(50, 24), (51, 544)] (alignAt [88])

/-- The header of `vec![constant(gpow(opcode))]` at the frame's 40, `operands`' at 64. -/
def vecW : List Write := [⟨0, 40, 8, .lit 1⟩, ⟨0, 48, 8, .var 43⟩, ⟨0, 56, 8, .lit 1⟩]
def opsW : List Write := [⟨0, 64, 8, .var 31⟩, ⟨0, 72, 8, .var 32⟩, ⟨0, 80, 8, .var 33⟩]

/-- The header of the suffix, `concat`'s result, at the frame's 136. -/
def sufW : List Write := [⟨0, 136, 8, .var 42⟩, ⟨0, 144, 8, .var 40⟩, ⟨0, 152, 8, .var 41⟩]

/-- The two vectors on the frame; `concat` returns to 83. -/
def e3 : Cut2 := mk 79 83 [(.r12, .var 43)] (argW ++ vecW ++ opsW)

/-- After `concat`; `drop_glue::<[Form]>` returns to 87. -/
def c1 : Cut2 := mk2 83 87 [(.r12, .var 43)] (argW ++ vecW ++ opsW ++ sufW)

/-! ## The two vectors dropped -/

/-- After the first drop; `free` returns to 92. -/
def c2 : Cut2 := mk2 87 92 [(.r12, .var 43)] (argW ++ vecW ++ opsW ++ sufW)

/-- After the first `free`; `drop_glue::<[Form]>` returns to 99. -/
def c3 : Cut2 := mk2 92 99 [(.rbx, .var 3)] (argW ++ opsW ++ sufW)

/-- After the second drop; `free` returns to 103. -/
def c4 : Cut2 := mk2 99 103 [(.rbx, .var 3), (.r12, .var 32)] (argW ++ opsW ++ sufW)

/-! ## `prefix` and `col(count, 1)` -/

/-- After the second `free`; `malloc(544)` returns to 106. -/
def d0 : Cut2 := mk2 103 106 [(.rbx, .var 3)] (argW ++ sufW)

/-- After `malloc(544)`, its result RAX (ghost 52); `handle_alloc_error` returns to 220. -/
def d1 : Cut2 := mk2 106 220 [(.rbx, .var 3), (.rax, .var 52)] (argW ++ sufW)

/-- The constant's leaf (region 7), `.LCPI1182_0` 32-byte aligned. -/
def d2 : Cut2 := mk2 108 0 [(.rbx, .var 3), (.rax, .ptr 7 0)] (argW ++ sufW) [(52, 544)] [alignFactAt 3 0 32]

/-- `constant(SEP_BYTECODE)` a record at the frame's 8; `malloc(8)` returns to 120. -/
def d3 : Cut2 := mk2 117 120 [(.rbx, .var 3)] (argW ++ sufW)

/-- After `malloc(8)`, its result RAX (ghost 53); `handle_alloc_error` returns to 225. -/
def d4 : Cut2 := mk2 120 225 [(.rbx, .var 3), (.rax, .var 53)] (argW ++ sufW)

/-- The key's buffer (region 7); `malloc(544)` returns to 127. -/
def d5 : Cut2 := mk2 122 127 [(.rbx, .var 3), (.rax, .ptr 7 0)] (argW ++ sufW) [(53, 8)]

/-- After `malloc(544)`, its result RAX (ghost 54), the key `[pc]` in region 7; `handle_alloc_error` returns to 230. -/
def d6 : Cut2 :=
  mk2 127 230 [(.rbx, .var 3), (.r12, .ptr 7 0), (.rax, .var 54)] (argW ++ sufW ++ [⟨7, 0, 8, .var 4⟩]) [(53, 8)]

/-- The leaf (region 8). -/
def d7 : Cut2 :=
  mk2 129 0 [(.rbx, .var 3), (.r12, .ptr 7 0), (.rax, .ptr 8 0)] (argW ++ sufW ++ [⟨7, 0, 8, .var 4⟩])
    [(53, 8), (54, 544)] (alignAt [40])

/-- `prefix` two records, at the frame's 40 and 64; `col` returns to 148. -/
def d8 : Cut2 := mk2 144 148 [(.rbx, .var 3)] (argW ++ sufW)

/-! ## The rows -/

/-- After `col(count, 1)` into the frame's 208; the first `counted` returns to 158. -/
def f1 : Cut2 := mk2 148 158 [(.rbx, .var 3)] (argW ++ sufW)

/-- The registers and the closure's words of the rows: the suffix's address and length. -/
def fR : List (Reg64 × Sym) := [(.r15, .var 40), (.r12, .var 41)]
def envW : List Write := [⟨0, 160, 8, .ptr 0 40⟩, ⟨0, 168, 8, .var 40⟩, ⟨0, 176, 8, .var 41⟩]

/-- After the first `counted` into the frame's 184; `malloc(8)` returns to 160. -/
def f2 : Cut2 := mk2 158 160 ((.rbx, .var 3) :: fR) (argW ++ sufW ++ envW)

/-- After `malloc(8)`, its result RAX (ghost 55); `handle_alloc_error` returns to 235. -/
def f3 : Cut2 := mk2 160 235 ((.rbx, .var 3) :: (.rax, .var 55) :: fR) (argW ++ sufW ++ envW)

/-- The key's buffer (region 7); `malloc(544)` returns to 166. -/
def f4 : Cut2 := mk2 162 166 ((.rbx, .var 3) :: (.rax, .ptr 7 0) :: fR) (argW ++ sufW ++ envW) [(55, 8)]

/-- After `malloc(544)`, its result RAX (ghost 56), the key `[count]` in region 7; `handle_alloc_error` returns to
240. -/
def f5 : Cut2 :=
  mk2 166 240 ((.r13, .ptr 7 0) :: (.rax, .var 56) :: fR) (argW ++ sufW ++ envW ++ [⟨7, 0, 8, .var 3⟩]) [(55, 8)]

/-- The leaf (region 8). -/
def f6 : Cut2 :=
  mk2 168 0 ((.r13, .ptr 7 0) :: (.rax, .ptr 8 0) :: fR) (argW ++ sufW ++ envW ++ [⟨7, 0, 8, .var 3⟩])
    [(55, 8), (56, 544)]

/-- `col(count, 0)` a record at the frame's 8; the second `counted` returns to 183. -/
def f7 : Cut2 := mk2 179 183 fR (argW ++ sufW ++ envW)

/-! ## `pair`, the drops and the return -/

/-- A cut of the tail at `pc`: the frame and `free`'s GOT slot. -/
def mkT (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := pc
  ret := ret
  rs := [(17, 312), (19, 8)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ ⟨1, 0, 8, .label "free"⟩ :: words
  dirty := [(0, 0, 304)]
  labels := [(gotLabel "free", 1)]
  ro := [1]

/-- After the second `counted` into the frame's 232; `pair` returns to 187. -/
def g1 : Cut2 := mkT 183 187 fR (argW ++ sufW)

/-- After `pair`; the drop of `prefix` returns to 190. -/
def g2 : Cut2 := mkT 187 190 fR sufW

/-- After the drop of `prefix`; the drop of the suffix returns to 193. -/
def g3 : Cut2 := mkT 190 193 fR sufW

/-- After the drop of the suffix; the free of its buffer returns to 197. -/
def g4 : Cut2 := mkT 193 197 [(.r15, .var 40)] sufW

/-- The return. -/
def g5 : Cut2 := mkT 197 0 [] []

/-- The cuts' directives. -/
def cuts : List Nat :=
  [15, 17, 44, 50, 34, 37, 56, 58, 60, 79, 83, 87, 92, 99, 103, 106, 108, 117, 120, 122, 127, 129, 144, 148, 158, 160,
    162, 166, 168, 179, 183, 187, 190, 193, 197]

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
