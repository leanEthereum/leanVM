module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Layout.FillJob.Jump
public meta import ProverAsm.Layout.FillJob.Jump

/-!
# `JUMP`'s block closure: the cuts

The piece of `JUMP`'s trampoline (`Contract.Layout.FillJobJump.code`) from `FillPieces.jumpHd` (69) to
`FillPieces.jumpTl` (804, `.LBB426_115`), as a fragment entered with `fsz = 8` (`Layout.FillJob.Block.Base`).

The regions, at every cut: 0 the frame from the callees' return slot, `frameSize + 8` bytes; 1 the closure's
captures `clo` (`152(%rsp)`: the rows, the program, the memory's handle, the context); 2 the rows (`Rows`); 3 the
program (`Vec<Op>`); 4 the memory's handle; 5 `TABLES` (a label region); 6 the memory (`Memory`); 7 the context
(`gpow` at `40`, its length at `48`); 8 the zero cell `Memory::cell` falls back to (a label region); 9 the spill
table of `F64`'s product (`.LCPI426_0`, a label region). In the row loop also 10 the row's chunk header, 11 the
row, 12 its `Op` (past the head, whose walk checks the row's `pc` against the program's length: new at `cC0` and
`cC1`, `keyOp`); a load cut adds the 8 bytes it loads as 13 (and 14), read-only, by an alias on its address, new at
each load cut (`pOf` at most 13, at most 10 into `cR`, whose 10 and 11 are the next row's, their keys' loads of them
taken at their addresses, `absLd`); a word of `TABLES`' buffers (the `cZ`s' 13, the `cT`s' 13 and 14) is born, outer memory or the runtime's at the start. Every region is
read-only but the frame and `TABLES`, which `OnceLock::initialize` writes.

Ghosts: 27 the row `j` (RBX), 28 the running product; register `r` at a cut of the row loop is ghost
`100 + r.idx`; the frame word at `o(%rsp)` ghost `200 + o / 8` (`32 t` at `104`, ghost 213; the row's address at
`0`, ghost 200, an alias of region 11). Each cut keeps the frame words its successors read (computed as the greatest
set every edge preserves); its dirty ranges are the frame and `TABLES` (`dirtyAll`).

The cuts of the row loop: its head `cR`; for each of the nine `g_at`s (`pc`, `fp`, the three offsets, then the
four counts) the load of `gpow[i]` (`cG`), of `TABLES.0[i]` (`cZ`), of both tables' words (`cT`), the returns of
`clmul` (`cM`) and of `OnceLock::initialize` (`cI`); the six steps of the three `Memory::cell`s (`cC`). After the
loop: `F64::inv`'s return `cV`, the backward pass's head `cB`; `cW` after the empty block's `F64::inv(1)`; the end
`cE`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The piece's jumps (`jumpTable code`, a literal). -/
def jt : List (Nat × Nat) := [(10,887),(38,49),(48,887),(70,804),(75,800),(97,105),(104,762),(112,929),(119,925),(126,922),(134,897),(145,150),(148,152),(166,196),(171,234),(177,272),(183,310),(190,350),(194,439),(199,735),(203,388),(207,919),(210,915),(233,172),(237,738),(241,399),(245,919),(248,915),(271,178),(275,741),(279,410),(283,919),(286,915),(309,184),(313,744),(317,421),(321,919),(325,915),(349,191),(353,747),(358,433),(362,919),(366,915),(387,441),(391,941),(397,172),(398,234),(402,939),(408,178),(409,272),(413,935),(419,184),(420,310),(424,948),(431,191),(432,350),(436,941),(449,453),(452,455),(468,473),(471,475),(488,513),(494,560),(501,607),(508,654),(511,694),(516,750),(520,548),(524,919),(527,915),(547,554),(551,941),(559,495),(563,753),(567,595),(571,919),(574,915),(594,601),(598,941),(606,502),(610,756),(614,642),(618,919),(621,915),(641,648),(645,941),(653,509),(657,759),(661,689),(665,919),(668,915),(688,696),(692,941),(723,99),(734,99),(737,200),(740,238),(743,276),(746,314),(749,354),(752,517),(755,564),(758,611),(761,658),(766,773),(772,804),(776,768),(798,773),(799,804),(816,834),(833,40),(838,829),(861,818),(885,875),(886,818),(914,946),(918,943),(921,943),(924,931),(928,931),(934,946),(938,943),(951,943)]

/-- The cuts' directives, `FillPieces.jumpTl` among them. -/
def cuts : List Nat := [69, 105, 133, 147, 162, 168, 174, 180, 186, 193, 213, 216, 251, 254, 289, 292, 328, 331, 369, 372, 393, 404, 415, 426, 438, 451, 462, 470, 482, 490, 497, 504, 530, 533, 553, 577, 580, 600, 624, 627, 647, 671, 674, 695, 737, 740, 743, 746, 749, 752, 755, 758, 761, 764, 773, 803, 804, 897, 931, 943]

/-- The label regions: `TABLES`, the zero cell, the spill table. -/
def labs : List (Label × Nat) :=
  [(ProverAsm.Statement.Build.X64.gPowTablesLabel, 5), (ProverAsm.Statement.Build.X64.unwrittenCellLabel, 8),
    (".LCPI426_0", 9)]

/-- The frame and `TABLES`, the ranges a cut's walks may write. -/
def dirtyAll : List (Nat × Nat × Nat) := [(0, 0, 3936), (5, 0, 56)]

/-- Row `32 t + j`, its chunk (`/ 2^14`) and its index in the chunk. -/
def rowS : Sym := mkBin .add .W64 (.var 27) (.var 213)
def hiS : Sym := mkBin .shr .W64 rowS (.lit 14)
def loS : Sym := mkBin .and .W32 rowS (.lit 16383)

/-- `3 x`, as `leaq (x,x,2)` computes it. -/
def triS (x : Sym) : Sym := mkBin .add .W64 x (mkBin .mul .W64 x (.lit 2))

/-- The addresses of the row's chunk header, of the row and of its `Op`. -/
def keyChunk : Sym := mkAdd64 (.load 2 8 8) (mkBin .mul .W64 (triS hiS) (.lit 8))
def keyRow : Sym := mkAdd64 (.load 10 8 8) (mkBin .mul .W64 (triS loS) (.lit 8))
def keyOp : Sym := mkAdd64 (.load 3 0 8) (mkBin .mul .W64 (mkBin .shl .W64 (triS (.load 11 0 4)) (.lit 4)) (.lit 1))

/-- `g_at` of the row's `pc`: the load of `gpow[i]`, past the bound check. -/
def cG0 : Cut2 where
  i := 168
  ret := 740
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the row's `pc`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ0 : Cut2 where
  i := 393
  ret := 740
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the row's `pc`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT0 : Cut2 where
  i := 213
  ret := 216
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the row's `pc`: after `clmul` of the two (RAX, RDX the product). -/
def cM0 : Cut2 where
  i := 216
  ret := 740
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the row's `pc`: after `OnceLock::initialize` of `TABLES`. -/
def cI0 : Cut2 where
  i := 737
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of `fp`: the load of `gpow[i]`, past the bound check. -/
def cG1 : Cut2 where
  i := 174
  ret := 743
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 115) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of `fp`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ1 : Cut2 where
  i := 404
  ret := 743
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 115) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of `fp`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT1 : Cut2 where
  i := 251
  ret := 254
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of `fp`: after `clmul` of the two (RAX, RDX the product). -/
def cM1 : Cut2 where
  i := 254
  ret := 743
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of `fp`: after `OnceLock::initialize` of `TABLES`. -/
def cI1 : Cut2 where
  i := 740
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the offset `oc`: the load of `gpow[i]`, past the bound check. -/
def cG2 : Cut2 where
  i := 180
  ret := 746
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 114) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the offset `oc`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ2 : Cut2 where
  i := 415
  ret := 746
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 114) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the offset `oc`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT2 : Cut2 where
  i := 289
  ret := 292
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the offset `oc`: after `clmul` of the two (RAX, RDX the product). -/
def cM2 : Cut2 where
  i := 292
  ret := 746
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the offset `oc`: after `OnceLock::initialize` of `TABLES`. -/
def cI2 : Cut2 where
  i := 743
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the offset `od`: the load of `gpow[i]`, past the bound check. -/
def cG3 : Cut2 where
  i := 186
  ret := 749
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 112) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the offset `od`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ3 : Cut2 where
  i := 426
  ret := 749
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 112) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the offset `od`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT3 : Cut2 where
  i := 328
  ret := 331
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the offset `od`: after `clmul` of the two (RAX, RDX the product). -/
def cM3 : Cut2 where
  i := 331
  ret := 749
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the offset `od`: after `OnceLock::initialize` of `TABLES`. -/
def cI3 : Cut2 where
  i := 746
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the offset `of`: the load of `gpow[i]`, past the bound check. -/
def cG4 : Cut2 where
  i := 193
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 101) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the offset `of`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ4 : Cut2 where
  i := 438
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the offset `of`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT4 : Cut2 where
  i := 369
  ret := 372
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the offset `of`: after `clmul` of the two (RAX, RDX the product). -/
def cM4 : Cut2 where
  i := 372
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the offset `of`: after `OnceLock::initialize` of `TABLES`. -/
def cI4 : Cut2 where
  i := 749
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `rc`: the load of `gpow[i]`, past the bound check. -/
def cG5 : Cut2 where
  i := 490
  ret := 755
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the count `rc`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ5 : Cut2 where
  i := 553
  ret := 755
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the count `rc`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT5 : Cut2 where
  i := 530
  ret := 533
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the count `rc`: after `clmul` of the two (RAX, RDX the product). -/
def cM5 : Cut2 where
  i := 533
  ret := 755
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `rc`: after `OnceLock::initialize` of `TABLES`. -/
def cI5 : Cut2 where
  i := 752
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `rd`: the load of `gpow[i]`, past the bound check. -/
def cG6 : Cut2 where
  i := 497
  ret := 758
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the count `rd`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ6 : Cut2 where
  i := 600
  ret := 758
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the count `rd`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT6 : Cut2 where
  i := 577
  ret := 580
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the count `rd`: after `clmul` of the two (RAX, RDX the product). -/
def cM6 : Cut2 where
  i := 580
  ret := 758
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `rd`: after `OnceLock::initialize` of `TABLES`. -/
def cI6 : Cut2 where
  i := 755
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `rf`: the load of `gpow[i]`, past the bound check. -/
def cG7 : Cut2 where
  i := 504
  ret := 761
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the count `rf`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ7 : Cut2 where
  i := 647
  ret := 761
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the count `rf`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT7 : Cut2 where
  i := 624
  ret := 627
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the count `rf`: after `clmul` of the two (RAX, RDX the product). -/
def cM7 : Cut2 where
  i := 627
  ret := 761
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `rf`: after `OnceLock::initialize` of `TABLES`. -/
def cI7 : Cut2 where
  i := 758
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `bytecode_read`: the load of `TABLES.0[i]` (`i < 2^16`). -/
def cZ8 : Cut2 where
  i := 695
  ret := 764
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs
  born := [13]

/-- `g_at` of the count `bytecode_read`: the load of `gpow[i]` (`i` below `gpow`'s length), at `cZ8`'s directive, its
word the program's, not born. -/
def cG8 : Cut2 where
  i := 695
  ret := 764
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `g_at` of the count `bytecode_read`: the loads of `TABLES.0[i mod 2^16]` and `TABLES.1[i / 2^16]`. -/
def cT8 : Cut2 where
  i := 671
  ret := 674
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8), (36, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 113) (.lit 8))), 13, 0), ((mkAdd64 (.var 101) (mkBin .mul .W64 (.var 100) (.lit 8))), 14, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  labels := labs
  born := [13, 14]

/-- `g_at` of the count `bytecode_read`: after `clmul` of the two (RAX, RDX the product). -/
def cM8 : Cut2 where
  i := 674
  ret := 764
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rdx, .var 102), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `g_at` of the count `bytecode_read`: after `OnceLock::initialize` of `TABLES`. -/
def cI8 : Cut2 where
  i := 761
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- `Memory::cell`, step 0: the load of the page pointer (oc's cell). -/
def cC0 : Cut2 where
  i := 147
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 100, 12, 0), (.var 200, 11, 0), ((mkAdd64 (.var 102) (mkBin .mul .W64 (.var 106) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `Memory::cell`, step 1: the load of the cell (oc's cell). -/
def cC1 : Cut2 where
  i := 162
  ret := 737
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((.var 101), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `Memory::cell`, step 2: the load of the page pointer (od's cell). -/
def cC2 : Cut2 where
  i := 451
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .ptr 6 0), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 106) (mkBin .mul .W64 (.var 102) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `Memory::cell`, step 3: the load of the cell (od's cell). -/
def cC3 : Cut2 where
  i := 462
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .ptr 6 0), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((.var 106), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `Memory::cell`, step 4: the load of the page pointer (of's cell). -/
def cC4 : Cut2 where
  i := 470
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((mkAdd64 (.var 100) (mkBin .mul .W64 (.var 102) (.lit 8))), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- `Memory::cell`, step 5: the load of the cell (of's cell). -/
def cC5 : Cut2 where
  i := 482
  ret := 752
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48), (35, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.rdi, .var 107), (.r8, .var 108), (.r9, .var 109), (.r10, .var 110), (.r11, .var 111), (.r12, .var 112), (.r13, .var 113), (.r14, .var 114), (.r15, .var 115)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  aliases := [(.var 200, 11, 0), ((.var 101), 13, 0)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]
  labels := labs

/-- **The row loop's head** (`.LBB426_7`): RBX the row `j` (ghost 27, below `32`), RDI the running product (28); the row's chunk header and the row (regions 10 and 11) at their addresses, which depend only on `j`, `32 t` and
loaded words. -/
def cR : Cut2 where
  i := 105
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rdi, .var 28), (.r9, .ptr 2 0), (.r8, .ptr 3 0), (.rbp, .ptr 7 0)]
  words := [⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32)]
  aliases := [(keyChunk, 10, 0), (keyRow, 11, 0)]
  dirty := dirtyAll
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11]
  labels := labs

/-- **The row's `Op`'s load** (past the head's checks of the row's chunk, its entry and its `pc`): region 12 the
`Op` at `keyOp` (RAX; RCX the program's buffer, RDX `48 pc`), RSI the row, R13 its `pc`. -/
def cO : Cut2 where
  i := 133
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16), (32, 24), (33, 24), (34, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rdi, .var 28), (.r9, .ptr 2 0), (.r8, .ptr 3 0), (.rbp, .ptr 7 0), (.rax, .var 100), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 106), (.r13, .var 113)]
  words := [⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 27, 32)]
  aliases := [(keyOp, 12, 0), (.var 100, 12, 0), (mkAdd64 (.var 101) (.var 102), 12, 0), (.var 106, 11, 0)]
  dirty := dirtyAll
  ro := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
  labels := labs

/-- **The piece's start** (`FillPieces.jumpHd`, the guard's `subq`): RBX the windows' array, R14 `32 t`, RCX and RDX the trace rows' count. -/
def c0 : Cut2 where
  i := 69
  ret := 803
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 103), (.r14, .var 114), (.rcx, .var 101), (.rdx, .var 101)]
  words := [⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  ro := [1, 2, 3, 4, 6, 7, 8, 9]
  labels := labs

/-- After `F64::inv` of the product (RAX its inverse). -/
def cV : Cut2 where
  i := 764
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 7 0), (.rax, .var 100)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  dirty := dirtyAll
  ro := [1, 2, 3, 4, 6, 7, 8, 9]
  labels := labs

/-- **The backward pass's head** (`.LBB426_112`): RSI the row plus one (below `33`), RAX the running inverse, RBX the windows' array again. -/
def cB : Cut2 where
  i := 773
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 103), (.rsi, .var 106), (.rax, .var 100)]
  words := [⟨0, 8, 8, .var 200⟩, ⟨0, 16, 8, .var 201⟩, ⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 48, 8, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 64, 8, .var 207⟩, ⟨0, 72, 8, .var 208⟩, ⟨0, 80, 8, .var 209⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 96, 8, .ptr 3 0⟩, ⟨0, 104, 8, .ptr 2 0⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 168, 8, .var 220⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 208, 8, .var 225⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 224, 8, .var 227⟩, ⟨0, 232, 8, .var 228⟩, ⟨0, 240, 8, .var 229⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  bounds := [(.var 106, 33), alignFactAt 0 248 16, alignFact 9 16]
  dirty := dirtyAll
  ro := [1, 2, 3, 4, 6, 7, 8, 9]
  labels := labs

/-- **The piece's end** (`FillPieces.jumpTl`, `.LBB426_115`): RBX the windows' array. -/
def cE : Cut2 where
  i := 804
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 103)]
  words := [⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  dirty := dirtyAll
  ro := [1, 2, 3, 4, 6, 7, 8, 9]
  labels := labs

/-- After `F64::inv(1)`, the empty block's call. -/
def cW : Cut2 where
  i := 803
  rs := [(17, 3936), (18, 32), (19, 24), (20, 16), (21, 8), (22, 56), (23, 24), (24, 56), (25, 32), (26, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 103)]
  words := [⟨0, 24, 8, .var 202⟩, ⟨0, 32, 8, .var 203⟩, ⟨0, 40, 8, .var 204⟩, ⟨0, 88, 8, .var 210⟩, ⟨0, 112, 8, .var 213⟩, ⟨0, 120, 8, .var 214⟩, ⟨0, 128, 8, .var 215⟩, ⟨0, 136, 8, .var 216⟩, ⟨0, 144, 8, .var 217⟩, ⟨0, 160, 8, .ptr 1 0⟩, ⟨0, 176, 8, .var 221⟩, ⟨0, 184, 8, .var 222⟩, ⟨0, 192, 8, .var 223⟩, ⟨0, 200, 8, .var 224⟩, ⟨0, 216, 8, .var 226⟩, ⟨0, 248, 8, .lit 27⟩, ⟨0, 256, 8, .lit 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 7 0⟩, ⟨4, 0, 8, .ptr 6 0⟩]
  dirty := dirtyAll
  ro := [1, 2, 3, 4, 6, 7, 8, 9]
  labels := labs


/-! ## The ghosts an edge gives -/

/-- `A`'s index of the region whose base ghost is `B`'s region `r`'s. -/
def regIdxOf (A B : Cut2) (r : Nat) : Option Nat := (B.rs[r]?).bind fun q => findVar q.1 A.rs

/-- The regions `B` takes from `A`: its first, as long as `A` has them; never a load's (13 and 14, new at each
load cut, though their base ghosts are the same), nor at the loop's head the row's (10 and 11, the next row's). -/
def pOf (A B : Cut2) : Nat :=
  min (if B.i = cR.i then 10 else 13) ((List.range B.rs.length).takeWhile fun r => (regIdxOf A B r).isSome).length

/-- `e` with the ghosts `σ` gives in place of theirs. -/
def subst (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .loadx r o i n => .loadx r o (subst σ i) n
  | .bin op w a b => .bin op w (subst σ a) (subst σ b)
  | .un op w a => .un op w (subst σ a)
  | e => e

/-- `B`'s alias key `e` with each load of a region from `p` on, new at the edge, as a load at its address from the
frame's base (region 0, ghost 17): `A` has no such region, or another (at `cR`, the previous row's). -/
def absLd (B : Cut2) (p : Nat) : Sym → Sym
  | .load r o n => if p ≤ r then
      match B.rs[r]? with
      | some (v, _) => .loadx 0 o (.bin .sub .W64 (.var v) (.var 17)) n
      | none => .load r o n
    else .load r o n
  | .bin op w a b => .bin op w (absLd B p a) (absLd B p b)
  | .un op w a => .un op w (absLd B p a)
  | e => e

/-- **The ghosts of an edge from `A` to `B`** at the leaf state `S` (`ex` a call's results): a register's ghost the
leaf's value, a word's ghost the value the leaf wrote there, a new region's base its alias's key (`absLd`). -/
def mkσ (ex : List Nat) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let σ1 := B.regs.foldl (fun σ q => match q.2 with
    | .var j => if 18 ≤ j ∧ j ∉ ex ∧ (σ.lookup j).isNone then
        (match S.reg q.1 with | some v => σ ++ [(j, v)] | none => σ) else σ
    | _ => σ) []
  let σ2 := B.words.foldl (fun σ w => match w.v with
    | .var j => if 18 ≤ j ∧ (σ.lookup j).isNone then
        match regIdxOf A B w.r with
        | some r' => match findWrite r' w.off (S.mem ++ S.known) with
          | some (v, 0) => σ ++ [(j, v)]
          | _ => σ
        | none => σ
      else σ
    | _ => σ) σ1
  (List.range B.rs.length).foldl (fun σ r => if pOf A B ≤ r then
      match B.rs[r]?, B.aliases.find? (·.2.1 == r) with
      | some (v, _), some (key, _, _) => σ ++ [(v, subst σ (absLd B (pOf A B) key))]
      | _, _ => σ
    else σ) σ2

/-! ## What a leaf's ghosts are -/

/-- The ghosts that hold the start's: the regions' bases, the frame words the piece keeps, RBX. -/
def keepG : List Nat :=
  [18, 19, 20, 21, 22, 23, 24, 25, 26, 103, 202, 203, 204, 210, 213, 214, 215, 216, 217, 221, 222, 223, 224, 226]

/-- The ghosts `σ` gives are the expressions `l` says. -/
def svIs (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun q => sv σ q.1 == q.2

/-- An edge into `cR` gives its new regions' bases (ghosts 32 and 33) by their keys, as `mkσ` does. -/
def keysOk (σ : List (Nat × Sym)) : Bool :=
  [(32, keyChunk), (33, keyRow)].all fun q => sv σ q.1 == subst σ (absLd cR 10 q.2)

/-- The ghosts `l` that `σ` keeps. -/
def svKeep (σ : List (Nat × Sym)) (l : List Nat) : Bool := l.all fun x => sv σ x == .var x

/-- The ghosts a row-loop edge keeps for `RowIn`: the row, its regions' bases, the count, the product. -/
def rowG : List Nat := [27, 33, 34, 220, 225, 229]

/-- `Memory::cell`'s address of the cell `x` from its page's address, the 8 bytes of region 13: the zero cell when
the page is null, else the page plus `32 (x mod 2^16)`. -/
def cellS (x : Sym) : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.load 13 0 8) (.load 13 0 8)) (.lit 0))
    (.label ProverAsm.Statement.Build.X64.unwrittenCellLabel)
    (.bin .add .W64 (.load 13 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 x) (.lit 5)))

/-! ## What a lookup leaf's ghosts are -/

/-- Ghost `q.1` after the edge is ghost `q.2` before. -/
def ren (R : List (Nat × Nat)) : List (Nat × Sym) := R.map fun q => (q.1, .var q.2)

/-- A key of only ghosts and literals. -/
def varsOnly : Sym → Bool
  | .var _ => true
  | .lit _ => true
  | .bin _ _ a b => varsOnly a && varsOnly b
  | .un _ _ a => varsOnly a
  | _ => false

/-- `B`'s new regions' keys (from region 13 on) are the ghosts the edge gives their bases. -/
def alNew (σ : List (Nat × Sym)) (B : Cut2) : Bool :=
  B.aliases.all fun q => decide (q.2.1 < 13) || (q.2.2 == 0 && varsOnly q.1 &&
    match B.rs[q.2.1]? with
    | some (v, _) => sv σ v == subst σ q.1
    | none => false)

/-- `gpow[i]`'s address, `i` the value of `ix`. -/
def gKey (ix : Sym) : Sym := .bin .add .W64 (.load 7 40 8) (.bin .mul .W64 ix (.lit 8))
/-- `TABLES.0[i]`'s address. -/
def zKey (ix : Sym) : Sym := .bin .add .W64 (.load 5 8 8) (.bin .mul .W64 ix (.lit 8))
/-- `i mod 2^16`, as `movzwl`. -/
def lo16 (ix : Sym) : Sym := .un (.zext .W16) .W32 ix
/-- `i / 2^16` of a `u32`, as `shrl $16`. -/
def hi16 (ix : Sym) : Sym := .bin .shr .W32 (.un .trunc .W32 ix) (.lit 16)
/-- `i / 2^16` of a loaded `u32`. -/
def hi16L (ix : Sym) : Sym := .bin .shr .W32 ix (.lit 16)
/-- `TABLES.1[h]`'s address, `h` the value of `hi`. -/
def tKey (hi : Sym) : Sym := .bin .add .W64 (.load 5 32 8) (.bin .mul .W64 hi (.lit 8))

/-- `hi ^ hi >>> 60 ^ hi >>> 61`, as the reduction computes it. -/
def sS (hi : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) (.bin .shr .W64 hi (.lit 61))) hi

/-- The reduction `g_at` inlines after `clmul` (`reduceTail`), as the walks compute it. -/
def redS (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (sS hi) (sS hi)) lo)
    (.bin .xor .W64 (.bin .shl .W64 (sS hi) (.lit 4)) (.bin .mul .W64 (sS hi) (.lit 8)))) (sS hi)


/-- The taken indicator `bitK (c != 0)` of the cell `c` in ghost 228, as `setne` writes it. -/
def bitS : Sym :=
  .bin .merge .W8 (.lit 0)
    (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.var 228) (.var 228)) (.lit 0))) (.lit 1) (.lit 0))

/-- The row's 14 values as the row's end stores them, `v` the last lookup's: the lookups' slots, the cells, the
running product, the taken indicator. -/
def rowVals (v : Sym) : List Sym :=
  [.var 209, .var 208, .var 207, .var 206, .var 205, .var 228, .var 227, .var 201, .var 115, .var 112, .var 114, v,
    .var 229, bitS]

end

end ProverAsm.Layout.FillJob.Jump
