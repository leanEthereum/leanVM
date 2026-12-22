module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: its frame and the pair loop's head

`round_message_scalar::{closure#1}(env, index)` of the pinned `x86v3clmul` tier, as the ingested
code `ProverX64V3Clmul.Bus.RoundMessageScalarClosure1.code` (958 directives):

- the frame (region 0): six registers pushed and 680 bytes of locals, 728 bytes below the return
  address;
- the message at RDI (region 1, 96 bytes), the environment at RSI (region 2, 40 bytes, read-only),
  the reduction's nibbles `.LCPI394_0` (region 3, 32 bytes, read-only, its words literal);
- from the setup on, the rows' `Vec` (region 4, 24 bytes, read-only);
- in a pair's body, the pair's eight scalars (region 5, 192 bytes) and its low `eq` factor
  (region 6, 24 bytes), both read-only, new at `b0` (directive 201, after the bounds checks).

The locals the loops keep (`loopW`): the runs' end at 16, `hi`'s length at 24, `lo`'s at 32, the
block's end at 40, the message's address at 104, the window's end at 112, the rows' `Vec` at 120,
the runs' cursor at 128, the peeked run at 136, the rows' address plus 184 at 144, `hi`'s address
at 152, the low bits at 160, the run's end at 168, the run flag at 176, the next block's start at
184, the block at 192, `lo`'s address at 200, `-1 << loBits` at 208, the flags at 11 (byte) and 12
(dword); the totals at 416 (12 words) and the run's sums at 512 (12 words).

The block's accumulators (`Sum4`'s unreduced words, four sums of three coefficients of two words):
ten in general registers, six in the locals at 48, eight in the low lanes of four vector registers.

Ghosts: the fixed ones (4 the entry's RSI, 5 its RDI); 18 the nibbles' base, 19 the rows' `Vec`'s;
`30 + j` the loop's local `j` (`loopG`); 60 the pair (RDX), 61 eight times it (R9), 62 the
scalars' count (RSI), 63 the pair's scalars' address plus 184 (RBX); 70 to 79 the accumulators
in registers, 80 to 85 in the locals, 90 to 97 in vector lanes; 120 to 131 the totals, 132 to 143
the run's sums; the body's from 200 on.

`jt` is the code's jump table, as a literal (`jumpTable code`; a walk checks every target it takes).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes

@[expose] public section

/-- The entry's label region: the nibbles. -/
abbrev elabs : List (Label × Nat) := [(".LCPI394_0", 32)]

/-- The nibbles' words. -/
def labW : List Write :=
  [⟨3, 0, 8, .lit tab0⟩, ⟨3, 8, 8, .lit tab1⟩, ⟨3, 16, 8, .lit tab0⟩, ⟨3, 24, 8, .lit tab1⟩]

/-- The entry: the frame, the message (RDI), the environment (RSI, read-only), the nibbles. -/
def entry : Cut2 :=
  Cut2.entry 728 [(Reg64.rdi.idx, 96), (Reg64.rsi.idx, 40)] elabs labW 0 [2, 3]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 728, 8, .var 16⟩, ⟨0, 720, 8, .var 7⟩, ⟨0, 712, 8, .var 15⟩, ⟨0, 704, 8, .var 14⟩,
    ⟨0, 696, 8, .var 13⟩, ⟨0, 688, 8, .var 12⟩, ⟨0, 680, 8, .var 1⟩]

/-- The regions of the loops: the frame, the message, the environment, the nibbles, the rows'
`Vec`. -/
def loopRs : List (Nat × Nat) := [(17, 736), (5, 96), (4, 40), (18, 32), (19, 24)]

/-- The label region. -/
def labs : List (Label × Nat) := [(".LCPI394_0", 3)]

/-- The nibbles' alignment and the frame's. -/
def alignB : List (Sym × Nat) := [alignFact 3 32, alignFact 0 16]

/-- The dirty range: the frame's locals and pushes. -/
def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 728)]

/-- The locals the loops keep, and their ghosts. -/
def loopG : List (Nat × Nat) :=
  [(16, 30), (24, 31), (32, 32), (40, 33), (112, 35), (128, 37), (136, 38), (144, 39), (152, 40),
    (160, 41), (168, 42), (176, 43), (184, 44), (192, 45), (200, 46), (208, 47)]

/-- The loop's words: `loopG`, the message's and the rows' `Vec`'s addresses, the flags, the totals
and the run's sums. -/
def loopW : List Write :=
  loopG.map (fun p => ⟨0, p.1, 8, .var p.2⟩) ++
    [⟨0, 104, 8, .ptr 1 0⟩, ⟨0, 120, 8, .ptr 4 0⟩, ⟨0, 11, 1, .var 48⟩, ⟨0, 12, 4, .var 49⟩] ++
    (List.range 12).map (fun j => ⟨0, 416 + 8 * j, 8, .var (120 + j)⟩) ++
    (List.range 12).map fun j => ⟨0, 512 + 8 * j, 8, .var (132 + j)⟩

/-- The accumulators in the locals. -/
def accW : List Write := (List.range 6).map fun j => ⟨0, 48 + 8 * j, 8, .var (80 + j)⟩

/-- The accumulators in general registers. -/
def accRegs : List (Reg64 × Sym) :=
  [(.r11, .var 70), (.rcx, .var 71), (.rbp, .var 72), (.rax, .var 73), (.r15, .var 74), (.r8, .var 75),
    (.r13, .var 76), (.r12, .var 77), (.r14, .var 78), (.rdi, .var 79)]

/-- The accumulators in vector lanes (YMM10's high lanes copies of R15 and R8). -/
def accV : List (RegMm × List Sym) :=
  [(.mm7, [.var 90, .var 91]), (.mm12, [.var 92, .var 93]), (.mm5, [.var 94, .var 95]),
    (.mm10, [.var 96, .var 97, .var 74, .var 75])]

/-- A cut of the loops at `i`: the loops' regions and those `rs`, the registers `regs`, the vector
registers `vr`, the words `ws` and the loop's, the aliases `al`. -/
def mkL (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym))
    (ws : List Write) (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := loopRs ++ rs
  regs := (.rsp, .ptr 0 0) :: regs
  vregs := vr
  words := pushW ++ labW ++ loopW ++ ws
  labels := labs
  aliases := al
  bounds := alignB
  ro := [2, 3, 4, 5, 6]
  dirty := dirtyB

/-- **The pair loop's head** (directive 180): the pair in RDX, eight times it in R9, the scalars'
count in RSI, the pair's scalars' address plus 184 in RBX, the accumulators. -/
def h0 : Cut2 :=
  mkL 180 [] ([(.rdx, .var 60), (.r9, .var 61), (.rsi, .var 62), (.rbx, .var 63)] ++ accRegs) accV accW

/-- The pair's index into `lo`: `p & !(-1 << loBits)`, as the code computes it (`andn`). -/
def idxS : Sym := .bin .and .W64 (.un .not .W64 (.var 47)) (.var 60)

/-- The pair's low `eq` factor: `lo + 24 · idx`, as the code computes it. -/
def loAt : Sym := .bin .add .W64 (.var 46) (.bin .mul .W64 (.bin .add .W64 idxS (.bin .mul .W64 idxS (.lit 2))) (.lit 8))

/-- The pair's regions: its scalars (ghost 20) and its low factor (21). -/
def pairRs : List (Nat × Nat) := [(20, 192), (21, 24)]

/-- The pair's aliases: its scalars at RBX less 184, its low factor at `loAt`. -/
def pairAl : List (Sym × Nat × Int) := [(.var 63, 5, 184), (loAt, 6, 0)]

/-- **The pair's body** (directive 201, after the bounds checks): the pair's scalars and low factor
new; the accumulators in R11 and RAX spilled to the locals at 272 and 280, `idx` in R10. -/
def b0 : Cut2 :=
  mkL 201 pairRs
    ([(.rdx, .var 60), (.r9, .var 61), (.rsi, .var 62), (.rbx, .var 63), (.r10, idxS)] ++
      accRegs.filter fun p => p.1 != .r11 && p.1 != .rax)
    accV (accW ++ [⟨0, 272, 8, .var 70⟩, ⟨0, 280, 8, .var 73⟩]) pairAl

/-- The code's jump table. -/
def jt : List (Nat × Nat) :=
  [(22, 50), (24, 28), (27, 44), (43, 32), (55, 923), (82, 103), (102, 923), (115, 121), (118, 84),
    (125, 89), (156, 703), (185, 942), (187, 948), (191, 937), (194, 937), (197, 937), (200, 937),
    (700, 180), (701, 715), (719, 953), (912, 142), (922, 89)]

/-- The accumulators' places: ghost `j` is word `q` of coefficient `c` of accumulator `k`. -/
def accAt : List (Nat × Nat × Nat × Nat) :=
  [(70, 1, 2, 1), (71, 1, 2, 0), (72, 0, 2, 1), (73, 0, 2, 0), (74, 3, 0, 0), (75, 3, 0, 1), (76, 3, 1, 0),
    (77, 3, 1, 1), (78, 3, 2, 0), (79, 3, 2, 1), (80, 1, 0, 0), (81, 1, 1, 0), (82, 0, 0, 0), (83, 0, 1, 0),
    (84, 0, 0, 1), (85, 0, 1, 1), (90, 2, 0, 1), (91, 2, 1, 1), (92, 2, 0, 0), (93, 2, 1, 0), (94, 1, 0, 1),
    (95, 1, 1, 1), (96, 2, 2, 0), (97, 2, 2, 1)]

end

end ProverAsm.Bus.X64.Rms
