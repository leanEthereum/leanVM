module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: its cuts
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4

@[expose] public section

/-- `F192::ONE`'s label. -/
def oneL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- The entry's label regions: the GOT slots, the splat's word, the reduction table, `F192::ONE`. -/
def elabs : List (Label × Nat) :=
  gotLabs ["memcpy", "memset"] ++ [(".LCPI400_0", 8), (".LCPI400_1", 32), (oneL, 24)]

/-- The entry: the frame, the result at RDI (288 bytes), the environment at RSI (56, read-only). -/
def entry : Cut2 :=
  Cut2.entry 48 [(5, 288), (4, 56)] elabs (gotWords 2 ["memcpy", "memset"]) 0 [2, 3, 4, 5, 6, 7]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The label regions' words. -/
def gotW : List Write := gotWords 2 ["memcpy", "memset"]

/-- The label regions. -/
def labs : List (Label × Nat) :=
  [(gotLabel "memcpy", 3), (gotLabel "memset", 4), (".LCPI400_0", 5), (".LCPI400_1", 6), (oneL, 7)]

/-- The regions of every cut from `f` on: the entry's, the local area (ghost 23, 8768 bytes, 64-aligned)
and the callees' return slot below it (ghost 24). -/
def baseRs : List (Nat × Nat) :=
  [(17, 56), (5, 288), (4, 56), (18, 8), (19, 8), (20, 8), (21, 32), (22, 24), (23, 8768), (24, 8)]

def alignB : List (Sym × Nat) :=
  [alignFact 8 64, alignFact 8 32, alignFact 8 16, alignFact 6 32, alignFact 6 16]

/-- The environment's objects (regions 10 to 16): the tasks' `Vec` (ghost 25), the `SplitEq`'s
header (27), the output counts (28), the coarsened runs' `Vec`s (29), the inputs (30), the challenge
(31), the outputs' addresses (32). -/
def envRs : List (Nat × Nat) :=
  [(25, 24), (27, 80), (28, 24), (29, 72), (30, 120), (31, 192), (32, 24)]

/-- The environment's words point to the regions 10 to 16. -/
def envAl : List (Sym × Nat × Int) :=
  (List.range 7).map fun j => (.load 2 (8 * j) 8, 10 + j, 0)

/-- After the realignment (directive 9): RSP the local area's top; the environment's objects. -/
def f : Cut2 where
  i := 9
  rs := baseRs ++ envRs
  regs := [(.rsp, .ptr 8 8768), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 3)]
  words := pushW ++ gotW
  labels := labs
  aliases := (.ptr 8 (-8), 9, 0) :: envAl
  bounds := alignB
  ro := [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16]
  born := [8, 9]
  dirty := [(0, 0, 48)]

/-- The task's entry (directive 21): RAX the tasks' buffer, RDX `16 i`, RCX the tasks' `Vec`; the
entry `(t, first)` (region 17, ghost 26), `t < 3`. -/
def ft : Cut2 where
  i := 21
  rs := baseRs ++ envRs ++ [(26, 16)]
  regs := [(.rsp, .ptr 8 0), (.rbp, .ptr 0 40), (.rsi, .ptr 2 0), (.rcx, .ptr 10 0), (.rax, .load 10 8 8),
    (.rdx, .bin .shl .W64 (.var 3) (.lit 4))]
  words := pushW ++ gotW ++ [⟨8, 784, 8, .ptr 1 0⟩]
  labels := labs
  aliases := (.ptr 8 (-8), 9, 0) :: envAl ++
    [(.bin .add .W64 (.load 10 8 8) (.bin .shl .W64 (.var 3) (.lit 4)), 17, 0)]
  bounds := alignB ++ [(.load 17 0 8, 3)]
  ro := [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17]
  born := [8, 9]
  dirty := [(0, 0, 48), (8, 0, 8768)]

/-! ## The loop over the task's output groups -/

/-- The regions of the loop's cuts: `baseRs`, the `SplitEq`'s header (region 10, ghost 25), the
challenge (11, ghost 26), the outputs' addresses (12, ghost 27), tree `t`'s coarsened runs' `Vec`
(13, ghost 28) and its input (14, ghost 29). -/
def loopRs : List (Nat × Nat) := baseRs ++ [(25, 80), (26, 192), (27, 24), (28, 24), (29, 40)]

/-- The message's words at 3232: its sums (ghosts 100 to 147), its total (148 to 159). -/
def msgW : List Write := (List.range 60).map fun j => ⟨8, 3232 + 8 * j, 8, .var (100 + j)⟩

/-- The words every cut of the loop knows: the input's address at 240, `3 t` at 776 (ghost 36), the
result's address at 784, the outputs' at 792, the runs' `Vec` at 800, `t` at 808 (ghost 30), the
challenge at 816, the end at 824 (ghost 32), the splat of `F192::ONE`'s low word at 3200, the
message (`msgW`), its block at 3712 (ghost 33) and its `SplitEq` at 3720. -/
def loopW : List Write :=
  pushW ++ gotW ++
  [⟨8, 240, 8, .ptr 14 0⟩, ⟨8, 776, 8, .var 36⟩, ⟨8, 784, 8, .ptr 1 0⟩,
    ⟨8, 792, 8, .ptr 12 0⟩, ⟨8, 800, 8, .ptr 13 0⟩, ⟨8, 808, 8, .var 30⟩, ⟨8, 816, 8, .ptr 11 0⟩,
    ⟨8, 824, 8, .var 32⟩, ⟨8, 3200, 8, .load 5 0 8⟩, ⟨8, 3208, 8, .load 5 0 8⟩,
    ⟨8, 3216, 8, .load 5 0 8⟩, ⟨8, 3224, 8, .load 5 0 8⟩, ⟨8, 3712, 8, .var 33⟩,
    ⟨8, 3720, 8, .ptr 10 0⟩] ++ msgW

/-- The group's words: `3072 g + 1360` at 568 (ghost 34), `3072 g + 2896` at 560 (35), `g` at 248 (31). -/
def grpW : List Write := [⟨8, 568, 8, .var 34⟩, ⟨8, 560, 8, .var 35⟩, ⟨8, 248, 8, .var 31⟩]

/-- The staging of an input group at `o` as the identity: `F192::ONE`'s splat, zeros. -/
def onesW (o : Nat) : List Write :=
  (List.range 16).flatMap fun v => (List.range 12).map fun j =>
    ⟨8, o + 96 * v + 8 * j, 8, if j < 4 then .load 5 0 8 else .lit 0⟩

/-- A cut of the loop: `loopRs` and `rs` (regions 15 on, read-only), RSP, RBP, R13 and R15 into the
local area and `regs`, `loopW` and `ws`, the return `ret`. -/
def mk (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write := [])
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) (ro : Bool := true)
    (bs : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := loopRs ++ rs
  regs := [(.rsp, .ptr 8 0), (.rbp, .ptr 0 40), (.r13, .ptr 8 7200), (.r15, .ptr 8 5664)] ++ regs
  words := loopW ++ ws
  labels := labs
  aliases := (.ptr 8 (-8), 9, 0) :: al
  bounds := alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)] ++ bs
  ro := [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14] ++ (if ro then (List.range rs.length).map (15 + ·) else [])
  born := [8, 9]
  dirty := [(0, 0, 48), (8, 0, 8768)]
  ret := ret

/-- The loop's head (directive 88): R11 the runs' `Vec`, R12 the group (ghost 31), RBX `3072 g + 1360`
(ghost 34), `3072 g + 2896` at 560 (ghost 35). -/
def h : Cut2 :=
  mk 88 [] [(.r11, .ptr 13 0), (.r12, .var 31), (.rbx, .var 34)] [⟨8, 560, 8, .var 35⟩] [] 381

/-- The head's registers. -/
def hRegs : List (Reg64 × Sym) := [(.r11, .ptr 13 0), (.r12, .var 31), (.rbx, .var 34)]

/-- The first search's probe (directive 105): RAX the runs (ghost 37), RCX `16 g` (38), RSI the
middle (39), R10 the base (40), RDX the size (41), R8 the half (42), R9 `16 mid` (43); the run
(region 15, ghost 44). -/
def p1 : Cut2 :=
  mk 105 [(44, 16)] (hRegs ++ [(.rax, .var 37), (.rcx, .var 38), (.rsi, .var 39), (.r10, .var 40),
    (.rdx, .var 41), (.r8, .var 42), (.r9, .var 43)]) [⟨8, 560, 8, .var 35⟩]
    [(.bin .add .W64 (.var 37) (.var 43), 15, 0)] 381

/-- The first search's last probe (directive 114): RSI the base, R8 `16 base`. -/
def f1 : Cut2 :=
  mk 114 [(44, 16)] (hRegs ++ [(.rax, .var 37), (.rcx, .var 38), (.rsi, .var 39), (.r8, .var 43),
    (.rdx, .lit 0)]) [⟨8, 560, 8, .var 35⟩] [(.bin .add .W64 (.var 37) (.var 43), 15, 0)] 381

/-- The first search's end (directive 120): RDX `16 idx` (ghost 43), RCX `16 g + 16`; the run's
end (region 15, 8 bytes). -/
def e1 : Cut2 :=
  mk 120 [(44, 8)] (hRegs ++ [(.rax, .var 37), (.rcx, .var 38), (.rdx, .var 43)]) [⟨8, 560, 8, .var 35⟩]
    [(.bin .add .W64 (.bin .add .W64 (.var 37) (.var 43)) (.lit 18446744073709551608), 15, 0)] 381

/-- The second search's registers: R14 `2 g` (ghost 47), RBX the runs (37), R12 their count (46). -/
def g2Regs : List (Reg64 × Sym) := [(.r14, .var 47), (.rbx, .var 37), (.r12, .var 46)]

def p2 : Cut2 :=
  mk 199 [(44, 16)] (g2Regs ++ [(.rax, .var 38), (.rcx, .var 39), (.rsi, .var 40), (.rdx, .var 41),
    (.rdi, .var 42), (.r8, .var 43)]) (grpW ++ onesW 5632) [(.bin .add .W64 (.var 37) (.var 43), 15, 0)] 381

def f2 : Cut2 :=
  mk 208 [(44, 16)] (g2Regs ++ [(.rax, .var 38), (.rcx, .var 39), (.rsi, .var 43), (.rdx, .lit 0)])
    (grpW ++ onesW 5632) [(.bin .add .W64 (.var 37) (.var 43), 15, 0)] 381

def e2 : Cut2 :=
  mk 214 [(44, 8)] (g2Regs ++ [(.rax, .var 38), (.rdx, .var 43)]) (grpW ++ onesW 5632)
    [(.bin .add .W64 (.bin .add .W64 (.var 37) (.var 43)) (.lit 18446744073709551608), 15, 0)] 381

/-- The rows' path (directive 231): RSI the rows (ghost 48), RAX their count (49), RCX `128 g`. -/
def rw2 : Cut2 :=
  mk 231 [] [(.r14, .var 47), (.rsi, .var 48), (.rax, .var 49)] (grpW ++ onesW 5632) [] 264

/-- After the padded rows' `memcpy` (directive 264). -/
def pd2 : Cut2 := mk 264 [] [(.r14, .var 47)] grpW [] 381

/-- The full rows' path (directive 320): RSI `1360` into the group's rows (region 15, ghost 44). -/
def rf2 : Cut2 := mk 320 [(44, 1536)] [(.r14, .var 47), (.rsi, .ptr 15 1360)] grpW [] 381

/-- After the first input group (directive 381): R14 `2 g`. -/
def g2 : Cut2 := mk 381 [] [(.r14, .var 47)] grpW [] 629

/-- The third search's registers: R14 `2 g + 1` (ghost 47), RBX the runs (37). -/
def g3Regs : List (Reg64 × Sym) := [(.r14, .var 47), (.rbx, .var 37)]

def p3 : Cut2 :=
  mk 448 [(44, 16)] (g3Regs ++ [(.rax, .var 38), (.rcx, .var 39), (.rdx, .var 40), (.r12, .var 41),
    (.rsi, .var 42), (.rdi, .var 43)]) (grpW ++ onesW 7168) [(.bin .add .W64 (.var 37) (.var 43), 15, 0)] 629

def f3 : Cut2 :=
  mk 457 [(44, 16)] (g3Regs ++ [(.rax, .var 38), (.rcx, .var 39), (.rsi, .var 43), (.rdx, .lit 0)])
    (grpW ++ onesW 7168) [(.bin .add .W64 (.var 37) (.var 43), 15, 0)] 629

def e3 : Cut2 :=
  mk 463 [(44, 8)] (g3Regs ++ [(.rax, .var 38), (.rdx, .var 43)]) (grpW ++ onesW 7168)
    [(.bin .add .W64 (.bin .add .W64 (.var 37) (.var 43)) (.lit 18446744073709551608), 15, 0)] 629

def rw3 : Cut2 :=
  mk 480 [] [(.r14, .var 47), (.rsi, .var 48), (.rax, .var 49)] (grpW ++ onesW 7168) [] 569

def pd3 : Cut2 := mk 569 [] [] grpW [] 629

def rf3 : Cut2 := mk 486 [(44, 1536)] [(.rsi, .ptr 15 1360)] grpW [] 629

/-- Both input groups staged (directive 629). -/
def fo : Cut2 := mk 629 [] [] grpW [] 660

/-- The challenge's word `o` (region 11). -/
def ch (o : Nat) : Sym := .load 11 o 8

/-- The challenge's halves as the fold kernel keeps them on the stack: each coefficient and each
pair's XOR, four words each. -/
def chalW : List Write :=
  let xo (a b : Nat) (j : Nat) : Sym := .bin .xor .W64 (ch (a + 8 * j)) (ch (b + 8 * j))
  (List.range 4).flatMap fun j =>
    [⟨8, 128 + 8 * j, 8, ch (8 * j)⟩, ⟨8, 1184 + 8 * j, 8, ch (32 + 8 * j)⟩, ⟨8, 96 + 8 * j, 8, ch (64 + 8 * j)⟩,
      ⟨8, 512 + 8 * j, 8, xo 32 0 j⟩, ⟨8, 480 + 8 * j, 8, xo 64 0 j⟩, ⟨8, 448 + 8 * j, 8, xo 64 32 j⟩,
      ⟨8, 736 + 8 * j, 8, ch (96 + 8 * j)⟩, ⟨8, 704 + 8 * j, 8, ch (128 + 8 * j)⟩,
      ⟨8, 640 + 8 * j, 8, ch (160 + 8 * j)⟩, ⟨8, 672 + 8 * j, 8, xo 128 96 j⟩,
      ⟨8, 256 + 8 * j, 8, xo 160 96 j⟩, ⟨8, 320 + 8 * j, 8, xo 160 128 j⟩]

/-- After `memset` (directive 660): the challenge's words. -/
def fz : Cut2 := mk 660 [] [] (grpW ++ chalW) [] 1055

/-- The folded group's words at 1664: ghosts 200 to 391. -/
def outW : List Write := (List.range 192).map fun j => ⟨8, 1664 + 8 * j, 8, .var (200 + j)⟩

/-- The pairs folded (directive 1044). -/
def fk : Cut2 := mk 1044 [] [] (grpW ++ outW) [] 1055

/-- After `flush` (directive 1055): R14 the new block (ghost 33), RBX the shift (ghost 48), RAX the
`SplitEq` (region 10). -/
def fl : Cut2 := mk 1055 [] [(.r14, .var 33), (.rbx, .var 48), (.r12, .var 31)] (grpW ++ outW) [] 0

/-- The message's block current (directive 1057): RBX the shift (48), RAX the `SplitEq`. -/
def mq : Cut2 := mk 1057 [] [(.rbx, .var 48), (.r12, .var 31), (.rax, .ptr 10 0)] (grpW ++ outW) [] 0

/-- `lo8`'s entry `idx` (directive 1065): RAX `lo8`'s buffer, RCX `192 idx` (ghost 52), RDI `idx`
(53), RSI `lo8`'s length; the entry (region 15, ghost 50, 192 bytes, 32-aligned). -/
def lo : Cut2 :=
  mk 1065 [(50, 192)] [(.rbx, .var 48), (.r12, .var 31), (.rax, .load 10 56 8), (.rcx, .var 52),
    (.rdi, .var 53), (.rsi, .load 10 64 8)] (grpW ++ outW)
    [(.bin .add .W64 (.load 10 56 8) (.var 52), 15, 0)] 0 true [alignFact 15 32]

/-- Where the folded group's 48 vectors wait for their streamed stores (directive 2863), in the
order of the stores. -/
def stOffs : List Nat :=
  [1184, 1088, 1120, 672, 1792, 1824, 1632, 1888, 1920, 1952, 1984, 2016, 1568, 2080, 2112, 2144, 2176,
    2208, 1600, 2272, 2304, 2336, 2368, 2400, 1152, 2464, 2496, 2528, 2560, 2592, 736, 2656, 2688, 2720,
    2752, 2784, 640, 2848, 2880, 2912, 2944, 2976, 704, 3040, 3072, 3104, 3136, 3168]

/-- The folded group's words at 2863: vector `k`'s word `j` is ghost `200 + 4 k + j`. -/
def stW : List Write :=
  stOffs.zipIdx.flatMap fun (o, k) => (List.range 4).map fun j => ⟨8, o + 8 * j, 8, .var (200 + 4 * k + j)⟩

/-- Group `g`'s 1536 bytes of output `t`, as the code addresses them: `dst t + 1536 g`. -/
def dstG : Sym :=
  .bin .add .W64 (.loadx 12 0 (.bin .mul .W64 (.var 30) (.lit 8)) 8)
    (.bin .shl .W64 (.bin .add .W64 (.var 31) (.bin .mul .W64 (.var 31) (.lit 2))) (.lit 9))

/-- The message added (directive 2863): R12 the group; its output (region 15, ghost 50, 1536
bytes, 32-aligned, written). -/
def ms : Cut2 :=
  mk 2863 [(50, 1536)] [(.r12, .var 31)] (grpW ++ stW) [(dstG, 15, 0), (.bin .add .W64 (.lit 32) dstG, 15, 32)] 0 false [alignFact 15 32]

/-! ## The exit -/

/-- The exit's regions: `baseRs` and the `SplitEq`'s header (region 10, ghost 25). -/
def exitRs : List (Nat × Nat) := baseRs ++ [(25, 80)]

/-- The words the exit knows: `3 t` at 776 (ghost 36), the result's address at 784, the message
(`msgW`), its block (ghost 33) and its `SplitEq`. -/
def exitW : List Write :=
  pushW ++ gotW ++ [⟨8, 776, 8, .var 36⟩, ⟨8, 784, 8, .ptr 1 0⟩, ⟨8, 3712, 8, .var 33⟩,
    ⟨8, 3720, 8, .ptr 10 0⟩] ++ msgW

/-- An exit's cut: the result (region 1) written from here on. -/
def mkX (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat) : Cut2 where
  i := i
  rs := exitRs
  regs := [(.rsp, .ptr 8 0), (.rbp, .ptr 0 40)] ++ regs
  words := ws
  labels := labs
  aliases := [(.ptr 8 (-8), 9, 0)]
  bounds := alignB
  ro := [2, 3, 4, 5, 6, 7, 10]
  born := [8, 9]
  dirty := [(0, 0, 48), (8, 0, 8768), (1, 0, 288)]
  ret := ret

/-- The exit (directive 3016), to the message's copy (`memcpy`). -/
def x0 : Cut2 := mkX 3016 [] exitW 3034

/-- The message's copy at 1664 (ghosts 100 to 159, its block 33): 64 words. -/
def copyW : List Write :=
  (List.range 60).map (fun j => ⟨8, 1664 + 8 * j, 8, .var (100 + j)⟩) ++
    [⟨8, 2144, 8, .var 33⟩, ⟨8, 2152, 8, .ptr 10 0⟩]

/-- After the copy (directive 3034): R14 the copy, RBX the result; to `flush`. -/
def x1 : Cut2 :=
  mkX 3034 [(.r14, .ptr 8 1664), (.rbx, .ptr 1 0)] (pushW ++ gotW ++ [⟨8, 776, 8, .var 36⟩] ++ copyW) 3036

/-- After `flush` (directive 3036): the message's total at 2048 (ghosts 148 to 159), RBX the
result. -/
def x2 : Cut2 :=
  { mkX 3036 [(.rbx, .ptr 1 0)]
      (pushW ++ gotW ++ [⟨8, 776, 8, .var 36⟩] ++
        (List.range 12).map fun j => ⟨8, 2048 + 8 * j, 8, .var (148 + j)⟩) 0 with
    bounds := alignB ++ [(.var 36, 7)] }

/-! ## The panics -/

/-- A panic's block at directive `i`, its call returning at `r` (one return per walk). -/
def pnc (i r : Nat) : Cut2 where
  i := i
  rs := baseRs
  regs := [(.rsp, .ptr 8 0)]
  words := []
  labels := labs
  aliases := [(.ptr 8 (-8), 9, 0)]
  ro := [2, 3, 4, 5, 6, 7]
  born := [8, 9]
  dirty := [(0, 0, 48), (8, 0, 8768)]
  ret := r

/-- `slice_index_fail` (`.LBB400_54`), `panic_bounds_check` from `.LBB400_37`, `.LBB400_64` and
`.LBB400_12`. -/
def p54 : Cut2 := pnc 3057 3064
def p37 : Cut2 := pnc 3065 3069
def p64 : Cut2 := pnc 3070 3076
def p12 : Cut2 := pnc 3076 3081

def cuts : List Nat := [9, 21, 88, 105, 114, 120, 199, 208, 214, 231, 264, 320, 381, 448, 457, 463, 480, 486, 569, 629, 660, 1044, 1055, 1057, 1065, 2863, 3016, 3034, 3036, 3057, 3065, 3070, 3076]

end

end ProverAsm.Bus.X64.VFold
