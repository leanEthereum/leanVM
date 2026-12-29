module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesKeccakClosure8
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesKeccakClosure8

/-!
# `placed`'s cuts

`flushes_keccak`'s closure `placed(base, k)` of the pinned assembly (`FlushesKeccakClosure8.code`). The frame
(region 0) is the six pushes, 328 bytes of locals and the callees' return slot: 384 bytes below the return address,
RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`. Region 1 is `place` (RSI, 64 bytes), region 2
`base` (RDX, 24 bytes), region 3 the result (RDI, 24 bytes, written only at the exit); regions 4 to 7 the read-only
label regions: `malloc`'s and `free`'s GOT slots, `E::ONE` (`.Lanon….51`) and the switch table of
`out(window_word(s))`. The blocks the code fills are the regions from 8 on, born.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (leafW formW keyW htW minV maxV)

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(27, 438), (41, 25), (55, 467), (69, 472), (90, 132), (94, 139), (105, 477), (107, 477), (118, 124), (130, 144),
    (138, 144), (159, 175), (174, 422), (179, 171), (191, 451), (202, 456), (229, 169), (234, 369), (237, 255),
    (244, 250), (254, 399), (257, 266), (260, 310), (264, 324), (268, 285), (272, 288), (279, 275), (283, 293),
    (284, 304), (287, 304), (291, 304), (303, 293), (309, 261), (316, 461), (323, 313), (326, 239), (331, 364),
    (339, 334), (343, 357), (356, 345), (361, 245), (362, 250), (367, 345), (368, 357), (371, 399), (374, 416),
    (381, 377), (385, 399), (397, 387), (402, 160), (414, 407), (415, 165), (419, 387), (420, 399), (437, 22),
    (455, 482), (460, 482), (466, 482), (471, 482), (476, 482), (486, 519), (493, 519), (500, 503), (506, 522),
    (513, 516)]

/-- The switch table's label. -/
abbrev swLabel : Label := ".Lswitch.table._RNCNvNtCs2L9M1WNSt1a_8verifier6layout14flushes_keccaks6_0B5_"

/-- The switch table's bytes. -/
def swBytes : List Nat :=
  [69, 0, 70, 0, 71, 0, 43, 0, 72, 0, 73, 0, 74, 0, 44, 0, 75, 0, 76, 0, 77, 0, 68, 0, 78]

/-- The label regions: `malloc`'s and `free`'s GOT slots, `E::ONE`, the switch table. -/
def labs : List (Label × Nat) := gotLabs ["malloc", "free"] ++ [(oneLabel, 24), (swLabel, 25)]

/-- Eight-byte words `xs` from offset `0` of region `r`. -/
def litsW (r : Nat) (xs : List Nat) : List Write := xs.zipIdx.map fun (x, i) => ⟨r, 8 * i, 8, .lit x⟩

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 3 ["malloc", "free"] ++ litsW 6 [1, 0, 0] ++ swBytes.zipIdx.map fun (x, i) => ⟨7, i, 1, .lit x⟩

/-- The read-only regions: `place`, `base`, the label regions. -/
def roR : List Nat := [1, 2, 4, 5, 6, 7]

/-- The entry: the frame, `place`, `base`, the result, the label regions; the frame's 40 16-byte aligned. -/
def entry : Cut2 := Cut2.entry 384 [(4, 64), (3, 24), (5, 24)] labs labW 0 roR [alignFactAt 0 40 16]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 384, 8, .var 16⟩, ⟨0, 376, 8, .var 7⟩, ⟨0, 368, 8, .var 15⟩, ⟨0, 360, 8, .var 14⟩,
    ⟨0, 352, 8, .var 13⟩, ⟨0, 344, 8, .var 12⟩, ⟨0, 336, 8, .var 1⟩]

/-- The label regions of every cut. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 4), (gotLabel "free", 5), (oneLabel, 6), (swLabel, 7)]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 392), (4, 64), (3, 24), (5, 24), (18, 8), (19, 8), (20, 24), (21, 25)]

/-- A cut at `pc` with the registers `regs` besides RSP, the words `words` besides the pushes' and the label
regions', the blocks `bl` (base ghost, bytes; regions from 8 on, born); its walk's call returns to `ret`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW ++ words
  dirty := (0, 0, 384) :: bl.zipIdx.map fun (q, j) => (8 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 8 + j
  labels := labsAt
  ro := roR
  bounds := bounds


/-! ## The loop over the placed writes -/

/-- `2 ^ 64 - 2`, the wrapped `-2`. -/
abbrev m2 : Nat := 18446744073709551614

/-- The loop's index `c` (ghost 22). -/
abbrev cV : Sym := .var 22

/-- The words the entry writes once: `8k + 8` (the frame's 32), `8k` (216), `k + 43` (264), `k` the entry's RCX. -/
def kW : List Write :=
  [⟨0, 32, 8, .bin .add .W64 (.bin .mul .W64 (.var 2) (.lit 8)) (.lit 8)⟩,
    ⟨0, 216, 8, .bin .mul .W64 (.var 2) (.lit 8)⟩, ⟨0, 264, 8, .bin .add .W64 (.var 2) (.lit 43)⟩]

/-- The registers the loop keeps: `k`, `place`, the result, `malloc`, the terms' table (the frame's 152). -/
def regsK : List (Reg64 × Sym) :=
  [(.rcx, .var 2), (.rsi, .ptr 1 0), (.rdi, .ptr 3 0), (.r15, .label "malloc"), (.r12, .ptr 0 152)]

/-- The loop's head at `c`: R9 `c`, R10 `8c`, R14 `2c - 2`. -/
def cL : Cut2 :=
  mk 25 0 (regsK ++ [(.r9, cV), (.r10, .bin .mul .W64 cV (.lit 8)),
    (.r14, .bin .add .W64 (.bin .mul .W64 cV (.lit 2)) (.lit m2))]) kW [] [alignFactAt 0 40 16]

/-- `c` times `n`, and `c` times `n` plus `a`. -/
abbrev cMul (n : Nat) : Sym := .bin .mul .W64 cV (.lit n)

/-- The loop's next index and its words, saved on the frame: R10 (`8c + 8`, the frame's 224), R9 (`c + 1`, 232),
`place` (240), `k` (248), the result (256). -/
def saveW : List Write :=
  [⟨0, 224, 8, .bin .add .W64 (.lit 8) (cMul 8)⟩, ⟨0, 232, 8, .bin .add .W64 cV (.lit 1)⟩, ⟨0, 240, 8, .ptr 1 0⟩,
    ⟨0, 248, 8, .var 2⟩, ⟨0, 256, 8, .ptr 3 0⟩]

/-- The body's words: `kW`, `saveW`, and `place[c]` (ghost 23) at the frame's 128. -/
def bW : List Write := kW ++ saveW ++ [⟨0, 128, 8, .var 23⟩]

/-- The body's registers across calls: `o = 2c` (R14), `o + 20` (RBX), the terms' table (R12). -/
def regsB : List (Reg64 × Sym) := [(.r14, cMul 2), (.rbx, .bin .add .W64 (cMul 2) (.lit 20)), (.r12, .ptr 0 152)]

/-- After the loop's test, `c < 8`: RAX `8c`, R10 `8c + 8`, R9 `c + 1`. -/
def cB : Cut2 :=
  mk 42 54 (regsK ++ regsB ++ [(.rax, cMul 8), (.r10, .bin .add .W64 (.lit 8) (cMul 8)),
    (.r9, .bin .add .W64 cV (.lit 1))])
    kW [] [(cV, 8), alignFactAt 0 40 16, alignFactAt 0 72 16]

/-- After `malloc(16)`, its result RAX (ghost 50); `place[c]` in R13 and RBP (ghost 23). -/
def cM1 : Cut2 :=
  mk 54 471 (regsB ++ [(.r15, .label "malloc"), (.r13, .var 23), (.rax, .var 50)]) (kW ++ saveW)

/-- The key's buffer (region 8); `malloc(544)` returns to 68. -/
def cN1 : Cut2 :=
  mk 56 68 (regsB ++ [(.r15, .label "malloc"), (.r13, .var 23), (.rax, .ptr 8 0)]) (kW ++ saveW) [(50, 16)]

/-- After `malloc(544)` (ghost 51), the key `[min(f, k + 43), max(f, k + 43)]` (ghosts 55, 56) in region 8. -/
def cM2 : Cut2 :=
  mk 68 476 (regsB ++ [(.r15, .ptr 8 0), (.rax, .var 51)]) (bW ++ keyW 8 [.var 55, .var 56]) [(50, 16)]

/-- The leaf (region 9). -/
def cN2 : Cut2 :=
  mk 70 0 (regsB ++ [(.r15, .ptr 8 0), (.rax, .ptr 9 0)]) (bW ++ keyW 8 [.var 55, .var 56]) [(50, 16), (51, 544)]

/-- `prod(f, out(k), 0)` a record at the frame's 136; `add` returns to 85. -/
def cP1 : Cut2 := mk 81 85 regsB bW

/-- After `add`, the sum at the frame's 40; the frame's 40 and 280 16-byte aligned. -/
def cA1 : Cut2 := mk 85 482 regsB bW [] [alignFactAt 0 40 16, alignFactAt 0 280 16]

/-- The general case's switch load: RCX its index (ghost 30, below 25), R14 `below`'s word (31), R9 `below > 0`
(32), RDX `past > 0` (33), RDI and RSI the last term's tag and value (34, 35). -/
def cW : Cut2 :=
  mk 125 0 [(.r12, .ptr 0 152), (.r15, .label "malloc"), (.rax, .lit 0), (.rcx, .var 30), (.r14, .var 31),
    (.r9, .var 32), (.rdx, .var 33), (.rdi, .var 34), (.rsi, .var 35)] bW [] [(.var 30, 25)]

/-- The terms' table at the frame's 152: four `(tag, value)` pairs, the first `(1, v0)`, the third's value `4`. -/
def entW : List Write :=
  [⟨0, 152, 8, .lit 1⟩, ⟨0, 160, 8, .var 40⟩, ⟨0, 168, 8, .var 41⟩, ⟨0, 176, 8, .var 42⟩, ⟨0, 184, 8, .var 43⟩,
    ⟨0, 192, 8, .lit 4⟩, ⟨0, 200, 8, .var 44⟩, ⟨0, 208, 8, .var 45⟩]

/-- The terms' loop's words: `bW`, the table, the sum's root (the frame's 16, ghost 60) and length (24, ghost 62). -/
def tW : List Write := bW ++ entW ++ [⟨0, 16, 8, .var 60⟩, ⟨0, 24, 8, .var 62⟩]

/-- The sum at the frame's 72 (its root, height and length the ghosts 60 to 62), once it is a record. -/
def sumW : List Write := [⟨0, 72, 8, .var 60⟩, ⟨0, 80, 8, .var 61⟩, ⟨0, 88, 8, .var 62⟩]

/-- The terms' loop's registers: the table (R12), `f` (R14), `malloc` (R15). -/
def regsT : List (Reg64 × Sym) := [(.r12, .ptr 0 152), (.r14, .var 23), (.r15, .label "malloc")]

/-- The first term's head: RCX `0`, the sum empty. -/
def cT0 : Cut2 :=
  mk 175 190 (regsT ++ [(.rcx, .lit 0), (.rbp, .var 61)]) (bW ++ entW ++ [⟨0, 16, 8, .lit 0⟩, ⟨0, 24, 8, .lit 0⟩])

/-- Term `i`'s head (ghost 24, below 4), `i > 0`: the sum a record at the frame's 72, its height in RBP. -/
def cT1 : Cut2 :=
  mk 175 190 (regsT ++ [(.rcx, .var 24), (.rbp, .var 61)]) (tW ++ sumW) [] [(.var 24, 4)]

/-- The words of a term's cuts: `tW`, the term's index at the frame's 272, the sum's words once it is a record
(`s`). -/
def tWs (s : Bool) : List Write := tW ++ [⟨0, 272, 8, .var 24⟩] ++ if s then sumW else []

/-- After `malloc(16)` (ghost 50), the term's column in RBX (ghost 57). -/
def cTM1 (s : Bool) : Cut2 :=
  mk 190 455 (regsT ++ [(.rbp, .var 61), (.rbx, .var 57), (.rax, .var 50)]) (tWs s)

/-- The key's buffer (region 8). -/
def cTN1 (s : Bool) : Cut2 :=
  mk 192 201 (regsT ++ [(.rbp, .var 61), (.rbx, .var 57), (.rax, .ptr 8 0)]) (tWs s) [(50, 16)]

/-- After `malloc(544)` (ghost 51), the key `[min, max]` (ghosts 55, 56) in region 8 (R13). -/
def cTM2 (s : Bool) : Cut2 :=
  mk 201 460 (regsT ++ [(.rbp, .var 61), (.r13, .ptr 8 0), (.rax, .var 51)]) (tWs s ++ keyW 8 [.var 55, .var 56])
    [(50, 16)]

/-- The leaf (region 9); `add_scaled` returns to 222. -/
def cTN2 (s : Bool) : Cut2 :=
  mk 203 222 (regsT ++ [(.rbp, .var 61), (.r13, .ptr 8 0), (.rax, .ptr 9 0)]) (tWs s ++ keyW 8 [.var 55, .var 56])
    [(50, 16), (51, 544)]

/-- The product at the frame's 96: its form, its leaf (region 9), its key (region 8). -/
def prodW : List Write := formW 96 9 ++ leafW 9 8 2 ++ keyW 8 [.var 55, .var 56]

/-- After `add_scaled`, the sum at the frame's 72 (ghosts 60 to 62); `free` of the key returns to 250. -/
def cTS : Cut2 :=
  mk 222 250 regsT (bW ++ entW ++ [⟨0, 272, 8, .var 24⟩] ++ sumW ++ prodW) [(50, 16), (51, 544)]

/-- After `free` of the key: the leaf region 8 (R13), its parent `0`; the sum's height saved at the frame's 120;
`free` of the leaf returns to 168. -/
def cTF1 : Cut2 :=
  mk 250 168 [(.r13, .ptr 8 0), (.r15, .lit 1), (.rbx, .lit 0), (.rbp, .lit 1), (.r12, .lit 0)]
    (tWs true ++ [⟨0, 120, 8, .var 61⟩, ⟨8, 0, 8, .lit 0⟩]) [(51, 544)]

/-- After the term: `free` of the leaf done; the next term's head, or `add` returning to 432. -/
def cTF2 : Cut2 :=
  mk 168 432 [(.r12, .ptr 0 152), (.r14, .var 23), (.rbp, .var 61)] (tWs true ++ [⟨0, 120, 8, .var 61⟩])

/-- After the last term: the second `add`, `add(acc, sum)` (the sum copied to the frame's 136), returns to 432. -/
def cAdd : Cut2 :=
  mk 422 432 [(.r12, .ptr 0 152), (.r14, .var 23), (.r15, .label "malloc"), (.rbp, .var 61)] (tW ++ sumW)

/-- After the second `add`: the sum at the frame's 40; back to the loop's head. -/
def cF : Cut2 := mk 432 0 [(.r12, .ptr 0 152), (.r15, .label "malloc")] bW

/-- The cut directives. -/
def cuts : List Nat := [25, 42, 54, 56, 68, 70, 81, 85, 125, 175, 190, 192, 201, 203, 222, 250, 168, 422, 432]

end

end ProverAsm.Bus.X64.LayoutTables.Placed
