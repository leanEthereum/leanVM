module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutLayoutLimb
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutLayoutLimb

/-!
# `layout_limb`'s cuts

`verifier::layout::layout_limb(even, odd, flag, missing)` of the pinned assembly (`LayoutLayoutLimb.code`). The frame
(region 0) is the six pushes, 488 bytes of locals and the callees' return slot: 544 bytes below the return address,
RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`. Region 1 is the result (RDI, 24 bytes), region 2
`missing`'s two words past the return address (ghost 22, read-only, the frame's 552 as an alias); regions 3 to 6 the
read-only label regions: `malloc`'s and `free`'s GOT slots, `E::ONE` (`.Lanon….51`) and `.LCPI1184_0` (a `constant`
leaf's first 32 bytes, 32-byte aligned). The blocks the code fills are the regions from 7 on, born.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus ProverX64V3Clmul.Verifier.LayoutLayoutLimb
open ProverAsm.Bus.X64.LayoutTables.Tables (leafW formW keyW)

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(22, 80), (26, 152), (30, 304), (36, 308), (52, 313), (63, 318), (77, 85), (79, 110), (82, 152), (89, 294),
    (100, 299), (148, 220), (151, 264), (156, 290), (168, 273), (173, 323), (179, 328), (210, 280), (214, 204),
    (219, 204), (230, 237), (236, 260), (243, 232), (259, 237), (272, 280), (298, 332), (303, 332), (312, 332),
    (317, 332), (322, 332), (327, 332), (336, 344), (349, 396), (360, 363), (366, 396), (373, 393), (376, 393),
    (387, 390)]

/-- `.LCPI1184_0`, a `constant` leaf's first four words: parent `0`, the empty key (capacity `0`, the dangling
pointer `8`, length `0`). -/
abbrev lcpiLabel : Label := ".LCPI1184_0"

/-- The label regions: `malloc`'s and `free`'s GOT slots, `E::ONE`, `.LCPI1184_0`. -/
def labs : List (Label × Nat) := gotLabs ["malloc", "free"] ++ [(oneLabel, 24), (lcpiLabel, 32)]

/-- Eight-byte words `xs` from offset `0` of region `r`. -/
def litsW (r : Nat) (xs : List Nat) : List Write := xs.zipIdx.map fun (x, i) => ⟨r, 8 * i, 8, .lit x⟩

/-- The label regions' words. -/
def labW : List Write := gotWords 2 ["malloc", "free"] ++ litsW 5 [1, 0, 0] ++ litsW 6 [0, 0, 8, 0]

/-- The read-only regions: `missing`, the label regions. -/
def roR : List Nat := [2, 3, 4, 5, 6]

/-- `missing`'s words: its tag (ghost 23) and its value (ghost 24). -/
def missW : List Write := [⟨2, 0, 8, .var 23⟩, ⟨2, 8, 8, .var 24⟩]

/-- The entry: the frame, the result, `missing` (the 16 bytes past the return address, as an alias), the label
regions; `.LCPI1184_0` 32-byte aligned. -/
def entry : Cut2 :=
  { Cut2.entry 544 [(5, 24), (22, 16)] labs (missW ++ labW) 29 roR [alignFactAt 6 0 32] with
    aliases := [(.ptr 0 552, 2, 0), (.ptr 0 560, 2, 8)] }

/-- The label regions of every cut. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 3), (gotLabel "free", 4), (oneLabel, 5), (lcpiLabel, 6)]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 552), (5, 24), (22, 16), (18, 8), (19, 8), (20, 24), (21, 32)]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 544, 8, .var 16⟩, ⟨0, 536, 8, .var 7⟩, ⟨0, 528, 8, .var 15⟩, ⟨0, 520, 8, .var 14⟩,
    ⟨0, 512, 8, .var 13⟩, ⟨0, 504, 8, .var 12⟩, ⟨0, 496, 8, .var 1⟩]

/-- A cut at `pc` with the registers `regs` besides RSP, the words `words` besides the pushes' and the label
regions', the blocks `bl` (base ghost, bytes; regions from 7 on, born), the aliases `al`; its walk's call returns to
`ret`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW ++ words
  dirty := (0, 0, 544) :: bl.zipIdx.map fun (q, j) => (7 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 7 + j
  labels := labsAt
  ro := roR
  aliases := al
  bounds := bd

/-! ## The values the entry computes

`a = even.or(missing)` and `b = odd.or(missing)`: their values (ghosts 25, 26), RBP's tag word `odd | missing` (27)
and R13's `even | missing` (28). -/

/-- `a`'s value: `even`'s when its tag's bit is set, else `missing`'s. -/
def aV : Sym := .ite (.cmp .eq .W8 (.bin .and .W8 (.var 4) (.lit 1)) (.lit 0)) (.var 24) (.var 3)

/-- `b`'s value. -/
def bV : Sym := .ite (.cmp .eq .W8 (.bin .and .W8 (.var 2) (.lit 1)) (.lit 0)) (.var 24) (.var 8)

/-- The entry's ghosts. -/
def σE : List (Nat × Sym) :=
  [(25, aV), (26, bV), (27, .bin .or .W64 (.var 23) (.var 2)), (28, .bin .or .W32 (.var 4) (.var 23))]

/-- The registers the entry sets and the code keeps: the result (RBX), `a` (R12), `flag` (R14), `b` (R15), RBP. -/
def regsE : List (Reg64 × Sym) := [(.rbx, .ptr 1 0), (.r12, .var 25), (.r14, .var 9), (.r15, .var 26), (.rbp, .var 27)]

/-! ## `a` set: `col(a, 0)` and `prod(flag, a, 0)` -/

/-- After `malloc(8)` (ghost 50). -/
def aM1 : Cut2 := mk 29 308 (regsE ++ [(.rax, .var 50)]) []

/-- The key's buffer (region 7); `malloc(544)` returns to 35. -/
def aN1 : Cut2 := mk 31 35 (regsE ++ [(.rax, .ptr 7 0)]) [] [(50, 8)]

/-- After `malloc(544)` (ghost 51), the key `[a]` in region 7. -/
def aM2 : Cut2 := mk 35 312 (regsE ++ [(.r13, .ptr 7 0), (.rax, .var 51)]) (keyW 7 [.var 25]) [(50, 8)]

/-- The leaf (region 8). -/
def aN2 : Cut2 := mk 37 0 (regsE ++ [(.r13, .ptr 7 0), (.rax, .ptr 8 0)]) (keyW 7 [.var 25]) [(50, 8), (51, 544)]

/-- `col(a, 0)` a record at the frame's 168, its tag `1` at 160; `malloc(16)` returns to 51. -/
def aP1 : Cut2 := mk 49 51 regsE [⟨0, 160, 8, .lit 1⟩]

/-- After `malloc(16)` (ghost 52). -/
def aM3 : Cut2 := mk 51 317 (regsE ++ [(.rax, .var 52)]) [⟨0, 160, 8, .lit 1⟩]

/-- The key's buffer (region 7); `malloc(544)` returns to 62. -/
def aN3 : Cut2 := mk 53 62 (regsE ++ [(.rax, .ptr 7 0)]) [⟨0, 160, 8, .lit 1⟩] [(52, 16)]

/-- After `malloc(544)` (ghost 53), the key `[min(flag, a), max(flag, a)]` (ghosts 55, 56) in region 7. -/
def aM4 : Cut2 :=
  mk 62 322 [(.rbx, .ptr 1 0), (.r14, .var 9), (.r15, .var 26), (.rbp, .var 27), (.r13, .ptr 7 0), (.rax, .var 53)]
    ([⟨0, 160, 8, .lit 1⟩] ++ keyW 7 [.var 55, .var 56]) [(52, 16)]

/-- The leaf (region 8). -/
def aN4 : Cut2 :=
  mk 64 0 [(.rbx, .ptr 1 0), (.r14, .var 9), (.r15, .var 26), (.rbp, .var 27), (.r13, .ptr 7 0), (.rax, .ptr 8 0)]
    ([⟨0, 160, 8, .lit 1⟩] ++ keyW 7 [.var 55, .var 56]) [(52, 16), (53, 544)]

/-- `prod(flag, a, 0)` a record at the frame's 48, its tag `1` at 40. -/
def aP2 : Cut2 :=
  mk 76 0 [(.rbx, .ptr 1 0), (.r14, .var 9), (.r15, .var 26), (.rbp, .var 27)]
    [⟨0, 160, 8, .lit 1⟩, ⟨0, 40, 8, .lit 1⟩]

/-! ## `b` set: `prod(flag, b, 0)` -/

/-- The tags at the frame's 160 and 40: `1` after `a`'s two forms (`t`), else `0`. -/
def tagW (t : Bool) : List Write := [⟨0, 160, 8, .lit t.toNat⟩, ⟨0, 40, 8, .lit t.toNat⟩]

/-- At `prod(flag, b, 0)`; `malloc(16)` returns to 88. -/
def bP (t : Bool) : Cut2 := mk 85 88 [(.rbx, .ptr 1 0), (.r14, .var 9), (.r15, .var 26)] (tagW t)

/-- After `malloc(16)` (ghost 54). -/
def bM1 (t : Bool) : Cut2 := mk 88 298 [(.rbx, .ptr 1 0), (.r14, .var 9), (.r15, .var 26), (.rax, .var 54)] (tagW t)

/-- The key's buffer (region 7); `malloc(544)` returns to 99. -/
def bN1 (t : Bool) : Cut2 :=
  mk 90 99 [(.rbx, .ptr 1 0), (.r14, .var 9), (.r15, .var 26), (.rax, .ptr 7 0)] (tagW t) [(54, 16)]

/-- After `malloc(544)` (ghost 57), the key `[min(flag, b), max(flag, b)]` (ghosts 58, 59) in region 7. -/
def bM2 (t : Bool) : Cut2 :=
  mk 99 303 [(.rbx, .ptr 1 0), (.r12, .ptr 7 0), (.rax, .var 57)] (tagW t ++ keyW 7 [.var 58, .var 59]) [(54, 16)]

/-- The leaf (region 8). -/
def bN2 (t : Bool) : Cut2 :=
  mk 101 0 [(.rbx, .ptr 1 0), (.r12, .ptr 7 0), (.rax, .ptr 8 0)] (tagW t ++ keyW 7 [.var 58, .var 59])
    [(54, 16), (57, 544)]

/-! ## The sum -/

/-- The array's words: the result saved at the frame's 208, the alive range `[s, 3)` at 40 and 48, element `i`'s tag
at `56 + 32 i` (its form at `64 + 32 i`). -/
def arrW (s : Nat) (ts : List Bool) : List Write :=
  [⟨0, 208, 8, .ptr 1 0⟩, ⟨0, 40, 8, .lit s⟩, ⟨0, 48, 8, .lit 3⟩] ++
    ts.zipIdx.map fun (t, i) => ⟨0, 56 + 32 * i, 8, .lit t.toNat⟩

/-- The array built, before the loop. -/
def cR (ts : List Bool) : Cut2 := mk 145 255 [] (arrW 0 ts)

/-- The sum's words at the frame's 216: its root, height and length (ghosts 71 to 73). -/
def sumW : List Write := [⟨0, 216, 8, .var 71⟩, ⟨0, 224, 8, .var 72⟩, ⟨0, 232, 8, .var 73⟩]

/-- An `add`'s result words, ghosts 71 to 73. -/
def sumRes : List (Nat × Nat × Nat) := [(0, 216, 71), (0, 224, 72), (0, 232, 73)]

/-- A leaf keeps the frame's 24 bytes at `o`: each word left alone or written with the word the cut knows there. -/
def keptK (c : Cut2) (S : SState) (o : Nat) : Bool :=
  (List.range 3).all fun j => untouched S 0 (o + 8 * j) 8 || c.words.any fun w =>
    w.r == 0 && w.off == o + 8 * j && w.n == 8 && wrote S 0 (o + 8 * j) w.v

/-- After the `add` of element `j - 1`: the sum at the frame's 216. -/
def cS (j : Nat) (ts : List Bool) (ret : Nat) : Cut2 :=
  mk 255 ret [(.r13, .lit j), (.rbp, .lit 3), (.r15, .ptr 0 (64 + 32 * (j - 1))), (.r14, .ptr 0 184),
    (.r12, .ptr 0 160)] (arrW 0 ts ++ sumW)

/-- After the drop glue: the sum's words in RBX, R15 and R14 (ghosts 71 to 73), at the frame's 216. -/
def cG (ts : List Bool) : Cut2 := mk 268 0 [(.rbx, .var 71), (.r15, .var 72), (.r14, .var 73)] (arrW 3 ts ++ sumW)

/-! ## `a = b`: `constant(E::ZERO)`, and `col(a, 0)` when `a` is set -/

/-- R13's tag word (ghost 28) and the registers kept. -/
def regsK : List (Reg64 × Sym) := [(.rbx, .ptr 1 0), (.r12, .var 25), (.r13, .var 28)]

/-- At `a = b`; `malloc(544)` returns to 155. -/
def kP : Cut2 := mk 152 155 regsK []

/-- After `malloc(544)` (ghost 51). -/
def kM1 : Cut2 := mk 155 294 (regsK ++ [(.rax, .var 51)]) []

/-- The constant's leaf (region 7). -/
def kN1 : Cut2 := mk 157 0 (regsK ++ [(.rax, .ptr 7 0)]) [] [(51, 544)] [] [alignFactAt 6 0 32]

/-- `constant(E::ZERO)` a record at the frame's 8 (its leaf at ghost 51), `a` unset: the copy to the result. -/
def kC : Cut2 := mk 273 0 [(.rbx, .ptr 1 0)] []

/-- The constant's words while its leaf is region 7: its form at the frame's 8, the leaf's words and length. -/
def constK : List Write := Tables.formWr 0 8 7 ++ Tables.constW 7 ++ [⟨7, 538, 2, .lit 1⟩]

/-- The constant's leaf, region 7. -/
def blK : List (Nat × Nat) := [(51, 544)]

/-- `constant(E::ZERO)` a record at the frame's 8 (its leaf region 7), `a` set: `col(a, 0)`; `malloc(8)` returns
to 172. -/
def kQ : Cut2 := mk 169 172 [(.rbx, .ptr 1 0), (.r12, .var 25), (.r14, .ptr 7 0)] constK blK

/-- After `malloc(8)` (ghost 52). -/
def kM2 : Cut2 := mk 172 327 [(.rbx, .ptr 1 0), (.r12, .var 25), (.r14, .ptr 7 0), (.rax, .var 52)] constK blK

/-- The key's buffer (region 8); `malloc(544)` returns to 178. -/
def kN2 : Cut2 :=
  mk 174 178 [(.rbx, .ptr 1 0), (.r12, .var 25), (.r14, .ptr 7 0), (.rax, .ptr 8 0)] constK (blK ++ [(52, 8)])

/-- After `malloc(544)` (ghost 53), the key `[a]` in region 8. -/
def kM3 : Cut2 :=
  mk 178 332 [(.rbx, .ptr 1 0), (.r14, .ptr 7 0), (.r15, .ptr 8 0), (.rax, .var 53)] (constK ++ keyW 8 [.var 25])
    (blK ++ [(52, 8)])

/-- The leaf (region 9). -/
def kN3 : Cut2 :=
  mk 180 0 [(.rbx, .ptr 1 0), (.r14, .ptr 7 0), (.r15, .ptr 8 0), (.rax, .ptr 9 0)] (constK ++ keyW 8 [.var 25])
    (blK ++ [(52, 8), (53, 544)])

/-- The iterator at the frame's 40 over the constant's tree (its leaf region 7), its front the lazy root: the front
and back handles, the length `1`. -/
def iterW : List Write :=
  [⟨0, 40, 8, .lit 1⟩, ⟨0, 48, 8, .lit 0⟩, ⟨0, 56, 8, .ptr 7 0⟩, ⟨0, 64, 8, .lit 0⟩, ⟨0, 72, 8, .lit 1⟩,
    ⟨0, 80, 8, .lit 0⟩, ⟨0, 88, 8, .ptr 7 0⟩, ⟨0, 96, 8, .lit 0⟩, ⟨0, 104, 8, .lit 1⟩]

/-- `col(a, 0)` in the result (region 1), its key region `rk` and its leaf region `rl`. -/
def colWr (rk rl : Nat) : List Write := Tables.formWr 1 0 rl ++ leafW rl rk 1 ++ keyW rk [.var 25]

/-- The registers of the drop loop: the handle's address (RBX, the frame's 160), the iterator's (R14, the frame's
40), `free` (R15). -/
def regsD : List (Reg64 × Sym) := [(.rbx, .ptr 0 160), (.r14, .ptr 0 40), (.r15, .label "free")]

/-- The constant's leaf and `col(a, 0)`'s blocks. -/
def blQ : List (Nat × Nat) := blK ++ [(52, 8), (53, 544)]

/-- A cut that has written the result (region 1). -/
def withRes (c : Cut2) : Cut2 := { c with dirty := (1, 0, 24) :: c.dirty }

/-- At the drop loop's head before the first `dying_next`: the iterator's words; it returns to 208. -/
def kD1 : Cut2 := withRes (mk 204 208 regsD (constK ++ colWr 8 9 ++ iterW) blQ)

/-- The handle's words, ghosts 60 to 62, at the frame's 160. -/
def handleW : List Write := [⟨0, 160, 8, .var 60⟩, ⟨0, 168, 8, .var 61⟩, ⟨0, 176, 8, .var 62⟩]

/-- After the first `dying_next`. -/
def kE1 : Cut2 := withRes (mk 208 0 regsD (constK ++ colWr 8 9 ++ handleW) blQ)

/-- The handle's key's address less 8, as the code computes it: the node plus `8 · (3 · index)`. -/
def keyA : Sym :=
  .bin .add .W64 (.var 60) (.bin .mul .W64 (.bin .add .W64 (.var 62) (.bin .mul .W64 (.var 62) (.lit 2))) (.lit 8))

/-- At the handle's key: RAX the handle's node (ghost 60), the constant's leaf (region 7) at the key's address. -/
def kF1 : Cut2 := withRes (mk 211 0 (regsD ++ [(.rax, .var 60)]) (constK ++ colWr 8 9 ++ handleW) blQ [(keyA, 7, 0)])

/-- At the drop loop's head before the second `dying_next`: no region past the standard ones. -/
def kD2 : Cut2 := withRes (mk 204 208 regsD [])

/-- After the second `dying_next`. -/
def kE2 : Cut2 := withRes (mk 208 0 regsD handleW)

/-- The cut directives: the returns of the calls, the null tests' ends, and the heads the walks meet. -/
def cuts : List Nat :=
  [29, 31, 35, 37, 49, 51, 53, 62, 64, 76, 85, 88, 90, 99, 101, 145, 152, 155, 157, 169, 172, 174, 178, 180, 204,
    208, 211, 255, 268, 273]

end

end ProverAsm.Bus.X64.LayoutTables.LL
