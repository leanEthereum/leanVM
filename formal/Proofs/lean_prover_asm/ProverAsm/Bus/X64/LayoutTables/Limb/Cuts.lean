module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesKeccakClosure6
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesKeccakClosure6

/-!
# `limb`'s cuts

`flushes_keccak`'s closure `limb(e, o, high)` of the pinned assembly (`FlushesKeccakClosure6.code`). The frame
(region 0) is 640 bytes below the return address: the six pushes, 568 bytes of locals, and 16 bytes below them for
`layout_limb`'s two stack arguments and its return slot. After the entry's `subq`, RSP is the frame's 24, so the
assembly's `o(%rsp)` is the frame's `o + 24`. `layout_limb` is entered at the frame's base (RSP the frame's 0, its
stack arguments at the frame's 8 and 16); `value_column`, `malloc` and `add` are entered at the frame's 16.

Region 1 is the closure's 32 bytes from RSI + 8 (RSI its base less 8), regions 2 to 5 the captures
`cell`, `val`, `in_odd` and `fill` (8 bytes each, at the closure's words 8 to 32), region 6 the byte `high` past the
return address; regions 7 to 20 the
read-only label regions: `malloc`'s GOT slot, `E::ONE` and the twelve 32-byte constants `.LCPI1189_*` (the table
`keccak_cell_lanes(false)`). The blocks the code fills are the regions from 21 on, born.

Ghosts: the fixed ones (registers 0 to 15, the return address 16, the frame's base 17); the label regions' bases
18 to 31; the captures' addresses 32 to 36; the closure's 8 37; `high` 41, `val` 42, `in_odd` 43, `fill` 44. `cell` is a
literal (`entry c`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (leafW formW keyW)

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(39, 179), (53, 107), (71, 110), (80, 170), (91, 174), (106, 112), (109, 114), (136, 151), (150, 154), (190, 204),
    (197, 204)]

/-- The twelve constants of `keccak_cell_lanes(false)`: each four words, two `(tag, lane)` pairs. -/
def lcpi : List (Label × List Nat) :=
  [(".LCPI1189_0", [1, 0, 1, 1]), (".LCPI1189_1", [1, 2, 1, 3]), (".LCPI1189_2", [1, 4, 1, 5]),
    (".LCPI1189_3", [1, 6, 1, 7]), (".LCPI1189_4", [1, 8, 1, 9]), (".LCPI1189_5", [1, 10, 1, 11]),
    (".LCPI1189_6", [1, 12, 1, 13]), (".LCPI1189_7", [1, 14, 1, 15]), (".LCPI1189_8", [1, 17, 1, 18]),
    (".LCPI1189_9", [1, 19, 1, 20]), (".LCPI1189_10", [1, 21, 1, 22]), (".LCPI1189_11", [1, 23, 1, 24])]

/-- The label regions: `malloc`'s GOT slot, `E::ONE`, the twelve constants. -/
def labs : List (Label × Nat) := gotLabs ["malloc"] ++ (oneLabel, 24) :: lcpi.map fun q => (q.1, 32)

/-- Eight-byte words `xs` from offset `0` of region `r`. -/
def litsW (r : Nat) (xs : List Nat) : List Write := xs.zipIdx.map fun (x, i) => ⟨r, 8 * i, 8, .lit x⟩

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 6 ["malloc"] ++ litsW 8 [1, 0, 0] ++ (lcpi.zipIdx.flatMap fun (q, j) => litsW (9 + j) q.2)

/-- The closure's words (its captures' addresses) and the captures' words, `cell` the literal `c`, `high` the
literal `h`. -/
def capW (c : Nat) (h : Bool) : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 5 0⟩,
    ⟨2, 0, 8, .lit c⟩, ⟨3, 0, 8, .var 42⟩, ⟨4, 0, 8, .var 43⟩, ⟨5, 0, 8, .var 44⟩, ⟨6, 0, 1, .lit h.toNat⟩]

/-- The read-only regions: the closure, the captures, `high`, the label regions. -/
def roR : List Nat := (List.range 20).map (· + 1)

/-- The twelve constants 32-byte aligned. -/
def bd0 : List (Sym × Nat) := (List.range 12).map fun j => alignFactAt (9 + j) 0 32

/-- The entry for `cell = c` and `high = h`: the frame, the closure, the captures, `high` (the byte past the frame,
which the code reads at `624(%rsp)`, as an alias), the label regions. One entry cut per cell and `high` makes the
table's index and the `value_column` arguments literals. -/
def entry (c : Nat) (h : Bool) : Cut2 :=
  { Cut2.entry 640 [(37, 32), (32, 8), (33, 8), (34, 8), (35, 8), (36, 1)] labs (capW c h ++ labW) 70 roR bd0 with
    regs := allRegs.map fun r => (r, if r == .rsp then .ptr 0 640 else if r == .rsi then .ptr 1 (-8) else .var r.idx)
    aliases := [(.ptr 0 648, 6, 0)] }

/-- The cut directives. -/
def cuts : List Nat := [70, 79, 81, 90, 92, 115, 130, 148, 162]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 640, 8, .var 16⟩, ⟨0, 632, 8, .var 7⟩, ⟨0, 624, 8, .var 15⟩, ⟨0, 616, 8, .var 14⟩,
    ⟨0, 608, 8, .var 13⟩, ⟨0, 600, 8, .var 12⟩, ⟨0, 592, 8, .var 1⟩]

/-- The closure's and the captures' words after the entry (`cell` no longer read). -/
def capW1 : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 5 0⟩,
    ⟨3, 0, 8, .var 42⟩, ⟨4, 0, 8, .var 43⟩, ⟨5, 0, 8, .var 44⟩, ⟨6, 0, 1, .var 41⟩]

/-- The label regions of every cut. -/
def labsAt : List (Label × Nat) := labs.zipIdx.map fun (q, j) => (q.1, 7 + j)

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) :=
  [(17, 648), (37, 32), (32, 8), (33, 8), (34, 8), (35, 8), (36, 1)] ++ labs.zipIdx.map fun (q, j) => (18 + j, q.2)

/-- The registers the code keeps across its calls: the result (RBX), the closure (RBP), `e`'s value (R12), `o`'s
tag and value (R13, R14). -/
def regsK : List (Reg64 × Sym) := [(.rbx, .var 5), (.rbp, .ptr 1 (-8)), (.r12, .var 2), (.r13, .var 8), (.r14, .var 9)]

/-- The registers the code keeps across `layout_limb` and the `add`s: the result (RBX), the closure (RBP). -/
def regsL : List (Reg64 × Sym) := [(.rbx, .var 5), (.rbp, .ptr 1 (-8))]

/-- A cut at `pc` with RSP the frame's `sp`, the registers `regs`, the words `words` besides the pushes', the
captures' and the label regions', the blocks `bl` (base ghost, bytes; regions from 21 on, born); its walk's call
returns to `ret`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (sp : Int := 24) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 sp) :: regs
  words := pushW ++ capW1 ++ labW ++ words
  dirty := (0, 0, 640) :: bl.zipIdx.map fun (q, j) => (21 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 21 + j
  labels := labsAt
  ro := roR

/-- `e`'s tag saved at the frame's 32. -/
def eW : List Write := [⟨0, 32, 8, .var 3⟩]

/-- Before `malloc(16)`: `o`'s tag and the result saved at the frame's 40 and 48. -/
def sW : List Write := eW ++ [⟨0, 40, 8, .var 8⟩, ⟨0, 48, 8, .var 5⟩]

/-- After `value_column`: RAX and RDX its result (ghosts 46, 47); `malloc(16)` returns to 79. -/
def cV : Cut2 := mk 70 79 (regsK ++ [(.rax, .var 46), (.rdx, .var 47)]) eW

/-- After `malloc(16)` (ghost 50): R13 `val`, R15 the column; a null block calls `handle_alloc_error`, which
"returns" to 174. -/
def cM1 : Cut2 :=
  mk 79 174 [(.rbx, .var 5), (.rbp, .ptr 1 (-8)), (.r12, .var 2), (.r14, .var 9), (.r13, .var 42), (.r15, .var 47),
    (.rax, .var 50)] sW

/-- The key's buffer (region 21); `malloc(544)` returns to 90. -/
def cN1 : Cut2 :=
  mk 81 90 [(.rbx, .var 5), (.rbp, .ptr 1 (-8)), (.r12, .var 2), (.r14, .var 9), (.r13, .var 42), (.r15, .var 47),
    (.rax, .ptr 21 0)] sW [(50, 16)]

/-- After `malloc(544)` (ghost 51), the key `[min, max]` of `val` and the column (ghosts 55, 56) in region 21. -/
def cM2 : Cut2 :=
  mk 90 178 [(.rbp, .ptr 1 (-8)), (.r12, .var 2), (.r14, .var 9), (.rbx, .ptr 21 0), (.rax, .var 51)]
    (sW ++ keyW 21 [.var 55, .var 56]) [(50, 16)]

/-- The leaf (region 22). -/
def cN2 : Cut2 :=
  mk 92 0 [(.rbp, .ptr 1 (-8)), (.r12, .var 2), (.r14, .var 9), (.rbx, .ptr 21 0), (.rax, .ptr 22 0)]
    (sW ++ keyW 21 [.var 55, .var 56]) [(50, 16), (51, 544)]

/-- Before `layout_limb`, the term built (`t`: RAX `1`, the term a record at the frame's 64) or not (RAX `0`);
`layout_limb` returns to 130. -/
def cT (t : Bool) : Cut2 := mk 115 130 (regsK ++ [(.rax, .lit t.toNat), (.rdx, .var 3)]) []

/-- After `layout_limb`, RSP the frame's 8: its result at the frame's 128; the term's tag at the frame's 56 (`t`).
The first `add` returns to 148, the last to 162. -/
def cL (t : Bool) : Cut2 :=
  mk 130 (if t then 148 else 162) regsL [⟨0, 56, 8, .lit t.toNat⟩] (sp := 8)

/-- After the first `add`, the sum at the frame's 152; the last `add` returns to 162. -/
def cA : Cut2 := mk 148 162 regsL []

/-- After the last `add`. -/
def cX : Cut2 := mk 162 0 regsL []

end

end ProverAsm.Bus.X64.LayoutTables.Limb
