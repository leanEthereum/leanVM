module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.PSumMul
public import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym
public meta import X86.Sym.Facts
public meta import X86.Sym.Div
public meta import X86.Pilot.LayerMulAdd
public meta import X86.Pilot.PSumMul

/-!
# `sumcheck::product_sumcheck`: the walks

Region 0 is the stack, 232 bytes from 16 below the body's RSP (the callees' return slot at 8) to the stack argument
`scale.hi` (offset 224), the return address at 216. Body offsets `o` are region offsets `o + 16`: the point's
length copy at 0, its `Vec` at 8, `out` at 32, `2 width` at 40, `width` at 48, `&a` at 56, `&b` at 64, `ps` at 72,
`scale.lo` at 80, `32 width` at 88, the chunks' count at 96, the coefficients and `fold`'s output at 104, the saves
from 152. The cuts: 32 (a round's head), 38 and 42 (the `DIV`s), 62 and 64 (the chunks' and the elements' heads), 142
(the sums done), 176 (the point has room), 199 and 218 (after `free`). `G_SPILL` (`.LCPI.Leaves_4f5325c5.5`, region 1 of the entry
and of the tail) is loaded into XMM7 at 28 and 225 and stays there through the sums.
-/

namespace X86.Pilot.PSumWalks

open X86.Sym X86.Code.F.Sumcheck_product_sumcheck_79cce789
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The constant pool's `G_SPILL`. -/
def tL : Label := ".LCPI.Leaves_4f5325c5.5"

/-- The cuts. -/
def cuts : List Nat := [32, 38, 42, 62, 64, 142, 176, 199, 218]

/-- The entry: the stack (RSP at the return address), `G_SPILL` (1, aligned, its words), `&a` (2), `out` (3), `&b`
(4). -/
def S0 : SState := ((((((init [232, 16, 24, 72, 24] [(.rsp, .ptr 0 216)] [(tL, 1)]).withAlign 0 4).withAlign 1
  4).withKnownList [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]).withAlias (.reg .rdx) 2 0).withAlias (.reg .rdi) 3
  0).withAlias (.reg .rcx) 4 0
/-- A round's head: the stack, `&a` (1), `&b` (2). -/
def S32 : SState := ((((init [232, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r13) 1 0).withAlias
  (.reg .rbx) 2 0).setVReg .mm7 (some tV)
/-- After the first `DIV`, at 39. -/
def S39 : SState := (divState .W64 .r9 (leafState (run code jumps cuts 32 S32) 0 S32)).getD S32
/-- The stack, XMM7 `G_SPILL`. -/
def SV : SState := ((init [232] [(.rsp, .ptr 0 16)]).withAlign 0 4).setVReg .mm7 (some tV)
/-- The elements' head: the stack, `a[i]` (1), `b[i]` (2), `a[i + width]` (3), `b[i + width]` (4), each 8 below
its cursor; XMM7 `G_SPILL`. -/
def S64 : SState := ((((((init [232, 16, 16, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r11)) 1 8).withAlias (.bin .add .W64 (.reg .r8) (.reg .r11)) 2 8).withAlias
  (.bin .add .W64 (.reg .r9) (.reg .r11)) 3 8).withAlias (.bin .add .W64 (.reg .rsi) (.reg .r11)) 4 8).setVReg .mm7
  (some tV)
/-- The stack. -/
def SB : SState := (init [232] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The point has room: the stack, the point's slot (1), `&a` (2). -/
def S176 : SState := (((init [232, 16, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 32
  8) (.bin .shl .W64 (.reg .r15) (.lit 4))) 1 0).withAlias (.load 0 72 8) 2 0
/-- After `fold(a)`: the stack, `&a` (1). -/
def S195 : SState := ((init [232, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r13) 1 0
/-- After `free(a)`: the stack, `&a` (1), `&b` (2). -/
def S199 : SState := (((init [232, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r13) 1 0).withAlias
  (.load 0 80 8) 2 0
/-- After `fold(b)`: the stack, `&b` (1). -/
def S214 : SState := ((init [232, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- After `free(b)`: the stack, `G_SPILL` (1, aligned, its words), `&b` (2), `&a` (3), `out` (4). -/
def S218 : SState := ((((((init [232, 16, 24, 24, 72] [(.rsp, .ptr 0 16)] [(tL, 1)]).withAlign 0 4).withAlign 1
  4).withKnownList [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]).withAlias (.reg .rbx) 2 0).withAlias (.reg .r13) 3
  0).withAlias (.load 0 48 8) 4 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w32 := run code jumps cuts 32 S32
sym_walk w39 := run code jumps cuts 39 S39

/-- After the second `DIV`, at 43. -/
def S43 : SState := (divState .W64 .r9 (leafState (run code jumps cuts 39 S39) 0 S39)).getD S39

sym_walk w43 := run code jumps cuts 43 S43
sym_walk w62 := run code jumps cuts 62 SV
sym_walk w64 := run code jumps cuts 64 S64
sym_walk w142 := run code jumps cuts 142 SB
sym_walk w147 := run code jumps cuts 147 SB
sym_walk w154 := run code jumps cuts 154 SB
sym_walk w167 := run code jumps cuts 167 SB
sym_walk w169 := run code jumps cuts 169 SB
sym_walk w176 := run code jumps cuts 176 S176
sym_walk w195 := run code jumps cuts 195 S195
sym_walk w199 := run code jumps cuts 199 S199
sym_walk w214 := run code jumps cuts 214 S214
sym_walk w218 := run code jumps cuts 218 S218

theorem l32 : leafState (run code jumps cuts 32 S32) 0 S32 = w32.S0 := by rw [w32]; rfl
theorem l39 : leafState (run code jumps cuts 39 S39) 0 S39 = w39.S0 := by rw [w39]; rfl

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The saves the entry writes (region offsets 168 to 208). -/
def saves (S : SState) : Bool :=
  loadSym S.mem 0 168 8 == .reg .rbx && loadSym S.mem 0 176 8 == .reg .r12 && loadSym S.mem 0 184 8 == .reg .r13 &&
    loadSym S.mem 0 192 8 == .reg .r14 && loadSym S.mem 0 200 8 == .reg .r15 && loadSym S.mem 0 208 8 == .reg .rbp

/-- `a`'s and `b`'s chunk counts, `len / (2 width)`. -/
def qA : Sym := .bin .udiv .W64 (.reg .rax) (.load 0 56 8)
def qB : Sym := .bin .udiv .W64 (.load 2 16 8) (.load 0 56 8)
/-- Their minimum. -/
def qM : Sym := .ite (.cmp .ult .W64 qA qB) qA qB

theorem w32_d : (divState .W64 .r9 w32.S0).isSome = true := by decide +kernel
theorem w39_d : (divState .W64 .r9 w39.S0).isSome = true := by decide +kernel
/-- The exit's pops: the saves at region offsets 168 to 208. -/
def pops : List (Reg64 × Nat) := [(.rbx, 168), (.r12, 176), (.r13, 184), (.r14, 192), (.r15, 200), (.rbp, 208)]

/-! ## The element turn (`w64`) -/

open X86.Pilot.PSumMul (RZ RI) in
/-- The products added to the accumulators (`RZ`'s lanes to RDX:RCX, `RI`'s to R12:RBX), the stack and the element
cursor. -/
def prods (S : SState) : Bool :=
  S.reg .rdx == some (.bin .xor .W64 (.reg .rdx) (.vlane RZ 0)) &&
    S.reg .rcx == some (.bin .xor .W64 (.reg .rcx) (.vlane RZ 1)) &&
    S.reg .r12 == some (.bin .xor .W64 (.reg .r12) (.vlane RI 0)) &&
    S.reg .rbx == some (.bin .xor .W64 (.reg .rbx) (.vlane RI 1)) && S.vreg .mm7 == some tV &&
    S.reg .rsp == some (.ptr 0 16) && S.reg .r14 == some (.reg .r14) &&
    S.reg .r11 == some (.bin .add .W64 (.lit 16) (.reg .r11)) && S.regions == [232, 16, 16, 16, 16]

/-- The cursors moved by the word at 88 (`32 width`). -/
def curs (S : SState) : Bool :=
  S.reg .rdi == some (.bin .add .W64 (.load 0 104 8) (.reg .rdi)) &&
    S.reg .r8 == some (.bin .add .W64 (.load 0 104 8) (.reg .r8)) &&
    S.reg .r9 == some (.bin .add .W64 (.load 0 104 8) (.reg .r9)) &&
    S.reg .rsi == some (.bin .add .W64 (.load 0 104 8) (.reg .rsi))

end

end X86.Pilot.PSumWalks
