module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.PSumMul
public import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Code.F.Sumcheck_product_sumcheck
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
(the sums done), 176 (the point has room), 199 and 218 (after `free`). `G_SPILL` (`.LCPI280_0`, region 1 of the entry
and of the tail) is loaded into XMM7 at 28 and 225 and stays there through the sums.
-/

namespace X86.Pilot.PSumWalks

open X86.Sym X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The constant pool's `G_SPILL`. -/
def tL : Label := ".LCPI280_0"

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

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w0.S0.reg .rax == some (.lit 0) && w0.S0.reg .rcx == some (.reg .rdi) &&
    w0.S0.reg .rsp == some (.ptr 0 224) && saves w0.S0 &&
    loadSym w0.S0.mem 3 64 8 == .lit 0 && loadSym w0.S0.mem 3 56 8 == .lit 8 && loadSym w0.S0.mem 3 48 8 == .lit 0 &&
    loadSym w0.S0.mem 3 40 8 == .load 4 16 8 && loadSym w0.S0.mem 3 32 8 == .load 4 8 8 &&
    loadSym w0.S0.mem 3 24 8 == .load 4 0 8 && loadSym w0.S0.mem 3 16 8 == .load 2 16 8 &&
    loadSym w0.S0.mem 3 8 8 == .load 2 8 8 && loadSym w0.S0.mem 3 0 8 == .load 2 0 8 &&
    loadSym w0.S0.mem 0 216 8 == .load 0 216 8 &&
    writesWithin w0.S0 [(0, 24, 56), (0, 88, 104), (0, 168, 216), (3, 0, 72)] &&
    w0.S0.regions == [232, 16, 24, 72, 24] &&
    keeps w0.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w0.S1.reg .rax == some (.load 2 16 8) && w0.S1.reg .rbx == some (.reg .rcx) &&
    w0.S1.reg .rcx == some (.bin .shl .W64 (.reg .r8) (.lit 5)) && w0.S1.reg .rsp == some (.ptr 0 16) &&
    w0.S1.reg .r13 == some (.reg .rdx) && w0.S1.reg .r14 == some (.bin .shl .W64 (.reg .r8) (.lit 4)) &&
    w0.S1.vreg .mm7 == some tV && saves w0.S1 &&
    loadSym w0.S1.mem 0 16 8 == .lit 0 && loadSym w0.S1.mem 0 24 8 == .lit 0 && loadSym w0.S1.mem 0 32 8 == .lit 8 &&
    loadSym w0.S1.mem 0 40 8 == .lit 0 && loadSym w0.S1.mem 0 48 8 == .reg .rdi &&
    loadSym w0.S1.mem 0 56 8 == .bin .add .W64 (.reg .r8) (.reg .r8) && loadSym w0.S1.mem 0 64 8 == .reg .r8 &&
    loadSym w0.S1.mem 0 72 8 == .reg .rdx && loadSym w0.S1.mem 0 80 8 == .reg .rcx &&
    loadSym w0.S1.mem 0 88 8 == .reg .rsi && loadSym w0.S1.mem 0 96 8 == .reg .r9 &&
    loadSym w0.S1.mem 0 104 8 == .bin .shl .W64 (.reg .r8) (.lit 5) && loadSym w0.S1.mem 0 216 8 == .load 0 216 8 &&
    loadSym w0.S1.mem 0 224 8 == .load 0 224 8 &&
    writesWithin w0.S1 [(0, 16, 112), (0, 168, 216)] && w0.S1.regions == [232, 16, 24, 72, 24]) = true := by
  decide +kernel

theorem w32_ok : (csOk w32.S0 && keeps w32.S0 [.rax, .rbx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w32.S0.reg .rcx == some (.load 2 16 8) && w32.S0.reg .rdx == some (.lit 0) &&
    w32.S0.reg .rdi == some (.load 1 8 8) && w32.S0.reg .rsp == some (.ptr 0 16) &&
    w32.S0.reg .r8 == some (.load 2 8 8) && w32.S0.reg .r9 == some (.load 0 56 8) && w32.S0.vreg .mm7 == some tV &&
    w32.S0.mem == [] && w32.S0.regions == [232, 24, 24]) = true := by
  decide +kernel

/-- `a`'s and `b`'s chunk counts, `len / (2 width)`. -/
def qA : Sym := .bin .udiv .W64 (.reg .rax) (.load 0 56 8)
def qB : Sym := .bin .udiv .W64 (.load 2 16 8) (.load 0 56 8)
/-- Their minimum. -/
def qM : Sym := .ite (.cmp .ult .W64 qA qB) qA qB

theorem w39_ok : (csOk w39.S0 && keeps w39.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w39.S0.reg .rax == some (.load 2 16 8) && w39.S0.reg .rcx == some (.load 2 16 8) &&
    w39.S0.reg .rdx == some (.lit 0) && w39.S0.reg .rsi == some qA && w39.S0.reg .rdi == some (.load 1 8 8) &&
    w39.S0.reg .rsp == some (.ptr 0 16) && w39.S0.reg .r8 == some (.load 2 8 8) &&
    w39.S0.reg .r9 == some (.load 0 56 8) && w39.S0.vreg .mm7 == some tV && w39.S0.mem == [] &&
    w39.S0.regions == [232, 24, 24]) = true := by
  decide +kernel

theorem w43_ok : (keeps w43.S0 [.rbp, .r10, .r11, .r13, .r14, .r15] && w43.S0.reg .rax == some qM &&
    w43.S0.reg .rbx == some (.lit 0) && w43.S0.reg .rcx == some (.lit 0) && w43.S0.reg .rdx == some (.lit 0) &&
    w43.S0.reg .rsp == some (.ptr 0 16) && w43.S0.reg .r12 == some (.lit 0) && loadSym w43.S0.mem 0 112 8 == qM &&
    writesWithin w43.S0 [(0, 112, 120)] && w43.S0.regions == [232, 24, 24] &&
    keeps w43.S1 [.rbp, .r10, .r11, .r13, .r14, .r15] && w43.S1.reg .rax == some (.lit 0) &&
    w43.S1.reg .rbx == some (.lit 0) && w43.S1.reg .rcx == some (.lit 0) && w43.S1.reg .rdx == some (.lit 0) &&
    w43.S1.reg .rsi == some (.bin .add .W64 (.load 2 8 8) (.bin .add .W64 (.reg .r14) (.lit 8))) &&
    w43.S1.reg .rdi == some (.bin .add .W64 (.lit 8) (.load 1 8 8)) && w43.S1.reg .rsp == some (.ptr 0 16) &&
    w43.S1.reg .r8 == some (.bin .add .W64 (.lit 8) (.load 2 8 8)) &&
    w43.S1.reg .r9 == some (.bin .add .W64 (.load 1 8 8) (.bin .add .W64 (.reg .r14) (.lit 8))) &&
    w43.S1.reg .r12 == some (.lit 0) && w43.S1.vreg .mm7 == some tV && loadSym w43.S1.mem 0 112 8 == qM &&
    writesWithin w43.S1 [(0, 112, 120)] && w43.S1.regions == [232, 24, 24]) = true := by
  decide +kernel

theorem w62_ok : (csOk w62.S0 && keeps w62.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13,
    .r14, .r15] && w62.S0.reg .rsp == some (.ptr 0 16) && w62.S0.reg .r11 == some (.lit 0) &&
    w62.S0.vreg .mm7 == some tV && w62.S0.mem == [] && w62.S0.regions == [232]) = true := by
  decide +kernel

theorem w142_ok : (keeps w142.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w142.S0.reg .rdi == some (.load 0 96 8) && w142.S0.reg .rsp == some (.ptr 0 8) &&
    w142.S0.reg .r15 == some (.load 0 96 8) && w142.S0.reg .rsi == some (.load 0 224 8) &&
    loadSym w142.S0.mem 0 8 8 == .retAddr && writesWithin w142.S0 [(0, 8, 16)] &&
    w142.S0.regions == [232]) = true := by
  decide +kernel

theorem w147_ok : (keeps w147.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w147.S0.reg .rdi == some (.reg .r15) && w147.S0.reg .rbp == some (.reg .rax) &&
    w147.S0.reg .r13 == some (.reg .rdx) && w147.S0.reg .rsi == some (.load 0 224 8) &&
    w147.S0.reg .rdx == some (.reg .r12) && w147.S0.reg .rcx == some (.reg .rbx) &&
    w147.S0.reg .rsp == some (.ptr 0 8) && loadSym w147.S0.mem 0 8 8 == .retAddr &&
    writesWithin w147.S0 [(0, 8, 16)] && w147.S0.regions == [232]) = true := by
  decide +kernel

theorem w154_ok : (keeps w154.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w154.S0.reg .rbx == some (.load 0 88 8) && w154.S0.reg .rcx == some (.lit 0) &&
    w154.S0.reg .rdx == some (.lit 3) && w154.S0.reg .rsi == some (.ptr 0 120) &&
    w154.S0.reg .rdi == some (.load 0 88 8) && w154.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w154.S0.mem 0 8 8 == .retAddr && loadSym w154.S0.mem 0 160 8 == .reg .rdx &&
    loadSym w154.S0.mem 0 152 8 == .reg .rax && loadSym w154.S0.mem 0 144 8 == .lit 0 &&
    loadSym w154.S0.mem 0 136 8 == .lit 0 && loadSym w154.S0.mem 0 128 8 == .reg .r13 &&
    loadSym w154.S0.mem 0 120 8 == .reg .rbp && writesWithin w154.S0 [(0, 8, 16), (0, 120, 168)] &&
    w154.S0.regions == [232]) = true := by
  decide +kernel

theorem w167_ok : (csOk w167.S0 && keeps w167.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w167.S0.reg .rdi == some (.reg .rbx) && w167.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w167.S0.mem 0 8 8 == .retAddr && writesWithin w167.S0 [(0, 8, 16)] &&
    w167.S0.regions == [232]) = true := by
  decide +kernel

theorem w169_ok : (keeps w169.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w169.S0.reg .rbx == some (.reg .rax) && w169.S0.reg .rsp == some (.ptr 0 16) &&
    w169.S0.reg .r12 == some (.reg .rdx) && w169.S0.reg .r15 == some (.load 0 16 8) && w169.S0.mem == [] &&
    w169.S0.regions == [232] && keeps w169.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w169.S1.reg .rbx == some (.reg .rax) && w169.S1.reg .rdi == some (.ptr 0 24) &&
    w169.S1.reg .rsp == some (.ptr 0 8) && w169.S1.reg .r12 == some (.reg .rdx) &&
    w169.S1.reg .r15 == some (.load 0 16 8) && loadSym w169.S1.mem 0 8 8 == .retAddr &&
    writesWithin w169.S1 [(0, 8, 16)] && w169.S1.regions == [232]) = true := by
  decide +kernel

theorem w176_ok : (keeps w176.S0 [.rbx, .r10, .r11, .r12, .r14] && w176.S0.reg .rax == some (.load 0 32 8) &&
    w176.S0.reg .rcx == some (.load 0 64 8) && w176.S0.reg .rdx == some (.load 2 16 8) &&
    w176.S0.reg .rsi == some (.load 2 8 8) && w176.S0.reg .rdi == some (.ptr 0 120) &&
    w176.S0.reg .rbp == some (.load 2 8 8) && w176.S0.reg .rsp == some (.ptr 0 8) &&
    w176.S0.reg .r8 == some (.reg .rbx) && w176.S0.reg .r9 == some (.reg .r12) &&
    w176.S0.reg .r13 == some (.load 0 72 8) && w176.S0.reg .r15 == some (.load 0 64 8) &&
    loadSym w176.S0.mem 0 8 8 == .retAddr && loadSym w176.S0.mem 0 40 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w176.S0.mem 0 16 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w176.S0.mem 1 8 8 == .reg .r12 &&
    loadSym w176.S0.mem 1 0 8 == .reg .rbx && writesWithin w176.S0 [(0, 8, 24), (0, 40, 48), (1, 0, 16)] &&
    w176.S0.regions == [232, 16, 24]) = true := by
  decide +kernel

theorem w195_ok : (csOk w195.S0 && keeps w195.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11,
    .r12, .r13, .r14, .r15] && w195.S0.reg .rsp == some (.ptr 0 16) && w195.S0.mem == [] &&
    w195.S0.regions == [232, 24] && csOk w195.S1 &&
    keeps w195.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w195.S1.reg .rdi == some (.reg .rbp) && w195.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w195.S1.mem 0 8 8 == .retAddr && writesWithin w195.S1 [(0, 8, 16)] &&
    w195.S1.regions == [232, 24]) = true := by
  decide +kernel

theorem w199_ok : (keeps w199.S0 [.r10, .r11, .r12, .r13, .r14, .r15] && w199.S0.reg .rax == some (.load 0 80 8) &&
    w199.S0.reg .rbx == some (.load 0 80 8) && w199.S0.reg .rcx == some (.reg .r15) &&
    w199.S0.reg .rdx == some (.load 2 16 8) && w199.S0.reg .rsi == some (.load 2 8 8) &&
    w199.S0.reg .rdi == some (.ptr 0 120) && w199.S0.reg .rbp == some (.load 2 8 8) &&
    w199.S0.reg .rsp == some (.ptr 0 8) && w199.S0.reg .r8 == some (.reg .rbx) &&
    w199.S0.reg .r9 == some (.reg .r12) && loadSym w199.S0.mem 0 8 8 == .retAddr &&
    loadSym w199.S0.mem 1 8 8 == .load 0 128 8 && loadSym w199.S0.mem 1 0 8 == .load 0 120 8 &&
    loadSym w199.S0.mem 1 16 8 == .load 0 136 8 && writesWithin w199.S0 [(0, 8, 16), (1, 0, 24)] &&
    w199.S0.regions == [232, 24, 24]) = true := by
  decide +kernel

theorem w214_ok : (csOk w214.S0 && keeps w214.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11,
    .r12, .r13, .r14, .r15] && w214.S0.reg .rsp == some (.ptr 0 16) && w214.S0.mem == [] &&
    w214.S0.regions == [232, 24] && csOk w214.S1 &&
    keeps w214.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w214.S1.reg .rdi == some (.reg .rbp) && w214.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w214.S1.mem 0 8 8 == .retAddr && writesWithin w214.S1 [(0, 8, 16)] &&
    w214.S1.regions == [232, 24]) = true := by
  decide +kernel

theorem w218_ok : (csOk w218.S0 && keeps w218.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12,
    .r13, .r14, .r15] && w218.S0.reg .rax == some (.load 3 16 8) && w218.S0.reg .rsp == some (.ptr 0 16) &&
    w218.S0.vreg .mm7 == some tV &&
    loadSym w218.S0.mem 2 8 8 == .load 0 128 8 && loadSym w218.S0.mem 2 0 8 == .load 0 120 8 &&
    loadSym w218.S0.mem 2 16 8 == .load 0 136 8 && writesWithin w218.S0 [(2, 0, 24)] &&
    w218.S0.regions == [232, 16, 24, 24, 72] &&
    keeps w218.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w218.S1.reg .rax == some (.load 0 40 8) &&
    w218.S1.reg .rbx == some (.load 0 168 8) && w218.S1.reg .rcx == some (.load 0 48 8) &&
    w218.S1.reg .rbp == some (.load 0 208 8) && w218.S1.reg .rsp == some (.ptr 0 224) &&
    w218.S1.reg .r12 == some (.load 0 176 8) && w218.S1.reg .r13 == some (.load 0 184 8) &&
    w218.S1.reg .r14 == some (.load 0 192 8) && w218.S1.reg .r15 == some (.load 0 200 8) &&
    loadSym w218.S1.mem 4 64 8 == .load 0 40 8 && loadSym w218.S1.mem 4 56 8 == .load 0 32 8 &&
    loadSym w218.S1.mem 4 48 8 == .load 0 24 8 && loadSym w218.S1.mem 4 40 8 == .load 0 136 8 &&
    loadSym w218.S1.mem 4 32 8 == .load 0 128 8 && loadSym w218.S1.mem 4 24 8 == .load 0 120 8 &&
    loadSym w218.S1.mem 4 16 8 == .load 3 16 8 && loadSym w218.S1.mem 4 8 8 == .load 3 8 8 &&
    loadSym w218.S1.mem 4 0 8 == .load 3 0 8 && loadSym w218.S1.mem 2 8 8 == .load 0 128 8 &&
    loadSym w218.S1.mem 2 0 8 == .load 0 120 8 && loadSym w218.S1.mem 2 16 8 == .load 0 136 8 &&
    loadSym w218.S1.mem 0 216 8 == .load 0 216 8 &&
    writesWithin w218.S1 [(2, 0, 24), (4, 0, 72)] && w218.S1.regions == [232, 16, 24, 24, 72]) = true := by
  decide +kernel

theorem w32_d : (divState .W64 .r9 w32.S0).isSome = true := by decide +kernel
theorem w39_d : (divState .W64 .r9 w39.S0).isSome = true := by decide +kernel
theorem div_dx : (w32.S0.getR (.low .rdx .W64) == some (.lit 0) &&
    w32.S0.getR (.low .r9 .W64) == some (.load 0 56 8) && w39.S0.getR (.low .rdx .W64) == some (.lit 0) &&
    w39.S0.getR (.low .r9 .W64) == some (.load 0 56 8)) = true := by
  decide +kernel

/-- The exit's pops: the saves at region offsets 168 to 208. -/
def pops : List (Reg64 × Nat) := [(.rbx, 168), (.r12, 176), (.r13, 184), (.r14, 192), (.r15, 200), (.rbp, 208)]

theorem w218_pops : X86.popsOk w218.S1 0 pops = true := by decide +kernel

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

/-- `w64`'s leaves: the next element, the next chunk (RAX up by one, the cursors moved), the sums' end (the point's
length copy at 0 rewritten from its header at 24). -/
theorem w64_ok : (prods w64.S0 && keeps w64.S0 [.rax, .rsi, .rdi, .r8, .r9] && w64.S0.mem == [] &&
    prods w64.S1 && curs w64.S1 && w64.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w64.S1.mem == [] &&
    prods w64.S2 && loadSym w64.S2.mem 0 16 8 == .load 0 40 8 && writesWithin w64.S2 [(0, 16, 24)]) = true := by
  decide +kernel

end

end X86.Pilot.PSumWalks
