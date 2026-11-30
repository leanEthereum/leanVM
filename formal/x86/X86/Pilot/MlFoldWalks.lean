module

public import X86.Pilot.MlFoldMul
public import X86.Code.F.Multilinear_fold
public meta import X86.Code.F.Multilinear_fold
public meta import X86.Sym
public meta import X86.Sym.Facts
public import X86.Sym.Div
public import X86.Spec.CallFrame
public meta import X86.Sym.Div
public meta import X86.Pilot.MlFoldMul

/-!
# `multilinear::fold`: the walks

`fold(table, width, challenge)` (`crates/stable_prover/primitives/src/multilinear.rs`): `out` in RDI, `table` in RSI
(`n` elements of 16 bytes, RDX), `width` in RCX, the challenge's words in R8 and R9. Region 0 is the frame, 144 bytes
below the return address and that address (a callee's return slot at 0): the cap, pointer and length of the vector
at 8, 16, 24, `width` at 32, `out` at 40, `32 width` at 48, the saves from 96. The cuts: 29 (the block's pointer in R8),
48 (after the `DIV`), 52 (the return), 93 (the outer loop's head) and 109 (the inner loop's head). The challenge
lives in XMM5 and XMM6 from 71 on, `G_SPILL` in XMM7 from 82 on (an aligned load of the constant pool, region 1
of `S48`).
-/

namespace X86.Pilot.MlFold

open X86.Sym X86.Code.F.Multilinear_fold
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The constant pool's `G_SPILL`. -/
def tL : Label := ".LCPI298_0"

/-- The entry: the frame, RSP at the return address. -/
def SE : SState := init [152] [(.rsp, .ptr 0 144)]
/-- Back from `malloc`, at 29 and after a `DIV`: the frame. -/
def SB : SState := init [152] [(.rsp, .ptr 0 8)]
/-- At 48: the frame, `G_SPILL` (region 1, 16-byte aligned, its words). -/
def S48 : SState := ((init [152, 16] [(.rsp, .ptr 0 8)] [(tL, 1)]).withAlign 1 4).withKnownList
  [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]
/-- At 52: the frame, `out` (region 1). -/
def SR : SState := (init [152, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 40 8) 1 0
/-- At 93: the frame; the challenge in XMM5 and XMM6, `G_SPILL` in XMM7. -/
def SO : SState := (((init [152] [(.rsp, .ptr 0 8)]).setVReg .mm5 (some cV)).setVReg .mm6 (some c2V)).setVReg .mm7
  (some tV)
def loS : Sym := .bin .add .W64 (.reg .r12) (.reg .rdx)
def hiS : Sym := .bin .add .W64 (.reg .r13) (.reg .rdx)
def outS : Sym := .bin .add .W64 (.reg .rax) (.reg .rdx)
/-- At 109: the frame, `lo` (1), `hi` (2) and the output's element (3), each 8 below its address. -/
def SI : SState := ((((((init [152, 16, 16, 16] [(.rsp, .ptr 0 8)]).withAlias loS 1 8).withAlias hiS 2 8).withAlias
  outS 3 8).setVReg .mm5 (some cV)).setVReg .mm6 (some c2V)).setVReg .mm7 (some tV)

sym_walk wE := run code jumps [29] 0 SE
sym_walk wB := run code jumps [29] 21 SB
sym_walk wJ := run code jumps [42, 47] 29 SB
sym_walk wL := run code jumps [52, 93] 48 S48
sym_walk wR := run code jumps [] 52 SR
sym_walk wO := run code jumps [109, 52, 93] 93 SO
sym_walk wI := run code jumps [109, 52, 93] 109 SI

/-- After the 64-bit `DIV`, at 43. -/
def S43 : SState := (divState .W64 .r14 (leafState (run code jumps [42, 47] 29 SB) 2 SB)).getD SB
/-- After the 32-bit `DIV`, at 48. -/
def S47 : SState := (divState .W32 .r14 (leafState (run code jumps [42, 47] 29 SB) 1 SB)).getD SB

sym_walk wJ43 := run code jumps [48] 43 S43

theorem lJ2 : leafState (run code jumps [42, 47] 29 SB) 2 SB = wJ.S2 := by rw [wJ]; rfl
theorem lJ1 : leafState (run code jumps [42, 47] 29 SB) 1 SB = wJ.S1 := by rw [wJ]; rfl

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The caller's words in the frame: `width`, `out`, the saves, the return address. -/
def wsSyms : List (Nat × Sym) := [(32, .reg .rcx), (40, .reg .rdi), (96, .reg .rbx), (104, .reg .r12),
  (112, .reg .r13), (120, .reg .r14), (128, .reg .r15), (136, .reg .rbp), (144, .load 0 144 8)]

/-- The entry's writes leave the caller's words. -/
def wsOk (S : SState) : Bool := wsSyms.all fun p => loadSym S.mem 0 p.1 8 == p.2

def halfS : Sym := .bin .shr .W64 (.reg .rdx) (.lit 1)

theorem wE_ok : (keeps wE.S0 [.rcx] && wE.S0.reg .rbp == some (.reg .r9) && wE.S0.reg .rsp == some (.ptr 0 8) &&
    wE.S0.reg .r8 == some (.lit 8) && wE.S0.reg .r11 == some halfS && wE.S0.reg .r12 == some (.reg .rsi) &&
    wE.S0.reg .r13 == some (.reg .r8) && wE.S0.reg .r15 == some (.reg .rdx) && wsOk wE.S0 &&
    writesWithin wE.S0 [(0, 32, 48), (0, 96, 144)] && wE.S0.regions == [152] &&
    wE.S1.reg .rbx == some halfS && wE.S1.reg .rdi == some (.bin .shl .W64 halfS (.lit 4)) &&
    wE.S1.reg .rbp == some (.reg .r9) && wE.S1.reg .rsp == some (.ptr 0 0) && wE.S1.reg .r12 == some (.reg .rsi) &&
    wE.S1.reg .r13 == some (.reg .r8) && wE.S1.reg .r15 == some (.reg .rdx) && wsOk wE.S1 &&
    writesWithin wE.S1 [(0, 0, 8), (0, 32, 48), (0, 96, 144)] && wE.S1.regions == [152]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S1 [.rbx, .rbp, .r12, .r13, .r15] && wB.S1.reg .rcx == some (.load 0 32 8) &&
    wB.S1.reg .rsp == some (.ptr 0 8) && wB.S1.reg .r8 == some (.reg .rax) && wB.S1.reg .r11 == some (.reg .rbx) &&
    wB.S1.mem == []) = true := by
  decide +kernel

theorem wJ_ok : (keeps wJ.S1 [.rcx, .rbp, .r8, .r11, .r12, .r13, .r15] && wJ.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym wJ.S1.mem 0 8 8 == .reg .r11 && loadSym wJ.S1.mem 0 16 8 == .reg .r8 &&
    loadSym wJ.S1.mem 0 24 8 == .lit 0 &&
    writesWithin wJ.S1 [(0, 8, 32)] &&
    keeps wJ.S2 [.rcx, .rbp, .r8, .r11, .r12, .r13, .r15] && wJ.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym wJ.S2.mem 0 8 8 == .reg .r11 && loadSym wJ.S2.mem 0 16 8 == .reg .r8 &&
    loadSym wJ.S2.mem 0 24 8 == .lit 0 &&
    writesWithin wJ.S2 [(0, 8, 32)] && wJ.S2.regions == [152] && wJ.S1.regions == [152]) = true := by
  decide +kernel

theorem wJ_d64 : (divState .W64 .r14 wJ.S2).isSome = true := by decide +kernel
theorem wJ_d32 : (divState .W32 .r14 wJ.S1).isSome = true := by decide +kernel
theorem wJ_dx : (wJ.S1.getR (.low .rdx .W32) == some (.lit 0) && wJ.S2.getR (.low .rdx .W64) == some (.lit 0) &&
    wJ.S1.reg .r14 == some (.bin .add .W64 (.reg .rcx) (.reg .rcx)) &&
    wJ.S2.reg .r14 == some (.bin .add .W64 (.reg .rcx) (.reg .rcx))) = true := by decide +kernel

def twoW : Sym := .bin .add .W64 (.reg .rcx) (.reg .rcx)

theorem wJ43_ok : (keeps wJ43.S0 [.rcx, .rbp, .r8, .r11, .r12, .r13, .r15] && wJ43.S0.reg .r14 == some twoW &&
    wJ43.S0.reg .rdx == some (.bin .umod .W64 (.reg .r15) twoW) && wJ43.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym wJ43.S0.mem 0 8 8 == .reg .r11 && loadSym wJ43.S0.mem 0 16 8 == .reg .r8 &&
    loadSym wJ43.S0.mem 0 24 8 == .lit 0 && writesWithin wJ43.S0 [(0, 8, 32)] && wJ43.S0.regions == [152]) = true := by
  decide +kernel

theorem s47_ok : (keeps S47 [.rcx, .rbp, .r8, .r11, .r12, .r13, .r15] && S47.reg .r14 == some twoW &&
    S47.reg .rdx == some (.bin .umod .W32 (.un .trunc .W32 (.reg .r15)) twoW) && S47.reg .rsp == some (.ptr 0 8) &&
    loadSym S47.mem 0 8 8 == .reg .r11 && loadSym S47.mem 0 16 8 == .reg .r8 &&
    loadSym S47.mem 0 24 8 == .lit 0 && writesWithin S47 [(0, 8, 32)] && S47.regions == [152]) = true := by
  decide +kernel

def remS : Sym := .bin .sub .W64 (.reg .r15) (.reg .rdx)
def c5V : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.reg .r13) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg .rbp) (.lit 0) (.lit 0) (.lit 0))
def c6V : VSym := .bin .xor .W128 c5V (.lanes4 (.reg .rbp) (.lit 0) (.lit 0) (.lit 0))

theorem wL_ok : (wL.S1.reg .rax == some (.bin .shl .W64 (.reg .rcx) (.lit 5)) &&
    wL.S1.reg .rbx == some (.un .neg .W64 (.reg .rcx)) && wL.S1.reg .rsi == some (.lit 0) &&
    wL.S1.reg .rsp == some (.ptr 0 8) &&
    wL.S1.reg .r13 == some (.bin .add .W64 (.reg .r12) (.bin .shl .W64 (.reg .rcx) (.lit 4))) &&
    wL.S1.reg .r15 == some remS && keeps wL.S1 [.rcx, .r8, .r11, .r12, .r14] &&
    wL.S1.vreg .mm5 == some c5V && wL.S1.vreg .mm6 == some c6V && wL.S1.vreg .mm7 == some tV &&
    loadSym wL.S1.mem 0 48 8 == .bin .shl .W64 (.reg .rcx) (.lit 5) && writesWithin wL.S1 [(0, 48, 56)] &&
    wL.S1.regions == [152, 16] && wL.S2.reg .rsp == some (.ptr 0 8) && wL.S2.mem == [] &&
    wL.S2.regions == [152, 16]) = true := by
  decide +kernel

theorem wR_ok : (wR.S0.reg .rsp == some (.ptr 0 152) &&
    popsOk wR.S0 0 [(.rbx, 96), (.r12, 104), (.r13, 112), (.r14, 120), (.r15, 128), (.rbp, 136)] &&
    loadSym wR.S0.mem 1 0 8 == .load 0 8 8 && loadSym wR.S0.mem 1 8 8 == .load 0 16 8 &&
    loadSym wR.S0.mem 1 16 8 == .load 0 24 8 && writesWithin wR.S0 [(1, 0, 24)] && wR.S0.regions == [152, 24]) =
    true := by
  decide +kernel

theorem wO_ok : (wO.S1.reg .rax == some (.load 0 48 8) && wO.S1.reg .rsp == some (.ptr 0 8) &&
    wO.S1.reg .r12 == some (.bin .add .W64 (.load 0 48 8) (.reg .r12)) &&
    wO.S1.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.reg .r13)) &&
    wO.S1.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .r14)) &&
    keeps wO.S1 [.rbx, .rcx, .rsi, .r8, .r11, .r14] && wO.S1.vreg .mm5 == some cV && wO.S1.vreg .mm6 == some c2V &&
    wO.S1.vreg .mm7 == some tV && loadSym wO.S1.mem 0 24 8 == .reg .rsi && writesWithin wO.S1 [(0, 24, 32)] &&
    wO.S1.regions == [152] &&
    wO.S2.reg .rax == some (.bin .add .W64 (.reg .r8) (.bin .shl .W64 (.reg .rsi) (.lit 4))) &&
    wO.S2.reg .rdx == some (.lit 8) && wO.S2.reg .rdi == some (.lit 0) && wO.S2.reg .rbp == some (.reg .r14) &&
    wO.S2.reg .rsp == some (.ptr 0 8) && wO.S2.reg .r14 == some (.reg .r8) &&
    keeps wO.S2 [.rbx, .rcx, .rsi, .r8, .r11, .r12, .r13, .r15] && wO.S2.vreg .mm5 == some cV &&
    wO.S2.vreg .mm6 == some c2V && wO.S2.vreg .mm7 == some tV && wO.S2.mem == []) = true := by
  decide +kernel

/-- `rsi - (rdi - 1)`, the length after a row. -/
def lenS : Sym := .bin .sub .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdi) (.lit 1))

/-- A turn's two stores: `lo` plus the product. -/
def iStores (S : SState) : Bool :=
  loadSym S.mem 3 0 8 == .bin .xor .W64 (.vlane RV 0) (.load 1 0 8) &&
    loadSym S.mem 3 8 8 == .bin .xor .W64 (.vlane RV 1) (.load 1 8 8)

theorem wI_ok : (iStores wI.S0 && writesWithin wI.S0 [(3, 0, 16)] && wI.S0.regions == [152, 16, 16, 16] &&
    wI.S0.reg .rdx == some (.bin .add .W64 (.lit 16) (.reg .rdx)) &&
    wI.S0.reg .rdi == some (.bin .sub .W64 (.reg .rdi) (.lit 1)) && wI.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wI.S0 [.rax, .rbx, .rcx, .rsi, .rbp, .r11, .r12, .r13, .r14, .r15] && wI.S0.vreg .mm5 == some cV &&
    wI.S0.vreg .mm6 == some c2V && wI.S0.vreg .mm7 == some tV &&
    iStores wI.S1 && writesWithin wI.S1 [(0, 24, 32), (3, 0, 16)] && wI.S1.regions == [152, 16, 16, 16] &&
    wI.S1.reg .rax == some (.load 0 48 8) && wI.S1.reg .rcx == some (.load 0 32 8) && wI.S1.reg .rsi == some lenS &&
    wI.S1.reg .rsp == some (.ptr 0 8) && wI.S1.reg .r8 == some (.reg .r14) &&
    wI.S1.reg .r12 == some (.bin .add .W64 (.load 0 48 8) (.reg .r12)) &&
    wI.S1.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.reg .r13)) && wI.S1.reg .r14 == some (.reg .rbp) &&
    wI.S1.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && keeps wI.S1 [.rbx, .r11] &&
    wI.S1.vreg .mm5 == some cV && wI.S1.vreg .mm6 == some c2V && wI.S1.vreg .mm7 == some tV &&
    loadSym wI.S1.mem 0 24 8 == lenS) = true := by
  decide +kernel

theorem wI_l24 : loadSym wI.S0.mem 0 24 8 = .load 0 24 8 := by decide +kernel

end

end X86.Pilot.MlFold
