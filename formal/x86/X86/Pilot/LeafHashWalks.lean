module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Code.F.Hash_d0f4fd82
public meta import X86.Code.F.Hash_d0f4fd82
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# The walks of `LeafHasher::hash`

Cuts at the two divisions (35, 39) and the copy loop's head (51). Region 0 is the stack: 136 bytes up to the return
address's end (`from_elem`'s return address at 0), RSP at its offset in each walk; region 1 `self` at the entry. The
walks across the divisions continue in one environment (`wD1`, `wD2`, from `divState` of the leaf before).
-/

namespace X86.Pilot.LeafHashWalks

open X86.Sym X86.Code.F.Hash_d0f4fd82

@[expose] public section

def cuts : List Nat := [35, 39, 51]

def SE : SState := init [136, 216] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]
def S8 : SState := init [136] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wA := run code jumps cuts 24 S8
/-- From the first division. -/
def SD1 : SState := (divState .W64 .rbp (leafState (run code jumps cuts 24 S8) 2 S8)).getD S8
sym_walk wD1 := run code jumps cuts 36 SD1
/-- From the second. -/
def SD2 : SState := (divState .W64 .r13 (leafState (run code jumps cuts 36 SD1) 0 S8)).getD S8
sym_walk wD2 := run code jumps cuts 40 SD2
sym_walk wL := run code jumps cuts 51 S8
sym_walk wM := run code jumps cuts 57 S8
sym_walk wX := run code jumps cuts 71 S8

theorem wE_ok : (wE.S1.reg .rsp == some (.ptr 0 0) && wE.S1.reg .rbx == some (.reg .r8) &&
    wE.S1.reg .rsi == some (.bin .mul .W64 (.load 1 208 8) (.reg .r8)) && wE.S1.reg .rdi == some (.ptr 0 56) &&
    wE.S1.reg .rbp == some (.load 1 208 8) && wE.S1.reg .r12 == some (.reg .rsi) &&
    wE.S1.reg .r13 == some (.load 1 200 8) && wE.S1.reg .r14 == some (.reg .rcx) &&
    wE.S1.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 3)) && loadSym wE.S1.mem 0 0 8 == .retAddr &&
    loadSym wE.S1.mem 0 48 8 == .ptr 1 0 && loadSym wE.S1.mem 0 80 8 == .reg .rbx &&
    loadSym wE.S1.mem 0 88 8 == .reg .r12 && loadSym wE.S1.mem 0 96 8 == .reg .r13 &&
    loadSym wE.S1.mem 0 104 8 == .reg .r14 && loadSym wE.S1.mem 0 112 8 == .reg .r15 &&
    loadSym wE.S1.mem 0 120 8 == .reg .rbp && writesWithin wE.S1 [(0, 0, 8), (0, 48, 56), (0, 80, 128)] &&
    wE.S1.regions == [136, 216]) = true := by
  decide +kernel

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The frame words a state leaves as they were. -/
def unch (S : SState) (os : List Nat) : Bool := os.all fun o => loadSym S.mem 0 o 8 == .load 0 o 8

/-- The leaves' count: `len / image` and `8 w / row_bytes`, their minimum. -/
def q1S : Sym := .bin .udiv .W64 (.load 0 72 8) (.reg .rbp)
def q2S : Sym := .bin .udiv .W64 (.reg .r15) (.reg .r13)
def minS : Sym := .ite (.cmp .ult .W64 q1S q2S) q1S q2S

theorem wA_ok : (keeps wA.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wA.S2.reg .rax == some (.load 0 72 8) &&
    wA.S2.getR (.low .rdx .W64) == some (.lit 0) && wA.S2.reg .rsp == some (.ptr 0 8) &&
    writesWithin wA.S2 [(0, 16, 48)] && wA.S2.regions == [136]) = true := by
  decide +kernel
theorem wA_d : (divState .W64 .rbp wA.S2).isSome = true := by decide +kernel
theorem lA2 : leafState (run code jumps cuts 24 S8) 2 S8 = wA.S2 := by rw [wA]; rfl

theorem wD1_ok : (wD1.S0.getR (.low .rdx .W64) == some (.lit 0) && keeps wD1.S0 [.r13]) = true := by
  decide +kernel
theorem wD1_d : (divState .W64 .r13 wD1.S0).isSome = true := by decide +kernel
theorem lD1 : leafState (run code jumps cuts 36 SD1) 0 S8 = wD1.S0 := by rw [wD1]; rfl

theorem wD2_ok : (keeps wD2.S0 [.rbp, .r12, .r13, .r14] && wD2.S0.reg .rbx == some (.load 0 64 8) &&
    wD2.S0.reg .rcx == some (.load 0 48 8) && wD2.S0.reg .rdx == some (.reg .rbp) &&
    wD2.S0.reg .rsi == some (.load 0 72 8) && wD2.S0.reg .rdi == some (.load 0 64 8) &&
    wD2.S0.reg .rsp == some (.ptr 0 0) && wD2.S0.reg .r8 == some (.reg .r14) &&
    wD2.S0.reg .r9 == some (.bin .shl .W64 (.reg .rbx) (.lit 5)) && loadSym wD2.S0.mem 0 0 8 == .retAddr &&
    loadSym wD2.S0.mem 0 16 8 == .load 0 64 8 && loadSym wD2.S0.mem 0 24 8 == .load 0 72 8 &&
    loadSym wD2.S0.mem 0 32 8 == .reg .r14 && loadSym wD2.S0.mem 0 40 8 == .reg .rbx &&
    writesWithin wD2.S0 [(0, 0, 8), (0, 16, 48)] && wD2.S0.regions == [136] && unch wD2.S0 [48, 56] &&
    keeps wD2.S2 [.rbp, .r12, .r13] && wD2.S2.reg .rbx == some (.lit 0) && wD2.S2.reg .rsp == some (.ptr 0 8) &&
    wD2.S2.reg .r14 == some (.bin .add .W64 (.load 0 64 8) (.bin .sub .W64 (.reg .rbp) (.reg .r13))) &&
    wD2.S2.reg .r15 == some minS && loadSym wD2.S2.mem 0 16 8 == .load 0 64 8 &&
    loadSym wD2.S2.mem 0 24 8 == .load 0 72 8 && loadSym wD2.S2.mem 0 32 8 == .reg .r14 &&
    loadSym wD2.S2.mem 0 40 8 == .reg .rbx && writesWithin wD2.S2 [(0, 16, 48)] && wD2.S2.regions == [136] &&
    unch wD2.S2 [48, 56]) = true := by
  decide +kernel

theorem wL_ok : (keeps wL.S0 [.rbp, .r12, .r13, .r14, .r15] &&
    wL.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    wL.S0.reg .rdx == some (.reg .r13) && wL.S0.reg .rsi == some (.reg .r12) && wL.S0.reg .rdi == some (.reg .r14) &&
    wL.S0.reg .rsp == some (.ptr 0 0) && writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [136] &&
    unch wL.S0 [16, 24, 32, 40, 48, 56]) = true := by
  decide +kernel

theorem wM_ok : (keeps wM.S0 [.rbx, .rbp, .r13, .r15] && wM.S0.reg .rsp == some (.ptr 0 8) &&
    wM.S0.reg .r12 == some (.bin .add .W64 (.reg .r13) (.reg .r12)) &&
    wM.S0.reg .r14 == some (.bin .add .W64 (.reg .rbp) (.reg .r14)) && wM.S0.mem == [] &&
    wM.S0.regions == [136] &&
    keeps wM.S1 [.rbp, .r13, .r15] && wM.S1.reg .rbx == some (.load 0 16 8) &&
    wM.S1.reg .rcx == some (.load 0 48 8) && wM.S1.reg .rdx == some (.reg .rbp) &&
    wM.S1.reg .rsi == some (.load 0 24 8) && wM.S1.reg .rdi == some (.load 0 16 8) &&
    wM.S1.reg .rsp == some (.ptr 0 0) && wM.S1.reg .r8 == some (.load 0 32 8) &&
    wM.S1.reg .r9 == some (.bin .shl .W64 (.load 0 40 8) (.lit 5)) && writesWithin wM.S1 [(0, 0, 8)] &&
    wM.S1.regions == [136] && unch wM.S1 [16, 24, 32, 40, 48, 56]) = true := by
  decide +kernel

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 136) && popsOk wX.S0 0 pops && wX.S0.mem == [] &&
    wX.S1.reg .rsp == some (.ptr 0 128) && popsOk wX.S1 0 pops && wX.S1.reg .rdi == some (.reg .rbx) &&
    wX.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.LeafHashWalks
