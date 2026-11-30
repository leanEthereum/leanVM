module

public import X86.Spec.CallStep
public import X86.Code.F.Multilinear_stack_offsets_1bbfae70
public meta import X86.Code.F.Multilinear_stack_offsets_1bbfae70
public meta import X86.Sym

/-!
# `multilinear::stack_offsets`: the walks

Region 0 is the frame, 72 bytes from the callee's return address to the caller's. `wA`: the entry to `vec![0; n]`'s
call. `wB`: back from it, to the passes' head (44, `n = 0`) or to the first size's read (14). `wC`: the first size, to
the head (`n = 1`) or the maximum's loop (21). `wM`: a turn of that loop (`sizes[i + 1]` region 1), back or to the head.
`wH`: the head (`out` region 1): the next level, the return, or the scan's body (47). `wI`: the body, the size region 1
and the offset's slot region 2: back to the head, the bounds check's `ud2`, or the store and back.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Code.F.Multilinear_stack_offsets_1bbfae70

@[expose] public section

def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [14, 21, 44, 47]

/-- `sizes[i]`'s address for `i` in RDX. -/
def elS : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rdx) (.lit 8))
/-- The slot `offsets[j]` for `j` in R10. -/
def slotS : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r10) (.lit 8))
/-- The end of `sizes`. -/
def endS : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r15) (.lit 8))
/-- The running maximum after `sizes[i + 1]`. -/
def mxS : Sym := .ite (.and (.not (.cmp .ult .W64 (.reg .rax) (.load 1 8 8)))
  (.not (.cmp .eq .W64 (.reg .rax) (.load 1 8 8)))) (.reg .rax) (.load 1 8 8)
/-- `log2_ceil(total)` for `total` in RCX. -/
def logS : Sym := .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.ite (.not (.cmp .ult .W64 (.reg .rcx) (.lit 1)))
  (.bin .sub .W64 (.reg .rcx) (.lit 1)) (.lit 0)))

def SA : SState := init [72] [(.rsp, .ptr 0 64)]
def SB : SState := init [72] [(.rsp, .ptr 0 8)]
def SC : SState := (init [72, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
def SM : SState := (init [72, 16] [(.rsp, .ptr 0 8)]).withAlias elS 1 0
def SH : SState := init [72, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def SI : SState := (init [72, 8, 8] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wA := run code jumps cuts 0 SA
sym_walk wB := run code jumps cuts 12 SB
sym_walk wC := run code jumps cuts 14 SC
sym_walk wM := run code jumps cuts 21 SM
sym_walk wH := run code jumps cuts 44 SH
sym_walk wI := run code jumps cuts 47 SI

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 8) && wA.S0.reg .rsi == some (.reg .rdx) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r14 == some (.reg .rsi) &&
    wA.S0.reg .r15 == some (.reg .rdx) && keeps wA.S0 [.rbp, .r12, .r13] && loadSym wA.S0.mem 0 32 8 == .reg .rbx &&
    loadSym wA.S0.mem 0 40 8 == .reg .r12 && loadSym wA.S0.mem 0 48 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 56 8 == .reg .r15 && loadSym wA.S0.mem 0 64 8 == .load 0 64 8 &&
    writesWithin wA.S0 [(0, 0, 8), (0, 32, 64)] && wA.S0.regions == [72]) = true := by decide +kernel

/-- The registers at the head, first entered, the first level `lv` in RAX. -/
def atH (S : SState) (lv : Sym) : Bool :=
  S.reg .rax == some lv && S.reg .rcx == some (.lit 0) && S.reg .rdx == some endS &&
    S.reg .rsi == some (.load 0 16 8) && S.reg .rdi == some (.load 0 24 8) && S.reg .rsp == some (.ptr 0 8) &&
    S.reg .r8 == some (.lit 1) && S.reg .r9 == some (.bin .shl .W64 (.lit 1) lv) && S.reg .r10 == some (.lit 0) &&
    S.reg .r12 == some (.reg .r14) && keeps S [.rbx, .rbp, .r13, .r14] && writesWithin S []

theorem wB0_ok : (wB.S0.reg .rax == some (.lit 0) && wB.S0.reg .rcx == some (.lit 0) && wB.S0.reg .rdx == some endS &&
    wB.S0.reg .rsi == some (.load 0 16 8) && wB.S0.reg .rdi == some (.load 0 24 8) &&
    wB.S0.reg .rsp == some (.ptr 0 8) && wB.S0.reg .r8 == some (.lit 1) && wB.S0.reg .r9 == some (.lit 1) &&
    wB.S0.reg .r10 == some (.lit 0) && wB.S0.reg .r12 == some (.reg .r14) && keeps wB.S0 [.rbx, .rbp, .r13, .r14] &&
    writesWithin wB.S0 []) = true := by decide +kernel

theorem wB1_ok : (wB.S1.reg .rsp == some (.ptr 0 8) && keeps wB.S1 [.rbx, .rbp, .r13, .r14, .r15] &&
    writesWithin wB.S1 []) = true := by decide +kernel

theorem wC0_ok : atH wC.S0 (.load 1 0 8) = true := by decide +kernel

theorem wC1_ok : (wC.S1.reg .rax == some (.load 1 0 8) && wC.S1.reg .rcx == some (.bin .shr .W64
    (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .r15) (.lit 8))) (.lit 3)) &&
    wC.S1.reg .rdx == some (.lit 0) && wC.S1.reg .rsp == some (.ptr 0 8) &&
    keeps wC.S1 [.rbx, .rbp, .r13, .r14, .r15] && writesWithin wC.S1 []) = true := by decide +kernel

theorem wM0_ok : (wM.S0.reg .rax == some mxS && wM.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    wM.S0.reg .rsp == some (.ptr 0 8) && keeps wM.S0 [.rcx, .rbx, .rbp, .r13, .r14, .r15] &&
    writesWithin wM.S0 []) = true := by decide +kernel

theorem wM1_ok : atH wM.S1 mxS = true := by decide +kernel

theorem wH0_ok : (wH.S0.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) && wH.S0.reg .rbx == some (.ptr 1 0) &&
    wH.S0.reg .rsp == some (.ptr 0 8) &&
    wH.S0.reg .r9 == some (.bin .shl .W64 (.reg .r8) (.bin .sub .W64 (.reg .rax) (.lit 1))) &&
    wH.S0.reg .r10 == some (.lit 0) && wH.S0.reg .r12 == some (.reg .r14) &&
    keeps wH.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r13, .r14] && writesWithin wH.S0 []) = true := by decide +kernel

theorem wH1_ok : (wH.S1.reg .rsp == some (.ptr 0 72) &&
    popsOk wH.S1 0 [(.rbx, 32), (.r12, 40), (.r14, 48), (.r15, 56)] && keeps wH.S1 [.rbp, .r13] &&
    loadSym wH.S1.mem 1 0 8 == .load 0 8 8 && loadSym wH.S1.mem 1 8 8 == .load 0 16 8 &&
    loadSym wH.S1.mem 1 16 8 == .load 0 24 8 && loadSym wH.S1.mem 1 24 8 == logS &&
    writesWithin wH.S1 [(1, 0, 32)] && wH.S1.regions == [72, 32]) = true := by decide +kernel

theorem wH2_ok : (wH.S2.reg .rbx == some (.ptr 1 0) && wH.S2.reg .rsp == some (.ptr 0 8) &&
    keeps wH.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14] &&
    writesWithin wH.S2 []) = true := by
  decide +kernel

theorem wI0_ok : (wI.S0.reg .rsp == some (.ptr 0 8) && wI.S0.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) &&
    wI.S0.reg .r12 == some (.ptr 1 8) && keeps wI.S0 [.rax, .rcx, .rdx, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r13, .r14] &&
    writesWithin wI.S0 []) = true := by decide +kernel

theorem wI2_ok : (wI.S2.reg .rcx == some (.bin .add .W64 (.reg .r9) (.reg .rcx)) &&
    wI.S2.reg .rsp == some (.ptr 0 8) && wI.S2.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) &&
    wI.S2.reg .r12 == some (.ptr 1 8) &&
    keeps wI.S2 [.rax, .rdx, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r13, .r14] && loadSym wI.S2.mem 2 0 8 == .reg .rcx &&
    writesWithin wI.S2 [(2, 0, 8)] && wI.S2.regions == [72, 8, 8]) = true := by decide +kernel

end

end X86.Pilot.Mso
