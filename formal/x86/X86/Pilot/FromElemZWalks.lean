module

public import X86.Pilot.RustAllocKit
public import X86.Code.F.From_elem_454346b3
public meta import X86.Code.F.From_elem_454346b3
public meta import X86.Sym

/-!
# Walks of `<F128Unreduced as SpecFromElem>::from_elem`

The frame from the callee's return address up is region 0 (pushes at 32 and 40, the return address at 48), `out`
region 1. `wA` runs to `__rust_alloc` or the return of `n = 0`, `wB` from its return to the zero-fill loop's head (YMM0
zeroed), `wL` one turn of the loop (the slot a region of its own at RAX, YMM0 known zero).
-/

namespace X86.Pilot.FromElemZ

open X86.Sym X86.Code.F.From_elem_454346b3

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- YMM0 zero. -/
def z4 : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)

def SA : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
def SB : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def SL : SState :=
  ((init [56, 24, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias (.reg .rax) 2 0).setVReg .mm0 (some z4)

sym_walk wA := run code jumps [38] 0 SA
sym_walk wB := run code jumps [38] 23 SB
sym_walk wL := run code jumps [38] 38 SL

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- `32 n` as the binary computes it, and its overflow test (`n >> 59 != 0` or `32 n > isize::MAX - 15`). -/
def s32 : Sym := .bin .shl .W64 (.reg .rsi) (.lit 5)
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775792) (.ite (.and
    (.not (.cmp .ult .W64 s32 (.lit 9223372036854775792))) (.not (.cmp .eq .W64 s32 (.lit 9223372036854775792))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.reg .rsi) (.lit 59))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rsi) (.lit 59)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 56) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 16 && loadSym wA.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 8, 48), (1, 0, 24)] && wA.S0.regions == [56, 24] &&
    wA.S2.reg .rdi == some s32 && wA.S2.reg .rsi == some (.lit 16) && wA.S2.reg .rsp == some (.ptr 0 0) &&
    wA.S2.reg .rbx == some (.ptr 1 0) && wA.S2.reg .r14 == some (.reg .rsi) &&
    kept4.all (fun q => wA.S2.reg q == some (.reg q)) && loadSym wA.S2.mem 0 32 8 == .reg .rbx &&
    loadSym wA.S2.mem 0 40 8 == .reg .r14 && loadSym wA.S2.mem 0 48 8 == .load 0 48 8 &&
    writesWithin wA.S2 [(0, 0, 48)] && wA.S2.regions == [56, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S2.reg .rsp == some (.ptr 0 8) && wB.S2.reg .rbx == some (.ptr 1 0) &&
    wB.S2.reg .rcx == some (.lit 0) && wB.S2.reg .rax == some (.reg .rax) && wB.S2.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wB.S2.reg q == some (.reg q)) && wB.S2.vreg .mm0 == some z4 &&
    loadSym wB.S2.mem 0 8 8 == .reg .r14 && loadSym wB.S2.mem 0 16 8 == .reg .rax &&
    loadSym wB.S2.mem 0 24 8 == .lit 0 && writesWithin wB.S2 [(0, 8, 32)] &&
    wB.S2.regions == [56, 24]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rsp == some (.ptr 0 8) && wL.S0.reg .rbx == some (.ptr 1 0) &&
    wL.S0.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    wL.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && wL.S0.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wL.S0.reg q == some (.reg q)) && wL.S0.vreg .mm0 == some z4 &&
    [0, 8, 16, 24].all (fun o => loadSym wL.S0.mem 2 o 8 == .lit 0) && writesWithin wL.S0 [(2, 0, 32)] &&
    wL.S0.regions == [56, 24, 32] &&
    wL.S1.reg .rsp == some (.ptr 0 56) && popsOk wL.S1 0 [(.rbx, 32), (.r14, 40)] &&
    loadSym wL.S1.mem 1 0 8 == .load 0 8 8 && loadSym wL.S1.mem 1 8 8 == .load 0 16 8 &&
    loadSym wL.S1.mem 1 16 8 == .reg .r14 && [0, 8, 16, 24].all (fun o => loadSym wL.S1.mem 2 o 8 == .lit 0) &&
    writesWithin wL.S1 [(0, 24, 32), (1, 0, 24), (2, 0, 32)] && wL.S1.regions == [56, 24, 32]) = true := by
  decide +kernel

end

end X86.Pilot.FromElemZ
