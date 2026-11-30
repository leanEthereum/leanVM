module

public import X86.Pilot.ZeroedKit
public import X86.Pilot.RustAllocKit
public import X86.Code.F.Vec_from_elem_global_420bc056
public meta import X86.Code.F.Vec_from_elem_global_420bc056
public meta import X86.Sym

/-!
# Walks of `vec::from_elem_global::<usize>`

The frame from the callees' return address up is region 0 (pushes at 32 and 40, the return address at 48), `out`
region 1. `wA` runs to the element's test (at 8 for a nonzero element, at 26 for zero), `wZ` and `wR` from there to the
return of `n = 0` or a call (each its own walk: a call's return address is the environment's), `wB` from
`__rust_alloc`'s return to the fill loop's head, `wL` one turn of the loop (the element a region of its own, `slotS`),
`wC` from `__rust_alloc_zeroed`'s return.
-/

namespace X86.Pilot.FromElemUsize

open X86.Sym X86.Code.F.Vec_from_elem_global_420bc056

@[expose] public section

def azL : Label := "_RNvCseLJZi906U4A_7___rustc19___rust_alloc_zeroed"
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

def SA : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
def SB : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
/-- The element's address, `RAX + 8 RCX`. -/
def slotS : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rcx) (.lit 8))
def SL : SState := (init [56, 24, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wA := run code jumps [8, 26] 0 SA
sym_walk wZ := run code jumps [19] 26 SB
sym_walk wR := run code jumps [19] 8 SB
sym_walk wB := run code jumps [19] 13 SB
sym_walk wL := run code jumps [19] 19 SL
sym_walk wC := run code jumps [19] 32 SB

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- `8 n` as the binary computes it. -/
def m8 : Sym := .bin .mul .W64 (.reg .r14) (.lit 8)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .rbx == some (.ptr 1 0) &&
    wA.S0.reg .r14 == some (.reg .rdx) && kept4.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 32 8 == .reg .rbx && loadSym wA.S0.mem 0 40 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 48 8 == .load 0 48 8 && writesWithin wA.S0 [(0, 32, 48)] &&
    wA.S0.regions == [56, 24]) = true := by decide +kernel

theorem wZ_ok : (wZ.S0.reg .rsp == some (.ptr 0 56) && popsOk wZ.S0 0 [(.rbx, 32), (.r14, 40)] &&
    loadSym wZ.S0.mem 1 0 8 == .lit 0 && loadSym wZ.S0.mem 1 8 8 == .lit 8 && loadSym wZ.S0.mem 1 16 8 == .reg .r14 &&
    writesWithin wZ.S0 [(1, 0, 24)] && wZ.S0.regions == [56, 24] &&
    wZ.S1.reg .rdi == some m8 && wZ.S1.reg .rsi == some (.lit 8) && wZ.S1.reg .rsp == some (.ptr 0 0) &&
    wZ.S1.reg .rbx == some (.ptr 1 0) && wZ.S1.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wZ.S1.reg q == some (.reg q)) && writesWithin wZ.S1 [(0, 0, 8)] &&
    wZ.S1.regions == [56, 24]) = true := by decide +kernel

theorem wR_ok : (wR.S0.reg .rsp == some (.ptr 0 56) && popsOk wR.S0 0 [(.rbx, 32), (.r14, 40)] &&
    loadSym wR.S0.mem 1 0 8 == .lit 0 && loadSym wR.S0.mem 1 8 8 == .lit 8 && loadSym wR.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wR.S0 [(0, 8, 32), (1, 0, 24)] && wR.S0.regions == [56, 24] &&
    wR.S1.reg .rdi == some m8 && wR.S1.reg .rsi == some (.lit 8) && wR.S1.reg .rsp == some (.ptr 0 0) &&
    wR.S1.reg .rbx == some (.ptr 1 0) && wR.S1.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wR.S1.reg q == some (.reg q)) && writesWithin wR.S1 [(0, 0, 8)] &&
    wR.S1.regions == [56, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 0 8) && wB.S1.reg .rbx == some (.ptr 1 0) &&
    wB.S1.reg .rcx == some (.lit 0) && wB.S1.reg .rax == some (.reg .rax) && wB.S1.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wB.S1.reg q == some (.reg q)) && loadSym wB.S1.mem 0 8 8 == .reg .r14 &&
    loadSym wB.S1.mem 0 16 8 == .reg .rax && loadSym wB.S1.mem 0 24 8 == .lit 0 &&
    writesWithin wB.S1 [(0, 8, 32)] && wB.S1.regions == [56, 24]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rsp == some (.ptr 0 8) && wL.S0.reg .rbx == some (.ptr 1 0) &&
    wL.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && wL.S0.reg .rax == some (.reg .rax) &&
    wL.S0.reg .r14 == some (.reg .r14) && kept4.all (fun q => wL.S0.reg q == some (.reg q)) &&
    loadSym wL.S0.mem 2 0 8 == .lit 18446744073709551615 && writesWithin wL.S0 [(2, 0, 8)] &&
    wL.S0.regions == [56, 24, 8] &&
    wL.S1.reg .rsp == some (.ptr 0 56) && popsOk wL.S1 0 [(.rbx, 32), (.r14, 40)] &&
    loadSym wL.S1.mem 1 0 8 == .load 0 8 8 && loadSym wL.S1.mem 1 8 8 == .load 0 16 8 &&
    loadSym wL.S1.mem 1 16 8 == .reg .r14 && loadSym wL.S1.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin wL.S1 [(0, 24, 32), (1, 0, 24), (2, 0, 8)] && wL.S1.regions == [56, 24, 8]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 56) && popsOk wC.S0 0 [(.rbx, 32), (.r14, 40)] &&
    loadSym wC.S0.mem 1 0 8 == .reg .r14 && loadSym wC.S0.mem 1 8 8 == .reg .rax &&
    loadSym wC.S0.mem 1 16 8 == .reg .r14 && writesWithin wC.S0 [(1, 0, 24)] &&
    wC.S0.regions == [56, 24]) = true := by decide +kernel

end

end X86.Pilot.FromElemUsize
