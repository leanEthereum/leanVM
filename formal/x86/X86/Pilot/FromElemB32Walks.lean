module

public import X86.Pilot.RustAllocKit
public import X86.Code.F.Vec_from_elem_global_e0acb8c1
public meta import X86.Code.F.Vec_from_elem_global_e0acb8c1
public meta import X86.Sym

/-!
# Walks of `vec::from_elem_global::<[u8; 32]>`

The frame from the callee's return address up is region 0 (pushes at 40, 48, 56, the return address at 64), `out`
region 1, the element region 2. `wA` runs to `__rust_alloc` or the return of `n = 0`, `wB` from its return to the copy
loop's head, `wL` one turn of the loop (the destination a region of its own at RAX).
-/

namespace X86.Pilot.FromElemB32

open X86.Sym X86.Code.F.Vec_from_elem_global_e0acb8c1

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

def SA : SState := init [72, 24, 32] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]
def SB : SState := init [72, 24, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 2 0)]
def SL : SState :=
  (init [72, 24, 32, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 2 0)]).withAlias (.reg .rax) 3 0

sym_walk wA := run code jumps [38] 0 SA
sym_walk wB := run code jumps [38] 24 SB
sym_walk wL := run code jumps [38] 38 SL

def kept3 : List Reg64 := [.rbp, .r12, .r13]

/-- `32 n` as the binary computes it, and its overflow test (`n >> 59 != 0` or `32 n` negative). -/
def s32 : Sym := .bin .shl .W64 (.reg .rdx) (.lit 5)
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite (.msb .W64 (.bin .and .W64 s32 s32)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 59))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rdx) (.lit 59)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 72) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 1 && loadSym wA.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 16, 64), (1, 0, 24)] && wA.S0.regions == [72, 24, 32] &&
    wA.S2.reg .rdi == some s32 && wA.S2.reg .rsi == some (.lit 1) && wA.S2.reg .rsp == some (.ptr 0 0) &&
    wA.S2.reg .rbx == some (.ptr 1 0) && wA.S2.reg .r14 == some (.reg .rdx) && wA.S2.reg .r15 == some (.ptr 2 0) &&
    kept3.all (fun q => wA.S2.reg q == some (.reg q)) && loadSym wA.S2.mem 0 40 8 == .reg .rbx &&
    loadSym wA.S2.mem 0 48 8 == .reg .r14 && loadSym wA.S2.mem 0 56 8 == .reg .r15 &&
    loadSym wA.S2.mem 0 64 8 == .load 0 64 8 && writesWithin wA.S2 [(0, 0, 64)] &&
    wA.S2.regions == [72, 24, 32]) = true := by decide +kernel

theorem wB_ok : (wB.S2.reg .rsp == some (.ptr 0 8) && wB.S2.reg .rbx == some (.ptr 1 0) &&
    wB.S2.reg .rcx == some (.lit 0) && wB.S2.reg .rax == some (.reg .rax) && wB.S2.reg .r14 == some (.reg .r14) &&
    wB.S2.reg .r15 == some (.ptr 2 0) && kept3.all (fun q => wB.S2.reg q == some (.reg q)) &&
    loadSym wB.S2.mem 0 16 8 == .reg .r14 && loadSym wB.S2.mem 0 24 8 == .reg .rax &&
    loadSym wB.S2.mem 0 32 8 == .lit 0 && writesWithin wB.S2 [(0, 16, 40)] &&
    wB.S2.regions == [72, 24, 32]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rsp == some (.ptr 0 8) && wL.S0.reg .rbx == some (.ptr 1 0) &&
    wL.S0.reg .r15 == some (.ptr 2 0) && wL.S0.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    wL.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && wL.S0.reg .r14 == some (.reg .r14) &&
    kept3.all (fun q => wL.S0.reg q == some (.reg q)) &&
    [0, 8, 16, 24].all (fun o => loadSym wL.S0.mem 3 o 8 == .load 2 o 8) && writesWithin wL.S0 [(3, 0, 32)] &&
    wL.S0.regions == [72, 24, 32, 32] &&
    wL.S1.reg .rsp == some (.ptr 0 72) && popsOk wL.S1 0 [(.rbx, 40), (.r14, 48), (.r15, 56)] &&
    loadSym wL.S1.mem 1 0 8 == .load 0 16 8 && loadSym wL.S1.mem 1 8 8 == .load 0 24 8 &&
    loadSym wL.S1.mem 1 16 8 == .reg .r14 &&
    [0, 8, 16, 24].all (fun o => loadSym wL.S1.mem 3 o 8 == .load 2 o 8) &&
    writesWithin wL.S1 [(0, 32, 40), (1, 0, 24), (3, 0, 32)] && wL.S1.regions == [72, 24, 32, 32]) = true := by
  decide +kernel

end

end X86.Pilot.FromElemB32
