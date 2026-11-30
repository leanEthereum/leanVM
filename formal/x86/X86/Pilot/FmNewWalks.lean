module

public import X86.Spec.CallStep
public import X86.Code.F.New_180f7a81
public meta import X86.Code.F.New_180f7a81
public meta import X86.Sym

/-!
# `leaf::Formula::new`, the walks

Region 0 is the frame: 152 bytes from 128 below the return address (the callees' return slot at 0, the locals from 8:
the block pointer at 16, `offset` at 24, the constant at 32 and 40, the vector's header at 48, `out` at 72; the pushes
at 80 to 120, the return address at 128, `beta`'s high word and `public` at 136 and 144). Region 1 is the `Block` (80
bytes). `wE`: the entry, to `__rust_alloc` (back at 30), the loop's head (53) or the exit (70); `wA`: back from
`__rust_alloc`; `wL`: the loop's turn, the call to `add` (back at 61, the current `alpha` region 1); `wC`: the next head
or the exit; `wX`: the exit, the `Formula` written at `out` (region 2).
-/

namespace X86.Pilot.FmNew

open X86.Sym X86.Code.F.New_180f7a81

@[expose] public section

def allocL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def addL : Label := "_RNvMs0_NtCs6aX68PUoJQI_19stable_lean_vm_core4leafNtB5_7Formula3add"

def SE : SState := init [152, 80] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0)]
def SA : SState := (init [152, 80] [(.rsp, .ptr 0 8)]).withAlias (.load 0 16 8) 1 0
def SL : SState := (init [152, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r13) (.reg .rbp)) 1 0
def SC : SState := init [152] [(.rsp, .ptr 0 8)]
def SX : SState := ((init [152, 80, 64] [(.rsp, .ptr 0 8)]).withAlias (.reg .rsi) 1 0).withAlias (.reg .r15) 2 0

sym_walk wE := run code jumps [53, 70] 0 SE
sym_walk wA := run code jumps [53, 70] 30 SA
sym_walk wL := run code jumps [] 53 SL
sym_walk wC := run code jumps [53, 70] 61 SC
sym_walk wX := run code jumps [] 70 SX

/-- The pushes. -/
def pushesN : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

def keepN (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pushes' words in the frame. -/
def pushedN (S : SState) : Bool := pushesN.all fun p => loadSym S.mem 0 p.2 8 == .reg p.1

/-- `min(a, b)`, as the binary forms it. -/
def minS (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b

/-- `40 len`, as the binary forms it. -/
def sz40S : Sym := .bin .add .W64 (.bin .mul .W64 (.load 1 32 8) (.lit 8))
  (.bin .mul .W64 (.bin .mul .W64 (.load 1 32 8) (.lit 8)) (.lit 4))

/-- The entry: the empty vector and the exit (`S0`, no coordinate), the call to `__rust_alloc` (`S2`). -/
theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 8) && wE.S0.reg .rbp == some (.reg .r9) &&
    wE.S0.reg .rbx == some (.load 0 136 8) && wE.S0.reg .r15 == some (.reg .rdi) &&
    wE.S0.reg .rsi == some (.ptr 1 0) && keepN wE.S0 [.rdx] && pushedN wE.S0 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r9 && loadSym wE.S0.mem 0 40 8 == .load 0 136 8 &&
    loadSym wE.S0.mem 0 48 8 == .lit 0 && loadSym wE.S0.mem 0 56 8 == .lit 8 && loadSym wE.S0.mem 0 64 8 == .lit 0 &&
    writesWithin wE.S0 [(0, 16, 128)] && wE.S0.regions == [152, 80] &&
    wE.S2.reg .rdi == some sz40S && wE.S2.reg .rsi == some (.lit 8) && wE.S2.reg .rsp == some (.ptr 0 0) &&
    wE.S2.reg .rbp == some (.reg .r9) && wE.S2.reg .rbx == some (.load 0 136 8) &&
    wE.S2.reg .r12 == some (.reg .r8) && wE.S2.reg .r13 == some (.reg .rcx) &&
    wE.S2.reg .r14 == some (.load 1 32 8) && wE.S2.reg .r15 == some (.reg .rdi) && pushedN wE.S2 &&
    loadSym wE.S2.mem 0 16 8 == .ptr 1 0 && loadSym wE.S2.mem 0 24 8 == .reg .rdx &&
    loadSym wE.S2.mem 0 32 8 == .reg .r9 && loadSym wE.S2.mem 0 40 8 == .load 0 136 8 &&
    writesWithin wE.S2 [(0, 0, 8), (0, 16, 128)] && wE.S2.regions == [152, 80]) = true := by decide +kernel

/-- Back from `__rust_alloc`: the exit (`S1`, no turn), the loop's first head (`S2`). -/
theorem wA_ok : (wA.S1.reg .rsi == some (.load 0 16 8) && wA.S1.reg .rdx == some (.load 0 24 8) &&
    wA.S1.reg .rsp == some (.ptr 0 8) && keepN wA.S1 [.rbx, .rbp, .r15] &&
    loadSym wA.S1.mem 0 48 8 == .reg .r14 && loadSym wA.S1.mem 0 56 8 == .reg .rax &&
    loadSym wA.S1.mem 0 64 8 == .lit 0 && writesWithin wA.S1 [(0, 48, 72)] && wA.S1.regions == [152, 80] &&
    wA.S2.reg .rsp == some (.ptr 0 8) && wA.S2.reg .rbp == some (.lit 0) && wA.S2.reg .rbx == some (.ptr 0 32) &&
    wA.S2.reg .r12 == some (.bin .shl .W64 (minS (.reg .r14) (.reg .r12)) (.lit 4)) && keepN wA.S2 [.r13] &&
    wA.S2.reg .r14 == some (.load 1 24 8) && wA.S2.reg .r15 == some (.ptr 0 48) &&
    loadSym wA.S2.mem 0 48 8 == .reg .r14 && loadSym wA.S2.mem 0 56 8 == .reg .rax &&
    loadSym wA.S2.mem 0 64 8 == .lit 0 && loadSym wA.S2.mem 0 72 8 == .reg .r15 &&
    writesWithin wA.S2 [(0, 48, 80)] && wA.S2.regions == [152, 80]) = true := by decide +kernel

/-- `1 << kappa`, as the binary forms it. -/
def sizeS : Sym := .bin .shl .W64 (.lit 1) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 1 64 1)))

/-- The exit: the `Formula`'s words at `out`, the pops, the return. -/
theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 136) && popsOk wX.S0 0 pushesN &&
    loadSym wX.S0.mem 2 0 8 == .load 0 48 8 && loadSym wX.S0.mem 2 8 8 == .load 0 56 8 &&
    loadSym wX.S0.mem 2 16 8 == .load 0 64 8 && loadSym wX.S0.mem 2 24 8 == .reg .rdx &&
    loadSym wX.S0.mem 2 32 8 == sizeS && loadSym wX.S0.mem 2 40 8 == .load 1 72 8 &&
    loadSym wX.S0.mem 2 48 8 == .reg .rbp && loadSym wX.S0.mem 2 56 8 == .reg .rbx &&
    writesWithin wX.S0 [(2, 0, 64)] && wX.S0.regions == [152, 80, 64]) = true := by decide +kernel

/-- The turn: the call to `add` on the current coordinate and `alpha` element, `public`, the vector and the constant. -/
theorem wL_ok : (wL.S0.reg .rdi == some (.reg .r14) && wL.S0.reg .rsi == some (.load 1 0 8) &&
    wL.S0.reg .rdx == some (.load 1 8 8) && wL.S0.reg .rcx == some (.load 0 144 8) &&
    wL.S0.reg .r8 == some (.reg .r15) && wL.S0.reg .r9 == some (.reg .rbx) && wL.S0.reg .rsp == some (.ptr 0 0) &&
    keepN wL.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && writesWithin wL.S0 [(0, 0, 8)] &&
    wL.S0.regions == [152, 16]) = true := by decide +kernel

/-- Back from `add`: the next head (`S0`), the exit (`S1`). -/
theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 8) && wC.S0.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) &&
    wC.S0.reg .r14 == some (.bin .add .W64 (.lit 32) (.reg .r14)) && keepN wC.S0 [.rbx, .r12, .r13, .r15] &&
    wC.S0.mem == [] && wC.S1.reg .rsi == some (.load 0 16 8) && wC.S1.reg .rdx == some (.load 0 24 8) &&
    wC.S1.reg .rsp == some (.ptr 0 8) && wC.S1.reg .rbp == some (.load 0 32 8) &&
    wC.S1.reg .rbx == some (.load 0 40 8) && wC.S1.reg .r15 == some (.load 0 72 8) && wC.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.FmNew
