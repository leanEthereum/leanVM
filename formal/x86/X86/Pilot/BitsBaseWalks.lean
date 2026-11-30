module

public import X86.Spec.CallStep
public import X86.Code.F.Execute_bits_base_be8da4c4
public meta import X86.Code.F.Execute_bits_base_be8da4c4
public meta import X86.Sym

/-!
# `cpu::execute::bits_base`, its walks

Region 0 is the frame from `log_at`'s return slot: 152 bytes from 112 below the return address (`what` pushed at 8
and 16, `log_at`'s result at 32, `fault`'s return slot at 16 and its `Fault` at 32, the pushes at 88 to 112, the return
address at 112, the stack arguments `offset`, `len` and `what` at 120 to 152). Region 1 is the result `Res<u32>` (16
bytes, RDI). A walk to `log_at` or, for a frame run, to the bounds check (directive 28); a walk from `log_at` to its
`Err` passed on or to the bounds check; a walk from the bounds check to `Ok` or to `fault` (`Fault::OutOfMemory`, tag
6); a walk back from `fault`.
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Code.F.Execute_bits_base_be8da4c4

@[expose] public section

def SA : SState := init [152] [(.rsp, .ptr 0 112)]
/-- Back from `log_at`: RBX the result, R14 `log_at`'s result. -/
def SH : SState := init [152, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 0 32)]
/-- At the bounds check and back from `fault`. -/
def ST : SState := init [152, 16] [(.rsp, .ptr 0 24), (.rbx, .ptr 1 0)]

sym_walk wA := run code jumps [28] 0 SA
sym_walk wH := run code jumps [28] 16 SH
sym_walk wT := run code jumps [] 28 ST
sym_walk wF := run code jumps [] 36 ST

def t32 (q : Reg64) : Sym := .un .trunc .W32 (.reg q)

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 88), (.r14, 96), (.rbp, 104)]

/-- The callee-saved registers not pushed. -/
def keep3 : List Reg64 := [.r12, .r13, .r15]

theorem wA_ok0 : (wA.S0.reg .rax == some (.bin .add .W64 (t32 .r8) (.load 0 120 4)) &&
    wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .rbp == some (.load 0 128 4) &&
    wA.S0.reg .rsp == some (.ptr 0 24) && pushes.all (fun q => loadSym wA.S0.mem 0 q.2 8 == .reg q.1) &&
    loadSym wA.S0.mem 0 112 8 == .load 0 112 8 && writesWithin wA.S0 [(0, 88, 112)] &&
    keep3.all (fun q => wA.S0.reg q == some (.reg q)) && wA.S0.regions == [152]) = true := by decide +kernel

theorem wA_ok1 : (wA.S1.reg .rdi == some (.ptr 0 32) && wA.S1.reg .rsi == some (.reg .rsi) &&
    wA.S1.reg .rdx == some (.reg .rdx) && wA.S1.reg .rcx == some (.reg .rcx) && wA.S1.reg .r8 == some (.reg .r8) &&
    wA.S1.reg .r9 == some (.load 0 120 4) && wA.S1.reg .rbx == some (.reg .rdi) &&
    wA.S1.reg .rbp == some (.load 0 128 4) && wA.S1.reg .r14 == some (.ptr 0 32) &&
    wA.S1.reg .rsp == some (.ptr 0 0) && pushes.all (fun q => loadSym wA.S1.mem 0 q.2 8 == .reg q.1) &&
    loadSym wA.S1.mem 0 8 8 == .load 0 136 8 && loadSym wA.S1.mem 0 16 8 == .load 0 144 8 &&
    loadSym wA.S1.mem 0 112 8 == .load 0 112 8 && writesWithin wA.S1 [(0, 0, 24), (0, 88, 112)] &&
    keep3.all (fun q => wA.S1.reg q == some (.reg q)) && wA.S1.regions == [152]) = true := by decide +kernel

theorem wH_ok0 : (wH.S0.reg .rax == some (.load 0 36 4) && wH.S0.reg .rbx == some (.ptr 1 0) &&
    wH.S0.reg .rsp == some (.ptr 0 24) && wH.S0.reg .rbp == some (.reg .rbp) && writesWithin wH.S0 [] &&
    keep3.all (fun q => wH.S0.reg q == some (.reg q)) && wH.S0.regions == [152, 16]) = true := by decide +kernel

theorem wH_ok1 : (wH.S1.reg .rsp == some (.ptr 0 120) && popsOk wH.S1 0 pushes &&
    loadSym wH.S1.mem 1 0 4 == .lit 1 && loadSym wH.S1.mem 1 8 8 == .load 0 40 8 &&
    writesWithin wH.S1 [(1, 0, 4), (1, 8, 16)] && wH.S1.regions == [152, 16]) = true := by decide +kernel

theorem wT_ok0 : (wT.S0.reg .rsp == some (.ptr 0 120) && popsOk wT.S0 0 pushes &&
    loadSym wT.S0.mem 1 0 4 == .lit 0 && loadSym wT.S0.mem 1 4 4 == t32 .rax && writesWithin wT.S0 [(1, 0, 8)] &&
    wT.S0.regions == [152, 16]) = true := by decide +kernel

theorem wT_ok1 : (wT.S1.reg .rdi == some (.ptr 0 32) && wT.S1.reg .rsp == some (.ptr 0 16) &&
    wT.S1.reg .rbx == some (.ptr 1 0) && wT.S1.reg .rbp == some (.reg .rbp) && loadSym wT.S1.mem 0 32 4 == .lit 6 &&
    writesWithin wT.S1 [(0, 16, 24), (0, 32, 36)] && keep3.all (fun q => wT.S1.reg q == some (.reg q)) &&
    wT.S1.regions == [152, 16]) = true := by decide +kernel

theorem wF_ok : (wF.S0.reg .rsp == some (.ptr 0 120) && popsOk wF.S0 0 pushes &&
    loadSym wF.S0.mem 1 0 4 == .lit 1 && loadSym wF.S0.mem 1 8 8 == .reg .rax &&
    writesWithin wF.S0 [(1, 0, 4), (1, 8, 16)] && wF.S0.regions == [152, 16]) = true := by decide +kernel

end

end X86.Pilot.BitsBase
