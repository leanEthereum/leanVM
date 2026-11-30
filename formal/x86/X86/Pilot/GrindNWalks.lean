module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.GrindFrom0
public import X86.Code.F.Grind_ce796b59
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym

/-!
# The walks of `ProverState::grind`

Region 0 is the frame: 40 bytes up to the return address's end (the call's return slot, the pushes, the return
address); region 1 the stream's header (24 bytes, `self + 232`, so `self` is `.ptr 1 (-232)`); region 2 the slot
written. The entry to the call to `grind_from` (`wA`); back from it, the nonce test and the capacity test (`wB`: the
return, the store, or the call to `grow_one`); the store and the return (`wS`).
-/

namespace X86.Pilot.GrindNWalks

open X86 X86.Sym X86.Code.F.Grind_ce796b59
open X86.Pilot.GrindFrom0 (keeps)

@[expose] public section

def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .r15) (.lit 4))

def SA : SState := init [40] [(.rsp, .ptr 0 32)]
def SB : SState := init [40, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-232))]
def SS : SState := (init [40, 24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-232))]).withAlias slotS 2 0

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [15] 7 SB
sym_walk wS := run code jumps [] 15 SS

def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r14, 16), (.r15, 24)]

theorem wA_ok : (keeps wA.S0 [.rbp, .rdi, .rsi, .r12, .r13] && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .rdx == some (.lit 0) && wA.S0.reg .rsp == some (.ptr 0 0) && loadSym wA.S0.mem 0 0 8 == .retAddr &&
    loadSym wA.S0.mem 0 8 8 == .reg .rbx && loadSym wA.S0.mem 0 16 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 24 8 == .reg .r15 && loadSym wA.S0.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wA.S0 [(0, 0, 32)] && wA.S0.regions == [40]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S1 [.r12, .r13, .rbp, .rax, .rdx] && wB.S1.reg .rbx == some (.ptr 1 (-232)) &&
    wB.S1.reg .r14 == some (.reg .rdx) && wB.S1.reg .r15 == some (.load 1 16 8) &&
    wB.S1.reg .rsp == some (.ptr 0 8) && wB.S1.mem == [] && wB.S1.regions == [40, 24] &&
    keeps wB.S2 [.r12, .r13, .rbp] && wB.S2.reg .rbx == some (.ptr 1 (-232)) &&
    wB.S2.reg .r14 == some (.reg .rdx) && wB.S2.reg .r15 == some (.load 1 16 8) &&
    wB.S2.reg .rdi == some (.ptr 1 0) && wB.S2.reg .rsp == some (.ptr 0 0) && loadSym wB.S2.mem 0 0 8 == .retAddr &&
    writesWithin wB.S2 [(0, 0, 8)] && wB.S2.regions == [40, 24]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rbp, .r12, .r13] && wS.S0.reg .rsp == some (.ptr 0 40) && popsOk wS.S0 0 pops &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .reg .r14 &&
    loadSym wS.S0.mem 2 8 8 == .lit 0 && writesWithin wS.S0 [(1, 16, 24), (2, 0, 16)] &&
    wS.S0.regions == [40, 24, 16]) = true := by
  decide +kernel

end

end X86.Pilot.GrindNWalks
