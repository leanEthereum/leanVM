module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Cells_19d5c705
public meta import X86.Code.F.Cells_19d5c705
public meta import X86.Sym

/-!
# The walks of `cells`

Region 0 is the frame: 88 bytes up to the return address's end, the local vector's header at 16; region 1 the source
(40 bytes: a `Vec<F128>`'s header, then an `F128`) or `out` (24 bytes); region 2 the slot written. The entry to the
call to `Vec::clone` (`wA`); the capacity test (`wB`: the store, or the call to `grow_one`); the store, the header
copied to `out`, the return (`wS`).
-/

namespace X86.Pilot.CellsWalks

open X86 X86.Sym X86.Code.F.Cells_19d5c705

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def slotS : Sym := .bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .r14) (.lit 4))

def SA : SState := init [88, 40] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)]
def SB : SState := init [88, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .ptr 0 16)]
def SS : SState := (init [88, 24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [21] 14 SB
sym_walk wS := run code jumps [] 21 SS

def pops : List (Reg64 × Nat) := [(.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)]

theorem wA_ok : (keeps wA.S0 [.rbp] && wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .rdx == some (.load 1 16 8) &&
    wA.S0.reg .rsi == some (.load 1 8 8) && wA.S0.reg .rdi == some (.ptr 0 16) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .r14 == some (.ptr 1 0) && wA.S0.reg .r15 == some (.ptr 0 16) && loadSym wA.S0.mem 0 0 8 == .retAddr &&
    loadSym wA.S0.mem 0 40 8 == .reg .rbx && loadSym wA.S0.mem 0 48 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 56 8 == .reg .r13 && loadSym wA.S0.mem 0 64 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 72 8 == .reg .r15 && loadSym wA.S0.mem 0 80 8 == .load 0 80 8 &&
    writesWithin wA.S0 [(0, 0, 8), (0, 40, 80)] && wA.S0.regions == [88, 40]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S1 [.rbx, .rbp] && wB.S1.reg .rdi == some (.ptr 0 16) && wB.S1.reg .rsp == some (.ptr 0 0) &&
    wB.S1.reg .r12 == some (.load 1 24 8) && wB.S1.reg .r13 == some (.load 1 32 8) &&
    wB.S1.reg .r14 == some (.load 0 32 8) && loadSym wB.S1.mem 0 0 8 == .retAddr &&
    writesWithin wB.S1 [(0, 0, 8)] && wB.S1.regions == [88, 40]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rbp] && wS.S0.reg .rsp == some (.ptr 0 88) && popsOk wS.S0 0 pops &&
    loadSym wS.S0.mem 1 0 8 == .load 0 16 8 && loadSym wS.S0.mem 1 8 8 == .load 0 24 8 &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym wS.S0.mem 0 32 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .reg .r12 &&
    loadSym wS.S0.mem 2 8 8 == .reg .r13 && writesWithin wS.S0 [(0, 32, 40), (1, 0, 24), (2, 0, 16)] &&
    wS.S0.regions == [88, 24, 16]) = true := by
  decide +kernel

end

end X86.Pilot.CellsWalks
