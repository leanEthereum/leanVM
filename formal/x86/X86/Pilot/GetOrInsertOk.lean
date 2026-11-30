module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Get_or_insert_9a0e55ef
public meta import X86.Code.F.Get_or_insert_9a0e55ef
public meta import X86.Sym

/-!
# `cpu::hints::WordMap::get_or_insert`'s walks, decided

`GetOrInsertWalks`' walks again from the states the proof uses (a walk's states unfold only in its own module), with
the facts of each leaf the proof needs. Region 0 is the frame, 168 below the entry RSP up to the return address's
end; `WordMap`'s header is a region at RDI (entry) or R14. The rehash loop's head (65) is cut from its read of the
old slot (68), which past the table's end the walk does not own.
-/

namespace X86.Pilot.GetOrInsertOk

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pushes, at the frame's 120 to 168. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 120 8 == .reg .rbx && loadSym S.mem 0 128 8 == .reg .r12 &&
    loadSym S.mem 0 136 8 == .reg .r13 && loadSym S.mem 0 144 8 == .reg .r14 &&
    loadSym S.mem 0 152 8 == .reg .r15 && loadSym S.mem 0 160 8 == .reg .rbp && loadSym S.mem 0 168 8 == .load 0 168 8

/-- The pops at the return. -/
def pops : List (Reg64 × Nat) := [(.rbx, 120), (.r12, 128), (.r13, 136), (.r14, 144), (.r15, 152), (.rbp, 160)]

/-- The new size, `max (2 n) 16`. -/
def szS : Sym := .ite (.not (.cmp .ult .W64 (.bin .mul .W64 (.load 1 16 8) (.lit 2)) (.lit 17)))
  (.bin .mul .W64 (.load 1 16 8) (.lit 2)) (.lit 16)

/-- `24 n` from `n` in R13. -/
def cx24 : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 3))
  (.bin .mul .W64 (.bin .shl .W64 (.reg .r13) (.lit 3)) (.lit 2))

/-- The slot at RAX from the table at `b`. -/
def atS (b : Reg64) : Sym := .bin .add .W64 (.reg b) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64
  (.reg .rax) (.lit 2))) (.lit 8))

def SA : SState := (init [176, 32] [(.rsp, .ptr 0 168), (.rdi, .ptr 1 0)]).withAlign 0 4
def SB : SState := (init [176, 32] [(.rsp, .ptr 0 16), (.r14, .ptr 1 0)]).withAlign 0 4
def SZ : SState := (init [176, 32, 8] [(.rsp, .ptr 0 16), (.r14, .ptr 1 0), (.rax, .ptr 2 0)]).withAlign 0 4
def SR : SState := (init [176] [(.rsp, .ptr 0 16)]).withAlign 0 4
def SL : SState := ((init [176, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r14)) 1 0
def SS : SState := ((init [176, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (atS .r15) 1 0
def SE : SState := ((init [176, 24, 32] [(.rsp, .ptr 0 16), (.r14, .ptr 2 0)]).withAlign 0 4).withAlias (atS .r12) 1 0

sym_walk wA := run code jumps [29] 0 SA
sym_walk wA2 := run code jumps [] 29 SR
sym_walk wB := run code jumps [42, 65] 34 SB
sym_walk wZ := run code jumps [42, 65] 42 SZ
sym_walk wR := run code jumps [68, 93] 65 SR
sym_walk wL := run code jumps [65, 93] 68 SL
sym_walk wS := run code jumps [65] 81 SS
sym_walk w93 := run code jumps [99] 93 SR
sym_walk wF := run code jumps [] 98 SR
sym_walk w99 := run code jumps [] 99 SR
sym_walk wE := run code jumps [65] 111 SE

theorem wA_ok : (wA.S0.reg .rbx == some (.un .trunc .W32 (.reg .rdx)) && wA.S0.reg .rdx == some (.reg .rsi) &&
    wA.S0.reg .rsi == some (.load 1 16 8) && wA.S0.reg .rdi == some (.load 1 8 8) &&
    wA.S0.reg .rbp == some (.reg .rsi) && wA.S0.reg .rsp == some (.ptr 0 8) &&
    wA.S0.reg .r12 == some (.load 1 8 8) && wA.S0.reg .r13 == some (.load 1 16 8) &&
    wA.S0.reg .r14 == some (.ptr 1 0) && wA.S0.reg .r15 == some (.load 1 24 8) && pushOk wA.S0 &&
    writesWithin wA.S0 [(0, 8, 168)] && wA.S0.regions == [176, 32] &&
    wA.S1.reg .rbx == some (.un .trunc .W32 (.reg .rdx)) && wA.S1.reg .rdx == some (.reg .rsi) &&
    wA.S1.reg .rsp == some (.ptr 0 16) && wA.S1.reg .r12 == some szS && wA.S1.reg .r13 == some (.load 1 16 8) &&
    wA.S1.reg .r14 == some (.ptr 1 0) && wA.S1.reg .r15 == some (.load 1 24 8) &&
    loadSym wA.S1.mem 0 48 8 == .reg .rsi && pushOk wA.S1 && writesWithin wA.S1 [(0, 48, 56), (0, 120, 168)] &&
    wA.S1.regions == [176, 32]) = true := by
  decide +kernel

theorem wA2_ok : (wA2.S0.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.reg .r12) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.reg .r12) (.lit 8)) (.lit 2))) && wA2.S0.reg .rsi == some (.lit 8) &&
    wA2.S0.reg .rsp == some (.ptr 0 8) && keeps wA2.S0 [.rbx, .rdx, .r12, .r13, .r14, .r15] &&
    writesWithin wA2.S0 [(0, 8, 16)] && wA2.S0.regions == [176]) = true := by
  decide +kernel

theorem wB_ok : (wB.S1.reg .rcx == some (.reg .r12) && wB.S1.reg .rsp == some (.ptr 0 16) &&
    wB.S1.reg .r14 == some (.ptr 1 0) && keeps wB.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .r12, .r13, .r15] &&
    loadSym wB.S1.mem 0 88 8 == .lit 0 && loadSym wB.S1.mem 0 80 8 == .reg .rax &&
    loadSym wB.S1.mem 0 72 8 == .reg .r12 && loadSym wB.S1.mem 0 20 4 == .un .trunc .W32 (.reg .rbx) &&
    loadSym wB.S1.mem 0 32 8 == .reg .r15 && writesWithin wB.S1 [(0, 20, 24), (0, 32, 40), (0, 72, 96)] &&
    wB.S1.regions == [176, 32]) = true := by
  decide +kernel

theorem wZ_ok : (wZ.S0.reg .rax == some (.ptr 2 24) && wZ.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) &&
    wZ.S0.reg .rsp == some (.ptr 0 16) && wZ.S0.reg .r14 == some (.ptr 1 0) &&
    keeps wZ.S0 [.rbx, .rdx, .rsi, .rdi, .r12, .r13, .r15] && loadSym wZ.S0.mem 2 0 8 == .lit 0 &&
    writesWithin wZ.S0 [(2, 0, 8)] && wZ.S0.regions == [176, 32, 8] &&
    wZ.S1.reg .rbx == some (.reg .r12) && wZ.S1.reg .rcx == some cx24 && wZ.S1.reg .rsi == some (.load 0 80 8) &&
    wZ.S1.reg .rdi == some (.load 1 8 8) && wZ.S1.reg .rsp == some (.ptr 0 16) && wZ.S1.reg .r14 == some (.lit 0) &&
    loadSym wZ.S1.mem 0 64 8 == cx24 && loadSym wZ.S1.mem 0 24 8 == .reg .r12 &&
    loadSym wZ.S1.mem 0 40 8 == .ptr 1 0 && loadSym wZ.S1.mem 1 8 8 == .load 0 80 8 &&
    loadSym wZ.S1.mem 1 0 8 == .load 0 72 8 && loadSym wZ.S1.mem 1 16 8 == .reg .r12 &&
    loadSym wZ.S1.mem 0 56 8 == .load 1 0 8 && loadSym wZ.S1.mem 2 0 8 == .lit 0 &&
    writesWithin wZ.S1 [(0, 24, 32), (0, 40, 48), (0, 56, 72), (0, 96, 120), (1, 0, 24), (2, 0, 8)] &&
    wZ.S1.regions == [176, 32, 8]) = true := by
  decide +kernel

theorem wR_ok : (keeps wR.S0 [.rbx, .rcx, .rsi, .rdi, .r14] && wR.S0.reg .rsp == some (.ptr 0 16) &&
    wR.S0.mem == [] && wR.S0.regions == [176]) = true := by
  decide +kernel

theorem w93_ok : (w93.S0.reg .rsp == some (.ptr 0 16) && keeps w93.S0 [.rsi, .rdi] && w93.S0.mem == [] &&
    w93.S0.regions == [176] &&
    w93.S1.reg .rbx == some (.reg .rsi) && w93.S1.reg .rsp == some (.ptr 0 8) && keeps w93.S1 [.rsi, .rdi] &&
    writesWithin w93.S1 [(0, 8, 16)] && w93.S1.regions == [176]) = true := by
  decide +kernel

theorem w99_ok : (w99.S0.reg .rbx == some (.load 0 20 4) && w99.S0.reg .rdx == some (.load 0 48 8) &&
    w99.S0.reg .rsi == some (.load 0 24 8) && w99.S0.reg .rdi == some (.reg .rsi) &&
    w99.S0.reg .rbp == some (.load 0 48 8) && w99.S0.reg .rsp == some (.ptr 0 8) &&
    w99.S0.reg .r12 == some (.reg .rsi) && w99.S0.reg .r13 == some (.load 0 24 8) &&
    w99.S0.reg .r14 == some (.load 0 40 8) && w99.S0.reg .r15 == some (.load 0 32 8) &&
    writesWithin w99.S0 [(0, 8, 16)] && w99.S0.regions == [176]) = true := by
  decide +kernel

theorem wL_ok : (wL.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    wL.S0.reg .rsp == some (.ptr 0 16) && keeps wL.S0 [.rbx, .rcx, .rsi, .rdi] && wL.S0.mem == [] &&
    wL.S0.regions == [176, 24] &&
    wL.S2.reg .rdx == some (.load 1 8 8) && wL.S2.reg .rsi == some (.reg .rbx) && wL.S2.reg .rdi == some (.reg .rsi) &&
    wL.S2.reg .rbp == some (.load 1 16 8) && wL.S2.reg .rsp == some (.ptr 0 8) && wL.S2.reg .r12 == some (.reg .rdi) &&
    wL.S2.reg .r13 == some (.load 1 8 8) && wL.S2.reg .r15 == some (.reg .rsi) && keeps wL.S2 [.rbx, .rcx, .r14] &&
    writesWithin wL.S2 [(0, 8, 16)] && wL.S2.regions == [176, 24]) = true := by
  decide +kernel

theorem wS_ok : (wS.S1.reg .rcx == some (.load 0 64 8) && wS.S1.reg .rsi == some (.reg .r15) &&
    wS.S1.reg .rdi == some (.reg .r12) && wS.S1.reg .rsp == some (.ptr 0 16) &&
    wS.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && keeps wS.S1 [.rbx] &&
    loadSym wS.S1.mem 1 0 8 == .lit 1 && loadSym wS.S1.mem 1 8 8 == .reg .r13 &&
    loadSym wS.S1.mem 1 16 4 == .un (.bytes 0 4) .W64 (.reg .rbp) && writesWithin wS.S1 [(1, 0, 24)] &&
    wS.S1.regions == [176, 24]) = true := by
  decide +kernel

theorem wF_ok : (wF.S0.reg .rbx == some (.load 0 20 4) && wF.S0.reg .rdx == some (.load 0 48 8) &&
    wF.S0.reg .rsi == some (.load 0 24 8) && wF.S0.reg .rdi == some (.reg .rbx) &&
    wF.S0.reg .rbp == some (.load 0 48 8) && wF.S0.reg .rsp == some (.ptr 0 8) &&
    wF.S0.reg .r12 == some (.reg .rbx) && wF.S0.reg .r13 == some (.load 0 24 8) &&
    wF.S0.reg .r14 == some (.load 0 40 8) && wF.S0.reg .r15 == some (.load 0 32 8) &&
    writesWithin wF.S0 [(0, 8, 16)] && wF.S0.regions == [176]) = true := by
  decide +kernel

theorem wE_ok : (wE.S1.reg .rax == some (.un .trunc .W32 (.reg .rbx)) && wE.S1.reg .rsp == some (.ptr 0 176) &&
    popsOk wE.S1 0 pops && loadSym wE.S1.mem 2 24 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym wE.S1.mem 1 16 4 == .un .trunc .W32 (.reg .rbx) && loadSym wE.S1.mem 1 8 8 == .reg .rbp &&
    loadSym wE.S1.mem 1 0 8 == .lit 1 && writesWithin wE.S1 [(1, 0, 20), (2, 24, 32)] &&
    wE.S1.regions == [176, 24, 32] &&
    wE.S2.reg .rax == some (.load 1 16 4) && wE.S2.reg .rsp == some (.ptr 0 176) && popsOk wE.S2 0 pops &&
    wE.S2.mem == [] && wE.S2.regions == [176, 24, 32]) = true := by
  decide +kernel

end

end X86.Pilot.GetOrInsertOk
