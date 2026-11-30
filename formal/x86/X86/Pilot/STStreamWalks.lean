module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Stream_8ace1ff9
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# The walks of `Hints::stream`

Region 0 is the frame: 72 bytes up to the return address's end (the call slot at 0, the pushes at 8..64). `wE`: the
pushes, the length tested, to the search's head 21 or the miss 38 (region 1 the header). `wH`: element `i`'s length
tested (region 1 the element), to the next element (21), the miss (38) or the byte loop's head 26. `wI`: the byte
count tested, the return (a hit) or the byte read (29). `wB`: the bytes compared (regions 1, 2 the bytes), to 26, 21
or 38. `wN`: the name's length, to 64 (empty) or `__rust_alloc`; `wR`: its result, `memcpy`; `wM`: to 64; `wG`: the
capacity test (region 1 the header), to 70 or `grow_one`; `wP`: the pointer reloaded, to 70; `wS`: the store (region 2
the slot) and the return.
-/

namespace X86.Pilot.STStreamWalks

open X86 X86.Sym X86.Code.F.Stream_8ace1ff9

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The string's byte: `ptr + j`. -/
def sbS : Sym := .bin .add .W64 (.reg .rsi) (.reg .rdi)
/-- The name's byte: `name + j`. -/
def nbS : Sym := .bin .add .W64 (.reg .r15) (.reg .rdi)
/-- The slot of the element pushed: `ptr + 48 len`. -/
def slotS : Sym := .bin .add .W64 (.reg .r13) (.reg .r12)

def SE : SState := init [72, 24] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]
def SH : SState := init [72, 48] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 0)]
def SI : SState := init [72] [(.rsp, .ptr 0 8)]
def SB : SState := ((init [72, 1, 1] [(.rsp, .ptr 0 8)]).withAlias sbS 1 0).withAlias nbS 2 0
def SN : SState := init [72] [(.rsp, .ptr 0 8)]
def SG : SState := init [72, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def SS : SState := (init [72, 24, 48] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wE := run code jumps [21, 38] 0 SE
sym_walk wH := run code jumps [21, 26, 38] 21 SH
sym_walk wI := run code jumps [29] 26 SI
sym_walk wB := run code jumps [21, 26, 38] 29 SB
sym_walk wN := run code jumps [64] 38 SN
sym_walk wR := run code jumps [] 51 SN
sym_walk wM := run code jumps [64] 58 SN
sym_walk wG := run code jumps [70] 64 SG
sym_walk wP := run code jumps [70] 69 SG
sym_walk wS := run code jumps [] 70 SS

def pushes : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- `48 len` as the binary computes it from the length term `x`. -/
def m48 (x : Sym) : Sym := .bin .shl .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 4)

/-- After the pushes: the arguments moved, the header read, the writes the pushes. -/
def aOk (S : SState) : Bool :=
  pushes.all (fun p => loadSym S.mem 0 p.2 8 == .reg p.1) && S.reg .rsp == some (.ptr 0 8) &&
    S.reg .rbx == some (.ptr 1 0) && S.reg .r15 == some (.reg .rsi) && S.reg .r14 == some (.reg .rdx) &&
    S.reg .r13 == some (.load 1 8 8) && S.reg .rbp == some (.load 1 16 8) &&
    S.reg .r12 == some (m48 (.load 1 16 8)) && writesWithin S [(0, 8, 64)] && S.regions == [72, 24]

theorem wE_ok : (aOk wE.S0 && aOk wE.S1 && wE.S1.reg .rax == some (.lit 0) &&
    wE.S1.reg .rdx == some (.load 1 8 8) &&
    wE.S1.reg .rcx == some (.bin .add .W64 (m48 (.load 1 16 8)) (.load 1 8 8))) = true := by
  decide +kernel

/-- The search's registers. -/
def srch : List Reg64 := [.rbx, .rcx, .rbp, .r12, .r13, .r14, .r15]

theorem wH_ok : (wH.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && wH.S0.reg .rdx == some (.ptr 1 48) &&
    wH.S0.reg .rsp == some (.ptr 0 8) && keeps wH.S0 srch && wH.S0.mem == [] &&
    wH.S1.reg .rdx == some (.ptr 1 0) && wH.S1.reg .rsi == some (.load 1 8 8) && wH.S1.reg .rdi == some (.lit 0) &&
    wH.S1.reg .rsp == some (.ptr 0 8) && keeps wH.S1 (.rax :: srch) && wH.S1.mem == []) = true := by
  decide +kernel

theorem wI_ok : (popsOk wI.S0 0 pushes && wI.S0.reg .rsp == some (.ptr 0 72) &&
    wI.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.reg .r13) (m48 (.reg .rax)))) &&
    wI.S0.mem == [] && wI.S1.reg .rsp == some (.ptr 0 8) &&
    keeps wI.S1 ([.rax, .rdx, .rsi, .rdi] ++ srch) && wI.S1.mem == []) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && wB.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wB.S0 ([.rax, .rdx, .rsi] ++ srch) && wB.S0.mem == [] &&
    wB.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    wB.S1.reg .rdx == some (.bin .add .W64 (.lit 48) (.reg .rdx)) && wB.S1.reg .rsp == some (.ptr 0 8) &&
    keeps wB.S1 srch && wB.S1.mem == []) = true := by
  decide +kernel

/-- What the push keeps: the header's address, the length, `48 len`, the pointer, the name's length. -/
def pk : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14]

theorem wN_ok : (wN.S0.reg .r15 == some (.lit 0) && loadSym wN.S0.mem 0 8 8 == .lit 1 &&
    writesWithin wN.S0 [(0, 8, 16)] && wN.S0.reg .rsp == some (.ptr 0 8) && keeps wN.S0 pk &&
    wN.S0.regions == [72] &&
    wN.S1.reg .rsi == some (.lit 1) && wN.S1.reg .rdi == some (.reg .r14) && wN.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym wN.S1.mem 0 0 8 == .retAddr && writesWithin wN.S1 [(0, 0, 8)] && keeps wN.S1 (.r15 :: pk) &&
    wN.S1.regions == [72]) = true := by
  decide +kernel

theorem wR_ok : (wR.S1.reg .rdi == some (.reg .rax) && wR.S1.reg .rsi == some (.reg .r15) &&
    wR.S1.reg .rdx == some (.reg .r14) && wR.S1.reg .rsp == some (.ptr 0 0) && loadSym wR.S1.mem 0 0 8 == .retAddr &&
    loadSym wR.S1.mem 0 8 8 == .reg .rax && writesWithin wR.S1 [(0, 0, 16)] && keeps wR.S1 (.r15 :: pk) &&
    wR.S1.regions == [72]) = true := by
  decide +kernel

theorem wM_ok : (wM.S0.reg .r15 == some (.reg .r14) && wM.S0.reg .rsp == some (.ptr 0 8) && keeps wM.S0 pk &&
    wM.S0.mem == []) = true := by
  decide +kernel

theorem wG_ok : (wG.S0.reg .rbx == some (.ptr 1 0) && wG.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wG.S0 [.rbp, .r12, .r13, .r14, .r15] && wG.S0.mem == [] &&
    wG.S1.reg .rbx == some (.ptr 1 0) && wG.S1.reg .rdi == some (.ptr 1 0) && wG.S1.reg .rsp == some (.ptr 0 0) &&
    keeps wG.S1 [.rbp, .r12, .r13, .r14, .r15] && loadSym wG.S1.mem 0 0 8 == .retAddr &&
    writesWithin wG.S1 [(0, 0, 8)] && wG.S1.regions == [72, 24]) = true := by
  decide +kernel

theorem wP_ok : (wP.S0.reg .r13 == some (.load 1 8 8) && wP.S0.reg .rbx == some (.ptr 1 0) &&
    wP.S0.reg .rsp == some (.ptr 0 8) && keeps wP.S0 [.rbp, .r12, .r14, .r15] && wP.S0.mem == []) = true := by
  decide +kernel

theorem wS_ok : (popsOk wS.S1 0 pushes && wS.S1.reg .rsp == some (.ptr 0 72) &&
    wS.S1.reg .rax == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.reg .r13) (m48 (.reg .rbp)))) &&
    loadSym wS.S1.mem 1 16 8 == .bin .add .W64 (.reg .rbp) (.lit 1) && loadSym wS.S1.mem 2 0 8 == .reg .r15 &&
    loadSym wS.S1.mem 2 8 8 == .load 0 8 8 && loadSym wS.S1.mem 2 16 8 == .reg .r14 &&
    loadSym wS.S1.mem 2 24 8 == .lit 0 && loadSym wS.S1.mem 2 32 8 == .lit 8 && loadSym wS.S1.mem 2 40 8 == .lit 0 &&
    writesWithin wS.S1 [(1, 16, 24), (2, 0, 48)] && wS.S1.regions == [72, 24, 48]) = true := by
  decide +kernel

end

end X86.Pilot.STStreamWalks
