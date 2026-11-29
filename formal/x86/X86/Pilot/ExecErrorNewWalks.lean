module

public import X86.Pilot.RustAllocKit
public import X86.Pilot.Memcpy
public import X86.Code.F.New_2
public meta import X86.Code.F.New_2
public meta import X86.Sym

/-!
# Walks of `ExecError::new`

The frame from the callees' return address up is region 0 (the fault's address at 8, the pushes at 16 to 56, the
return address at 64). `wA` runs from the entry to the search's head or to `__rust_alloc` of the default name, `wS` is
one turn of the search (the entry a region of its own at RAX), `wB` runs from `__rust_alloc` to `memcpy`, `wD` from
`memcpy`'s return to the source line's read (`wE`, the line a region of its own) or past it, `wF` writes `out`.
-/

namespace X86.Pilot.ExecErrorNew

open X86.Sym X86.Code.F.New_2

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
/-- The default name, `"<unknown fn>"`. -/
def anonL : Label := ".Lanon.307f68e657721b340738a2325a12f3e9.22"
def anon32 : Sym := .un .trunc .W32 (.label anonL)

def SA : SState := init [72, 96] [(.rsp, .ptr 0 64), (.rsi, .ptr 1 0)]
def SS : SState := (init [72, 32] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
def SB : SState := init [72] [(.rsp, .ptr 0 8)]
def SD : SState := (init [72, 96] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 0
/-- The source line's address, `src_lines + 4 pc`. -/
def elS : Sym := .bin .add .W64 (.load 1 80 8) (.bin .mul .W64 (.reg .rcx) (.lit 4))
def SE : SState := ((init [72, 96, 4] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 0).withAlias elS 2 0
def SF : SState := ((init [72, 88, 56] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.load 0 8 8) 2 0

sym_walk wA := run code jumps [19, 41] 0 SA
sym_walk wS := run code jumps [19, 41] 19 SS
sym_walk wB := run code jumps [19, 41] 34 SB
sym_walk wD := run code jumps [46, 48] 41 SD
sym_walk wE := run code jumps [48] 46 SE
sym_walk wF := run code jumps [48] 48 SF

/-- The registers `S` leaves as they were. -/
def same (S : SState) (rs : List Reg64) : Bool := rs.all fun q => S.reg q == some (.reg q)

/-- The frame's words after the entry walk. -/
def frameOk (S : SState) : Bool :=
  loadSym S.mem 0 8 8 == .reg .rcx && loadSym S.mem 0 16 8 == .reg .rbx && loadSym S.mem 0 24 8 == .reg .r12 &&
    loadSym S.mem 0 32 8 == .reg .r13 && loadSym S.mem 0 40 8 == .reg .r14 &&
    loadSym S.mem 0 48 8 == .reg .r15 && loadSym S.mem 0 56 8 == .reg .rbp &&
    loadSym S.mem 0 64 8 == .load 0 64 8

/-- The registers after the entry walk. -/
def entryRegs (S : SState) : Bool :=
  S.reg .rbp == some (.un .trunc .W32 (.reg .rdx)) && S.reg .r12 == some (.ptr 1 0) && S.reg .r13 == some anon32 &&
    S.reg .r14 == some (.reg .rdi) && S.reg .r15 == some (.lit 12) && same S [.rbx]

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 12) && wA.S0.reg .rsi == some (.lit 1) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && entryRegs wA.S0 && frameOk wA.S0 && writesWithin wA.S0 [(0, 0, 64)] &&
    wA.S0.regions == [72, 96] &&
    wA.S1.reg .rax == some (.load 1 56 8) && wA.S1.reg .rcx == some (.bin .shl .W64 (.load 1 64 8) (.lit 5)) &&
    wA.S1.reg .rsp == some (.ptr 0 8) && entryRegs wA.S1 && frameOk wA.S1 && writesWithin wA.S1 [(0, 8, 64)] &&
    wA.S1.regions == [72, 96]) = true := by decide +kernel

/-- A head of the search after a missed entry. -/
def missOk (S : SState) : Bool :=
  S.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    S.reg .rcx == some (.bin .add .W64 (.lit 18446744073709551584) (.reg .rcx)) && S.reg .rsp == some (.ptr 0 8) &&
    same S [.rbx, .rbp, .r12, .r13, .r14, .r15] && S.mem == []

/-- A call of `__rust_alloc` from the search. -/
def callOk (S : SState) (src len : Sym) : Bool :=
  S.reg .rdi == some len && S.reg .rsi == some (.lit 1) && S.reg .rsp == some (.ptr 0 0) &&
    S.reg .r13 == some src && S.reg .r15 == some len && same S [.rbx, .rbp, .r12, .r14] &&
    writesWithin S [(0, 0, 8)] && S.regions == [72, 32]

theorem wS_ok : (missOk wS.S0 && missOk wS.S5 && callOk wS.S1 (.reg .r13) (.reg .r15) &&
    callOk wS.S6 (.reg .r13) (.reg .r15) && callOk wS.S3 (.load 1 8 8) (.load 1 16 8) &&
    wS.S2.reg .rbx == some (.lit 1) && wS.S2.reg .r15 == some (.lit 0) && wS.S2.reg .rsp == some (.ptr 0 8) &&
    same wS.S2 [.rbp, .r12, .r13, .r14] && wS.S2.mem == []) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rbx == some (.reg .rax) && wB.S1.reg .rdi == some (.reg .rax) &&
    wB.S1.reg .rsi == some (.reg .r13) && wB.S1.reg .rdx == some (.reg .r15) && wB.S1.reg .rsp == some (.ptr 0 0) &&
    same wB.S1 [.rbp, .r12, .r13, .r14, .r15] && writesWithin wB.S1 [(0, 0, 8)] &&
    wB.S1.regions == [72]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rax == some (.lit 0) && wD.S0.reg .rcx == some (.un .trunc .W32 (.reg .rbp)) &&
    wD.S0.reg .rsp == some (.ptr 0 8) && csOk wD.S0 && wD.S0.mem == []) = true := by decide +kernel

theorem wE_ok : (wE.S0.reg .rax == some (.load 2 0 4) && wE.S0.reg .rsp == some (.ptr 0 8) && csOk wE.S0 &&
    wE.S0.mem == []) = true := by decide +kernel

theorem wF_ok : (wF.S0.reg .rsp == some (.ptr 0 72) &&
    popsOk wF.S0 0 [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)] &&
    (List.range 7).all (fun j => loadSym wF.S0.mem 1 (24 + 8 * j) 8 == .load 2 (8 * j) 8) &&
    loadSym wF.S0.mem 1 0 8 == .reg .r15 && loadSym wF.S0.mem 1 8 8 == .reg .rbx &&
    loadSym wF.S0.mem 1 16 8 == .reg .r15 && loadSym wF.S0.mem 1 80 4 == .un .trunc .W32 (.reg .rbp) &&
    loadSym wF.S0.mem 1 84 4 == .un .trunc .W32 (.reg .rax) && writesWithin wF.S0 [(1, 0, 88)] &&
    wF.S0.regions == [72, 88, 56]) = true := by decide +kernel

end

end X86.Pilot.ExecErrorNew
