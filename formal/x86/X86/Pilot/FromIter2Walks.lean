module

public import X86.Pilot.RustAllocKit
public import X86.Code.F.From_iter_c8371441
public meta import X86.Code.F.From_iter_c8371441
public meta import X86.Sym

/-!
# Walks of `Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter` over 64-byte pairs

Region 0 is the frame from 8 below the callee's return address up (144 bytes, 16-byte aligned: the vector at 24, the
copy's scratch at 48 to 112, pushes at 112 to 128, the return address at 136). `wA` runs to `__rust_alloc`, the empty
vector's return or the capacity trap; `wB` from `__rust_alloc`'s return to the null trap or the copy loop's head;
`wL` one turn: the source element region 1, the destination element region 2, `out` region 3.
-/

namespace X86.Pilot.FromIter2

open X86.Sym X86.Code.F.From_iter_c8371441

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

def SA : SState := ((init [144, 24] [(.rsp, .ptr 0 136)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
def SB : SState := (init [144] [(.rsp, .ptr 0 16)]).withAlign 0 4
def SL : SState := ((((init [144, 64, 64, 24] [(.rdx, .ptr 0 80), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .r15) (.reg .rsi)) 1 32).withAlias (.bin .add .W64 (.reg .rax) (.reg .rsi)) 2 0).withAlias
  (.reg .rbx) 3 0

sym_walk wA := run code jumps [27] 0 SA
sym_walk wB := run code jumps [27] 17 SB
sym_walk wL := run code jumps [27] 27 SL

def kept3 : List Reg64 := [.rbp, .r12, .r13]

/-- The pushes as the entry walk leaves them. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 112 8 == .reg .rbx && loadSym S.mem 0 120 8 == .reg .r14 && loadSym S.mem 0 128 8 == .reg .r15 &&
    loadSym S.mem 0 136 8 == .load 0 136 8

/-- An element moved: the destination's words the source's, as the scratch holds them. -/
def movedOk (S : SState) : Bool :=
  [0, 8, 16, 24, 32, 40, 48, 56].all fun o => loadSym S.mem 2 o 8 == .load 1 o 8

def lenS : Sym := .bin .sub .W64 (.reg .rdx) (.reg .rsi)

theorem wA0_ok : (csOk wA.S0 && wA.S0.reg .rsp == some (.ptr 0 144) && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 1 && loadSym wA.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 0, 136), (1, 0, 24)] && wA.S0.regions == [144, 24]) = true := by
  decide +kernel

theorem wA1_ok : (wA.S1.reg .rbx == some (.reg .rdi) && wA.S1.reg .rsi == some (.lit 1) &&
    wA.S1.reg .rdi == some lenS && wA.S1.reg .rsp == some (.ptr 0 8) && wA.S1.reg .r14 == some lenS &&
    wA.S1.reg .r15 == some (.reg .rsi) && kept3.all (fun q => wA.S1.reg q == some (.reg q)) && pushOk wA.S1 &&
    writesWithin wA.S1 [(0, 8, 136)] && wA.S1.regions == [144, 24]) = true := by
  decide +kernel

theorem wB1_ok : (wB.S1.reg .rax == some (.reg .rax) && wB.S1.reg .rbx == some (.reg .rbx) &&
    wB.S1.reg .rcx == some (.lit 0) && wB.S1.reg .rdx == some (.ptr 0 80) && wB.S1.reg .rsi == some (.lit 0) &&
    wB.S1.reg .rsp == some (.ptr 0 16) && wB.S1.reg .r14 == some (.bin .shr .W64 (.reg .r14) (.lit 6)) &&
    wB.S1.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) &&
    kept3.all (fun q => wB.S1.reg q == some (.reg q)) && loadSym wB.S1.mem 0 40 8 == .lit 0 &&
    loadSym wB.S1.mem 0 32 8 == .reg .rax && loadSym wB.S1.mem 0 24 8 == .bin .shr .W64 (.reg .r14) (.lit 6) &&
    writesWithin wB.S1 [(0, 24, 48)] && wB.S1.regions == [144]) = true := by
  decide +kernel

theorem wL0_ok : (wL.S0.reg .rax == some (.reg .rax) && wL.S0.reg .rbx == some (.reg .rbx) &&
    wL.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && wL.S0.reg .rdx == some (.ptr 0 80) &&
    wL.S0.reg .rsi == some (.bin .add .W64 (.lit 64) (.reg .rsi)) && wL.S0.reg .rsp == some (.ptr 0 16) &&
    wL.S0.reg .r14 == some (.reg .r14) && wL.S0.reg .r15 == some (.reg .r15) &&
    kept3.all (fun q => wL.S0.reg q == some (.reg q)) && movedOk wL.S0 && loadSym wL.S0.mem 0 24 8 == .load 0 24 8 &&
    loadSym wL.S0.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wL.S0 [(0, 48, 112), (2, 0, 64)] && wL.S0.regions == [144, 64, 64, 24]) = true := by
  decide +kernel

theorem wL1_ok : (wL.S1.reg .rsp == some (.ptr 0 144) && popsOk wL.S1 0 [(.rbx, 112), (.r14, 120), (.r15, 128)] &&
    loadSym wL.S1.mem 3 8 8 == .load 0 32 8 && loadSym wL.S1.mem 3 0 8 == .load 0 24 8 &&
    loadSym wL.S1.mem 3 16 8 == .bin .add .W64 (.reg .rcx) (.lit 1) && movedOk wL.S1 &&
    writesWithin wL.S1 [(0, 40, 112), (2, 0, 64), (3, 0, 24)] && wL.S1.regions == [144, 64, 64, 24]) = true := by
  decide +kernel

end

end X86.Pilot.FromIter2
