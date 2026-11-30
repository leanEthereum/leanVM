module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Code.F.Gkr_coarsen_2f593fe4
public meta import X86.Code.F.Gkr_coarsen_2f593fe4
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# The walks of `gkr::coarsen`

Region 0 is the frame: 104 bytes up to the return address's end (the call slot at 0, the vector's header at 16, `out`
at 40, the pushes at 48..96). `wE`: the entry, to the empty vector's return or `__rust_alloc`; `wA`: back from it, to
the loop's head (29); `wH`: the head (region 1 the range read, region 2 `out`, region 3 the slot after the elements),
to the first division; `wD1`: from it, to the second; `wD2`: from it, to the head or the return (a push or none), or
`grow_one`.
-/

namespace X86.Pilot.CoarsenWalks

open X86 X86.Sym X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The slot after the elements: `ptr + 16 len`. -/
def slotS : Sym := .bin .add .W64 (.reg .rcx) (.bin .shl .W64 (.reg .r13) (.lit 4))

def allocL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

def cuts : List Nat := [29, 33, 39]

def SE : SState := (init [104, 24] [(.rsp, .ptr 0 96)]).withAlias (.reg .rdi) 1 0
def SA : SState := init [104] [(.rsp, .ptr 0 8)]
def SH : SState :=
  (((init [104, 16, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.load 0 40 8) 2 0).withAlias
    slotS 3 0

/-- The run to the first division, and the state after it. -/
def rH : Option (List Leaf) := run code jumps cuts 29 SH
def SD1 : SState := (divState .W64 .r14 (leafState rH 0 SH)).getD SH
def rD1 : Option (List Leaf) := run code jumps cuts 34 SD1
def SD2 : SState := (divState .W64 .r14 (leafState rD1 0 SH)).getD SH

sym_walk wE := run code jumps cuts 0 SE
sym_walk wA := run code jumps cuts 19 SA
sym_walk wH := run code jumps cuts 29 SH
sym_walk wD1 := run code jumps cuts 34 SD1
sym_walk wD2 := run code jumps cuts 40 SD2

def pushes : List (Reg64 × Nat) := [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]

/-- `div_ceil`'s quotient, `q + (r != 0)`, and the end's quotient. -/
def qS : Sym := .bin .udiv .W64 (.load 1 0 8) (.reg .r14)
def rS : Sym := .bin .umod .W64 (.load 1 0 8) (.reg .r14)
def cS : Sym := .bin .sub .W64 (.bin .sub .W64 qS (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 rS (.lit 1))
  (.lit 1) (.lit 0))
def eS : Sym := .bin .udiv .W64 (.load 1 8 8) (.reg .r14)

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 104) && loadSym wE.S0.mem 1 0 8 == .lit 0 &&
    loadSym wE.S0.mem 1 8 8 == .lit 8 && loadSym wE.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wE.S0 [(0, 16, 96), (1, 0, 24)] && wE.S0.regions == [104, 24] &&
    wE.S1.reg .rbx == some (.reg .rdx) && wE.S1.reg .rdi == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
    wE.S1.reg .rsi == some (.lit 8) && wE.S1.reg .rsp == some (.ptr 0 0) &&
    wE.S1.reg .r12 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) && wE.S1.reg .r14 == some (.reg .rcx) &&
    wE.S1.reg .r15 == some (.reg .rsi) && keeps wE.S1 [.rbp, .r13] && loadSym wE.S1.mem 0 0 8 == .retAddr &&
    loadSym wE.S1.mem 0 40 8 == .reg .rdi && pushes.all (fun p => loadSym wE.S1.mem 0 p.2 8 == .reg p.1) &&
    writesWithin wE.S1 [(0, 0, 8), (0, 40, 96)] && wE.S1.regions == [104, 24]) = true := by
  decide +kernel

theorem wA_ok : (wA.S2.reg .rcx == some (.reg .rax) && wA.S2.reg .rsp == some (.ptr 0 8) &&
    wA.S2.reg .r12 == some (.bin .add .W64 (.reg .r15) (.reg .r12)) && wA.S2.reg .r13 == some (.lit 0) &&
    keeps wA.S2 [.rbx, .rbp, .r14, .r15] && loadSym wA.S2.mem 0 32 8 == .lit 0 &&
    loadSym wA.S2.mem 0 24 8 == .reg .rax && loadSym wA.S2.mem 0 16 8 == .reg .rbx &&
    writesWithin wA.S2 [(0, 16, 40)] && wA.S2.regions == [104]) = true := by
  decide +kernel

theorem wH_ok : (wH.S0.reg .rax == some (.load 1 0 8) && wH.S0.reg .rdx == some (.lit 0) &&
    wH.S0.reg .rsi == some (.load 1 8 8) && wH.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wH.S0 [.rbx, .rcx, .rbp, .r12, .r13, .r14, .r15] && wH.S0.mem == [] &&
    wH.S0.getR (.low .rdx .W64) == some (.lit 0)) = true := by
  decide +kernel

theorem lH : leafState rH 0 SH = wH.S0 := by rw [rH, wH]; rfl
theorem wH_d : (divState .W64 .r14 wH.S0).isSome = true := by decide +kernel

theorem wD1_ok : (wD1.S0.reg .rbp == some cS && wD1.S0.reg .rax == some (.load 1 8 8) &&
    wD1.S0.reg .rdx == some (.lit 0) && wD1.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wD1.S0 [.rbx, .rcx, .r12, .r13, .r14, .r15] && wD1.S0.mem == [] &&
    wD1.S0.getR (.low .rdx .W64) == some (.lit 0)) = true := by
  decide +kernel

theorem lD1 : leafState rD1 0 SH = wD1.S0 := by rw [rD1, wD1]; rfl
theorem wD1_d : (divState .W64 .r14 wD1.S0).isSome = true := by decide +kernel

/-- The return's writes: the header to `out`, the pops. -/
def retOk (S : SState) (len : Sym) : Bool :=
  loadSym S.mem 2 0 8 == .load 0 16 8 && loadSym S.mem 2 8 8 == .load 0 24 8 && loadSym S.mem 2 16 8 == len &&
    popsOk S 0 pushes && S.reg .rsp == some (.ptr 0 104) && S.regions == [104, 16, 24, 16]

/-- A push's writes: the length, the element. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 32 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym S.mem 3 0 8 == cS &&
    loadSym S.mem 3 8 8 == eS

theorem wD2_ok : (wD2.S0.reg .rsp == some (.ptr 0 8) && wD2.S0.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15))
    && keeps wD2.S0 [.rbx, .rcx, .r12, .r13, .r14] && wD2.S0.mem == [] &&
    retOk wD2.S1 (.load 0 32 8) && writesWithin wD2.S1 [(2, 0, 24)] &&
    wD2.S2.reg .rsp == some (.ptr 0 8) && wD2.S2.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) &&
    wD2.S2.reg .rbx == some eS && wD2.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    keeps wD2.S2 [.rcx, .r12, .r14] && pushOk wD2.S2 && writesWithin wD2.S2 [(0, 32, 40), (3, 0, 16)] &&
    wD2.S2.regions == [104, 16, 24, 16] &&
    retOk wD2.S3 (.bin .add .W64 (.reg .r13) (.lit 1)) && pushOk wD2.S3 &&
    writesWithin wD2.S3 [(0, 32, 40), (2, 0, 24), (3, 0, 16)]) = true := by
  decide +kernel

end

end X86.Pilot.CoarsenWalks
