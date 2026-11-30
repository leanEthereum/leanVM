module

public import X86.Pilot.RustAllocKit
public import X86.Code.F.From_elem_7ea7f35c
public meta import X86.Code.F.From_elem_7ea7f35c
public meta import X86.Sym

/-!
# Walks of `<F128 as SpecFromElem>::from_elem`

Region 0 is the frame from the callees' return address up (72 bytes: the vector built at 16, pushes at 40 to 56, the
return address at 64), region 1 `out`. `wA` runs to `__rust_alloc`, to the join at 31 for `n = 0`, or to the overflow
trap; `wB` from `__rust_alloc`'s return to the null trap or the join; `wD` from the join to `spec_extend_with`; `wC`
from its return to the return.
-/

namespace X86.Pilot.FromElemF128

open X86.Sym X86.Code.F.From_elem_7ea7f35c

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def sewL : Label :=
  "_RNvXs_NtNtCsaWpKMZoDXGk_5alloc3vec16spec_extend_withINtB6_3VecNtNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_\
64x24F128EINtB4_14SpecExtendWithBY_E16spec_extend_withCs7AEUeLLfiuW_10stable_pcs"

def SA : SState := init [72] [(.rsp, .ptr 0 64)]
def SB : SState := init [72] [(.rsp, .ptr 0 8)]
def SD : SState := init [72] [(.rsp, .ptr 0 8)]
def SC : SState := (init [72, 24] [(.r15, .ptr 0 16), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0

sym_walk wA := run code jumps [31] 0 SA
sym_walk wB := run code jumps [31] 24 SB
sym_walk wD := run code jumps [31] 31 SD
sym_walk wC := run code jumps [31] 40 SC

def kept3 : List Reg64 := [.rbp, .r12, .r13]

/-- `16 n` as the binary computes it, and its overflow test (`n >> 60 != 0` or `16 n > isize::MAX - 7`). -/
def s16 : Sym := .bin .shl .W64 (.reg .rsi) (.lit 4)
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
    (.not (.cmp .ult .W64 s16 (.lit 9223372036854775800))) (.not (.cmp .eq .W64 s16 (.lit 9223372036854775800))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.reg .rsi) (.lit 60))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rsi) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

/-- The pushes and the return address as the entry walk leaves them. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 40 8 == .reg .rbx && loadSym S.mem 0 48 8 == .reg .r14 && loadSym S.mem 0 56 8 == .reg .r15 &&
    loadSym S.mem 0 64 8 == .load 0 64 8

theorem wA0_ok : (wA.S0.reg .rax == some (.lit 8) && wA.S0.reg .rcx == some (.lit 0) &&
    wA.S0.reg .r14 == some (.reg .rsi) && wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .rsp == some (.ptr 0 8) &&
    kept3.all (fun q => wA.S0.reg q == some (.reg q)) && pushOk wA.S0 && writesWithin wA.S0 [(0, 0, 64)] &&
    wA.S0.regions == [72]) = true := by
  decide +kernel

theorem wA1_ok : (wA.S1.reg .rdi == some s16 && wA.S1.reg .rsi == some (.lit 8) &&
    wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .rbx == some (.reg .rdi) && wA.S1.reg .r14 == some (.reg .rsi) &&
    kept3.all (fun q => wA.S1.reg q == some (.reg q)) && pushOk wA.S1 && writesWithin wA.S1 [(0, 0, 64)] &&
    wA.S1.regions == [72]) = true := by
  decide +kernel

theorem wB1_ok : (wB.S0.reg .rax == some (.reg .rax) && wB.S0.reg .rcx == some (.reg .r14) &&
    wB.S0.reg .r14 == some (.reg .r14) && wB.S0.reg .rbx == some (.reg .rbx) && wB.S0.reg .rsp == some (.ptr 0 8) &&
    kept3.all (fun q => wB.S0.reg q == some (.reg q)) && writesWithin wB.S0 [] && wB.S0.regions == [72]) = true := by
  decide +kernel

theorem wD_ok : (wD.S0.reg .rdi == some (.ptr 0 16) && wD.S0.reg .rsi == some (.reg .r14) &&
    wD.S0.reg .rdx == some (.lit 0) && wD.S0.reg .r15 == some (.ptr 0 16) && wD.S0.reg .rsp == some (.ptr 0 0) &&
    wD.S0.reg .rbx == some (.reg .rbx) && kept3.all (fun q => wD.S0.reg q == some (.reg q)) &&
    loadSym wD.S0.mem 0 16 8 == .reg .rcx && loadSym wD.S0.mem 0 24 8 == .reg .rax &&
    loadSym wD.S0.mem 0 32 8 == .lit 0 && writesWithin wD.S0 [(0, 0, 40)] && wD.S0.regions == [72]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 72) && popsOk wC.S0 0 [(.rbx, 40), (.r14, 48), (.r15, 56)] &&
    loadSym wC.S0.mem 1 0 8 == .load 0 16 8 && loadSym wC.S0.mem 1 8 8 == .load 0 24 8 &&
    loadSym wC.S0.mem 1 16 8 == .load 0 32 8 && writesWithin wC.S0 [(1, 0, 24)] &&
    wC.S0.regions == [72, 24]) = true := by
  decide +kernel

end

end X86.Pilot.FromElemF128
