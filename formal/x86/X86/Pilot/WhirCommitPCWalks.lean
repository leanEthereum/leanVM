module

public import X86.Spec.Kit
public import X86.Pilot.XmulXAt
public import X86.Code.F.Whir_commit_words
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks of `standard`'s outer loop

Cuts at the outer head (120), the inner head (138), `.LWhir_commit_words_12` (187) and the division (206). `v120`
reads `s[i]` at an index bounded by 64 (no alias region over the frame), calls `F64::inv`; `v125` tests the bound and
enters the inner loop with the inverse in XMM0 (`.var 0` there); `v138` is an inner turn over two regions only, the
element `s[j]` and the element of `rows` it writes; `v187` closes the turn.
-/

namespace X86.Pilot.WhirCommitPCWalks

open X86.Sym X86.Code.F.Whir_commit_words X86.Pilot.ReduceMap X86.Pilot.XmulXAt

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `vS` with its last two shifts in the other order. -/
def vY (hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) hi)
    (.bin .xor .W64 (.bin .shr .W64 hi (.lit 63)) (.bin .shr .W64 hi (.lit 61)))

/-- The reduction of the first product (`rows`' word). -/
def redY (a b : Sym) : Sym :=
  let lo := Sym.vlane (pS a b) 0
  let hi := Sym.vlane (pS a b) 1
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vY hi) (.lit 4)) (.bin .mul .W64 (vY hi) (.lit 8)))
    (.bin .xor .W64 (.bin .add .W64 (vY hi) (vY hi)) lo)) (vY hi)

/-- `s[j]`'s address and `rows[at + t]`'s. -/
def sA : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 8))
def rA : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))

/-- The inverse in XMM0. -/
def invV : VSym := .lanes4 (.var 0) (.lit 0) (.lit 0) (.lit 0)

def S120 : SState := ((init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4).withBound (.reg .r13) 64
def S125 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
def S138 : SState := (((init [8, 8] []).withAlias sA 0 0).withAlias rA 1 0).setVReg .mm0 (some invV)
def S187 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk v120 := run code jumps [120, 138, 187, 206] 120 S120
sym_walk v125 := run code jumps [120, 138, 187, 206] 125 S125
sym_walk v138 := run code jumps [120, 138, 187, 206] 138 S138
sym_walk v187 := run code jumps [120, 138, 187, 206] 187 S187

/-- `s[i]`, read at the index. -/
def sI : Sym := .loadx 0 352 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8

theorem v120_ok : (keeps v120.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    v120.S0.reg .rbx == some sI && v120.S0.reg .rdi == some sI && v120.S0.reg .rsp == some (.ptr 0 8) &&
    v120.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && loadSym v120.S0.mem 0 8 8 == .retAddr &&
    writesWithin v120.S0 [(0, 8, 16)] && v120.S0.regions == [1168]) = true := by
  decide +kernel

theorem v125_ok : (keeps v125.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r11, .r12, .r13, .r14, .r15] &&
    v125.S0.reg .rsp == some (.ptr 0 16) && v125.S0.reg .r10 == some (.load 0 24 8) && v125.S0.mem == [] &&
    keeps v125.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] && v125.S2.reg .rax == some (.lit 0) &&
    v125.S2.reg .rcx == some (.bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    v125.S2.reg .rsp == some (.ptr 0 16) && v125.S2.reg .r10 == some (.load 0 24 8) && v125.S2.mem == [] &&
    v125.S2.vreg .mm0 == some (.lanes4 (.reg .rax) (.lit 0) (.lit 0) (.lit 0))) = true := by
  decide +kernel

theorem v138_ok : (([v138.S0, v138.S1].all fun S => keeps S [.rbx, .rcx, .rsp, .rbp, .r10, .r12, .r13, .r14] &&
      S.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
      loadSym S.mem 0 0 8 == redT (.load 0 0 8) (.bin .xor .W64 (.load 0 0 8) (.reg .rbx)) &&
      loadSym S.mem 1 0 8 == redY (.load 0 0 8) (.var 0) && writesWithin S [(0, 0, 8), (1, 0, 8)] &&
      S.regions == [8, 8]) &&
    keeps v138.S0 [.r15] && v138.S0.vreg .mm0 == some invV &&
    v138.S1.reg .r15 == some (.bin .add .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .r15))) = true := by
  decide +kernel

theorem v187_ok : (keeps v187.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    v187.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) &&
    v187.S0.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    v187.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && v187.S0.reg .rsp == some (.ptr 0 16) &&
    v187.S0.mem == [] && v187.S0.regions == [1168] &&
    v187.S1.reg .rax == some (.load 0 88 8) && v187.S1.reg .rdx == some (.lit 0) &&
    v187.S1.reg .rsi == some (.load 0 208 8) &&
    v187.S1.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 0 1160 1))) &&
    v187.S1.reg .r8 == some (.load 0 88 8) && v187.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym v187.S1.mem 0 216 8 == .load 0 208 8 && loadSym v187.S1.mem 0 152 8 == .reg .r10 &&
    loadSym v187.S1.mem 0 136 8 == .load 0 40 8 && loadSym v187.S1.mem 0 128 8 == .load 0 32 8 &&
    loadSym v187.S1.mem 0 144 8 == .load 0 48 8 &&
    loadSym v187.S1.mem 0 23 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.reg .rdi)
      (.un .trunc .W8 (.load 0 1160 1)))) &&
    writesWithin v187.S1 [(0, 23, 24), (0, 128, 160), (0, 216, 224)] && v187.S1.regions == [1168]) = true := by
  decide +kernel

/-- An inner turn's writes: `s[j]` (region 0) and `rows[at + t]` (region 1). -/
def tw (S : SState) : Bool :=
  loadSym S.mem 0 0 8 == redT (.load 0 0 8) (.bin .xor .W64 (.load 0 0 8) (.reg .rbx)) &&
    loadSym S.mem 1 0 8 == redY (.load 0 0 8) (.var 0) && writesWithin S [(0, 0, 8), (1, 0, 8)] &&
    S.regions == [8, 8]

theorem v138_t0 : tw v138.S0 = true := by decide +kernel
theorem v138_t1 : tw v138.S1 = true := by decide +kernel

theorem v138_r0 : (keeps v138.S0 [.rbx, .rcx, .rsp, .rbp, .r10, .r12, .r13, .r14, .r15] &&
    v138.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && v138.S0.vreg .mm0 == some invV) = true := by
  decide +kernel

theorem v138_r1 : (keeps v138.S1 [.rbx, .rcx, .rsp, .rbp, .r10, .r12, .r13, .r14] &&
    v138.S1.reg .r15 == some (.bin .add .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .r15))) = true := by
  decide +kernel

/-- The byte `lane_major`'s copy stores at region offset 23. -/
def bS : Sym := .un .trunc .W8 (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 0 1160 1)))

theorem v187_b23 : findWrite 0 23 v187.S1.mem = some (bS, 0) := by decide +kernel

end

end X86.Pilot.WhirCommitPCWalks
