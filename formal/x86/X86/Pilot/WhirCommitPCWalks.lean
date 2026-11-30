module

public import X86.Spec.Kit
public import X86.Pilot.XmulXAt
public import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks of `standard`'s outer loop

Cuts at the outer head (120), the inner head (138), `.LWhir_commit_words_41efdcb8_12` (187) and the division (206). `v120`
reads `s[i]` at an index bounded by 64 (no alias region over the frame), calls `F64::inv`; `v125` tests the bound and
enters the inner loop with the inverse in XMM0 (`.var 0` there); `v138` is an inner turn over two regions only, the
element `s[j]` and the element of `rows` it writes; `v187` closes the turn.
-/

namespace X86.Pilot.WhirCommitPCWalks

open X86.Sym X86.Code.F.Whir_commit_words_41efdcb8 X86.Pilot.ReduceMap X86.Pilot.XmulXAt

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
/-- `s[i]`, read at the index. -/
def sI : Sym := .loadx 0 352 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8

/-- An inner turn's writes: `s[j]` (region 0) and `rows[at + t]` (region 1). -/
def tw (S : SState) : Bool :=
  loadSym S.mem 0 0 8 == redT (.load 0 0 8) (.bin .xor .W64 (.load 0 0 8) (.reg .rbx)) &&
    loadSym S.mem 1 0 8 == redY (.load 0 0 8) (.var 0) && writesWithin S [(0, 0, 8), (1, 0, 8)] &&
    S.regions == [8, 8]

/-- The byte `lane_major`'s copy stores at region offset 23. -/
def bS : Sym := .un .trunc .W8 (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 0 1160 1)))

end

end X86.Pilot.WhirCommitPCWalks
