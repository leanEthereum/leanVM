module

public import X86.Spec.Kit
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of its tail

From the encodings' return (1547) to the error's code (1102) or the epilogue (1104), one walk per call site: region 0
the stack from 16 below the frame to the return address's end (19680 bytes), RSP at 16 at each start. `wA` from
1547 (the claims' vector at RBX, the proof's at R12): the checks, to the first error drop (1566) or the writes (1621);
`wB` from 1621 (region 1 the output's first word): the claims' length written, to the first `memcpy`. Each walk after
a call ends at the next call, or at the cut after a skipped `free`.
-/

namespace X86.Pilot.FvPOutWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove

@[expose] public section

/-- A start: RSP at 16. -/
def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

/-- At 1547: RBX the claims' vector, R12 the proof's. -/
def SA : SState := init [19680] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 6400), (.r12, .ptr 0 472)]

/-- At 1621: region 1 the output's first word (its pointer at 256). -/
def SB : SState := (init [19680, 4] [(.rsp, .ptr 0 16)]).withAlias (.load 0 272 8) 1 0

/-! ## The leaves' facts -/

/-- The callee-saved registers kept. -/
def csK (S : SState) : Bool := [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r => S.reg r == some (.reg r)

/-- The checks' sum: `4 + claims + proof`. -/
def totS : Sym := .bin .add .W64 (.lit 4) (.bin .add .W64 (.load 0 6416 8) (.load 0 488 8))

/-- The checks' conditions: the sum above the output's capacity, at most 3, the claims' length a `u32`. -/
def gtS : SBool := .and (.not (.cmp .ult .W64 totS (.load 0 280 8))) (.not (.cmp .eq .W64 totS (.load 0 280 8)))
def le3S : SBool := .or (.cmp .ult .W64 totS (.lit 3)) (.cmp .eq .W64 totS (.lit 3))
def u32X : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.load 0 6416 8) (.lit 32))
    (.bin .shr .W64 (.load 0 6416 8) (.lit 32))) (.lit 0)) (.bin .shl .W64 (.load 0 6416 8) (.lit 32)) (.lit 769)
def u32S : SBool := .cmp .eq .W8 (.bin .and .W8 u32X u32X) (.lit 0)

end

end X86.Pilot.FvPOutWalks
