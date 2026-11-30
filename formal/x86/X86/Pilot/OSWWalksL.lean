module

public import X86.Pilot.OSWWalks
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym
public meta import X86.Pilot.OSWWalks

/-!
# The loop's walks of `Open_slot_weights`

The walks from `calloc`'s return (54), the outer head (78), the inner head (100) and `field::mul`'s return (110),
over the start states of `OSWWalks`, each leaf's facts decided here (a walk's state does not unfold in another
module).
-/

namespace X86.Pilot.OSWWalksL

open X86 X86.Sym X86.Cfg X86.Code.F.Open_slot_weights_a7fa06b0 X86.Pilot.OSWWalks

@[expose] public section

sym_walk v54 := run code jumps [28, 78, 100] 54 T54
sym_walk v78 := run code jumps [28, 78, 100] 78 T78
sym_walk v100 := run code jumps [28, 78, 100] 100 T100
sym_walk v110 := run code jumps [28, 78, 100] 110 T110

/-- The exit's pops. -/
def popsL : List (Reg64 × Nat) := [(.rbx, 96), (.r12, 104), (.r13, 112), (.r14, 120), (.r15, 128), (.rbp, 136)]

/-- The output's `Vec` written: `(L, ptr, L)`. -/
def outW : List (Nat × Sym) := [(0, .reg .rbx), (8, .reg .rax), (16, .reg .rbx)]

/-- `count == 0`: the tail jump to `free(segments)`. -/
theorem v54_free : (v54.S2.reg .rdi == some (.load 0 80 8) && v54.S2.reg .rsp == some (.ptr 0 144) &&
    popsOk v54.S2 0 popsL && symsAt v54.S2 1 24 outW && writesWithin v54.S2 [(1, 0, 24)] &&
    v54.S2.regions == [152, 24, 48]) = true := by decide +kernel

/-- To the outer head with `segment = 0`. -/
theorem v54_go : (v54.S3.reg .rcx == some (.bin .mul .W64 (.reg .r15) (.lit 1600)) &&
    v54.S3.reg .rdx == some (.bin .mul .W64 (.reg .r15) (.lit 18446744073709550016)) &&
    v54.S3.reg .rbp == some (.lit 0) && v54.S3.reg .r12 == some (.load 2 32 8) &&
    v54.S3.reg .r14 == some (.bin .add .W64 (.bin .mul .W64 (.reg .r15) (.lit 25600)) (.reg .rax)) &&
    OSWWalks.keeps v54.S3 [.rbx, .r13, .r15] && v54.S3.reg .rsp == some (.ptr 0 8) &&
    symsAt v54.S3 0 152 [(16, .load 2 40 8), (24, .reg .rbx), (32, .load 0 80 8), (40, .load 0 88 8)] &&
    symsAt v54.S3 1 24 outW && writesWithin v54.S3 [(0, 16, 48), (1, 0, 24)] &&
    v54.S3.regions == [152, 24, 48]) = true := by decide +kernel

/-- The outer head's `max(len, 1600 (first + segment))` and `min(min(weights.len(), len - 1600 (first + segment)),
1599)`. -/
def cmx : SBool := .and (.not (.cmp .ult .W64 (.reg .rbx) (.reg .rcx))) (.not (.cmp .eq .W64 (.reg .rbx) (.reg .rcx)))
def r15S : Sym := .bin .add .W64 (.reg .rdx) (.ite cmx (.reg .rbx) (.reg .rcx))
def mnS : Sym := .ite (.cmp .ult .W64 (.load 0 16 8) r15S) (.load 0 16 8) r15S
def r13S : Sym := .ite (.not (.cmp .ult .W64 mnS (.lit 1599))) (.lit 1599) mnS
def rbpS : Sym := .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (.reg .rbp) (.lit 4))

/-- To the inner head with `j = 0`. -/
theorem v78_go : (v78.S1.reg .rbx == some (.lit 8) && v78.S1.reg .rbp == some rbpS && v78.S1.reg .r13 == some r13S &&
    v78.S1.reg .r15 == some r15S && OSWWalks.keeps v78.S1 [.r12, .r14] && v78.S1.reg .rsp == some (.ptr 0 8) &&
    symsAt v78.S1 0 152 [(48, .bin .add .W64 (.reg .rbp) (.lit 1)), (56, .reg .rdx), (64, .reg .rcx)] &&
    writesWithin v78.S1 [(0, 48, 72)] && v78.S1.regions == [152]) = true := by decide +kernel

/-- The call of `field::mul(segments[segment], weights[j])`. -/
theorem v100_call : (v100.S2.reg .rdi == some (.load 1 0 8) && v100.S2.reg .rsi == some (.load 1 8 8) &&
    v100.S2.reg .rdx == some (.load 2 0 8) && v100.S2.reg .rcx == some (.load 2 8 8) &&
    v100.S2.reg .rsp == some (.ptr 0 0) && OSWWalks.keeps v100.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    loadSym v100.S2.mem 0 0 8 == .retAddr && writesWithin v100.S2 [(0, 0, 8)] &&
    v100.S2.regions == [152, 16, 16]) = true := by decide +kernel

/-- The product written. -/
def elW : List (Nat × Sym) := [(0, .reg .rax), (8, .reg .rdx)]

/-- The next `j`. -/
theorem v110_next : (v110.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) &&
    OSWWalks.keeps v110.S0 [.rbp, .r12, .r13, .r14, .r15] && v110.S0.reg .rsp == some (.ptr 0 8) &&
    symsAt v110.S0 1 16 elW && writesWithin v110.S0 [(1, 0, 16)] && v110.S0.regions == [152, 16]) = true := by
  decide +kernel

/-- The next segment. -/
theorem v110_seg : (v110.S1.reg .rbx == some (.load 0 24 8) &&
    v110.S1.reg .rcx == some (.bin .add .W64 (.lit 1600) (.load 0 64 8)) &&
    v110.S1.reg .rdx == some (.bin .add .W64 (.lit 18446744073709550016) (.load 0 56 8)) &&
    v110.S1.reg .rbp == some (.load 0 48 8) && v110.S1.reg .r14 == some (.bin .add .W64 (.lit 25600) (.reg .r14)) &&
    OSWWalks.keeps v110.S1 [.r12] && v110.S1.reg .rsp == some (.ptr 0 8) && symsAt v110.S1 1 16 elW &&
    writesWithin v110.S1 [(1, 0, 16)] && v110.S1.regions == [152, 16]) = true := by decide +kernel

/-- The last segment done: the tail jump to `free(segments)`. -/
theorem v110_free : (v110.S3.reg .rdi == some (.load 0 80 8) && v110.S3.reg .rsp == some (.ptr 0 144) &&
    popsOk v110.S3 0 popsL && symsAt v110.S3 1 16 elW && writesWithin v110.S3 [(1, 0, 16)] &&
    v110.S3.regions == [152, 16]) = true := by decide +kernel

end

end X86.Pilot.OSWWalksL
