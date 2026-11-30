module

public import X86.Spec.Kit
public import X86.Pilot.WhirCommitPCWalks
public import X86.Code.F.Whir_commit_words
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walk of `s`'s powers

`u101`: from directive 101 (after `memset`) with RBX 0 and R14 504 as the walk enters it, the loop writing
`s[j] = 1 << j` for `j < 63` unrolls; then `log_domain`'s zero test: `standard`'s outer head (120) or, for
`log_domain = 0`, `encode`'s division (206), its stores as `v187`'s second leaf.
-/

namespace X86.Pilot.WhirCommitPBWalks

open X86.Sym X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitPCWalks (keeps bS)

@[expose] public section

/-- After `memset`: RBX 0, R14 504. -/
def S101 : SState :=
  (init [1168] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16), (.rbx, .lit 0), (.r14, .lit 504)]).withAlign 0 4

sym_walk u101 := run code jumps [120, 206] 101 S101

/-- `s`'s powers at region offsets `352 + 8 j`. -/
def pw (S : SState) : Bool :=
  (List.range 63).all fun j => loadSym S.mem 0 (352 + 8 * j) 8 == .lit (2 ^ j)

/-- `log_domain`'s zero test. -/
def ldZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)

theorem u101_ok : (pw u101.S0 && pw u101.S1 && keeps u101.S0 [.r9, .r11, .r13, .r15] &&
    u101.S0.reg .rax == some (.load 0 88 8) && u101.S0.reg .rdx == some (.lit 0) &&
    u101.S0.reg .rsi == some (.load 0 208 8) && u101.S0.reg .rsp == some (.ptr 0 16) &&
    u101.S0.reg .r8 == some (.load 0 88 8) &&
    u101.S0.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 0 1160 1))) &&
    loadSym u101.S0.mem 0 216 8 == .load 0 208 8 && loadSym u101.S0.mem 0 152 8 == .load 0 24 8 &&
    loadSym u101.S0.mem 0 136 8 == .load 0 40 8 && loadSym u101.S0.mem 0 128 8 == .load 0 32 8 &&
    loadSym u101.S0.mem 0 144 8 == .load 0 48 8 &&
    writesWithin u101.S0 [(0, 23, 24), (0, 128, 160), (0, 216, 224), (0, 352, 856)] &&
    u101.S0.regions == [1168] &&
    u101.S1.reg .rsp == some (.ptr 0 16) && u101.S1.reg .r12 == some (.ptr 0 360) &&
    u101.S1.reg .r13 == some (.lit 0) && u101.S1.reg .r15 == some (.lit 0) &&
    u101.S1.reg .rbp == some (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551614)) &&
    u101.S1.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) &&
    loadSym u101.S1.mem 0 120 8 == .load 0 48 8 && loadSym u101.S1.mem 0 56 8 == .load 0 40 8 &&
    writesWithin u101.S1 [(0, 56, 64), (0, 120, 128), (0, 352, 856)] && u101.S1.regions == [1168]) = true := by
  decide +kernel

theorem u101_b23 : findWrite 0 23 u101.S0.mem = some (bS, 0) := by decide +kernel

end

end X86.Pilot.WhirCommitPBWalks
