module

public import X86.Pilot.ExecScalarsRowWalks
public meta import X86.Pilot.ExecScalarsRowWalks
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the row's walks from the copy

Region 0 as in `ExecScalarsRowWalks`. `wR3 t` (887): `memcpy(ptr + 4 len, Fr + 512, 12 + 4 n)` (back at 893); `wR4 t`
(893): the length `len + 3 + n` written, then the back edge: `fp'` nonzero or `pc'` not `B - 1` to the head (261),
else to the end (1058).
-/

namespace X86.Pilot.ExecScalarsRow

open X86 X86.Sym X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

/-- At the copy: R14 the header, R15 the row's bytes, R12 its `u32`s. -/
def SR3 (t : Nat) : SState :=
  init [1752] [(.rsp, .ptr 0 8), (.r14, .ptr 0 (744 + 24 * t)), (.r15, .lit (12 + 4 * rW t)), (.r12, .lit (3 + rW t))]
/-- Back from `memcpy`. -/
def SR4 (t : Nat) : SState := init [1752] [(.rsp, .ptr 0 8), (.r14, .ptr 0 (744 + 24 * t)), (.r12, .lit (3 + rW t))]

/-- `memcpy`'s call. -/
def r3Call (t : Nat) (S : SState) : Bool :=
  S.regions == [1752] && S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)] &&
    S.reg .rdi == some (.bin .add .W64 (.load 0 (752 + 24 * t) 8) (.bin .mul .W64 (.reg .r13) (.lit 4))) &&
    S.reg .rsi == some (.ptr 0 520) && S.reg .rdx == some (.lit (12 + 4 * rW t)) &&
    S.reg .rbp == some (.reg .rbp) && S.reg .r12 == some (.lit (3 + rW t)) && S.reg .r13 == some (.reg .r13) &&
    S.reg .r14 == some (.ptr 0 (744 + 24 * t))

/-- The back edge's leaves: the length written, the next head's registers. -/
def r4Leaf (t : Nat) (S : SState) : Bool :=
  S.regions == [1752] && S.reg .rsp == some (.ptr 0 8) && writesWithin S [(0, 760 + 24 * t, 768 + 24 * t)] &&
    loadSym S.mem 0 (760 + 24 * t) 8 == .bin .add .W64 (.reg .r13) (.lit (3 + rW t)) &&
    S.reg .rdx == some (.load 0 68 4) && S.reg .rbp == some (.load 0 8 8) &&
    S.reg .r12 == some (.bin .add .W64 (.load 0 512 8) (.lit 1)) && S.reg .r13 == some (.load 0 504 8) &&
    S.reg .r14 == some (.un .trunc .W32 (.reg .rbp))

/-- `fp'`'s low half nonzero. -/
def c0 : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .rbp)) (.un .trunc .W32 (.reg .rbp)))
  (.lit 0))
/-- `B - 1` against `pc'`. -/
def c1 : SBool := .not (.cmp .eq .W32 (.load 0 48 4) (.load 0 68 4))

end

end X86.Pilot.ExecScalarsRow
