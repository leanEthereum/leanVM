module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the row's walks to the copy

Region 0 is the frame from its return slot (`F8`, 1752 bytes, a frame offset `o` at `o + 8`); `t` the table, `n =
rW t` its counts. `wR1 t` (869): the row's words `pc` (512), `fp` (516) and the bytecode read (`520 + 4 n`), the
room check `cap - len < 3 + n` against the header at `736 + 24 t`, to the copy (887) or `grow_amortized`'s call (back
at 1052). `wR2 t` (1052): `Ok` checked (the `ud2` at 228 otherwise), the length reloaded, to the copy.
-/

namespace X86.Pilot.ExecScalarsRow

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- Table `t`'s counts. -/
def rW (t : Nat) : Nat := if t = 2 then 1 else if t = 5 then 26 else 3

/-- At the row: RAX the last count's end, R15 the row's end, RBX the table. -/
def SR1 (t : Nat) : SState :=
  init [1752] [(.rsp, .ptr 0 8), (.rax, .ptr 0 (520 + 4 * rW t)), (.r15, .ptr 0 (532 + 4 * rW t)), (.rbx, .lit t)]
/-- Back from `grow_amortized`: R14 the header. -/
def SR2 (t : Nat) : SState := init [1752] [(.rsp, .ptr 0 8), (.r14, .ptr 0 (744 + 24 * t))]

sym_walk wR1_0 := run code jumps [887] 869 (SR1 0)
sym_walk wR1_1 := run code jumps [887] 869 (SR1 1)
sym_walk wR1_2 := run code jumps [887] 869 (SR1 2)
sym_walk wR1_3 := run code jumps [887] 869 (SR1 3)
sym_walk wR1_4 := run code jumps [887] 869 (SR1 4)
sym_walk wR1_5 := run code jumps [887] 869 (SR1 5)
sym_walk wR2_0 := run code jumps [887] 1052 (SR2 0)
sym_walk wR2_1 := run code jumps [887] 1052 (SR2 1)
sym_walk wR2_2 := run code jumps [887] 1052 (SR2 2)
sym_walk wR2_3 := run code jumps [887] 1052 (SR2 3)
sym_walk wR2_4 := run code jumps [887] 1052 (SR2 4)
sym_walk wR2_5 := run code jumps [887] 1052 (SR2 5)

/-- The room check: `3 + n > cap - len`. -/
def gC (t : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 (.lit (3 + rW t)) (.bin .sub .W64 (.load 0 (744 + 24 * t) 8) (.load 0 (760 + 24 * t) 8))))
    (.not (.cmp .eq .W64 (.lit (3 + rW t)) (.bin .sub .W64 (.load 0 (744 + 24 * t) 8) (.load 0 (760 + 24 * t) 8))))

/-- The row's words and the registers both leaves of `wR1 t` share. -/
def r1Com (t : Nat) (S : SState) : Bool :=
  S.regions == [1752] && loadSym S.mem 0 520 4 == .un .trunc .W32 (.load 0 432 8) &&
    loadSym S.mem 0 524 4 == .un .trunc .W32 (.reg .r14) &&
    loadSym S.mem 0 (528 + 4 * rW t) 4 == .un .trunc .W32 (.load 0 56 8) &&
    S.reg .r12 == some (.lit (3 + rW t)) && S.reg .r13 == some (.load 0 (760 + 24 * t) 8) &&
    S.reg .r14 == some (.ptr 0 (744 + 24 * t)) && S.reg .r15 == some (.lit (12 + 4 * rW t)) &&
    S.reg .rbp == some (.reg .rbp)

/-- `grow_amortized(header, len, 3 + n, 4, 4)`'s call. -/
def r1Call (t : Nat) (S : SState) : Bool :=
  r1Com t S && S.reg .rsp == some (.ptr 0 0) &&
    writesWithin S [(0, 0, 8), (0, 520, 528), (0, 528 + 4 * rW t, 532 + 4 * rW t)] &&
    S.reg .rdi == some (.ptr 0 (744 + 24 * t)) && S.reg .rsi == some (.load 0 (760 + 24 * t) 8) &&
    S.reg .rdx == some (.lit (3 + rW t)) && S.reg .rcx == some (.lit 4) && S.reg .r8 == some (.lit 4)

/-- The copy without growing. -/
def r1Cut (t : Nat) (S : SState) : Bool :=
  r1Com t S && S.reg .rsp == some (.ptr 0 8) && writesWithin S [(0, 520, 528), (0, 528 + 4 * rW t, 532 + 4 * rW t)]

/-- Back at the copy: the length reloaded. -/
def r2Cut (t : Nat) (S : SState) : Bool :=
  S.regions == [1752] && S.reg .rsp == some (.ptr 0 8) && writesWithin S [] &&
    S.reg .r13 == some (.load 0 (760 + 24 * t) 8) && S.reg .rbp == some (.reg .rbp) &&
    S.reg .r12 == some (.reg .r12) && S.reg .r14 == some (.ptr 0 (744 + 24 * t)) && S.reg .r15 == some (.reg .r15)

theorem wR1_0_f : r1Call 0 wR1_0.S0 = true ∧ r1Cut 0 wR1_0.S1 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem wR1_1_f : r1Call 1 wR1_1.S0 = true ∧ r1Cut 1 wR1_1.S1 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem wR1_2_f : r1Call 2 wR1_2.S0 = true ∧ r1Cut 2 wR1_2.S1 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem wR1_3_f : r1Call 3 wR1_3.S0 = true ∧ r1Cut 3 wR1_3.S1 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem wR1_4_f : r1Call 4 wR1_4.S0 = true ∧ r1Cut 4 wR1_4.S1 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem wR1_5_f : r1Call 5 wR1_5.S0 = true ∧ r1Cut 5 wR1_5.S1 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem wR2_0_f : r2Cut 0 wR2_0.S1 = true := by decide +kernel
theorem wR2_1_f : r2Cut 1 wR2_1.S1 = true := by decide +kernel
theorem wR2_2_f : r2Cut 2 wR2_2.S1 = true := by decide +kernel
theorem wR2_3_f : r2Cut 3 wR2_3.S1 = true := by decide +kernel
theorem wR2_4_f : r2Cut 4 wR2_4.S1 = true := by decide +kernel
theorem wR2_5_f : r2Cut 5 wR2_5.S1 = true := by decide +kernel

end

end X86.Pilot.ExecScalarsRow
