module

public import X86.Pilot.LiftWalks

/-!
# Pilot: `stack_open::basis::Terms::lift`'s pool task, the `out` update's checks (New_call_31)

The update `out[c0 + j] ^= fold_row(...)` at directive 297 (`LiftWalks.wO c0`, `j` the walk's variable 0, below
`64 - c0`): its four exits and its writes, one decision per range of `c0`.
-/

namespace X86.Pilot.LiftWalks

open X86.Sym X86.Code.F.New_call_31

@[expose] public section

/-- The conditions of the `out` update's exits: the run goes on, `done < len`, another ring. -/
def cJ : SBool := .cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .r13)
def cD : SBool := .and (.not (.cmp .ult .W64 (.load 0 176 8) (.load 0 64 8)))
  (.not (.cmp .eq .W64 (.load 0 176 8) (.load 0 64 8)))
def cR : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 88) (.load 0 88 8)) (.load 0 112 8))

/-- Word `o` (`o < 2`) of `out`'s element `c0 + i`. -/
def oL (c0 i o : Nat) : Sym := .load 0 (736 + 16 * (c0 + i) + 8 * o) 8

/-- The read of element `c0 + var 0` from element `c0 + i` on, `n` more after it: the executor's case split, the last
element its default. -/
def rdF (c0 o : Nat) : Nat → Nat → Sym
  | 0, i => oL c0 i o
  | n + 1, i => .ite (.cmp .eq .W64 (.var 0) (.lit i)) (oL c0 i o) (rdF c0 o n (i + 1))

/-- Word `o` of element `c0 + i` after the update at `c0 + var 0`. -/
def oW (c0 i o : Nat) : Sym :=
  .ite (.cmp .eq .W64 (.var 0) (.lit i)) (.bin .xor .W64 (rdF c0 o (63 - c0) 0) (.reg (if o = 0 then .rax else .rcx)))
    (oL c0 i o)

/-- The update's writes: each element from `c0` its `oW`, nothing else. -/
def oWr (c0 : Nat) (lf : Leaf) : Bool :=
  lf.S.reg .rsp == some (.ptr 0 32) && lf.S.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    kp lf.S [.rbp, .r12, .r13] &&
    (List.range (64 - c0)).all (fun i => loadSym lf.S.mem 0 (736 + 16 * (c0 + i)) 8 == oW c0 i 0 &&
      loadSym lf.S.mem 0 (744 + 16 * (c0 + i)) 8 == oW c0 i 1) &&
    writesWithin lf.S [(0, 736 + 16 * c0, 1760)] && lf.S.regions == [2816]

/-- The update at `c0 + j` (`j` var 0): the run's next element, the next run, the next ring, or the copy-out. -/
def oOk (c0 : Nat) : Bool :=
  match wO c0 with
  | some [l0, l1, l2, l3] =>
    l0.stop == .at 266 && l0.conds == [(cJ, true)] && l0.S.reg .r14 == some (.ptr 0 (736 + 16 * c0)) &&
      l1.stop == .at 228 && l1.conds == [(cD, true), (cJ, false)] && l2.stop == .at 174 &&
      l2.conds == [(cR, true), (cD, false), (cJ, false)] && l3.stop == .at 316 &&
      l3.conds == [(cR, false), (cD, false), (cJ, false)] &&
      [l1, l2, l3].all (fun lf => lf.S.reg .rax == some (.load 0 64 8) && lf.S.reg .r8 == some (.load 0 176 8) &&
        lf.S.reg .r9 == some (.load 0 168 8) && lf.S.reg .r14 == some (.load 0 40 8)) &&
      [l2, l3].all (fun lf => lf.S.reg .rdx == some (.bin .add .W64 (.lit 88) (.load 0 88 8))) &&
      [l0, l1, l2, l3].all (oWr c0)
  | _ => false


theorem o_ok0 : ∀ c0 < 8, oOk (8 * 0 + c0) = true := by decide +kernel

theorem o_ok1 : ∀ c0 < 8, oOk (8 * 1 + c0) = true := by decide +kernel

theorem o_ok2 : ∀ c0 < 8, oOk (8 * 2 + c0) = true := by decide +kernel

theorem o_ok3 : ∀ c0 < 8, oOk (8 * 3 + c0) = true := by decide +kernel

theorem o_ok4 : ∀ c0 < 8, oOk (8 * 4 + c0) = true := by decide +kernel

theorem o_ok5 : ∀ c0 < 8, oOk (8 * 5 + c0) = true := by decide +kernel

theorem o_ok6 : ∀ c0 < 8, oOk (8 * 6 + c0) = true := by decide +kernel

theorem o_ok7 : ∀ c0 < 8, oOk (8 * 7 + c0) = true := by decide +kernel

theorem o_ok : ∀ c0 < 64, oOk c0 = true := fun c0 h => by
  have e : c0 = 8 * (c0 / 8) + c0 % 8 := by omega
  have hq : c0 / 8 < 8 := by omega
  have hr : c0 % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [e]
  generalize c0 / 8 = q at hq
  generalize c0 % 8 = r at hr
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact o_ok0 r hr
  · exact o_ok1 r hr
  · exact o_ok2 r hr
  · exact o_ok3 r hr
  · exact o_ok4 r hr
  · exact o_ok5 r hr
  · exact o_ok6 r hr
  · exact o_ok7 r hr

end

end X86.Pilot.LiftWalks
