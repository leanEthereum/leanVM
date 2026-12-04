/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.FpDot

  **`table_sumcheck`'s two `dot`s** through `DotC`: the constraints' (labels 1270 to 1279), the powers' slice at
  `(s2, s1)` and the constraints' `Vec` at the frame's `0x198`, to label 1280; the forms' (labels 1330 to 1336),
  `dot(fps, values)` with the form powers' slice at the frame's `0x50`, `0x58`, the values' at `(s4, s1)` (`s4 = 8`
  dangling from label 1330), to label 1337. Each stops where `Model.dotRust` fails.

  ## Main results

  * `fp_dot`, `fp_dot0`, `cs_dot`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (DotC ESliceH)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 1331 to 1336**: `dot(fps, values)` with `fps`'s slice read from the frame's `0x50`, `0x58` and the
values' in `(s4, s1)`; a return gives `Model.dotRust`'s value in `(a0, a1)` at label 1337 with the saved registers
and every word at or above `sp` kept; the stop is `dot`'s. -/
theorem fp_dot (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nD : Nat} (hD : DotC env p L.dot.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0) {M : MachineState}
    (hW : WindowsH env top M) (hst : env.Static M) {fps vals : List E} {P N : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (m120 : M.getMem (top + 18446744073709551120#64) = P)
    (m128 : M.getMem (top + 18446744073709551128#64) = N)
    (hF : ESliceH env (top + 18446744073709551040#64) P N fps M)
    (hV : ESliceH env (top + 18446744073709551040#64) (r .x20) (r .x9) vals M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → Model.dotRust fps vals = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' v, Model.dotRust fps vals = some v → r' .x2 = top + 18446744073709551040#64 →
      r' .x10 = (Model.limbs v).1 → r' .x11 = (Model.limbs v).2 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      (∀ a : Word, top + 18446744073709551040#64 ≤ a → M'.getMem a = M.getMem a) →
      FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) M M' →
      env.Static M' → M'.code = M.code → At p i Q ret top rest 2674 r' M') :
    At p i Q ret top rest 2662 r M := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  subst m120 m128
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨v1, v2, v3⟩ := hV
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2674] with [hL] using [keepAbove (hD fps vals)]
  all_goals first
    | (intro k hk; rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact f2.2 k hk)
    | (intro k hk; rw [Tactic.rf_set_x1, Tactic.rf_get_x12]; exact v2.2 k hk)
    | (intro fr st r' m' hs hacc; exact hstop fr st r' m' hs.1 hs.2 hacc)
    | (obtain ⟨v, hv, h10, h11⟩ := hret1_16
       exact hk _ m1 v hv rfl (by rw [Tactic.rf_get_x10]; exact h10) (by rw [Tactic.rf_get_x11]; exact h11) rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hret1_17 hret1_14 hret1_15 hret1_18)

set_option rv_sym.heap true in
/-- **Label 1330**: no forms, the values' pointer `8` (dangling), to `fp_dot`. -/
theorem fp_dot0 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nD : Nat} (hD : DotC env p L.dot.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0) {M : MachineState}
    (hW : WindowsH env top M) (hst : env.Static M) {fps vals : List E} {P N : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (m120 : M.getMem (top + 18446744073709551120#64) = P)
    (m128 : M.getMem (top + 18446744073709551128#64) = N)
    (hF : ESliceH env (top + 18446744073709551040#64) P N fps M)
    (hV : ESliceH env (top + 18446744073709551040#64) 8#64 (r .x9) vals M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → Model.dotRust fps vals = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' v, Model.dotRust fps vals = some v → r' .x2 = top + 18446744073709551040#64 →
      r' .x10 = (Model.limbs v).1 → r' .x11 = (Model.limbs v).2 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = 8#64 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      (∀ a : Word, top + 18446744073709551040#64 ≤ a → M'.getMem a = M.getMem a) →
      FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) M M' →
      env.Static M' → M'.code = M.code → At p i Q ret top rest 2674 r' M') :
    At p i Q ret top rest 2660 r M := by
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2662] with [hL]
  exact fp_dot hp hL hD hroom h16 hW hst rfl m120 m128 hF (by rw [Tactic.rf_get_x20, Tactic.rf_get_x9]; exact hV)
    hstop fun r' M' v hv e2 e10 e11 e8 e9 e18 e19 e20 => hk r' M' v hv e2 e10 e11 e8 e9 e18 e19 e20

set_option rv_sym.heap true in
/-- **Labels 1270 to 1279**: `dot(cps[cursor..][..n_k], cons)`, the powers' slice at `(s2, s1)` and the constraints'
`Vec` read from the frame's `0x1a0`, `0x1a8`; a return gives `Model.dotRust`'s value in `(s11, s2)`, the constraints'
pointer in `s3` and their capacity in `a3` at label 1280; the stop is `dot`'s. -/
theorem cs_dot (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nD : Nat} (hD : DotC env p L.dot.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0) {M : MachineState}
    (hW : WindowsH env top M) (hst : env.Static M) {cps cons : List E} {P N : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (m456 : M.getMem (top + 18446744073709551456#64) = P)
    (m464 : M.getMem (top + 18446744073709551464#64) = N)
    (hF : ESliceH env (top + 18446744073709551040#64) (r .x18) (r .x9) cps M)
    (hV : ESliceH env (top + 18446744073709551040#64) P N cons M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → Model.dotRust cps cons = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' v, Model.dotRust cps cons = some v → r' .x2 = top + 18446744073709551040#64 →
      r' .x27 = (Model.limbs v).1 → r' .x18 = (Model.limbs v).2 → r' .x19 = P →
      r' .x13 = M.getMem (top + 18446744073709551448#64) → r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x20 = r .x20 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 →
      r' .x26 = r .x26 → (∀ a : Word, top + 18446744073709551040#64 ≤ a → M'.getMem a = M.getMem a) →
      FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) M M' →
      env.Static M' → M'.code = M.code → At p i Q ret top rest 2560 r' M') :
    At p i Q ret top rest 2540 r M := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  subst m456 m464
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨v1, v2, v3⟩ := hV
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2560] with [hL] using [keepAbove (hD cps cons)]
  all_goals first
    | (intro k hk; rw [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact f2.2 k hk)
    | (intro k hk; rw [Tactic.rf_set_x1, Tactic.rf_get_x12]; exact v2.2 k hk)
    | (intro fr st r' m' hs hacc; exact hstop fr st r' m' hs.1 hs.2 hacc)
    | (obtain ⟨v, hv, h10, h11⟩ := hret1_16
       exact hk _ m1 v hv rfl (by rw [Tactic.rf_get_x27]; exact h10) (by rw [Tactic.rf_get_x18]; exact h11)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x13 ..) rfl rfl rfl rfl rfl rfl rfl rfl rfl hret1_17 hret1_14
        hret1_15 hret1_18)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.fp_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp_dot

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.cs_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cs_dot

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.fp_dot0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp_dot0

end Rv64mc.ProofF.Bus.TableSumcheck
