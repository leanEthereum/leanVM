/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.EvLoop

  **`table_sumcheck`'s forms' values** (labels 1319 to 1329): one step of the loop, `evaluate(form, evals)` through
  `FormEvalC` with the form at `s5` and the row's evaluations' slice at `s0 + 0x20`, `s0 + 0x28`; its value stored at
  `s6 - 8`, `s6`; `s5 += 24`, `s6 += 16`; back to label 1319, or to the forms' `dot` (label 1331) at `s5 = s7`. The
  loop by induction on the forms left, over an invariant `I` of the memory.

  ## Main definitions

  * `evM`, `EvWr`

  ## Main results

  * `ev_step`, `ev_loop`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Layout.FormEval.Defs

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Layout.FormEval (FormEvalC FormFail RdH)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The memory after a step: `evaluate`'s value's limbs stored at `s6 - 8`, `s6`. -/
def evM (M : MachineState) (s6 : Word) (v : E) : MachineState :=
  (M.setMem (s6 + 18446744073709551608#64) (Model.limbs v).1).setMem s6 (Model.limbs v).2

set_option rv_sym.heap true in
/-- **Labels 1319 to 1329**, one form: `evaluate(form, evals)` (its stop `FormFail`), the value stored at `s6 - 8`,
`s6`, to label 1319 while `s5 + 24 ≠ s7`, else to label 1331; the saved registers kept but the cursors. -/
theorem ev_step (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nE : Nat} (hE : FormEvalC env p L.evaluate.idx nE)
    (hroom : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat) (h16 : top.toNat % 16 = 0) {M : MachineState}
    (hW : WindowsH env top M) (hst : env.Static M) {f : Form} {cols : List E} {bs : List Hole} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (hrd : RdH env (top + 18446744073709551040#64) (r .x21) 24) (hfm : Layout.FormEval.FormAtH M (r .x21) f bs)
    (hbs : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hcl : cols.length = (M.getMem (r .x8 + 40#64)).toNat)
    (hcr : cols = [] ∨ RdH env (top + 18446744073709551040#64) (M.getMem (r .x8 + 32#64)) (16 * cols.length))
    (hce : ∀ k (h : k < cols.length),
      EAtH M (M.getMem (r .x8 + 32#64) + BitVec.ofNat 64 (16 * k)) (Model.limbs cols[k]))
    (hr0 : inWindow (r .x8 + 32#64) 8 = true) (hr1 : inWindow (r .x8 + 40#64) 8 = true)
    (ha0 : (r .x8 + 32#64).toNat % 8 = 0) (ha1 : (r .x8 + 40#64).toNat % 8 = 0)
    (hw0 : inWindow (r .x22 + 18446744073709551608#64) 8 = true) (hw1 : inWindow (r .x22) 8 = true)
    (hb0 : (r .x22 + 18446744073709551608#64).toNat % 8 = 0) (hb1 : (r .x22).toNat % 8 = 0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → FormFail f cols →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M1, ¬ FormFail f cols → r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 + 24#64 →
      r' .x22 = r .x22 + 16#64 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 →
      r' .x27 = r .x27 → (∀ a : Word, top + 18446744073709551040#64 ≤ a → M1.getMem a = M.getMem a) →
      FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) M M1 → env.Static M1 →
      M1.code = M.code →
      (r .x21 + 24#64 ≠ r .x23 → At p i Q ret top rest 2638 r' (evM M1 (r .x22) (Model.formEvaluateRust f cols))) ∧
      (r .x21 + 24#64 = r .x23 → At p i Q ret top rest 2662 r' (evM M1 (r .x22) (Model.formEvaluateRust f cols)))) :
    At p i Q ret top rest 2638 r M := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2638, 2662] with [hL] using [keepAbove (hE f cols bs)]
  all_goals try first
    | with_reducible exact hr0
    | with_reducible exact hr1
    | with_reducible exact hw0
    | with_reducible exact hw1
    | (have h := hfm; unfold Layout.FormEval.FormAtH VecAtH at h; simpa [GenF.Layouts.Form.terms] using h)
    | (with_reducible refine hW.noCodeAt_of_code ?_ hw0 ?_
       · rw [hret1_20]
       · decide)
    | (with_reducible refine hW.noCodeAt_of_code ?_ hw1 ?_
       · simp only [MachineState.code_setMem, hret1_20]
       · decide)
    | (intro fr st r' m' hs hacc; exact hstop fr st r' m' hs.1 hs.2 hacc)
  · refine (hk _ m1 hret1_16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hret1_19 hret1_14 hret1_15 hret1_20).1 hc
    all_goals first
      | rw [Tactic.rf_get_x2]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
  · refine (hk _ m1 hret1_16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hret1_19 hret1_14 hret1_15 hret1_20).2 hc
    all_goals first
      | rw [Tactic.rf_get_x2]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ev_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ev_step

/-- The value's words: form `k`'s value at `V + 16 k`, `V + 16 k + 8`, for every `k < j`. -/
def EvWr (M : MachineState) (V : Word) (fs : List Form) (cols : List E) (j : Nat) : Prop :=
  ∀ k (hk : k < fs.length), k < j →
    M.getMem (V + BitVec.ofNat 64 (16 * k)) = (Model.limbs (Model.formEvaluateRust fs[k] cols)).1 ∧
    M.getMem (V + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (Model.formEvaluateRust fs[k] cols)).2

/-- **Labels 1319 to 1329, the loop**: from form `j` (of `fs`, at `F + 24 j`, the values' cursor `V + 16 j + 8`) to
label 1331 with every form's value written (`EvWr`), or `evaluate`'s stop; `I` an invariant of the memory that gives
each call's precondition and is kept by a call's frame and by the loop's stores. -/
theorem ev_loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nE : Nat} (hE : FormEvalC env p L.evaluate.idx nE)
    (hroom : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat) (h16 : top.toNat % 16 = 0) {fs : List Form}
    {cols : List E} {bss : Nat → List Hole} {F V R : Word} {I : MachineState → Prop} {r0 : Reg → Word}
    (hFl : F.toNat + 24 * fs.length < 2 ^ 64) (hVl : V.toNat + 16 * fs.length ≤ env.stackLimit.toNat)
    (hV8 : V.toNat % 8 = 0)
    (hVw : ∀ k, k < fs.length → inWindow (V + BitVec.ofNat 64 (16 * k)) 8 = true ∧
      inWindow (V + BitVec.ofNat 64 (16 * k + 8)) 8 = true)
    (hr0 : inWindow (R + 32#64) 8 = true) (hr1 : inWindow (R + 40#64) 8 = true)
    (ha0 : (R + 32#64).toNat % 8 = 0) (ha1 : (R + 40#64).toNat % 8 = 0)
    (hI : ∀ M, I M → WindowsH env top M ∧ env.Static M ∧ cols.length = (M.getMem (R + 40#64)).toNat ∧
      (cols = [] ∨ RdH env (top + 18446744073709551040#64) (M.getMem (R + 32#64)) (16 * cols.length)) ∧
      (∀ k (h : k < cols.length), EAtH M (M.getMem (R + 32#64) + BitVec.ofNat 64 (16 * k)) (Model.limbs cols[k])) ∧
      ∀ k (hk : k < fs.length), RdH env (top + 18446744073709551040#64) (F + BitVec.ofNat 64 (24 * k)) 24 ∧
        Layout.FormEval.FormAtH M (F + BitVec.ofNat 64 (24 * k)) fs[k] (bss k) ∧
        ∀ b ∈ bss k, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hIc : ∀ M M1, I M → FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) M M1 →
      env.Static M1 → M1.code = M.code → I M1)
    (hIs : ∀ M k v, k < fs.length → I M → I (evM M (V + BitVec.ofNat 64 (16 * k + 8)) v))
    (hstop : ∀ fr st r' m', r' .x10 = 2 → (∃ k, ∃ hk : k < fs.length, FormFail fs[k] cols) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M', (∀ k (hk : k < fs.length), ¬ FormFail fs[k] cols) → r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = R → r' .x9 = r0 .x9 → r' .x18 = r0 .x18 → r' .x19 = r0 .x19 → r' .x20 = r0 .x20 →
      r' .x24 = r0 .x24 → r' .x25 = r0 .x25 → r' .x26 = r0 .x26 → r' .x27 = r0 .x27 → I M' →
      EvWr M' V fs cols fs.length → At p i Q ret top rest 2662 r' M') :
    ∀ n j (r : Reg → Word) (M : MachineState), fs.length - j = n → j < fs.length →
      r .x2 = top + 18446744073709551040#64 → r .x8 = R → r .x9 = r0 .x9 → r .x18 = r0 .x18 →
      r .x19 = r0 .x19 → r .x20 = r0 .x20 → r .x24 = r0 .x24 → r .x25 = r0 .x25 → r .x26 = r0 .x26 →
      r .x27 = r0 .x27 → r .x21 = F + BitVec.ofNat 64 (24 * j) → r .x22 = V + BitVec.ofNat 64 (16 * j + 8) →
      r .x23 = F + BitVec.ofNat 64 (24 * fs.length) → I M → EvWr M V fs cols j →
      (∀ k (hk : k < fs.length), k < j → ¬ FormFail fs[k] cols) → At p i Q ret top rest 2638 r M := by
  have htl := top.isLt
  have eV : ∀ x, x ≤ 16 * fs.length + 8 → (V + BitVec.ofNat 64 x).toNat = V.toNat + x := fun x hx => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eF : ∀ x, x ≤ 24 * fs.length → (F + BitVec.ofNat 64 x).toNat = F.toNat + x := fun x hx => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have m8 : (18446744073709551608#64 : Word).toNat = 18446744073709551608 := rfl
  have nS : ∀ k, k < fs.length → ∀ o, o ≤ 8 →
      ¬ StackW env (top + 18446744073709551040#64) (fun _ => False) (V + BitVec.ofNat 64 (16 * k + o)) :=
    fun k hk o ho => by
      rintro (⟨h1, -⟩ | h)
      · rw [eV _ (by omega)] at h1; omega
      · exact h
  intro n
  induction n with
  | zero => intro j r M hn hj; omega
  | succ n ih =>
    intro j r M hn hj h2 h8 h9 h18 h19 h20 h24 h25 h26 h27 h21 h22 h23 hIM hWr hnf
    obtain ⟨hWM, hsM, hcl, hcr, hce, hfs⟩ := hI M hIM
    obtain ⟨hrd, hfm, hbs⟩ := hfs j hj
    have hs8 : V + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = V + BitVec.ofNat 64 (16 * j) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, eV _ (by omega), eV _ (by omega), m8]; omega
    have h0 : (V + BitVec.ofNat 64 (16 * j)) = V + BitVec.ofNat 64 (16 * j + 0) := rfl
    refine ev_step hp hL hE hroom h16 hWM hsM (f := fs[j]) (bs := bss j) h2 (by rw [h21]; exact hrd)
      (by rw [h21]; exact hfm) hbs (by rw [h8]; exact hcl) (by rw [h8]; exact hcr) (by rw [h8]; exact hce)
      (by rw [h8]; exact hr0) (by rw [h8]; exact hr1) (by rw [h8]; exact ha0) (by rw [h8]; exact ha1)
      (by rw [h22, hs8]; exact (hVw j hj).1) (by rw [h22]; exact (hVw j hj).2)
      (by rw [h22, hs8, eV _ (by omega)]; omega) (by rw [h22, eV _ (by omega)]; omega)
      (fun fr st r' m' h10 hf hacc => hstop fr st r' m' h10 ⟨j, hj, hf⟩ hacc) ?_
    intro r' M1 hnj e2 e8 e9 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 hab hfr hst1 hcd
    have hI1 : I (evM M1 (r .x22) (Model.formEvaluateRust fs[j] cols)) := by
      rw [h22]; exact hIs _ j _ hj (hIc M M1 hIM hfr hst1 hcd)
    have hWr1 : EvWr (evM M1 (r .x22) (Model.formEvaluateRust fs[j] cols)) V fs cols (j + 1) := by
      intro k hk hkj
      unfold evM
      rw [h22, hs8]
      have nA : V + BitVec.ofNat 64 (16 * j) ≠ V + BitVec.ofNat 64 (16 * j + 8) :=
        Tactic.ne_of_toNat (by rw [eV _ (by omega), eV _ (by omega)]; omega)
      by_cases hkj' : k = j
      · subst hkj'
        rw [MachineState.getMem_setMem_ne nA, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
        exact ⟨rfl, rfl⟩
      · have n1 : V + BitVec.ofNat 64 (16 * k) ≠ V + BitVec.ofNat 64 (16 * j + 8) :=
          Tactic.ne_of_toNat (by rw [eV _ (by omega), eV _ (by omega)]; omega)
        have n2 : V + BitVec.ofNat 64 (16 * k) ≠ V + BitVec.ofNat 64 (16 * j) :=
          Tactic.ne_of_toNat (by rw [eV _ (by omega), eV _ (by omega)]; omega)
        have n3 : V + BitVec.ofNat 64 (16 * k + 8) ≠ V + BitVec.ofNat 64 (16 * j + 8) :=
          Tactic.ne_of_toNat (by rw [eV _ (by omega), eV _ (by omega)]; omega)
        have n4 : V + BitVec.ofNat 64 (16 * k + 8) ≠ V + BitVec.ofNat 64 (16 * j) :=
          Tactic.ne_of_toNat (by rw [eV _ (by omega), eV _ (by omega)]; omega)
        rw [MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n3,
          MachineState.getMem_setMem_ne n4, hfr _ (nS k hk 8 (by omega)),
          show V + BitVec.ofNat 64 (16 * k) = V + BitVec.ofNat 64 (16 * k + 0) from rfl,
          hfr _ (nS k hk 0 (by omega))]
        exact hWr k hk (by omega)
    have hnf1 : ∀ k (hk : k < fs.length), k < j + 1 → ¬ FormFail fs[k] cols := fun k hk hkj => by
      by_cases hkj' : k = j
      · subst hkj'; exact hnj
      · exact hnf k hk (by omega)
    have e21' : r .x21 + 24#64 = F + BitVec.ofNat 64 (24 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [h21, BitVec.toNat_add, eF _ (by omega), eF _ (by omega)]
      have : (24#64 : Word).toNat = 24 := rfl
      omega
    have e22' : r .x22 + 16#64 = V + BitVec.ofNat 64 (16 * (j + 1) + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [h22, BitVec.toNat_add, eV _ (by omega), eV _ (by omega)]
      have : (16#64 : Word).toNat = 16 := rfl
      omega
    constructor
    · intro hne
      have hj1 : j + 1 < fs.length := by
        by_contra hc
        apply hne
        rw [e21', h23, show j + 1 = fs.length by omega]
      exact ih (j + 1) r' _ (by omega) hj1 e2 (e8.trans h8) (e9.trans h9) (e18.trans h18) (e19.trans h19)
        (e20.trans h20) (e24.trans h24) (e25.trans h25) (e26.trans h26) (e27.trans h27) (e21.trans e21')
        (e22.trans e22') (e23.trans h23) hI1 hWr1 hnf1
    · intro heq
      have hj1 : j + 1 = fs.length := by
        rw [e21', h23] at heq
        have := congrArg BitVec.toNat heq
        rw [eF _ (by omega), eF _ (by omega)] at this
        omega
      refine hk r' _ (fun k hk' => hnf1 k hk' (by omega)) e2 (e8.trans h8) (e9.trans h9) (e18.trans h18)
        (e19.trans h19) (e20.trans h20) (e24.trans h24) (e25.trans h25) (e26.trans h26) (e27.trans h27) hI1 ?_
      rw [← hj1]; exact hWr1

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ev_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ev_loop

end Rv64mc.ProofF.Bus.TableSumcheck
