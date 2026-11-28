/-
  Rv64mc.Proof.Layout.ProdB

  `prod` (192) never aborts where the heap at entry holds its budget (`prodSpecB`): the monomial's 16-byte block and
  `Form::term`'s, each with `alloc`'s rounding. `alloc` is called under `Fits` (`AllocB`), so its block is not null
  and `panic_nounwind_fmt` is reached on no path, and `Form::term` under its second contract (`TermB`), its `Fits`
  from the entry's and the heap use of `alloc` and `gpow` (which keeps `NEXT`). The proof is `ProdT.total`'s.

  ## Main definitions

  * `prodBudget`, `ProdPreB`, `prodSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ProdT
import Rv64mc.Proof.Layout.TermB

namespace Rv64mc.Proof.Layout.ProdB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Constant
open Rv64mc.Gen.Verifier.Layout.Prod (Link tmpl)

open Rv64mc.Proof.Layout.Prod
open Rv64mc.Spec.Runtime (AllocPre AllocPost)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.TermB (termBudget)

/-- `prod`'s budget: the monomial's block of two indices and `Form::term`'s, each with `alloc`'s rounding. -/
def prodBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 70

/-- The precondition with no abort: the total one and `Fits`. -/
def ProdPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (ColPre env regs m ∧ SretWin env regs m) ∧ Fits env prodBudget regs m

/-- **`prod` with no abort**, with `need` bytes of stack. -/
def prodSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ProdPreB env)
    (fun regs m r' m' => Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m')
    Term.Out

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i need needG : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hal : HoldsT env p L.alloc.idx 0 (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hgpow : HoldsT env p L.gpow.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Layout.Gpow.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hterm : TermB.specB env p L.term.idx)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hn : 64 + needG ≤ need)
    (hn' : 64 + Spec.Layout.Term.need ≤ need) : prodSpecB env p i need := by
  rv_autoT hp stop [66] with [hL, hn, hn'] using [hal, hgpow, hpanic]
  · show (env.next m).toNat + ((16#64 : Word).toNat + 7) ≤ env.heapEnd.toNat
    unfold prodBudget at hpre_10
    simp only [show (16#64 : Word).toNat = 16 from rfl]
    omega
  all_goals
    have h64 : env.stackLimit.toNat + 64 ≤ top.toNat := by
      have := hpre_3; simp only [Spec.Layout.Term.need] at hn'; omega
    have hr16 : (r1 .x10).toNat + 16 ≤ env.heapEnd.toNat := by
      have := hret1_14.2.1; simp only [BitVec.toNat_ofNat] at hret1_18; omega
    have hr1 : (r1 .x10).toNat < env.stackLimit.toNat := by have := env.layout; omega
    have hn1 : (env.next m1).toNat + termBudget regs m ≤ env.heapEnd.toNat := by
      have h19 : (env.next m1).toNat ≤ (env.next m).toNat + ((16#64 : Word).toNat + 7) := hret1_19
      unfold prodBudget at hpre_10
      unfold termBudget
      simp only [show (16#64 : Word).toNat = 16 from rfl] at h19
      omega
  · exact absurd hc (by rw [BitVec.lt_def] at hc_2 ⊢; omega)
  · have hnk : (env.next m4).toNat + termBudget regs m ≤ env.heapEnd.toNat := by have := hret4_18; omega
    rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x11).toNat, (regs .x12).toNat] (Model.gpowRust (regs .x13))
      (env.next m) (r1 .x10) 2]
    · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
      all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len,
        List.length_map, List.length_cons, List.length_nil]
      · rv_mem; rfl
      · rv_mem; rfl
      · rv_mem; rfl
      · have := (env.next m1).isLt
        simp only [BitVec.toNat_ofNat] at hret1_18; omega
      · simp only [BitVec.toNat_ofNat] at hret1_18
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · simp only [Nat.mul_zero, List.map_cons, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.add_zero]
          rw [keep4_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_ne (Tactic.ne_add (by decide)), MachineState.getMem_setMem_eq]
        · simp only [Nat.mul_one, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hr8 : (r1 .x10 + 8#64).toNat < env.stackLimit.toNat := by
            rw [Tactic.toNat_add_lit _ _ 8 rfl]; have := env.layout; omega
          rw [keep4_2 (r1 .x10 + 8#64) (Or.inl (by rv_mem; rw [Tactic.toNat_add_lit _ _ 8 rfl]; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr8)
              (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_eq]
    · have e : BitVec.ofNat 64 (regs .x13).toNat = regs .x13 := by simp
      simp only [Model.prodRust, e]
      have hmin : min (regs .x11).toNat (regs .x12).toNat = (regs .x11).toNat := by
        rw [BitVec.lt_def] at hc_2; omega
      have hmax : max (regs .x11).toNat (regs .x12).toNat = (regs .x12).toNat := by
        rw [BitVec.lt_def] at hc_2; omega
      rw [hmin, hmax]; exact hret1_16
  · have hnk : (env.next m5).toNat + termBudget regs m ≤ env.heapEnd.toNat := by have := hret5_18; omega
    rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x12).toNat, (regs .x11).toNat] (Model.gpowRust (regs .x13))
      (env.next m) (r1 .x10) 2]
    · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
      all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len,
        List.length_map, List.length_cons, List.length_nil]
      · rv_mem; rfl
      · rv_mem; rfl
      · rv_mem; rfl
      · have := (env.next m1).isLt
        simp only [BitVec.toNat_ofNat] at hret1_18; omega
      · simp only [BitVec.toNat_ofNat] at hret1_18
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · simp only [Nat.mul_zero, List.map_cons, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.add_zero]
          rw [keep5_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_ne (Tactic.ne_add (by decide)), MachineState.getMem_setMem_eq]
        · simp only [Nat.mul_one, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hr8 : (r1 .x10 + 8#64).toNat < env.stackLimit.toNat := by
            rw [Tactic.toNat_add_lit _ _ 8 rfl]; have := env.layout; omega
          rw [keep5_2 (r1 .x10 + 8#64) (Or.inl (by rv_mem; rw [Tactic.toNat_add_lit _ _ 8 rfl]; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr8)
              (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_eq]
    · have e : BitVec.ofNat 64 (regs .x13).toNat = regs .x13 := by simp
      simp only [Model.prodRust, e]
      have hmin : min (regs .x11).toNat (regs .x12).toNat = (regs .x12).toNat := by
        rw [BitVec.lt_def] at hc; omega
      have hmax : max (regs .x11).toNat (regs .x12).toNat = (regs .x11).toNat := by
        rw [BitVec.lt_def] at hc; omega
      rw [hmin, hmax]; exact hret1_16
  · have hab : regs .x12 = regs .x11 := BitVec.le_antisymm hc_2 hc
    have hnk : (env.next m6).toNat + termBudget regs m ≤ env.heapEnd.toNat := by have := hret6_18; omega
    rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x12).toNat, (regs .x11).toNat] (Model.gpowRust (regs .x13))
      (env.next m) (r1 .x10) 2]
    · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
      all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len,
        List.length_map, List.length_cons, List.length_nil]
      · rv_mem; rfl
      · rv_mem; rfl
      · rv_mem; rfl
      · have := (env.next m1).isLt
        simp only [BitVec.toNat_ofNat] at hret1_18; omega
      · simp only [BitVec.toNat_ofNat] at hret1_18
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · simp only [Nat.mul_zero, List.map_cons, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.add_zero]
          rw [keep6_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_ne (Tactic.ne_add (by decide)), MachineState.getMem_setMem_eq]
        · simp only [Nat.mul_one, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hr8 : (r1 .x10 + 8#64).toNat < env.stackLimit.toNat := by
            rw [Tactic.toNat_add_lit _ _ 8 rfl]; have := env.layout; omega
          rw [keep6_2 (r1 .x10 + 8#64) (Or.inl (by rv_mem; rw [Tactic.toNat_add_lit _ _ 8 rfl]; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr8)
              (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_eq, hab]
    · have e : BitVec.ofNat 64 (regs .x13).toNat = regs .x13 := by simp
      simp only [Model.prodRust, e]
      have hmin : min (regs .x11).toNat (regs .x12).toNat = (regs .x12).toNat := by rw [hab]; simp
      have hmax : max (regs .x11).toNat (regs .x12).toNat = (regs .x11).toNat := by rw [hab]; simp
      rw [hmin, hmax]; exact hret1_16

/-- `ProdPreB` at the heap end `hE = NEXT + 70`: the result's slot `Owned`, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (ProdPreB env) ret top regs m)
    (hle : (env.next m).toNat + prodBudget regs m = hE.toNat) : ProdPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hP, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨hP, Multilinear.OwnSliceB.inWin_lower hw hP hlim hn hge, ha⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`prod`'s heap use**: `NEXT` at most `70` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : prodSpecB env p i need)
    (hl : ∀ hE, prodSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (ProdPreB env)
      (fun regs m r' m' =>
        Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + prodBudget regs m) Term.Out :=
  HoldsT.within (Pre := ProdPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.ProdB

/-- info: 'Rv64mc.Proof.Layout.ProdB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ProdB.total
