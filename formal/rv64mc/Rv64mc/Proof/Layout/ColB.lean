/-
  Rv64mc.Proof.Layout.ColB

  `col` (179) never aborts where the heap at entry holds its budget (`colSpecB`): the monomial's 8-byte block and
  `Form::term`'s, each with `alloc`'s rounding. `alloc` is called under `Fits` (`AllocB`), so its block is not null
  and `panic_nounwind_fmt` is reached on no path, and `Form::term` under its second contract (`TermB`), its `Fits`
  from the entry's and the heap use of `alloc` and `gpow` (which keeps `NEXT`). The proof is `ColT.total`'s.

  ## Main definitions

  * `colBudget`, `ColPreB`, `colSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ColT
import Rv64mc.Proof.Layout.TermB

namespace Rv64mc.Proof.Layout.ColB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Constant
open Rv64mc.Spec.Runtime (AllocPre AllocPost)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.TermB (termBudget)
open Rv64mc.Gen.Verifier.Layout.Col (Link tmpl)

/-- `col`'s budget: the monomial's block of one index and `Form::term`'s, each with `alloc`'s rounding. -/
def colBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 62

/-- The precondition with no abort: the total one and `Fits`. -/
def ColPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (ColPre env regs m ∧ SretWin env regs m) ∧ Fits env colBudget regs m

/-- **`col` with no abort**, with `need` bytes of stack. -/
def colSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ColPreB env)
    (fun regs m r' m' => Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m r' m') Term.Out

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i need needG : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hal : HoldsT env p L.alloc.idx 0 (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hgpow : HoldsT env p L.gpow.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Layout.Gpow.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hterm : TermB.specB env p L.term.idx)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hn : 64 + needG ≤ need)
    (hn' : 64 + Spec.Layout.Term.need ≤ need) : colSpecB env p i need := by
  rv_autoT hp stop [50] with [hL, hn, hn'] using [hal, hgpow, hpanic]
  · show (env.next m).toNat + ((8#64 : Word).toNat + 7) ≤ env.heapEnd.toNat
    unfold colBudget at hpre_10
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  have hnx : (env.next m3).toNat + termBudget regs m ≤ env.heapEnd.toNat := by
    have h19 : (env.next m1).toNat ≤ (env.next m).toNat + ((8#64 : Word).toNat + 7) := hret1_19
    unfold colBudget at hpre_10
    unfold termBudget
    simp only [show (8#64 : Word).toNat = 8 from rfl] at h19
    omega
  have h64 : env.stackLimit.toNat + 64 ≤ top.toNat := by
    have := hpre_3; simp only [Spec.Layout.Term.need] at hn'; omega
  have hr1 : (r1 .x10).toNat < env.stackLimit.toNat := by
    have := hret1_14.2.1; have := env.layout; simp only [BitVec.toNat_ofNat] at hret1_18; omega
  rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x11).toNat] (Model.gpowRust (regs .x12)) (env.next m) (r1 .x10) 1]
  · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
    all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len, List.length_map,
      List.length_singleton]
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · have := (env.next m1).isLt
      simp only [BitVec.toNat_ofNat] at hret1_18; omega
    · simp only [List.length_map, List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simp only [Nat.mul_zero, List.map_cons, List.map_nil, List.getElem_cons_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      have h8 := hret1_18
      simp only [BitVec.toNat_ofNat] at h8
      rw [BitVec.add_zero, keep3_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
      repeat rw [MachineState.getMem_setMem_ne
        (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
      rw [MachineState.getMem_setMem_eq]
  · have e : BitVec.ofNat 64 (regs .x12).toNat = regs .x12 := by simp
    simpa [Model.colRust, e] using hret1_16

/-- `ColPreB` at the heap end `hE = NEXT + 62`: the result's slot `Owned`, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (ColPreB env) ret top regs m)
    (hle : (env.next m).toNat + colBudget regs m = hE.toNat) : ColPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hP, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨hP, Multilinear.OwnSliceB.inWin_lower hw hP hlim hn hge, ha⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`col`'s heap use**: `NEXT` at most `62` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : colSpecB env p i need)
    (hl : ∀ hE, colSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (ColPreB env)
      (fun regs m r' m' => Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + colBudget regs m) Term.Out :=
  HoldsT.within (Pre := ColPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.ColB

/-- info: 'Rv64mc.Proof.Layout.ColB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ColB.total
