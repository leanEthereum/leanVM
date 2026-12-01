/-
  Rv64mc.Proof.Whir.NovelEvalB

  `novel_eval(coefficients, what)` never aborts where `coefficients.len() ≤ 2^len(what)` and the heap at entry holds
  `neBudget` (`specB`): `NovelEvalT`'s contract with no stopping set under `PreB`, its proof over `novel_basis`'
  no-abort contract with its heap use (`NovelBasisB`, whose `count` is the coefficients' length and whose budget is
  `neBudget`). Both slices, unless empty, lie below `NEXT` or on the stack (`Placed`), for `HoldsT.within`.

  ## Main definitions

  * `neBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.NovelEvalT
import Rv64mc.Proof.Whir.NovelBasisB

namespace Rv64mc.Proof.Whir.NovelEvalB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.NovelEvalT
open Rv64mc.Gen.Verifier.Whir.NovelEval (Link tmpl)

/-- `novel_eval`'s heap: `novel_basis`' budget at `count = coefficients.len()` (`a1`), `len(what)` (`a3`). -/
def neBudget (regs : Reg → Word) (_m : MachineState) : Nat := 400 * (regs .x11).toNat + 160 * (regs .x13).toNat + 16

/-- The precondition with no abort: `PreT`, `coefficients.len() ≤ 2^len(what)`, `Fits`, both slices, unless empty,
    `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x11).toNat ≤ 2 ^ (regs .x13).toNat ∧ Fits env neBudget regs m ∧
    ((regs .x13).toNat = 0 ∨ Placed env m (regs .x12) (8 * (regs .x13).toNat)) ∧
    ((regs .x11).toNat = 0 ∨ Placed env m (regs .x10) (16 * (regs .x11).toNat))

/-- **`novel_eval` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True)

set_option rv_sym.heap true in
/-- **`novel_eval` never aborts**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS : Nat} (hnB : 112 + needB ≤ need) (hnS : 112 + needS ≤ need)
    (hnb : HoldsT env p L.novelBasis.idx needB (NovelBasisB.PreB env)
      (fun regs m r' m' => NovelBasisT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + NovelBasisB.nbBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hsum : Field.ESumNovelT.SumSafeT env p L.sumMapZipIterEIntoIterKNovelEvalClosure0.idx needS) :
    specB env p i need := by
  rv_autoT hp with [hL] using [hnb, hsum]
  -- the coefficients
  · exact (eslice hpre_6).1
  · exact (eslice hpre_6).2
  all_goals
    obtain ⟨hcA, hpA, hcV, hpV, hlV⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 m1
    simp only [BitVec.reduceAdd] at hpA hpV hlV
    rw [hcA, hpA] at hret1_19
    rw [hcV, hlV] at hret1_21
    have hk := kslice hret1_19 hret1_21 (Nat.le_trans (by unfold Env.Live at *; omega) hret1_14.2.1)
  -- the basis
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    simp [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, BitVec.add_right_inj]
    have := hk.1
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  · exact hk.2.2

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + neBudget`: both slices `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + neBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, hs, -, hn, ⟨⟨hc, hk⟩, hb, hf, hpk, hpc⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨?_, ?_⟩, hb, ?_, hpk, hpc⟩
  · rcases hc with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hpc with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp' hn hge, ha⟩
  · rcases hk with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hpk with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp' hn hge, ha⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`novel_eval`'s heap use**: `NEXT` at most `neBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + neBudget regs m) :=
  HoldsT.within (Pre := PreB) (B := neBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.NovelEvalB

/-- info: 'Rv64mc.Proof.Whir.NovelEvalB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.NovelEvalB.total
