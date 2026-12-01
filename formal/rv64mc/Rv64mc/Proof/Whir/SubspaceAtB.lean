/-
  Rv64mc.Proof.Whir.SubspaceAtB

  `<verifier::whir::Subspace>::at(&self, x)` never aborts where the heap at entry holds `saBudget` (`specB`):
  `SubspaceAtT`'s contract with no stopping set under `PreB`. Its one allocation is the result's block of
  `roots.len()` words (`saBudget = 8 roots.len() + 7`); `Fits` bounds those bytes, so the size check passes, and
  `alloc` under `Fits` never returns null, so `handle_error` is not reached. Only the entry (`total`) is restated: the
  parts after the allocation (`mid_ok`, `loop`, `fin_ok`) allocate nothing and are `SubspaceAtT`'s.

  ## Main definitions

  * `saBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.SubspaceAtT
import Rv64mc.Proof.Whir.SubspaceRootsB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.SubspaceAtB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3 ovf)
open Rv64mc.Proof.Whir.SubspaceAtT
open Rv64mc.Gen.Verifier.Whir.Subspace.At (Link tmpl)

/-- `Subspace::at`'s heap: `roots.len()` words (`roots`' length at `a1 + 16`) and `alloc`'s rounding. -/
def saBudget (regs : Reg → Word) (m : MachineState) : Nat := 8 * (m.getMem (regs .x11 + 16#64)).toNat + 7

/-- The precondition with no abort: `PreT`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env saBudget regs m

/-- **`Subspace::at` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Vec.byteSize)

set_option rv_sym.heap true in
/-- **`Subspace::at` never aborts where the heap holds `saBudget`**: the allocation of `roots.len()` words under
    `Fits`, the zip's length, then the loop or the exit. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needR needA needH : Nat} (hnB : 128 + needB ≤ need) (hnS : 128 + needS ≤ need)
    (hnR : 128 + needR ≤ need) (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB) (hsp : Field.SpreadT.specT env p L.spread.idx needS)
    (hrd : Field.ReduceT.specT env p L.reduce.idx needR) 
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) : specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hv1 : VecT env m (regs .x11) 8 := ⟨hpre_14, ⟨hpre_15, hpre_16, hpre_17, hpre_18⟩, hpre_19⟩
  have hv2 : VecT env m (regs .x11 + 24#64) 8 := ⟨hpre_20, ⟨hpre_21, hpre_22, hpre_23, hpre_24⟩, hpre_25⟩
  clear hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25
  obtain ⟨hr60, hi60, hsrc⟩ := src_of hv1 hv2
  have hfin := fin_ok env p i L hp hk hpre_3 (by omega) hpre_27 hpre_28 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩) rfl
  have hmid := mid_ok env p i L hp hpre_3 (by omega) hpre_27 hpre_28 hpre_10 hpre_11 (hpre_2 ▸ ⟨hpre_12, hpre_13⟩)
    hr60 hi60 hsrc hfin
    (loop env p i L hp hL hnB hnS hnR hbm hsp hrd hpre_3 hpre_27 hpre_28 (by omega) hfin)
  clear hfin
  have hf : (env.next m).toNat + saBudget regs m ≤ env.heapEnd.toNat := hpre_26
  unfold saBudget at hf
  have hhe' := hpre_28.heapEnd_le
  rv_symT hp stop [62] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)] using [hal, hhe]
  · refine hmid _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rv_closeT
    exact .inl rfl
  · rw [shl3 (by omega)]; omega
  · unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [shl3 (by omega)]
    omega
  · refine hmid _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rv_closeT
    · refine .inr ⟨by have := hpre_28.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      rw [shl3 (by omega)] at hret1_18; omega
    · exact .inr hret1_16

/-- `PreB` at the heap end `hE = NEXT + saBudget`: the slot and the `Subspace` `Owned` (below `NEXT` or above the
    stack pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + saBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho, hw1, ha1, ho1, hv1, hv2⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hl1 := hw1.lt
  have pl : ∀ (a : Word) (n : Nat), env.Owned m (regs .x2) a n → n ≤ 48 → Runtime.WinB.Placed env m a n :=
    fun a n hoa hn => by
      rcases hoa.1 with h1 | h1
      · exact .inl h1
      · rw [ht] at h1
        exact .inr (show env.stackLimit.toNat ≤ a.toNat by omega)
  have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
  refine ⟨⟨Runtime.WinB.InWin.lower hw (pl _ _ ho (by omega)) hn hge, ha, ho,
    Runtime.WinB.InWin.lower hw1 (pl _ _ ho1 (by omega)) hn hge, ha1, ho1,
    Runtime.WinB.VecT.lower hv1 ?_ hn hge, Runtime.WinB.VecT.lower hv2 ?_ hn hge⟩, ?_⟩
  · have := pl _ _ ho1 (Nat.le_refl _)
    unfold Runtime.WinB.Placed at this ⊢
    simp only [Layouts.Vec.byteSize]
    omega
  · have := pl _ _ ho1 (Nat.le_refl _)
    unfold Runtime.WinB.Placed at this ⊢
    simp only [Layouts.Vec.byteSize]
    rw [e24]
    omega
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`Subspace::at`'s heap use**: `NEXT` at most `saBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + saBudget regs m)
      (SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.SubspaceAtB

/-- info: 'Rv64mc.Proof.Whir.SubspaceAtB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceAtB.total
