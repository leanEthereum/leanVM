/-
  Rv64mcFaithful.ProofF.Walk.P4

  **P4** (labels 301 to 431): from `C3`, `grinding_bits(n_constraints + 3)` inlined (346 to 428) on the constraints'
  count of a layout `build_layout` made (`2`, so the bits are `0`), then `grind_check` (431), its post read into
  `C4` by cases on the Model. `grind_check` stops only at `grindFail`, which needs nonzero bits: no stop is reached.

  ## Main results

  * `g4`
-/

import Rv64mcFaithful.ProofF.Walk.P3Model
import Rv64mcFaithful.ProofF.Walk.P3Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (C3 C4)

variable {V : Ent} {L : Link} {need : Nat}

set_option maxHeartbeats 216000 in -- one executor run over `grind_check`'s call, then `C4`'s two Model cases
set_option rv_sym.heap true in
/-- **P4** (labels 301 to 431): the grind's bits, `grind_check`, to `C4`. -/
theorem g4 : G4 := by
  intro V L need hO hK v k lv r M hC
  obtain ⟨hd, hrun, hnC, hal25, hhv, htr, hheap⟩ := hC
  have hfr := hd.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nG, hgc, hnG⟩ := hO.callees.grind
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hcd : M.code = V.m0.code := hfr.code
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hcd
  have hst : V.env.Static M := hfr.static
  have hn2 : nConstraintsOf v.l = 2 := Cut.nConstraints_built hrun.a.built
  rw [hn2] at hnC
  have hb0 : Cut.bitsOf v.l = 0 := Cut.bitsOf_built hrun.a.built
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.pbs, b ∈ V.live ∧ InHeapB V.env b := fun b hb =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b hb).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have htA : TranscriptAtH V.env M (V.sp + 248#64) v.t4 V.pbs := etA ▸ htr.at_
  have hq : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    have := htr.proof; rw [etA] at this; unfold proofAddr at this; rwa [addK_addK] at this
  clear htr
  have stash : True → Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k ∧
      Cut.RunB V.bc V.pi V.pf v ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M k.toB 6 (alignSize 48) := fun _ => ⟨hd, hrun, hheap⟩
  clear hd hrun hheap hfr
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [864] with [hL, hnG] using [hgc v.t4 V.pbs]
  all_goals try (exfalso; rw [hnC] at hc; revert hc; decide)
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · rw [hnC]; decide
  · -- Budget note: no stop. `grind_check`'s only stop is `grindFail` at the bits passed, here `0` (a layout
    -- `build_layout` made has two constraints), and `grindFail` needs nonzero bits.
    intro fr st r' m' hs hacc
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x11, hnC] at hs
    exact absurd hs.2.1 (by decide)
  · simp only [hnC, BinOp.eval, UnOp.eval] at hret3_16
    simp only [BitVec.reduceAdd, BitVec.reduceOr, BitVec.reduceHShiftRight, BitVec.reduceXOr, BitVec.reduceAnd,
      BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceULT, Width.bits] at hret3_16
    simp only [Bool.false_eq_true, ite_false, BitVec.reduceSub, BitVec.reduceAnd, BitVec.reduceSetWidth,
      BitVec.reduceSignExtend, BitVec.reduceToNat] at hret3_16
    obtain ⟨hd, hrun, hheap⟩ := stash trivial
    have hW : ∀ a, StackW V.env V.sp (fun a ↦ (V.sp + 248#64).toNat ≤ a.toNat ∧
        a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize) a →
        V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by
      simp only [StackW, e248, GenF.Layouts.Transcript.byteSize] at ha; omega
    have hsp : (Cut.spOf V.R0).toNat + 0x620 ≤ 2 ^ 64 := by rw [hO.sp_eq]; omega
    have hal8 : (Cut.spOf V.R0).toNat % 8 = 0 := by
      have : V.top.toNat % 16 = 0 := hO.fx.ctx.al
      rw [hO.sp_eq]; omega
    have h168 : M.getMem (V.sp + 168#64) = 4#64 := by have := hd.halvesCap; rwa [hO.sl_eq] at this
    refine hK v k lv _ m3 ⟨hd.keep (hO.fr_stk hd.fr hret3_14 hW (Tactic.rf_get_x2 ..) hret3_15 hret3_17)
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩ hsp hal8
      (fun b hb => heapAt_bnd hheap b (by simp [Cut.Bk.toB, hb]))
      (fun y hy => hret3_14 y fun hw => by
        rw [hO.sp_eq] at hy; simp only [StackW, e248, GenF.Layouts.Transcript.byteSize] at hw; omega)
      (bk_stk hheap hret3_14 fun a ha => (hW a ha).1), hrun, by rw [hb0]; exact fun h => h.1 rfl,
      ⟨(Tactic.rf_get_x22 ..).trans (by rw [hnC, hn2]), (Tactic.rf_get_x24 ..).trans (by rw [hnC, hn2]; rfl)⟩,
      (Tactic.rf_get_x25 ..).trans hal25, ?_, heapAt_stk hheap hret3_14 fun a ha => (hW a ha).1, ?_⟩
    · rw [Tactic.rf_get_x21, Tactic.rf_get_x8, h168]; exact hhv
    · rw [hb0]
      split
      · rename_i t' hrun'
        rw [hrun'] at hret3_16
        obtain ⟨h10, htr', hpa⟩ := hret3_16
        refine ⟨(Tactic.rf_get_x10 ..).trans h10, ⟨etA ▸ htr', ?_⟩⟩
        rw [etA, hpa]; unfold proofAddr; rw [addK_addK]; exact hq
      · rename_i hrun'
        rw [hrun'] at hret3_16
        rw [Tactic.rf_get_x10]
        exact GrindCheckC.err_ne_ok hret3_16.1

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.g4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.g4
