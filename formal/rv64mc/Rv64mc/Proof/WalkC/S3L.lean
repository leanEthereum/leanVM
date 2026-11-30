/-
  Rv64mc.Proof.WalkC.S3L

  `walk`'s combined part `S3C`, the tables' loop (template labels 170 to 175, pc 340 to step 176 at pc 352):
  `WalkB.s3loopX`'s and `WalkW.s3loopW`'s loop in one, `n_constraints` through its contract with no abort and its
  value (`ncC`), `SQ` kept across each call (`SQ.keepF`).

  ## Main results

  * `s3loopC`
-/

import Rv64mc.Proof.WalkC.S3Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM Agree M3 FrameW mem_call)
open Rv64mc.Proof.WalkW (CCs F3 OpW nCs)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

private theorem ofNat_addC (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod])

/-- `Ground` kept by a memory keeping the transcript's first word. -/
private theorem ground_keepL {top : Word} {M X : MachineState}
    (h : Transcript.TranscriptOkB.Ground M (tr top) false) (hk : X.getMem (tr top) = M.getMem (tr top)) :
    Transcript.TranscriptOkB.Ground X (tr top) false := by
  show X.getMem (tr top) = 0#64
  rw [hk]; exact h

/-- **The tables' loop with no abort, functionally** (steps 170 to 175), to step 176. -/
theorem s3loopC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hncT : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {P : Word} (hP : WalkT.POk env P)
    (g352 : Goes env p i Q ret top rest regs m 352 (C3C bc pi pf)) :
    Goes env p i Q ret top rest regs m 340 (L170C P 0 bc pi pf) := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hhe := hW.heapEnd_le
  have hnc' := ncC hnc hncT
  obtain ⟨p1, p2, p3⟩ := hP
  suffices h : ∀ k R M, TabIC env bc pi pf ret top regs m P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 6 R M ⟨hI, by omega, by omega⟩
  refine Total.loop (I := rvIsa) (TabIC env bc pi pf ret top regs m P) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hj, h19, h20⟩, hXB, hG, hN, h26, h24, hTab⟩, hHX⟩,
    ⟨hF, hOp, h24W⟩, hSQ⟩, hk1, hk6⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hT1 := hTab.1
  have e19 : R .x19 = P + BitVec.ofNat 64 (72 + 80 * (6 - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega)
  have hop : M.getMem (R .x19) = BitVec.ofNat 64 (6 - k) := by rw [e19]; exact hTab.2 _ (by omega)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22 e19
  have hX := PLift.up (And.intro hM3 (And.intro hpM (And.intro hXB (And.intro hG (And.intro hTab hHX)))))
  have hY := PLift.up (And.intro hF (And.intro hOp hSQ))
  replace hC := fun (_ : True) => hC
  clear hM3 hpM hXB hG hTab hHX hF hOp hSQ
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352] with [hL, hlim] using [hnc']
  · rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  all_goals
    obtain ⟨hM3, hpM, hXB, hG, hTab, hHX⟩ := hX.down
    obtain ⟨hF, hOp, hSQ⟩ := hY.down
    have hpost := hret1_16
    unfold NcPostC at hpost
    obtain ⟨⟨-, hn1⟩, hq⟩ := hpost
    have hq := WalkW.ncQ hq
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
    rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    have hs1 : ∀ b : Word, FrameW top b → m1.getMem b = M.getMem b := fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hM3' := hM3.keep hA1 (by omega) hs1
    have hHX' := hHX.keep hA1 (by omega) hs1
    have hXB' := hXB.keep hM3 hB (hC trivial) hlim hA1 (hB1.2.2.2.trans hB.2.2.2.symm) hs1
    have hG' := ground_keepL hG (keep1_1 _ (Tactic.le_of_toNat (by
      rw [esp, show (tr top).toNat = top.toNat - 1112 by tn]; omega)))
    have hF' := F3D.keep (hC trivial) hB hM3 hA1 (by omega) hal (fun a h1 h2 => hr1 a (by omega) fun h => h)
      rfl rfl rfl rfl hF
    have hSQ' := hSQ.keepF hF.toF3 hA1 (by omega) hs1
    have hOp' := hOp.keep hA1
    have hN' := le_trans hn1 hN
    have hTab' := hTab.keep hA1
    have e : (R .x19 + 80#64).toNat = (R .x19).toNat + 80 := toNat_add_ofNat (by omega)
  · have hk : 2 ≤ k := by
      refine Nat.not_lt.1 fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e, h19, h20]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, by omega,
      by show (R .x19 + 80#64).toNat = _; rw [e, h19]; omega, h20⟩, hXB', hG', hN', h26, ?_, hTab'⟩, hHX'⟩,
      ⟨hF', hOp', ?_⟩, hSQ'⟩, by omega, by omega⟩
    · show r1 .x10 + R .x24 = _
      rw [hq, h24, ofNat_addC, show 6 - (k - 1) = 6 - k + 1 by omega]
      simp only [WalkB.ncPart]
    · show r1 .x10 + R .x24 = _
      rw [hq, h24W, show 6 - (k - 1) = 6 - k + 1 by omega]
      exact WalkW.nCs_succ _ (by omega)
  · have hk : k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [e, h19, h20] at this; omega
    refine g352 _ _ ⟨⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, hXB', hG', hN', h26, ?_⟩,
      hHX'⟩, ⟨hF', ?_⟩, hSQ'⟩
    · show (r1 .x10 + R .x24).toNat = _
      rw [hq, h24, ofNat_addC, hk, ← WalkB.ncPart_six]
      rfl
    · show r1 .x10 + R .x24 = _
      rw [hq, h24W, hk]
      exact WalkW.nCs_succ 5 (by decide)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s3loopC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s3loopC
