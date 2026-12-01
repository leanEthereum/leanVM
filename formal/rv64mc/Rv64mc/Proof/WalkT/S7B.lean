/-
  Rv64mc.Proof.WalkT.S7B

  The middle pieces of `S7a` (template labels 585 to 632): `ring_switch` (61) through `rs_sealed`, its `Err` into the
  result and `X192`, the ring weight's words stored into the frame (`J606`); `committed` (57) through `cm_sealed`, its
  `Err` into the result and `X192`, else `J632`.

  ## Main results

  * `cm_of_lay`, `pb1`, `pb2`
-/

import Rv64mc.Proof.WalkT.S7Calls
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk vecOk_of)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **The placements' slice** (words at `sp + 0x268`, `0x270`) of the `Layout`: none, or in a window and aligned. -/
theorem cm_of_lay {env : Env} {top : Word} {regs : Reg → Word} {M : MachineState} (h : LayS env top regs M)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (M.getMem (top + 18446744073709550976#64)).toNat = 0 ∨
      (InWin env (M.getMem (top + 18446744073709550968#64)) (24 * (M.getMem (top + 18446744073709550976#64)).toNat) ∧
        (M.getMem (top + 18446744073709550968#64)).toNat % 8 = 0) := by
  obtain ⟨⟨lm, -, -, -, -, ⟨-, ⟨-, -, hb, -⟩, hl⟩, -⟩, -⟩ := h
  simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    BitVec.add_assoc, BitVec.reduceAdd] at hb
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl
  rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709550976#64)).toNat with h0 | h0
  · exact .inl h0
  · rcases hb with hb | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2
      exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩

/-- **Labels 585 to 606**: `ring_switch`; its `Err` into the result and `X192`, else the ring weight's words into the
    frame, `J606`. -/
theorem pb1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hrs : Whir.RingSwitchT.specT env p L.ringSwitch.idx needR) :
    Part env p i need 1170 J585 [(1212, J606), (384, X192)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g606 : Goes env p i Q ret top rest regs m 1212 J606 := houts (1212, J606) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hpt, hs⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hrs' := rs_sealed (ret := ret) hrs hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt hs))))
  clear hB hO hR7 hpt hs
  rv_introT hR'
  rv_symT hp stop [1212, 384] with [hL, hlim] using [hrs']
  · obtain ⟨hB, hO, hR7, hpt, hs⟩ := hX.down
    unfold RsPre
    exact ⟨rfl, rfl, rfl, rfl, hs, hpt, hB, hO, hR7⟩
  · unfold RsPost at hret1_16
    obtain ⟨bB, -, ⟨bL, b3, -⟩, -⟩ := hret1_16
    exact g192 _ _ (x192_out bB bL b3 hC hlim rfl)
  · unfold RsPost at hret1_16
    obtain ⟨hB, hO, bR, bok⟩ := hret1_16
    have hR : R7 env top regs m1 (R .x22) := bR
    obtain ⟨o1, o2⟩ := bok hc
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have cm := cm_of_lay hR.1 hnx1
    obtain ⟨hB, hO, hR, n1⟩ := st7m (top + 18446744073709551408#64) (m1.getMem (top + 18446744073709551080#64))
    obtain ⟨hB, hO, hR, n2⟩ := st7m (top + 18446744073709551416#64) (m1.getMem (top + 18446744073709551088#64))
    obtain ⟨hB, hO, hR, n3⟩ := st7m (top + 18446744073709551392#64) (m1.getMem (top + 18446744073709551104#64))
    obtain ⟨hB, hO, hR, n4⟩ := st7m (top + 18446744073709551400#64) (m1.getMem (top + 18446744073709551112#64))
    refine g606 _ _ ⟨⟨rfl, rfl, hB, hO⟩, hR, h0, cm, ?_, ?_⟩
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o1.mono (by rw [n4, n3, n2, n1])
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o2.mono (by rw [n4, n3, n2, n1])

/-- **Labels 606 to 632**: `committed`; its `Err` into the result and `X192`, else `J632`. -/
theorem pb2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out) :
    Part env p i need 1212 J606 [(1264, J632), (384, X192)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g632 : Goes env p i Q ret top rest regs m 1264 J632 := houts (1264, J632) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hs, v1, v2⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hcm' := cm_sealed (ret := ret) hcm hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hs (And.intro v1 v2)))))
  clear hB hO hR7 hs v1 v2
  rv_introT hR'
  rv_symT hp stop [1264, 384] with [hL, hlim] using [hcm']
  · obtain ⟨hB, hO, hR7, hs, v1, v2⟩ := hX.down
    unfold CmPreS
    exact ⟨rfl, rfl, hs, hB, hO, hR7, v1, v2⟩
  all_goals
    unfold CmPostS at hret1_16
    obtain ⟨bB, bO, bR, b1, b2⟩ := hret1_16
  · exact g632 _ _ ⟨⟨rfl, rfl, bB, bO⟩, bR, h0, b1, b2⟩
  · exact g192 _ _ (x192_out bB bR.1 bR.2.1 hC hlim rfl)

end Rv64mc.Proof.WalkT
