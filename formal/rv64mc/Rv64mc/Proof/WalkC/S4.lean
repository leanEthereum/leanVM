/-
  Rv64mc.Proof.WalkC.S4

  `walk`'s part `S4` (template labels 252 to 285, pc 504) with no abort and functionally, from `I252D` to `I285C`:
  `WalkB.s4X`'s run (the `split_at` check refuted, `dot`, the four stack stores, `table_sumcheck`) carrying `I252D`'s
  functional facts, `dot` through `dotC` (its value `dot (powers[2..]) totals`, the Model's `kDot` target) and
  `table_sumcheck` through `tsC` (`H54Pt` and `TableSumcheckBF.FnTF`) at the Model's arguments (`tsPreW`).

  Its end is `I285C`: `I285X` and `F285s`, whose `Sep5` is `sep5_of` (`S4Sep`) from `F252D`'s `LKO` kept by the
  calls' agreement, `SQ`, the claims' buffer below `NEXT` at the entry (`ClaimsV`'s `BufT`) and the rows fresh since
  then (`tsC`'s `RowsFr`).

  ## Main definitions

  * `S4D`

  ## Main results

  * `s4D`
-/

import Rv64mc.Proof.WalkC.S4Pre
import Rv64mc.Proof.WalkC.S4Sep

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.WalkW (InvW)
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM B4 H5 I252 I285 X192 Agree)
open Rv64mc.Proof.WalkB (LayM OodW ClaimsFit pDepth FormsQ lay cS4 k3 k4 wB cS5 cS6 cS7 cS8 cS9 cP66)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `S4D`: `S4C` from the strengthened `I252D`. -/
def S4D (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 504 I252D [(570, I285C), (384, X192C)]

private theorem nc_sumC4 : Model.nConstraintsRust.sum = 2 := by decide

/-- **`S4D`**: `dot` and `table_sumcheck` with no abort and functionally, from `I252D` to `I285C`. -/
theorem s4D (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD n54 : Nat} (hnD : 1264 + needD ≤ need) (hn54 : 1264 + n54 ≤ need)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSafeT.PreS env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hdotT : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx needD)
    (h54 : WalkB.H54Pt env p L.tableSumcheck.idx n54)
    (hF : Bus.TableSumcheckB.BF.FnTF env p L.tableSumcheck.idx n54) : S4D env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW hx2 hC hCB _ hCF houts R M hI
  have g285 : Goes env p i Q ret top rest regs m 570 (I285C bc pi pf) := houts (570, I285C) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨⟨hR, hR8, hB, hO⟩, h22, h21, hLS, hW3, hCl, hbp, ⟨ct, htot⟩, hpw, hlen⟩, hTB, hLM⟩, hH, hHB⟩,
    ⟨g, bus, xp, tk, ⟨⟨hRun, hT⟩, hGh, hFrF, hBus, hEV, hCC, hPt, hTot, hFm, hFl⟩, hLK⟩, hSQ⟩ := hI
  obtain ⟨l, bc', hBL, hOk, hRk, hO6, hCF', hpd, hFQ, h26, h24⟩ := hLM
  have hLM' : LayM env M (lay top) (fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709550496#64)) (lay top)
        (M.getMem (top + 18446744073709550464#64)).toNat 4 M ∧
      (M.getMem (top + 18446744073709550488#64)).toNat = pDepth l ∧
      FormsQ env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat) :=
    ⟨l, bc', hBL, hOk, hRk, hO6, hCF', hpd, hFQ⟩
  have hfit : (env.next M).toNat + cS4 ≤ env.heapEnd.toNat := by
    have f1 := hTB.2.2
    have f2 := hCB.fit
    have ew : wB = k3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f2
    linarith
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB4 : B4 env ret top regs m (R .x18) (R .x23) (R .x24) M := ⟨hB, hO, hLS, hW3, hCl, hbp, hpw, hlen⟩
  -- the Model's values
  have ht := WalkW.s3_tables hGh.1.choose_spec
  have hdt := dotC hdot hdotT hne (xp.drop 2) bus.totals
  have hts := tsC (ret := ret) (M := M) (c18 := R .x18) (c23 := R .x23) (n := R .x24) h54 hF hC hlim htop hal
    g.layout.tables g.layout.tableLogHeights bus.forms (xp.take (g.layout.tables.map Model.TableRust.nConstraints).sum)
    (xp.drop (g.layout.tables.map Model.TableRust.nConstraints).sum) bus.point (dot (xp.drop 2) bus.totals) tk
  have hX := PLift.up (And.intro hB4 (And.intro htot (And.intro hH (And.intro hHB (And.intro hLM'
    (And.intro hTB (And.intro hfit (And.intro h26 h24))))))))
  have hY := PLift.up (And.intro hRun (And.intro hT (And.intro hGh (And.intro hFrF (And.intro hBus (And.intro hEV
    (And.intro hCC (And.intro hPt (And.intro hTot (And.intro hFm (And.intro hFl (And.intro hSQ (And.intro ht
    hLK)))))))))))))
  clear hB hO hLS hW3 hCl hbp hB4 htot hH hHB hLM' hTB hfit h26 h24 hBL hOk hRk hO6 hCF' hpd hFQ hCB hdot hdotT hne
    hRun hT hGh hFrF hBus hEV hCC hPt hTot hFm hFl hSQ ht hLK
  rv_introT hR'
  rv_symT hp stop [570, 1468] with [hL, hlim] using [hdt, hts]
  -- `split_at(n_constraints)`: the powers are `n_constraints + 3` long
  · exfalso
    obtain ⟨hB4, -, -, -, -, -, -, -, h24⟩ := hX.down
    have h := BitVec.lt_def.1 hc
    rw [hB4.2.2.2.2.2.2.2, BitVec.toNat_add, h24, nc_sumC4] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  · obtain ⟨hB4, htot, -, -, -, -, -, h26, h24⟩ := hX.down
    obtain ⟨-, -, -, -, -, hEV, -, -, hTot, -⟩ := hY.down
    have hn : R .x24 = 2#64 := BitVec.eq_of_toNat_eq (by rw [h24, nc_sumC4]; rfl)
    unfold DotPreC
    refine ⟨?_, dotPreW hEV hB4.2.2.2.2.2.2.2 hn hTot h26 ?_ rfl rfl rfl rfl⟩ <;>
      exact WalkB.dot_preB hB4.2.2.2.2.2.2.1 hB4.2.2.2.2.2.2.2 hc htot hnx h26 rfl rfl rfl rfl
  · obtain ⟨hB4, -, hH, hHB, hLM', hTB, hfit, h26, h24⟩ := hX.down
    obtain ⟨s0, s24, sf, sk, sc, ss⟩ := WalkT.st4 (v0 := M.getMem (top + 18446744073709550488#64)) (v1 := r1 .x10)
      (v2 := r1 .x11) (v3 := R .x21) hlim hret1_14 keep1_1 hret1_17 hret1_15
    unfold TsPreC
    refine ⟨?_, ?_⟩
    · unfold WalkB.TsPreX WalkT.TsPreH WalkT.TsPre
      refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, s0, s24.trans h21, sf, sk, sc, ss,
        hB4⟩, hH⟩, ?_, hfit, hTB.1, hTB.2.1, h24, hLM', hHB⟩
      have hn1 := hret1_16
      unfold DotPostC at hn1
      obtain ⟨⟨-, hn1⟩, -⟩ := hn1
      rw [WalkB.st4_next hlim]
      omega
    · obtain ⟨hRun, hT, hGh, hFrF, hBus, hEV, hCC, hPt, hTot, hFm, hFl, -, -, -⟩ := hY.down
      have hn : R .x24 = 2#64 := BitVec.eq_of_toNat_eq (by rw [h24, nc_sumC4]; rfl)
      have hl5 := (lens_of hEV hB4.2.2.2.2.2.2.2 hn hTot h26).1
      have hd : Model.dotRust (xp.drop 2) bus.totals = some (dot (xp.drop 2) bus.totals) :=
        Model.dotRust_eq (by rw [List.length_drop, hl5, (lens_of hEV hB4.2.2.2.2.2.2.2 hn hTot h26).2])
      have hq := hret1_16
      unfold DotPostC WalkW.DotQ Spec.Multilinear.Dot.Post at hq
      obtain ⟨q10, q11⟩ := hq.2 _ hd
      refine tsPreW (ret := ret) (c23 := R .x23) hC hlim htop hal ?_ ?_ ?_ hn hGh hBus
        ⟨hFrF, hCC, hPt, hTot, hFm, hFl⟩ hEV hl5 hT
      · unfold WalkT.TsPre
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, s0, s24.trans h21, sf, sk, sc, ss,
          hB4⟩
      · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
        exact q10
      · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
        exact q11
  · unfold TsPostC at hret2_16
    obtain ⟨hX2, ⟨hPM, hRF⟩, hA, hKW⟩ := hret2_16
    unfold WalkB.TsPostX WalkT.TsPostH WalkT.TsPost at hX2
    obtain ⟨⟨⟨bB, bO, bL, b3, bC, bR⟩, hH'⟩, hSP, hn4, hLM2, hHB'⟩ := hX2
    obtain ⟨hB4, -, -, -, -, hTB, -, h26, h24⟩ := hX.down
    obtain ⟨hRun, -, hGh, hFrF, hBus, hEV, hCC, hPt, hTot, hFm, hFl, hSQ, ht, hLK⟩ := hY.down
    have hn : R .x24 = 2#64 := BitVec.eq_of_toNat_eq (by rw [h24, nc_sumC4]; rfl)
    obtain ⟨hl5, hl3⟩ := lens_of hEV hB4.2.2.2.2.2.2.2 hn hTot h26
    have hd : Model.dotRust (xp.drop 2) bus.totals = some (dot (xp.drop 2) bus.totals) :=
      Model.dotRust_eq (by rw [List.length_drop, hl5, hl3])
    obtain ⟨lm, hLW⟩ := hB4.2.2.1.1
    have hG := (show WalkW.G3 env bc top M g bus (R .x18) (R .x25) (R .x26) from
      ⟨hFrF, hCC, hPt, hTot, hFm, hFl⟩).keep hA (by omega) hal
      (fun b hb => hKW b (by unfold WalkT.FrameW at hb; omega) (by unfold WalkT.FrameW at hb; omega)
        (by unfold WalkT.FrameW at hb; omega) (by unfold WalkT.FrameW at hb; omega))
      (fun b h1 h2 => hKW b (by omega) (by omega) (by omega) (by omega)) hLW.2.2.2.2.2.2.1 hC.bc.2.1
      (WalkW.bcOwned hC hB4.1)
    have hSQ' := SQ.keepC (top := top) (c := R .x23) hSQ hCC ⟨hA.next, hA.below⟩
      (hKW _ (by tn) (.inl (by tn)) (.inl (by tn)) (by tn)) (hKW _ (by tn) (.inl (by tn)) (.inl (by tn)) (by tn))
    refine g285 _ _ ⟨⟨⟨⟨⟨rfl, hR8, bB, bO⟩, h22, bL, b3, bC, bR⟩, hSP, ?_, hLM2⟩, hH', hHB'⟩, ?_⟩
    · have e4 : k4 = k3 + cS4 := rfl
      have h3 := hTB.2.2
      rw [e4]
      linarith
    · have k496 := hKW (top + 18446744073709550496#64) (by tn) (.inl (by tn)) (.inl (by tn)) (by tn)
      have k440 := hKW (top + 18446744073709550440#64) (by tn) (.inl (by tn)) (.inl (by tn)) (by tn)
      have hLK' : LKO env bc top m2 (R .x23) (m2.getMem (top + 18446744073709550496#64))
          (m2.getMem (top + 18446744073709550440#64)) g := by
        rw [k496, k440]
        refine hLK.keep ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, fun b hb => ?_⟩
        unfold InRange at hb
        rw [show (WalkW.lay top).toNat = top.toNat - 752 by tn] at hb
        exact hKW b (by omega) (.inl (by omega)) (.inr (by omega)) (by omega)
      have hBuf : (R .x23).toNat = 0 ∨
          (m2.getMem (top + 18446744073709550496#64)).toNat + 48 * (R .x23).toNat ≤ (env.next M).toNat := by
        rw [k496]
        rcases hB4.2.2.2.2.1.1 with h | ⟨-, h, -⟩
        · exact .inl h
        · unfold Env.Live at h; exact .inr (by rw [Nat.mul_comm]; exact h)
      refine ⟨g, bus, xp, _, tk, WalkW.RunEq.kDot ht hd hRun, hGh, hG.1, hBus, hG.2.1, ?_⟩
      simp only
      unfold PostM at hPM
      revert hPM
      rcases (Model.tableSumcheckRust g.layout.tables g.layout.tableLogHeights bus.forms
        (xp.take (g.layout.tables.map Model.TableRust.nConstraints).sum)
        (xp.drop (g.layout.tables.map Model.TableRust.nConstraints).sum) bus.point
        (dot (xp.drop 2) bus.totals)).run tk with _ | ⟨evs, t'⟩
      · exact id
      · intro h
        have hne : m2.getMem (WalkW.slot top) ≠ 18446744073709551615#64 := by
          have h1 := h.1.1
          simp only [Layouts.ResultTableEvaluations.tagOffset, Layouts.ResultTableEvaluations.Err.tag,
            BitVec.add_zero] at h1
          exact h1
        obtain ⟨hRT, hFX⟩ := hRF hne
        exact ⟨h.1, h.2, sep5_of (by omega) hal hG.1 hLK' hG.2.1 hSQ' hBuf hRT hFX h.1⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s4D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s4D
