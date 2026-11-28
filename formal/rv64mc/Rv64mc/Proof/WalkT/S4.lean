/-
  Rv64mc.Proof.WalkT.S4

  The part `S4` of `walk` (template labels 252 to 285): the powers' length checked against `n_constraints`
  (`panic_fmt` when it is shorter), `dot` of the powers from `n_constraints` on with the totals, the four stack
  arguments stored, `table_sumcheck` (54); from `I252` to `I285`. The calls go through the sealed contracts of
  `S4Defs` (`dot_sealed`, `ts_sealed`).

  ## Main results

  * `s4`
-/

import Rv64mc.Proof.WalkT.S4Defs
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`S4`**: from `I252`, through `dot` and `table_sumcheck`, to `I285`, or the run ends. -/
theorem s4 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needD needT : Nat} (hnP : 1264 + needP ≤ need) (hnD : 1264 + needD ≤ need)
    (hnT : 1264 + needT ≤ need) (hpf : Runtime.Aborts env p L.panicFmt.idx needP)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx needD)
    (hts : Bus.TableSumcheckT.specT env p L.tableSumcheck.idx needT) : S4 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g285 : Goes env p i Q ret top rest regs m 570 I285 := houts (570, I285) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, h22, h21, hLS, hW3, hCl, hbp, ⟨ct, htot⟩, hpw, hlen⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB4 : B4 env ret top regs m (R .x18) (R .x23) (R .x24) M := ⟨hB, hO, hLS, hW3, hCl, hbp, hpw, hlen⟩
  have hdt := dot_sealed hdot hne
  have hts' := ts_sealed (ret := ret) (M := M) (c18 := R .x18) (c23 := R .x23) (n := R .x24) hts hC hlim htop hal
  have hX := PLift.up (And.intro hB4 htot)
  clear hB hO hLS hW3 hCl hbp hB4 htot
  rv_introT hR'
  rv_symT hp stop [570] with [hL, hlim] using [hpf, hdt, hts']
  · obtain ⟨hB4, htot⟩ := hX.down
    exact dot_pre hB4.2.2.2.2.2.2.1 hB4.2.2.2.2.2.2.2 hc htot hnx rfl rfl rfl rfl
  · obtain ⟨hB4, -⟩ := hX.down
    obtain ⟨s0, s24, sf, sk, sc, ss⟩ := st4 (v0 := M.getMem (top + 18446744073709550488#64)) (v1 := r2 .x10)
      (v2 := r2 .x11) (v3 := R .x21) hlim hret2_14 keep2_1 hret2_16 hret2_15
    unfold TsPre
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, s0, s24.trans h21, sf, sk, sc, ss, hB4⟩
  · unfold TsPost at hret3_16
    obtain ⟨bB, bO, bL, b3, bC, bR⟩ := hret3_16
    exact g285 _ _ ⟨⟨rfl, hR8, bB, bO⟩, h22, bL, b3, bC, bR⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s4
