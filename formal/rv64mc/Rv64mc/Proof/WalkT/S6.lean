/-
  Rv64mc.Proof.WalkT.S6

  The part `S6` of `walk` (template labels 524 to 541): the sixth row's bounds checked (`panic_bounds_check` when
  there are at most five rows, `slice_index_fail` when its values have at most 64 elements), its point and its
  values from the 40th on passed to `verify_keccak` (60); from `I524` to `I541`, through the sealed contract
  `vk_sealed` (`S6Defs`).

  ## Main results

  * `s6`
-/

import Rv64mc.Proof.WalkT.S6Defs
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`S6`**: from `I524`, through `verify_keccak`, to `I541`, or the run ends. -/
theorem s6 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needK : Nat} (hnB : 1264 + needB ≤ need) (hnS : 1264 + needS ≤ need)
    (hnK : 1264 + needK ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hsi : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hvk : Keccak.VerifyKeccakT.specT env p L.verifyKeccak.idx needK) : S6 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g541 : Goes env p i Q ret top rest regs m 1082 I541 := houts (1082, I541) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hRows, h13, h70⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB6 : B6 env ret top regs m M := ⟨hB, hO, hLS, hW3, hCl, h70⟩
  have hvk' := vk_sealed (ret := ret) hvk hC hlim htop hal
  have h5 := PLift.up fun hc => row5_w hRows h13 hc hW'
  have hX := PLift.up (And.intro hB6 hRows)
  clear hB hO hLS hW3 hCl h70 hB6 hRows
  rv_introT hR'
  rv_symT hp stop [1082] with [hL, hlim] using [hpb, hsi, hvk']
  · exact (h5.down (by assumption)).2.2.2.1
  · exact (h5.down (by assumption)).2.2.2.2
  · exact (h5.down (by assumption)).1.1
  · exact (h5.down (by assumption)).1.2
  · exact (h5.down (by assumption)).2.1.1
  · exact (h5.down (by assumption)).2.1.2
  · exact (h5.down (by assumption)).2.2.1.1
  · exact (h5.down (by assumption)).2.2.1.2
  · obtain ⟨hB6, hRows⟩ := hX.down
    rw [h13] at hc_1
    obtain ⟨v1, v2⟩ := row5 hRows (BitVec.lt_def.1 hc_1)
    have o1 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v1
    have o2 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
    have hl := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hl
    unfold VkPre
    refine ⟨rfl, rfl, rfl, Multilinear.OwnSliceT.OwnSlice.of_bufT o1.1 o1.2.1 hnx, ?_, hB6⟩
    have s2 := ((Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550352#64) o2.1 o2.2.1
      hnx).drop (k := 40) (by omega)).take (k := 25) (by omega)
    rw [show (640#64 : Word) = BitVec.ofNat 64 (16 * 40) from rfl]
    exact s2
  · unfold VkPost at hret3_16
    obtain ⟨⟨bB, bO, bL, b3, bC, b70⟩, k3d8, bres⟩ := hret3_16
    exact g541 _ _ ⟨⟨rfl, hR8, bB, bO⟩, bL, b3, bC, h22.trans k3d8.symm, bres, b70⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s6
