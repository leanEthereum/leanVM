/-
  Rv64mc.Proof.Multilinear.EqKernelWF

  `EqKernelW.total` over `from_elem::<E>`'s functional total contract (`Runtime.FromElemEW.FnT`, track P3k) in place
  of `EqKernelW.FromElemFn`: the same proof, the initial buffer read from `FromElemEW.Post` (its elements at the
  result's pointer) rather than from `NewVecE`, of which `total` uses only the pointer and the elements.

  ## Main results

  * `totalF`
-/

import Rv64mc.Proof.Multilinear.EqKernelW
import Rv64mc.Proof.Runtime.FromElemEW

namespace Rv64mc.Proof.Multilinear.EqKernelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.FromElemT (FromElemPreT FromElemSpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Multilinear.EqKernelT
open Rv64mc.Spec.Multilinear.EqKernel (PreR Post)
open Rv64mc.Gen.Verifier.Multilinear.EqKernel (Link tmpl)

set_option rv_sym.heap true in
/-- **`eq_kernel` computes `Model.eqKernelRust`**, over `from_elem::<E>`'s functional total contract
    (`FromElemEW.FnT`): `total`'s proof, the buffer read from `FromElemEW.Post`. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needN needM needS needP needB : Nat} (hnF : 128 + needF ≤ need) (hnN : 128 + needN ≤ need)
    (hnM : 128 + needM ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need) (hnB : 128 + needB ≤ need)
    (hfe : Runtime.FromElemEW.FnT env p L.fromElemGlobal.idx needF)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    FnT env p i need := by
  intro pt
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hpb : (regs .x11).toNat + 16 * pt.length < 2 ^ 64 := by
    have := hpre_14.1; simpa only [List.length_map, Layouts.E.byteSize] using this
  have hlen : (regs .x12).toNat = pt.length := by
    rw [hpre_13, List.length_map, BitVec.toNat_ofNat]; omega
  have hin : Spec.Transcript.InFrame top (regs .x10) Layouts.Vec.byteSize := ⟨hpre_2 ▸ hpre_16, hpre_17⟩
  have hPt : True → EListAt m (regs .x11) (pt.map Model.limbs) ∧ env.Live m (regs .x11) (16 * pt.length) :=
    fun _ => ⟨hpre_14, hpre_15⟩
  have hx12 : True → regs .x12 = BitVec.ofNat 64 (List.map Model.limbs pt).length := fun _ => hpre_13
  clear hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_8
  have hNl : (1#64 <<< (BitVec.ofNat 64 (List.map Model.limbs pt).length &&& 63#64).toNat).toNat =
      2 ^ (pt.length % 64) := by
    have hm : (BitVec.ofNat 64 (List.map Model.limbs pt).length &&& 63#64).toNat = pt.length % 64 := by
      rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_ofNat, List.length_map]
      omega
    have : 2 ^ (pt.length % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
    rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, one_mul,
      Nat.mod_eq_of_lt this]
  have hfin := fun N q (hN : N = 1#64 <<< (BitVec.ofNat 64 (List.map Model.limbs pt).length &&& 63#64).toNat) =>
    finW p i L hp (by omega : 128 ≤ need) hk hpre_3 hpre_18 hpre_19 (N := N) (q := q) (by rw [hx12 trivial, hN])
      (by rw [hN, hNl])
  rv_symT hp stop [80, 154] with [hL, hlim] using [hfe, hpbc]
  all_goals
    have hlay := env.layout
    have hhe := hpre_19.heapEnd_le
    have hn1 := hret1_14.2.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := buf_of hret1_19 hret1_20 hret1_21 (by assumption)
    rw [Runtime.VecHdrT.vecPtr_eq] at b3 b4 b5
  · rw [inWindow_iff]; omega
  · exact b4
  · rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  all_goals
    obtain ⟨hM1, hn0⟩ := mem_call (m := m) (regs := regs) (ret := ret) hlim ho
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      hret1_14 (fun a ha => by
        simpa only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep1_1 hret1_25 hret1_15
    obtain ⟨hf1, -⟩ := hret1_23.resolve_left (by rw [← hret1_22]; omega)
    rw [Runtime.VecHdrT.vecPtr_eq] at hf1
    have hF1 : Frm env ret top regs m (vecLen m1 (regs .x10)) (m1.getMem (regs .x10 + 8#64)) m1 :=
      ⟨hM1, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, rfl, rfl, b1, b2, b3, b4, b5,
        by omega⟩
    obtain ⟨hF2, -⟩ := Frm.store hlim ho hF1 (a := m1.getMem (regs .x10 + 8#64)) (by omega) (by omega) 1#64
    obtain ⟨hF3, -⟩ := Frm.store hlim ho hF2 (a := m1.getMem (regs .x10 + 8#64) + 8#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega) 0#64
    have hB0 : EListAt ((m1.setMem (m1.getMem (regs .x10 + 8#64)) 1#64).setMem
        (m1.getMem (regs .x10 + 8#64) + 8#64) 0#64) (m1.getMem (regs .x10 + 8#64)) ((outAt pt 0).map Model.limbs) := by
      have hv : EListAt m1 (m1.getMem (regs .x10 + 8#64)) _ := hret1_24
      have h0 := elist_set hv (t := 0) (by rw [List.length_replicate, hNl]; exact Nat.one_le_two_pow)
        (a := m1.getMem (regs .x10 + 8#64))
        (a' := m1.getMem (regs .x10 + 8#64) + 8#64) (by omega) (toNat_add_ofNat (by omega)) 1#64 0#64
      rwa [outAt_zero, init_map, ← hNl]
  -- no coordinate: the exit
  · have hp0 : pt.length = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, List.length_map] at this; simp at this; omega
    refine hfin _ _ hret1_22 _ _ ⟨⟨rfl, hF3⟩, ?_⟩
    rwa [← outAt_length, hp0]
  -- the outer loop
  · have hl0 : pt.length ≠ 0 := fun h => hc (by simp [h])
    obtain ⟨hptv, hlv⟩ := hPt trivial
    refine outerW p i L hp hL hnN hnM hnS hnP hnew hmul hsif hpf hpre_3 hpre_18 hpre_19 ho
      (hpre_10.resolve_left (by omega)) (by rw [← hNl, ← hret1_22]) hlen hin hptv hlv hstop
      (hfin _ _ hret1_22) (regs .x12).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, hF3⟩,
        ?_⟩
    rotate_right
    · simpa only [Tactic.rf, BitVec.toNat_ofNat] using hB0
    all_goals simp only [Tactic.rf]
    all_goals simp
    rw [Nat.shiftLeft_eq]
    omega

end Rv64mc.Proof.Multilinear.EqKernelW

/-- info: 'Rv64mc.Proof.Multilinear.EqKernelW.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqKernelW.totalF
