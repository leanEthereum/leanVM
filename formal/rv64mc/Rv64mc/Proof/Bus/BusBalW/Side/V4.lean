/-
  Rv64mc.Proof.Bus.BusBalW.Side.V4

  The side loop's head with values, its third table's setup (template labels 600 to 640 or 649): `BusBalT.t3a_ok`
  with the first two tables' values kept (`TabV`) and `Hi`, the third table at or above both their ends, and the exit to
  `dot` past the xor loop taken only with no fingerprints.

  ## Main results

  * `t3aV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT3
import Rv64mc.Proof.Bus.BusBalW.Side.V0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

set_option rv_sym.heap true in
/-- **The third table's setup** (labels 600 to 640 or 649), the first two tables' values `l1`, `l2` kept. -/
theorem t3aV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 : Word)
    (l1 l2 : List (Word × Word))
    (hloop : ∀ t R M, T3LInv env ret top regs m k M1 t1 t2 t 0 R M ∧ TabV env M t1 l1 ∧ TabV env M t2 l2 ∧
        t1.toNat + 16 * l1.length ≤ t.toNat ∧ t2.toNat + 16 * l2.length ≤ t.toNat ∧
        Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1280, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ TabV env M t1 l1 ∧ TabV env M t2 l2 ∧
        (RW top k 16 M1).toNat = 0 ∧ (R .x12).toNat ≤ (env.next M).toNat ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T2Inv env ret top regs m k M1 t1 t2 R M ∧ TabV env M t1 l1 ∧ TabV env M t2 l2 ∧
      Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, hk3, h27, h25, h26, hK, hS, hT1, ⟨s1, s2, s3⟩, hT2⟩, hU1, hU2, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim htop h16 (RW top k 16 M1)
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x27 = vecLen M1 (BLA top k) ∧ R .x25 = RW top k 16 M1 ∧
      R .x26 = RW top k 64 M1 := ⟨h2, h8, h23, h24, h27, h25, h26⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨R1, hI⟩ := hK.2.1
  obtain ⟨hn16, -⟩ := fp_buf ((linv_lframe hI).2.2.2.2.1 k hk3)
  have e4 := sh4w hn16
  have hX := PLift.up (And.intro hK (And.intro hS (And.intro hT1 (And.intro s1 (And.intro s2 (And.intro hT2
    (And.intro hU1 (And.intro hU2 hH))))))))
  clear hB h2 h8 h23 h24 h27 h25 h26 hK hS hT1 s1 s2 hT2 hI hU1 hU2 hH
  rv_introT hR
  rv_symT hp stop [1280, 1298] with [hL, hlim] using [hac, hhe, hrs']
  · -- `reserve`'s arguments, no fingerprints
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hS, hT1, s1, s2, hT2, hU1, hU2, hH⟩ := hX.down
    obtain ⟨k1, -, -⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    unfold RsPre
    exact ⟨rfl, rfl, rfl, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (sh4b_bodyK (c := 0#64) (t := 8#64) hC.tO hlim k1).1⟩
  · -- no fingerprints, to `dot`
    obtain ⟨hK, hS, hT1, s1, s2, hT2, hU1, hU2, hH⟩ := hX.down
    obtain ⟨k1, a1, b1⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k5, a5, b5, e8, e3⟩ := mid_rs hC.tO hlim k1 a1 b1 hret2_16 hret2_14.1
    have n5 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have hn1 := hK.2.2.2.2.2.2
    rw [e3]
    have u4 := TabV.rs hC hlim (by exact (sh4b_bodyK hC.tO hlim k1).1)
      (by exact hU1.frame hK.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc]))
      hret2_16 hret2_14.1
    have u5 := TabV.rs hC hlim (by exact (sh4b_bodyK hC.tO hlim k1).1)
      (by exact hU2.frame hK.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc]))
      hret2_16 hret2_14.1
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, hk3, hc.symm,
      ⟨k5, a5, b5, TabOk.mono hT1 (by omega), TabOk.mono hT2 (by omega)⟩, .inl (by rw [hc]; rfl)⟩, u4, u5,
      by rw [hc]; rfl, ?_, ?hh⟩
    case hh => exact (hH.keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).rs hret2_14 hlim rfl
    show (MachineState.getMem m2 (top + 18446744073709551448#64)).toNat ≤ (env.next m2).toNat
    have := hW.next_ge
    have := k5.2.2.2.2.2.2
    have := hK.lt
    rw [e8]; simp only [BitVec.toNat_ofNat]; omega
  · exact absurd ((z4 hn16).1 hc_2) hc
  · rw [e4]; omega
  · -- `reserve`'s arguments after `alloc`
    obtain ⟨hK, hS, hT1, s1, s2, hT2, hU1, hU2, hH⟩ := hX.down
    obtain ⟨k1, -, -⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim k1 hret3_14 hret3_19 hret3_15 keep3_1
    have g18 := hret3_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rds, by rds, ?_, hn16, ?_⟩
    · rds
      refine .inr ⟨by omega, ?_, hret3_17⟩
      unfold Env.Live; nxf; omega
    · exact (sh4b_bodyK (c := RW top k 16 M1) (t := r3 .x10) hC.tO hlim k2).1
  · exact absurd ((z4 hn16).2 hc) hc_2
  · -- fingerprints, to the xor loop
    obtain ⟨hK, hS, hT1, s1, s2, hT2, hU1, hU2, hH⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k1, a1, b1⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k2, kk2⟩ := bodyK_none hC.tO hlim k1 hret3_14 hret3_19 hret3_15 keep3_1
    have w1 := (hU1.frame (X := Pre4 top k M1 M (M.getMem (top + 18446744073709551440#64))) hK.1.1.1.2.1 (by nxf)
      (fun c hc => by simp (disch := decide) only [lowS hlim hc])).call hret3_14.1 kk2
    have w2 := (hU2.frame (X := Pre4 top k M1 M (M.getMem (top + 18446744073709551440#64))) hK.1.1.1.2.1 (by nxf)
      (fun c hc => by simp (disch := decide) only [lowS hlim hc])).call hret3_14.1 kk2
    have q2 := frc_call keep3_1 (by omega)
    have b2 := t3sl_keep (fun c hc => by
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kpf keep3_1 hlim (by decide)) b1
    obtain ⟨k5, a5, b5, e2, e3⟩ := mid_rs hC.tO hlim k2 (slC_keep (by omega) q2.1 q2.2 a1) b2 hret5_16
      hret5_14.1
    have u4 := TabV.rs hC hlim (by exact (sh4b_bodyK hC.tO hlim k2).1)
      (by exact w1.frame k2.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc]))
      hret5_16 hret5_14.1
    have u5 := TabV.rs hC hlim (by exact (sh4b_bodyK hC.tO hlim k2).1)
      (by exact w2.frame k2.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc]))
      hret5_16 hret5_14.1
    have n5 := hret5_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have g18 := hret3_18
    rw [e4] at g18
    have n3 := hret3_14.1
    simp (disch := decide) only [next_slot hlim] at n3 g18
    rw [e2, e3, a5.2.1.1, a5.1.2.2.2, b5.1]
    simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
    have hpos : 0 < (RW top k 16 M1).toNat :=
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hloop (r3 .x10) _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      ⟨k5, a5, b5, TabOk.mono hT1 (by omega), TabOk.mono hT2 (by omega)⟩, by omega, by omega, hret3_17⟩, u4, u5,
      by have := hU1.2; omega, by have := hU2.2; omega, ?hh⟩
    case hh => exact ((((hH.keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).call kk2).keep
      fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).rs hret5_14 hlim rfl)

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.t3aV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.t3aV
