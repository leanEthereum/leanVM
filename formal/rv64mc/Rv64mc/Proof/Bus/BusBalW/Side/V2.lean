/-
  Rv64mc.Proof.Bus.BusBalW.Side.V2

  The side loop's head with values, its second table's setup (template labels 548 to 587 or 600):
  `BusBalT.t2a_ok` with the first table's values kept (`TabV`) and `Hi`, the second table at or above the first's end,
  and the exit past the loop taken only when the second table is empty.

  ## Main results

  * `t2aV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT2
import Rv64mc.Proof.Bus.BusBalW.Side.V0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

set_option rv_sym.heap true in
/-- **The second table's setup** (labels 548 to 587 or 600), the first table's values `e1` kept. -/
theorem t2aV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 : Word) (l1 : List (Word × Word))
    (hloop : ∀ t R M, T2LInv env ret top regs m k M1 t1 t 0 R M ∧ TabV env M t1 l1 ∧
        t1.toNat + 16 * l1.length ≤ t.toNat ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ t R M, T2Inv env ret top regs m k M1 t1 t R M ∧ TabV env M t1 l1 ∧
        (M1.getMem (BLA top k + 40#64)).toNat = 0 ∧ t = 8#64 ∧
        Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T1Inv env ret top regs m k M1 t1 R M ∧ TabV env M t1 l1 ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, hk3, h18, h25, h26, hK, hSA, hSB, ⟨s1, s2, s3⟩, hT1⟩, hTV, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hna := hW.nextAddr_ge
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim htop h16 (M1.getMem (BLA top k + 40#64))
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x18 = BLA top k ∧ R .x25 = RW top k 16 M1 ∧ R .x26 = RW top k 64 M1 :=
    ⟨h2, h8, h23, h24, h18, h25, h26⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨R1, hI⟩ := hK.2.1
  have hV := (bl_vecs hk3 (linv_lframe hI).1).2
  have hn16 := vec_len16 hV
  rw [Runtime.VecHdrT.vecLen_eq, add_cc] at hn16
  have e4 := sh4w hn16
  have r40 : M.getMem (BLA top k + 40#64) = M1.getMem (BLA top k + 40#64) :=
    bl_rd hK hk3 hlim htop (c := 40) (by omega)
  have r32 : M.getMem (BLA top k + 32#64) = M1.getMem (BLA top k + 32#64) :=
    bl_rd hK hk3 hlim htop (c := 32) (by omega)
  have hblN : (BLA top k).toNat = top.toNat - 864 + 56 * k := by rw [toNat_add_ofNat (by tn)]; tn
  have hX := PLift.up (And.intro hK (And.intro hSA (And.intro hSB (And.intro s1 (And.intro s2 (And.intro hT1
    (And.intro hTV hH)))))))
  clear hB h2 h8 h23 h24 h18 h25 h26 hK hSA hSB s1 s2 hT1 hI hTV hH
  generalize hbl : BLA top k = bl at hR r40 r32 hblN
  have hbw : 0xa0000000 ≤ bl.toNat ∧ bl.toNat + 56 ≤ 0xc0000000 := by omega
  have hba : bl.toNat % 8 = 0 := by omega
  clear hblN
  rv_introT hR
  rv_symT hp stop [1174, 1200] with [hL, hlim] using [hac, hhe, hrs']
  all_goals subst hbl
  · -- `reserve`'s arguments, the table empty
    rw [r40] at hc
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, hTV, hH⟩ := hX.down
    unfold RsPre
    refine ⟨rfl, rfl, r40, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (pre_rs2 (c := 0#64) (t := 8#64) hC.tO hlim hK ⟨hSA, hSB, c1, c2⟩).1.1⟩
  · -- the table empty, past its loop
    rw [r40] at hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, hTV, hH⟩ := hX.down
    obtain ⟨k3, a3⟩ := pre_rs2 (c := 0#64) (t := 8#64) hC.tO hlim hK ⟨hSA, hSB, c1, c2⟩
    obtain ⟨k4, a4, e1, e2, e3⟩ := post_rs2 hlim k3 a3 hret2_16 hret2_14.1
    have v3 : TabV env (Sh4 top M 0#64 8#64) t1 l1 := hTV.frame hK.1.1.1.2.1 (by nxf)
      (fun c hc => by simp (disch := decide) only [lowS hlim hc])
    have v4 := TabV.rs hC hlim k3.1 v3 hret2_16 hret2_14.1
    have n4 := hret2_14.1
    have el : MachineState.getMem m2 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m2 (top + 18446744073709551448#64) = 8#64 := by rw [e2]; rds
    rw [el, ep]
    have k5 := bodyK_slot (c := 18446744073709550528#64) (v := 0#64) hC.tO hlim (by decide) (by decide)
      (by decide) (bodyK_slot (c := 18446744073709550616#64) (v := 8#64) hC.tO hlim (by decide) (by decide)
        (by decide) k4)
    have q := ((FRC.refl (top := top) (X := m2)).slot (c := 18446744073709550616#64) (v := 8#64) (by omega)
      (by decide) (by decide)).slot
      (c := 18446744073709550528#64) (v := 0#64) (by omega) (by decide) (by decide)
    simp (disch := decide) only [next_slot hlim] at n4
    have hn5 := k5.2.2.2.2.2.2
    have hn1 := hK.2.2.2.2.2.2
    refine hnext 8#64 _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, s3, rfl, rfl, k5, slC_keep (by omega) q.1 q.2 a4,
      TabOk.mono hT1 (by nxf; omega), ⟨by rds, by rds; exact hc.symm, ?_⟩, .inl (by rw [hc]; rfl)⟩,
      ?hv, by rw [hc]; rfl, rfl, ?hh⟩
    case hh => exact ((hH.keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).rs hret2_14 hlim
        rfl).keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]
    case hv => exact v4.frame k4.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc])
    rds; rw [e1]; rds; exact hc.symm
  · rw [r40] at hc hc_2
    exact absurd ((z4 hn16).1 hc_2) hc
  · rw [r40, e4]; omega
  · -- `reserve`'s arguments after `alloc`
    rw [r40] at hret3_18
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, hTV, hH⟩ := hX.down
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret3_14 hret3_19 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have g18 := hret3_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, r40, by rds; exact r40, by rds, ?_, hn16,
      (pre_rs2 hC.tO hlim k2 (slC_keep (by omega) q2.1 q2.2 ⟨hSA, hSB, c1, c2⟩)).1.1⟩
    rds
    refine .inr ⟨by omega, ?_, hret3_17⟩
    unfold Env.Live; nxf; omega
  · rw [r40] at hc hc_2
    exact absurd ((z4 hn16).2 hc) hc_2
  · -- the table nonempty, to its loop
    rw [r40] at hret3_18 hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, hTV, hH⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k2, kk2⟩ := bodyK_none hC.tO hlim hK hret3_14 hret3_19 hret3_15 keep3_1
    have v3 := TabV.call hTV hret3_14.1 kk2
    have q2 := frc_call keep3_1 (by omega)
    have g18 := hret3_18
    rw [e4] at g18
    obtain ⟨k3, a3⟩ := pre_rs2 (c := M.getMem (BLA top k + 40#64)) (t := r3 .x10) hC.tO hlim k2
      (slC_keep (by omega) q2.1 q2.2 ⟨hSA, hSB, c1, c2⟩)
    obtain ⟨k4, a4, e1, e2, e3⟩ := post_rs2 hlim k3 a3 hret5_16 hret5_14.1
    have v4 : TabV env (Sh4 top m3 (M.getMem (BLA top k + 40#64)) (r3 .x10)) t1 l1 :=
      v3.frame k2.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc])
    have v5 := TabV.rs hC hlim k3.1 v4 hret5_16 hret5_14.1
    have hd1 : t1.toNat + 16 * l1.length ≤ (r3 .x10).toNat := by have := hTV.2; omega
    have n4 := hret5_14.1
    simp (disch := decide) only [next_slot hlim] at n4
    have el : MachineState.getMem m5 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m5 (top + 18446744073709551448#64) = r3 .x10 := by rw [e2]; rds
    have w1 := k4.2.2.1.2.1 (top + 18446744073709550696#64) (by tn) (by tn)
    have w2 := k4.2.2.1.2.1 (top + 18446744073709550704#64) (by tn) (by tn)
    rw [el, ep, w1, w2, r40, r32]
    simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
    have k5 := bodyK_slot (c := 18446744073709550528#64) (v := M1.getMem (BLA top k + 40#64)) hC.tO hlim
      (by decide) (by decide) (by decide) (bodyK_slot (c := 18446744073709550616#64) (v := r3 .x10) hC.tO hlim
        (by decide) (by decide) (by decide) k4)
    have q := ((FRC.refl (top := top) (X := m5)).slot (c := 18446744073709550616#64) (v := r3 .x10) (by omega)
      (by decide) (by decide)).slot
      (c := 18446744073709550528#64) (v := M1.getMem (BLA top k + 40#64)) (by omega)
      (by decide) (by decide)
    have hpos : 0 < (M1.getMem (BLA top k + 40#64)).toNat :=
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hloop (r3 .x10) _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, s3, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      k5, slC_keep (by omega) q.1 q.2 a4, TabOk.mono hT1 (by have := hret3_14.1; nxf; omega),
      ⟨by rds, by rds, ?_⟩, by omega, ?_, hret3_17⟩,
      ?hv, hd1, ?hh⟩
    case hh => exact (((hH.call kk2).keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).rs hret5_14
        hlim rfl).keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]
    case hv => exact v5.frame k4.1.1.1.2.1 (by nxf) (fun c hc => by simp (disch := decide) only [lowS hlim hc])
    · rds; rw [e1]; rds; exact r40
    · nxf; omega

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.t2aV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.t2aV
