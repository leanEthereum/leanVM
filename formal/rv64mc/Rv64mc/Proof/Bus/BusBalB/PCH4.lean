/-
  Rv64mc.Proof.Bus.BusBalB.PCH4

  The side loop's head with no abort, its second table's setup (template labels 548 to 587 or 600):
  `BusBalT.SideT2`'s `t2a_ok` with `alloc`'s and `reserve`'s no-abort contracts with heap use, `HX` carried. The
  table has the side's blocks' count of elements, at most `51` (`sizes_at`): `alloc` charges at most `16 * 51 + 7`,
  `reserve` at most `rsB 51`.

  ## Main definitions

  * `c2B`

  ## Main results

  * `hx_sh4`, `t2aB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH3

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK RW BLA SlA SlB SlC T1Inv T2Sl T2LInv T2Inv Sh4 RsPre RsPost FRC TabOk
  bodyK_none bodyK_slot linv_lframe next_slot sh4w end_eq' z4 kpf pre_rs2 post_rs2 slC_keep frc_call bl_rd bl_vecs
  vec_len16 add_cc)
open Rv64mc.Proof.Bus.BusBalT (FRC.refl FRC.slot TabOk.mono)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- The second table's stage: the first table and the second's setup. -/
abbrev c2B : Nat := c1B + 3 * eqB + tabB 51

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `HX` across the stores before `reserve` (`Sh4`). -/
theorem hx_sh4 {k c : Nat} {M1 X : MachineState} {c' t : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : HX env top regs m k M1 c X) :
    HX env top regs m k M1 c (Sh4 top X c' t) :=
  hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim
    (by decide) h)))

set_option rv_sym.heap true in
/-- **The second table's setup** (labels 548 to 587 or 600), `HX` carried: `alloc` within `16 n2 + 7`, `reserve`
    within `rsB n2`, `n2 ≤ 51`. -/
theorem t2aB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 : Word)
    (hloop : ∀ t R M, T2LInv env ret top regs m k M1 t1 t 0 R M ∧ HX env top regs m k M1 c2B M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ t R M, T2Inv env ret top regs m k M1 t1 t R M ∧ HX env top regs m k M1 c2B M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T1Inv env ret top regs m k M1 t1 R M ∧ HX env top regs m k M1 (c1B + 3 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, hk3, h18, h25, h26, hK, hSA, hSB, ⟨s1, s2, s3⟩, hT1⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hna := hW.nextAddr_ge
  have hrs' := rs_sealedB (ret := ret) hrs hC hlim htop h16 (M1.getMem (BLA top k + 40#64))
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
  have hn51 := (sizes_at hk3 hI hH.1).2.2
  have e1B : c1B = 334 := rfl
  have eB : eqB = 4192 := rfl
  have e2B : c2B = 16316 := rfl
  have eH : headB = 230442 := rfl
  have hfit := head_fit (d := tabB 51) hCB hk3 hH (by decide)
  have et : tabB 51 = 3406 := rfl
  have hn16 : (M1.getMem (BLA top k + 40#64)).toNat * 16 < 2 ^ 63 := by omega
  have e4 := sh4w hn16
  have r40 : M.getMem (BLA top k + 40#64) = M1.getMem (BLA top k + 40#64) :=
    bl_rd hK hk3 hlim htop (c := 40) (by omega)
  have r32 : M.getMem (BLA top k + 32#64) = M1.getMem (BLA top k + 32#64) :=
    bl_rd hK hk3 hlim htop (c := 32) (by omega)
  have hblN : (BLA top k).toNat = top.toNat - 864 + 56 * k := by rw [toNat_add_ofNat (by tn)]; tn
  have hX := PLift.up (And.intro hK (And.intro hSA (And.intro hSB (And.intro s1 (And.intro s2 (And.intro hT1
    hH))))))
  clear hB h2 h8 h23 h24 h18 h25 h26 hK hSA hSB s1 s2 hT1 hI hH
  generalize hbl : BLA top k = bl at hR r40 r32 hblN
  have hbw : 0xa0000000 ≤ bl.toNat ∧ bl.toNat + 56 ≤ 0xc0000000 := by omega
  have hba : bl.toNat % 8 = 0 := by omega
  clear hblN
  rv_introT hR
  rv_symT hp stop [1174, 1200] with [hL, hlim] using [hal, hrs']
  all_goals subst hbl
  · exact absurd (ovf_ok16 (by rw [r40]; omega)) hc
  · -- `reserve`'s arguments, the table empty
    rw [r40] at hc
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, -⟩ := hX.down
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, r40, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (pre_rs2 (c := 0#64) (t := 8#64) hC.tO hlim hK ⟨hSA, hSB, c1, c2⟩).1.1⟩, by omega, ?_⟩
    have : rsB (M1.getMem (BLA top k + 40#64)).toNat ≤ 2583 := by unfold rsB; omega
    nxf; omega
  · -- the table empty, past its loop
    rw [r40] at hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, hH⟩ := hX.down
    unfold RsPostB at hret2_16
    obtain ⟨hP2, hg2, hb2⟩ := hret2_16
    obtain ⟨k3, a3⟩ := pre_rs2 (c := 0#64) (t := 8#64) hC.tO hlim hK ⟨hSA, hSB, c1, c2⟩
    obtain ⟨k4, a4, e1, e2, e3⟩ := post_rs2 hlim k3 a3 hP2 hret2_14.1
    have x4 := hx_step (hx_sh4 (c' := 0#64) (t := 8#64) hC hlim hH) hg2 hb2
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
    refine hnext 8#64 _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, s3, rfl, rfl, k5, slC_keep (by omega) q.1 q.2 a4,
      TabOk.mono hT1 (by nxf; omega), ⟨by rds, by rds; exact hc.symm, ?_⟩, .inl (by rw [hc]; rfl)⟩,
      hx_mono (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) x4)) ?_⟩
    · rds; rw [e1]; rds; exact hc.symm
    · have : rsB (M1.getMem (BLA top k + 40#64)).toNat ≤ 2583 := by unfold rsB; omega
      omega
  · rw [r40] at hc hc_2
    exact absurd ((z4 hn16).1 hc_2) hc
  · rw [r40, e4]; omega
  · rw [r40] at hc ⊢
    show (env.next M).toNat + ((M1.getMem (BLA top k + 40#64) <<< 4).toNat + 7) ≤ env.heapEnd.toNat
    rw [e4]; omega
  · exact absurd hret3_16 (by rw [hc]; simp only [BitVec.toNat_ofNat]; omega)
  · -- `reserve`'s arguments after `alloc`
    rw [r40] at hret3_18 hret3_19
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, -⟩ := hX.down
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret3_14 hret3_20 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have g18 := hret3_18
    rw [e4] at g18
    have b3 : (env.next m3).toNat ≤ (env.next M).toNat + (16 * (M1.getMem (BLA top k + 40#64)).toNat + 7) := by
      have h := hret3_19
      rw [show Runtime.AllocB.allocBudget _ M = (M1.getMem (BLA top k + 40#64) <<< 4).toNat + 7 from rfl, e4] at h
      exact h
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, r40, by rds; exact r40, by rds, ?_, hn16,
      (pre_rs2 hC.tO hlim k2 (slC_keep (by omega) q2.1 q2.2 ⟨hSA, hSB, c1, c2⟩)).1.1⟩, by omega, ?_⟩
    · rds
      refine .inr ⟨by omega, ?_, hret3_17⟩
      unfold Env.Live; nxf; omega
    · have : rsB (M1.getMem (BLA top k + 40#64)).toNat ≤ 2583 := by unfold rsB; omega
      nxf; omega
  · rw [r40] at hc hc_2
    exact absurd ((z4 hn16).2 hc) hc_2
  · -- the table nonempty, to its loop
    rw [r40] at hret3_18 hret3_19 hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1, hH⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret3_14 hret3_20 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have g18 := hret3_18
    rw [e4] at g18
    have b3 : (env.next m3).toNat ≤ (env.next M).toNat + (16 * (M1.getMem (BLA top k + 40#64)).toNat + 7) := by
      have h := hret3_19
      rw [show Runtime.AllocB.allocBudget _ M = (M1.getMem (BLA top k + 40#64) <<< 4).toNat + 7 from rfl, e4] at h
      exact h
    have x3 := hx_call hC hlim hH keep3_1 b3
    unfold RsPostB at hret5_16
    obtain ⟨hP5, hg5, hb5⟩ := hret5_16
    obtain ⟨k3, a3⟩ := pre_rs2 (c := M.getMem (BLA top k + 40#64)) (t := r3 .x10) hC.tO hlim k2
      (slC_keep (by omega) q2.1 q2.2 ⟨hSA, hSB, c1, c2⟩)
    obtain ⟨k4, a4, e1, e2, e3⟩ := post_rs2 hlim k3 a3 hP5 hret5_14.1
    have x5 := hx_step (hx_sh4 (c' := M.getMem (BLA top k + 40#64)) (t := r3 .x10) hC hlim x3) hg5 hb5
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
    have hr : rsB (M.getMem (BLA top k + 40#64)).toNat ≤ 2583 := by rw [r40]; unfold rsB; omega
    have hr1 : rsB (M1.getMem (BLA top k + 40#64)).toNat ≤ 2583 := by unfold rsB; omega
    refine hloop (r3 .x10) _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, s3, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      k5, slC_keep (by omega) q.1 q.2 a4, TabOk.mono hT1 (by have := hret3_14.1; nxf; omega),
      ⟨by rds, by rds, ?_⟩, by omega, ?_, hret3_17⟩,
      hx_mono (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) x5)) (by omega)⟩
    · rds; rw [e1]; rds; exact r40
    · nxf; omega
end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.t2aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.t2aB
