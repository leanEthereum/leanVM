/-
  Rv64mc.Proof.Bus.BusBalB.PCH6

  The side loop's head with no abort, its third table (template labels 600 to 649): `BusBalT.SideT3`'s `t3a_ok`
  with `alloc`'s and `reserve`'s no-abort contracts with heap use, and the xor loop (`SideT3L`'s `t3l_loop`), `HX`
  carried. The fingerprints are `3` or `0` (`sizes_at`), so their bytes' size check (`handle_error`) passes; the head's
  charges are then all spent: `c2B + 51 eqB + tabB 3 = headB`. `side_t3B` chains the head from `LInvB k` to `T3Inv`
  and `HX` within `headB`.

  ## Main results

  * `hx_pre4`, `hx_sh4b`, `t3aB`, `t3lB`, `side_t3B`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH5

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK RW BLA SlC T2Inv T3Sl T3Mem T3LInv T3Inv Pre4 Sh4b RsPre RsPost FRC
  TabOk bodyK_none bodyK_fresh linv_lframe next_slot sh4w end_eq' z4 kpf pre4 sh4b_bodyK mid_rs slC_keep frc_call
  t3sl_keep fp_buf rd_hf)
open Rv64mc.Proof.Bus.BusBalT (FRC.refl FRC.set TabOk.mono)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `HX` across the stores before the third table (`Pre4`). -/
theorem hx_pre4 {k c : Nat} {M1 X : MachineState} {v : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : HX env top regs m k M1 c X) :
    HX env top regs m k M1 c (Pre4 top k M1 X v) :=
  hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim
    (by decide) h)))

/-- `HX` across the stores before `reserve` (`Sh4b`). -/
theorem hx_sh4b {k c : Nat} {M1 X : MachineState} {c' t : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : HX env top regs m k M1 c X) :
    HX env top regs m k M1 c (Sh4b top X c' t) :=
  hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim
    (by decide) h)))

theorem head_eq : c2B + 51 * eqB + tabB 3 = headB := rfl

set_option rv_sym.heap true in
/-- **The third table's setup** (labels 600 to 640 or 649), `HX` carried: `alloc` within `16 n3 + 7`, `reserve`
    within `rsB n3`, `n3 ≤ 3`. -/
theorem t3aB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 : Word)
    (hloop : ∀ t R M, T3LInv env ret top regs m k M1 t1 t2 t 0 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1280, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T2Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 (c2B + 51 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, hk3, h27, h25, h26, hK, hS, hT1, ⟨s1, s2, s3⟩, hT2⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hrs' := rs_sealedB (ret := ret) hrs hC hlim htop h16 (RW top k 16 M1)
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
  have hn3 : (RW top k 16 M1).toNat ≤ 3 := by rw [(sizes_at hk3 hI hH.1).2.1]; split <;> omega
  have hfit := head_fit (d := tabB 3) hCB hk3 hH (by rw [head_eq])
  have et : tabB 3 = 334 := rfl
  have hn16 : (RW top k 16 M1).toNat * 16 < 2 ^ 63 := by omega
  have e4 := sh4w hn16
  have hX := PLift.up (And.intro hK (And.intro hS (And.intro hT1 (And.intro s1 (And.intro s2 (And.intro hT2
    hH))))))
  clear hB h2 h8 h23 h24 h27 h25 h26 hK hS hT1 s1 s2 hT2 hI hH
  rv_introT hR
  rv_symT hp stop [1280, 1298] with [hL, hlim, hn3] using [hal, hrs']
  · exact absurd (ovf_ok16 (by omega)) hc
  · -- `reserve`'s arguments, no fingerprints
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hS, hT1, s1, s2, hT2, -⟩ := hX.down
    obtain ⟨k1, -, -⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (sh4b_bodyK (c := 0#64) (t := 8#64) hC.tO hlim k1).1⟩, by omega, ?_⟩
    have : rsB (RW top k 16 M1).toNat ≤ 279 := by unfold rsB; omega
    nxf; omega
  · -- no fingerprints, to `dot`
    obtain ⟨hK, hS, hT1, s1, s2, hT2, hH⟩ := hX.down
    unfold RsPostB at hret2_16
    obtain ⟨hP2, hg2, hb2⟩ := hret2_16
    obtain ⟨k1, a1, b1⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k5, a5, b5, -, e3⟩ := mid_rs hC.tO hlim k1 a1 b1 hP2 hret2_14.1
    have x2 := hx_step (hx_sh4b (c' := 0#64) (t := 8#64) hC hlim (hx_pre4 hC hlim hH)) hg2 hb2
    have n5 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have hn1 := hK.2.2.2.2.2.2
    rw [e3]
    have : rsB (RW top k 16 M1).toNat ≤ 279 := by unfold rsB; omega
    exact hnext _ _ ⟨⟨rfl, rfl, rfl, hk3, hc.symm,
      ⟨k5, a5, b5, TabOk.mono hT1 (by omega), TabOk.mono hT2 (by omega)⟩, .inl (by rw [hc]; rfl)⟩,
      hx_mono x2 (by rw [← head_eq]; omega)⟩
  · exact absurd ((z4 hn16).1 hc_2) hc
  · rw [e4]; omega
  · show (env.next M).toNat + ((RW top k 16 M1 <<< 4).toNat + 7) ≤ env.heapEnd.toNat
    rw [e4]; omega
  · exact absurd hret3_16 (by rw [hc]; simp only [BitVec.toNat_ofNat]; omega)
  · -- `reserve`'s arguments after `alloc`
    obtain ⟨hK, hS, hT1, s1, s2, hT2, -⟩ := hX.down
    obtain ⟨k1, -, -⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim k1 hret3_14 hret3_20 hret3_15 keep3_1
    have g18 := hret3_18
    rw [e4] at g18
    have b3 := hret3_19
    rw [show Runtime.AllocB.allocBudget _ _ = (RW top k 16 M1 <<< 4).toNat + 7 from rfl, e4] at b3
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rds, by rds, ?_, hn16, ?_⟩, by omega, ?_⟩
    · rds
      refine .inr ⟨by omega, ?_, hret3_17⟩
      unfold Env.Live; nxf; omega
    · exact (sh4b_bodyK (c := RW top k 16 M1) (t := r3 .x10) hC.tO hlim k2).1
    · have : rsB (RW top k 16 M1).toNat ≤ 279 := by unfold rsB; omega
      simp (disch := decide) only [next_slot hlim] at b3 ⊢; omega
  · exact absurd ((z4 hn16).2 hc) hc_2
  · -- fingerprints, to the xor loop
    obtain ⟨hK, hS, hT1, s1, s2, hT2, hH⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k1, a1, b1⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim k1 hret3_14 hret3_20 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have b2 := t3sl_keep (fun c hc => by
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kpf keep3_1 hlim (by decide)) b1
    have b3 := hret3_19
    rw [show Runtime.AllocB.allocBudget _ _ = (RW top k 16 M1 <<< 4).toNat + 7 from rfl, e4] at b3
    have x3 := hx_call hC hlim (hx_pre4 hC hlim hH) keep3_1
      (by simp (disch := decide) only [Pre4, next_slot hlim]; exact b3)
    unfold RsPostB at hret5_16
    obtain ⟨hP5, hg5, hb5⟩ := hret5_16
    have x5 := hx_step (hx_sh4b (c' := RW top k 16 M1) (t := r3 .x10) hC hlim x3) hg5 hb5
    obtain ⟨k5, a5, b5, e2, e3⟩ := mid_rs hC.tO hlim k2 (slC_keep (by omega) q2.1 q2.2 a1) b2 hP5
      hret5_14.1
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
    have : rsB (RW top k 16 M1).toNat ≤ 279 := by unfold rsB; omega
    refine hloop (r3 .x10) _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      ⟨k5, a5, b5, TabOk.mono hT1 (by omega), TabOk.mono hT2 (by omega)⟩, by omega, by omega, hret3_17⟩,
      hx_mono x5 (by rw [← head_eq]; omega)⟩
set_option rv_sym.heap true in
/-- **The xor loop** (label 640), `j` of the `n3` fingerprints shifted, `HX` within `headB` kept: it allocates
    nothing. The measure is `n3 - j`. -/
theorem t3lB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 t : Word)
    (hnext : ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (RW top k 16 M1).toNat ∧ T3LInv env ret top regs m k M1 t1 t2 t j R M ∧
      HX env top regs m k M1 headB M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1280, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI, hH⟩ ih => ?_
  obtain ⟨h2, h8, h23, hk3, h10, h22, h11, h12, h13, h16', h17, hjn, hT, ht1, ht2, ht3⟩ := hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x10 = RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) ∧
      R .x22 = RW top k 8 M1 + BitVec.ofNat 64 (16 * (RW top k 16 M1).toNat + 8) ∧
      R .x11 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x12 = t ∧ R .x13 = RW top k 16 M1 ∧
      R .x16 = RW top k 64 M1 ∧ R .x17 = RW top k 72 M1 := ⟨h2, h8, h23, h10, h22, h11, h12, h13, h16', h17⟩
  have hK := hT.1
  have hB0 := hK.1
  have hc0 := hB0.1.2.1
  have hn0 := hB0.1.1.1
  have hs0 := hB0.1.2.2.1
  have hnM := hB0.1.1.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  have hlay := env.layout
  have hn1 := hK.2.2.2.2.2.2
  obtain ⟨R1, hI1⟩ := hK.2.1
  have hq := (fp_buf ((linv_lframe hI1).2.2.2.2.1 k hk3)).2 (by omega)
  generalize hfd : RW top k 8 M1 = f at hR hq
  have e1 := GkrT.cur_lo f j (by omega)
  have e2 : (f + BitVec.ofNat 64 (16 * j + 8)).toNat = f.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hT hH)
  clear hB0 h2 h8 h23 h10 h22 h11 h12 h13 h16' h17 hK hT hI1 hH
  rv_introT hR
  rv_symT hp stop [1280, 1298] with [hlim]
  all_goals
    subst hfd
    obtain ⟨⟨hK, hS, hT3, hT1, hT2⟩, hH⟩ := hX.down
    obtain ⟨k2, nn2⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))
      hC.tO hlim (by rw [e3]; omega) (by rw [e3]; omega) hK
    obtain ⟨k3, nn3⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8))
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) hC.tO hlim
      (by rw [e4]; omega) (by rw [e4, nn2]; omega) k2
    have x3 := hx_set hC (hx_set hC hH (by rw [e3]; omega) nn2) (by rw [e4]; omega) nn3
    have q1 : FRC top M _ := ((FRC.refl (top := top) (X := M)).set (a := t + BitVec.ofNat 64 (16 * j + 8) +
      18446744073709551608#64) (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) +
        18446744073709551608#64)) (by rw [e3]; omega)).set (a := t + BitVec.ofNat 64 (16 * j + 8))
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) (by rw [e4]; omega)
    have hT3' := t3sl_keep (X := M) (Y := (M.setMem (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))).setMem
      (t + BitVec.ofNat 64 (16 * j + 8)) (RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))))
      (fun c hc => by
      rw [rd_hf (by rw [e4]; omega) hlim (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        rd_hf (by rw [e3]; omega) hlim (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]) hT3
    have hM : T3Mem env ret top regs m k M1 t1 t2 _ := ⟨k3, slC_keep (by omega) q1.1 q1.2 hS, hT3',
      TabOk.mono hT1 (by rw [nn3, nn2]), TabOk.mono hT2 (by rw [nn3, nn2])⟩
  · have hj : j + 1 < (RW top k 16 M1).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (RW top k 16 M1).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, hk3, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, hM, ht1, by rw [nn3, nn2]; omega, ht3⟩, x3⟩
  · exact hnext _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, hM, .inr ⟨ht1, by rw [nn3, nn2]; exact ht2, ht3⟩⟩, x3⟩

/-- **The body's start through the three tables with no abort**: from `LInvB k` (label 477) to `T3Inv` and `HX`
    within `headB` (label 649, before `dot`). -/
theorem side_t3B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needE : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hnE : 1152 + needE ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat)
    (hnext : ∀ M1 t1 t2 R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  side_t2B env p i L hp hL hnA hnR hnE hal hrs heq hstk h16 hW hC hCB k fun M1 t1 t2 =>
    t3aB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hCB k M1 t1 t2
      (fun t R M h => t3lB env p i L hp hstk (by omega) h16 hW hC k M1 t1 t2 t (hnext M1 t1 t2)
        (RW top k 16 M1).toNat R M ⟨0, by omega, h.1, h.2⟩)
      (hnext M1 t1 t2)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.side_t3B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.side_t3B
