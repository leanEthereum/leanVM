/-
  Rv64mc.Proof.Bus.BusBalW.Side.V1

  The side loop's head with values, its start: `BusBalT.t1e_ok` with the side's start `M1` the entry's memory, so
  that `LInvH`'s values at the entry are read at `M1` (`t1eV`), and `BusBalT.t1a_ok` reaching past the first table's
  loop only when the table is empty (`t1aV`), so that the table's values hold there vacuously;
  `t1r_ok` as `t1rV`. Each carries `Hi`: the words at or above `top` as at the side's start.

  ## Main results

  * `t1eV`, `t1rV`, `t1aV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT1a
import Rv64mc.Proof.Bus.BusBalW.Side.V0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

set_option rv_sym.heap true in
/-- **The record's address** (labels 477 to 482), the side's start `M1` the entry's memory. -/
theorem t1eV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat)
    (R : Reg → Word) (M : MachineState)
    (hnext : ∀ R' M', EInv1 env ret top regs m k M R' M' ∧ Hi top M M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R', M'⟩)
    (hI : LInv env ret top regs m k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨h2, h8, h9, h23, h24, hk3, hB, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = BitVec.ofNat 64 k ∧ R .x24 = 9223372036854775800#64 := ⟨h2, h8, h9, h23, h24⟩
  have hK : BodyK env ret top regs m k M M :=
    ⟨hB, ⟨R, hI⟩, BKeep.refl, FR.refl, FR.refl, fun _ _ _ => rfl, le_refl _⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up hK
  clear hB h2 h8 h9 h23 h24 hI hK
  generalize hkw : BitVec.ofNat 64 k = kw at hR
  rv_introT hR
  rv_symT hp stop [964] with [hlim]
  subst hkw
  refine hnext _ _ ⟨?_, Hi.refl.keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]⟩
  refine ⟨rfl, rfl, rfl, rfl, rec_eq top k, hk3,
    bodyK_slot (c := 18446744073709550712#64) hC.tO hlim (by decide) (by decide) (by decide) hX.down, by rdf⟩

set_option rv_sym.heap true in
/-- **The record's reads** (labels 482 to 502), `Hi` carried. -/
theorem t1rV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needH : Nat} (hnH : 1152 + needH ≤ need)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (hnext : ∀ R M, RInv1 env ret top regs m k M1 R M ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1004, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv1 env ret top regs m k M1 R M ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, h10, hk3, hK, hf8⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hna := hW.nextAddr_ge
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ R .x10 = top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) :=
    ⟨h2, h8, h23, h24, h10⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hbl := rec_bl hK hk3 hlim htop
  have hblN : (BLA top k).toNat = top.toNat - 864 + 56 * k := by
    rw [toNat_add_ofNat (by tn)]; tn
  have hrN : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)).toNat = top.toNat - 424 + 80 * k := by
    rw [toNat_add_ofNat (by tn)]; tn
  have hX := PLift.up (And.intro hK (And.intro hf8 hH))
  clear hB h2 h8 h23 h24 h10 hK hf8 hH
  generalize hrec : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) = rec at hR hbl hrN
  have hrw : 0xa0000000 ≤ rec.toNat ∧ rec.toNat + 80 ≤ 0xc0000000 := by omega
  have hra : rec.toNat % 8 = 0 := by omega
  have hbw : 0xa0000000 ≤ (M.getMem (rec + 40#64)).toNat ∧ (M.getMem (rec + 40#64)).toNat + 56 ≤ 0xc0000000 := by
    rw [hbl]; omega
  have hba : (M.getMem (rec + 40#64)).toNat % 8 = 0 := by rw [hbl]; omega
  have rr : ∀ (X : MachineState) (c v : Word) (d : Nat), d ≤ 72 → 2 ^ 64 - 1152 ≤ c.toNat →
      c.toNat ≤ 2 ^ 64 - 904 → (X.setMem (top + c) v).getMem (rec + BitVec.ofNat 64 d) =
        X.getMem (rec + BitVec.ofNat 64 d) := fun X c v d hd h1 h2 => by
    have := c.isLt
    refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
    rw [toNat_add_ofNat (by omega), BitVec.toNat_add]; omega
  have rb : ∀ (X : MachineState) (c v : Word) (d : Nat), d ≤ 48 → 2 ^ 64 - 1152 ≤ c.toNat →
      c.toNat ≤ 2 ^ 64 - 904 → (X.setMem (top + c) v).getMem (BLA top k + BitVec.ofNat 64 d) =
        X.getMem (BLA top k + BitVec.ofNat 64 d) := fun X c v d hd h1 h2 => by
    have := c.isLt
    have e1 : (BLA top k + BitVec.ofNat 64 d).toNat = top.toNat - 864 + 56 * k + d := by
      rw [toNat_add_ofNat (by omega), hblN]
    have e2 : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1, e2]; omega))
  have hX' := PLift.up (And.intro hblN rb)
  clear hblN hrN rb
  rv_introT hR
  rv_symT hp stop [1004] with [hL, hlim] using [hhe]
  obtain ⟨hK, hf8, hH⟩ := hX.down
  simp (disch := decide) only [rr]
  rw [hbl]
  simp (disch := decide) only [hX'.down.2]
  subst hrec
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, bl_rd hK hk3 hlim htop (c := 16) (by omega),
    by rw [bl_rd hK hk3 hlim htop (c := 16) (by omega)]; rfl, bl_rd hK hk3 hlim htop (c := 8) (by omega),
    rec_rd hK hk3 hlim htop (c := 8) (by omega), rec_rd hK hk3 hlim htop (c := 16) (by omega),
    rec_rd hK hk3 hlim htop (c := 32) (by omega), rec_rd hK hk3 hlim htop (c := 48) (by omega),
    rec_rd hK hk3 hlim htop (c := 64) (by omega), ?_, by rdf; exact hf8,
    by rds; exact rec_rd hK hk3 hlim htop (c := 24) (by omega),
    by rds; exact rec_rd hK hk3 hlim htop (c := 56) (by omega),
    by rds; exact rec_rd hK hk3 hlim htop (c := 72) (by omega)⟩,
    hH.keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]⟩
  refine bodyK_slot (c := 18446744073709550640#64) hC.tO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709550592#64) hC.tO hlim (by decide) (by decide) (by decide) ?_
  exact bodyK_slot (c := 18446744073709550632#64) hC.tO hlim (by decide) (by decide) (by decide) hK

set_option rv_sym.heap true in
/-- **The first table's setup** (labels 502 to 535 or 548), past the loop only when the table is empty. -/
theorem t1aV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (hloop : ∀ t R M, T1LInv env ret top regs m k M1 t 0 R M ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1070, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ t R M, T1Inv env ret top regs m k M1 t R M ∧ (vecLen M1 (BLA top k)).toNat = 0 ∧
        t = 8#64 ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv1 env ret top regs m k M1 R M ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1004, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, hk3, h18, h22, h27, h9, h21, h25, h20, h19, h26, hK, hSA⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim htop h16 (vecLen M1 (BLA top k))
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x18 = BLA top k ∧ R .x22 = vecLen M1 (BLA top k) ∧
      R .x27 = vecLen M1 (BLA top k) <<< 4 ∧ R .x9 = vecPtr M1 (BLA top k) ∧ R .x21 = RW top k 8 M1 ∧
      R .x25 = RW top k 16 M1 ∧ R .x20 = RW top k 32 M1 ∧ R .x19 = RW top k 48 M1 ∧ R .x26 = RW top k 64 M1 :=
    ⟨h2, h8, h23, h24, h18, h22, h27, h9, h21, h25, h20, h19, h26⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨R1, hI⟩ := hK.2.1
  have hBL := ((linv_lframe hI).1)
  have hV : VecT env M1 (BLA top k) 16 := by
    obtain ⟨b1, b2, b3⟩ := hBL
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
      rw [e]; exact b1.1
    · have e : BLA top 1 = top + 18446744073709550808#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e]; exact b2.1
    · have e : BLA top 2 = top + 18446744073709550864#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e]; exact b3.1
  have hn16 : (vecLen M1 (BLA top k)).toNat * 16 < 2 ^ 63 := by
    have h1 := hV.2.1.2.2.2
    have h2 := hV.2.2
    rw [Runtime.VecHdrT.vecCap_eq] at h2
    simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero] at h1
    omega
  have e4 := sh4w hn16
  have hX := PLift.up (And.intro hK (And.intro hSA hH))
  clear hB h2 h8 h23 h24 h18 h22 h27 h9 h21 h25 h20 h19 h26 hK hSA hI hBL hV hH
  rv_introT hR
  rv_symT hp stop [1070, 1096] with [hL, hlim] using [hac, hhe, hrs']
  · -- `reserve`'s arguments, the table empty
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hA, hH⟩ := hX.down
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (pre_rs (c := 0#64) (t := 8#64) hC.tO hlim hK hA).1.1⟩
  · -- the table empty, past its loop
    have hz := (z4 hn16).1 hc_1
    obtain ⟨hK, hA, hH⟩ := hX.down
    obtain ⟨k3, a3, b3⟩ := pre_rs (c := 0#64) (t := 8#64) hC.tO hlim hK hA
    obtain ⟨k4, a4, b4, e1, e2, e3⟩ := post_rs hlim k3 a3 b3 hret1_16 hret1_14.1
    have el : MachineState.getMem m1 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m1 (top + 18446744073709551448#64) = 8#64 := by rw [e2]; rds
    rw [el, ep]
    obtain ⟨k5, a5, b5⟩ := fin_rs (u := 8#64) (v := 0#64) hC.tO hlim k4 a4 b4
    refine hnext 8#64 _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k5, a5, b5,
      ⟨by rds, by rds; exact hz.symm, ?_⟩, .inl (by rw [hz]; rfl)⟩, by rw [hz]; rfl, rfl, ?_⟩
    · rds; rw [e1]; rds; exact hz.symm
    · exact ((hH.keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).rs hret1_14 hlim rfl).keep
        fun c hc => by simp (disch := decide) only [hiS (by omega) hc]
  · exact absurd ((z4 hn16).1 hc_1) hc
  · rw [e4]; omega
  · -- `reserve`'s arguments after `alloc`
    obtain ⟨hK, hA, hH⟩ := hX.down
    obtain ⟨k2, kk2⟩ := bodyK_none hC.tO hlim hK hret2_14 hret2_19 hret2_15 keep2_1
    have hA2 : SlA top k M1 m2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kpf keep2_1 hlim (by decide)]
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    have g18 := hret2_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rds, by rds, ?_, hn16, (pre_rs hC.tO hlim k2 hA2).1.1⟩
    rds
    refine .inr ⟨by omega, ?_, hret2_17⟩
    unfold Env.Live; nxf; omega
  · exact absurd ((z4 hn16).2 hc) hc_1
  · -- the table nonempty, to its loop
    obtain ⟨hK, hA, hH⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k2, kk2⟩ := bodyK_none hC.tO hlim hK hret2_14 hret2_19 hret2_15 keep2_1
    have hA2 : SlA top k M1 m2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kpf keep2_1 hlim (by decide)]
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    have g18 := hret2_18
    rw [e4] at g18
    obtain ⟨k3, a3, b3⟩ := pre_rs (c := vecLen M1 (BLA top k)) (t := r2 .x10) hC.tO hlim k2 hA2
    obtain ⟨k4, a4, b4, e1, e2, e3⟩ := post_rs hlim k3 a3 b3 hret4_16 hret4_14.1
    have n4 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n4
    have el : MachineState.getMem m4 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m4 (top + 18446744073709551448#64) = r2 .x10 := by rw [e2]; rds
    have w1 := k4.2.2.1.2.1 (top + 18446744073709550696#64) (by tn) (by tn)
    have w2 := k4.2.2.1.2.1 (top + 18446744073709550704#64) (by tn) (by tn)
    rw [el, ep, w1, w2]
    simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
    obtain ⟨k5, a5, b5⟩ := fin_rs (u := r2 .x10) (v := vecLen M1 (BLA top k)) hC.tO hlim k4 a4 b4
    have hpos : 0 < (vecLen M1 (BLA top k)).toNat :=
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hloop (r2 .x10) _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      k5, a5, b5, ⟨by rds, by rds, ?_⟩, by omega, ?_, hret2_17⟩, ?_⟩
    · rds; rw [e1]; rds
    · nxf; omega
    · exact (((hH.call kk2).keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]).rs hret4_14 hlim
        rfl).keep fun c hc => by simp (disch := decide) only [hiS (by omega) hc]

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.t1aV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.t1aV
