/-
  Rv64mc.Proof.Bus.BusBalBC.CH2

  The side loop's head over a join parameter `J` reading only the claims' words (template labels 477 to 674, or to
  794 with no block). Past `t1eG` every step of the head is parametric in the side's start `M1`, so `J M1` rides
  along unchanged: `side_eB` chains `BusBalB.PC`'s steps from `EInv1` (label 482) to `T3Inv` (label 649) as
  `side_t1B` to `side_t3B` do. `sdG` is `BusBalB.PC.sdB` (`dot` and the block loop's setup stores) with `J` at its
  start from `J M1` (`j_bodyK`), carried across `dot` (`j_call`) and the stores (`j_st5`). `headG_ok` composes them.

  ## Main results

  * `j_st5`, `side_eB`, `sdG`, `headG_ok`
-/

import Rv64mc.Proof.Bus.BusBalBC.CH1

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx BodyK RW BLA T3Inv DMem St5 EInv1 dmem_of dmem_none frd_call slT_keep sd_mem
  own_tab next_slot)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **`J` across the block loop's setup stores.** -/
theorem j_st5 {ret top : Word} {regs : Reg → Word} {m : MachineState} {J : MachineState → Prop} {k : Nat}
    {M1 X : MachineState} {t1 t2 t3 u v w1 w2 cn : Word} (hJ : KeepJ top J)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hX : (env.next X).toNat ≤ env.heapEnd.toNat) (hj : J X)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 X) : J (St5 top X u v w1 w2 cn) := by
  have hlay := env.layout
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  exact j_dmem hJ hj ht hD (fun a ha => st5_keep ht (.inl (by omega)))
    (fun a h1 _ => st5_keep ht (.inr (.inl (by omega))))

/-- **The head's steps past the record's address** with no abort, the side's start `M1` fixed: from `EInv1` and
    `HX` within `0` (label 482) to `T3Inv` and `HX` within `headB` (label 649). -/
theorem side_eB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needE : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hnE : 1152 + needE ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState)
    (hnext : ∀ t1 t2 R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv1 env ret top regs m k M1 R M ∧ HX env top regs m k M1 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩ := by
  have h3 : ∀ t1 t2 R M, BusBalT.T2Inv env ret top regs m k M1 t1 t2 R M ∧
      HX env top regs m k M1 (c2B + 51 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩ := fun t1 t2 =>
    t3aB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hCB k M1 t1 t2
      (fun t R M h => t3lB env p i L hp hstk (by omega) h16 hW hC k M1 t1 t2 t (hnext t1 t2)
        (RW top k 16 M1).toNat R M ⟨0, by omega, h.1, h.2⟩)
      (hnext t1 t2)
  have h2 : ∀ t1 R M, BusBalT.T1Inv env ret top regs m k M1 t1 R M ∧ HX env top regs m k M1 (c1B + 3 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩ := fun t1 =>
    t2aB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hCB k M1 t1
      (fun t R M h => t2lB env p i L hp hL hnE heq hstk h16 hW hC hCB k M1 t1 t (h3 t1)
        (M1.getMem (BLA top k + 40#64)).toNat R M ⟨0, by omega, h.1, hx_mono h.2 (by omega)⟩)
      (fun t R M h => h3 t1 t R M ⟨h.1, hx_mono h.2 (by omega)⟩)
  exact t1rB env p i L hp (by omega) hstk h16 hW hC k M1
    (t1aB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hCB k M1
      (fun t R M h => t1lB env p i L hp hL hnE heq hstk h16 hW hC hCB k M1 t h2
        (vecLen M1 (BLA top k)).toNat R M ⟨0, by omega, h.1, hx_mono h.2 (by omega)⟩)
      (fun t R M h => h2 t R M ⟨h.1, hx_mono h.2 (by omega)⟩))

set_option rv_sym.heap true in
/-- **`dot` and the block loop's setup with no abort** (labels 649 to 674, or to 794 with no block), `J` from the
    side's start: `BXJ` at block `0` within `bud k 0`. -/
theorem sdG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nD : Nat} (hnD : 1152 + nD ≤ need) (hdot : DotW env p L.dot.idx nD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {J : MachineState → Prop} (hJ : KeepJ top J) (k : Nat) (M1 : MachineState)
    (t1 t2 : Word) (hj1 : J M1)
    (hloop : ∀ t3 cnt R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt 0 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ t3 R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h13, hT, hT3⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hgT := hC.hT
  have hXJ := bxj_head hC hlim hT.1 hH
  have hjM : J M := j_bodyK hJ hj1 hC hlim hT.1
  obtain ⟨R1, hI1⟩ := hT.1.2.1
  obtain ⟨-, s16, -⟩ := sizes_at hk3 hI1 hH.1
  have hs1 := (sizes_at hk3 hI1 hH.1).1
  have e13 : RW top k 16 M1 = vecLen M1 (BLA top k) := BitVec.eq_of_toNat_eq (by rw [s16, hs1])
  obtain ⟨hD, hS⟩ := dmem_of hC hlim hT hT3
  obtain ⟨hK, ⟨⟨-, sA, sB, sC⟩, ⟨-, s100, s78⟩, -, -⟩, ⟨s90, -⟩, hT1, -⟩ := hT
  have hge : 268435456 ≤ (env.next M1).toNat := by have := hW.next_ge; have := hK.lt; omega
  have hnx := hK.1.1.1.2.1
  have o1 : OwnSlice env M (top + 18446744073709550464#64) t1 (vecLen M1 (BLA top k)).toNat :=
    own_tab hT1 hge hnx
  have o3 : OwnSlice env M (top + 18446744073709550464#64) (R .x12) (vecLen M1 (BLA top k)).toNat := by
    rw [← e13]; exact own_tab hT3 hge hnx
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x13 = vecLen M1 (BLA top k) := ⟨h2, h8, h23, by rw [h13, e13]⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have e58 : M.getMem (top + 18446744073709550552#64) = t1 := hS.1
  have e50 : M.getMem (top + 18446744073709550544#64) = vecLen M1 (BLA top k) := hS.2.1
  have hX := PLift.up (And.intro hD (And.intro hS (And.intro hXJ hjM)))
  clear hB h2 h8 h23 h13 hK hT1 hT3 hD hS hXJ hH hI1 hjM
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim] using [hdot]
  · show vecLen M1 (BLA top k) = M.getMem (top + 18446744073709550544#64)
    exact e50.symm
  all_goals
    obtain ⟨hD, hS, hXJ, hjM⟩ := hX.down
    obtain ⟨d1, kk⟩ := dmem_none hC.tO hlim hD hret1_14 hret1_17 hret1_15 keep1_1
    have j1 : J m1 := j_call hJ hjM (Nat.le_trans (Nat.le_add_left _ _) hlim) hD kk
    have fr1 : BusBalT.FRD top M m1 := frd_call keep1_1 (by omega)
    have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have x1 : BXJ env top regs m (bud k 0) k 0 m1 :=
      bxj_call hlim hgT hXJ (fun a ha => keep1_2 a (by rw [esp]; omega)) hret1_14.1
        (by have := hXJ.1.2; omega)
    have hn1 := hret1_14.2.1
    have g40 := hS.2.2.2.1
    have g30 := hS.2.2.1
    have gA0 := hD.2.2.1.1 (top + 18446744073709550624#64) (by tn) (by tn)
    rw [g40] at hc_1
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩,
      0, Nat.zero_le _, x1⟩, j1⟩
  · rw [s100] at hc_1
    rw [g40] at hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := M1.getMem (BLA top k + 40#64)) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, le_refl _, le_of_lt (BitVec.lt_def.mp hc_1), q1, q2,
      q3⟩, bxj_st5 hlim hgT hn1 x1⟩, j_st5 hJ hlim hn1 j1 d1⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩,
      0, Nat.zero_le _, x1⟩, j1⟩
  · rw [s100] at hc_1 hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := RW top k 32 M1) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, BitVec.le_def.mp hc_1, le_refl _, q1, q2, q3⟩,
      bxj_st5 hlim hgT hn1 x1⟩, j_st5 hJ hlim hn1 j1 d1⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

/-- **The side loop's head with no abort over `J`**, function `i` of `p` with `need` bytes of stack: from
    `LInvB k` and `J` at label 477 (pc 954) to the block loop's head (`BLInvB … cnt 0` and `J`, label 674, pc 1348)
    or, with no block, the tail's join (`TlInvB` and `J`, label 794, pc 1588). -/
theorem headG_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nR nE nD : Nat} (hnA : 1152 + nA ≤ need) (hnR : 1152 + nR ≤ need)
    (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need) (hal : AllocW env p L.alloc.idx nA)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx nR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx nE) (hdot : DotW env p L.dot.idx nD) :
    ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
      CtxB env top regs m → ∀ {J : MachineState → Prop}, KeepJ top J → ∀ k : Nat,
        (∀ M1 t1 t2 t3 cnt R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt 0 R M ∧ J M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩) →
        (∀ M1 t1 t2 t3 R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
        ∀ R M, LInvB env ret top regs m k R M ∧ J M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  fun hstk h16 hW hC hCB _ hJ k hloop htail =>
    t1eG env p i L hp hstk (by omega) h16 hW hC k fun M1 R M ⟨h, hj1⟩ =>
      side_eB env p i L hp hL hnA hnR hnE hal hrs heq hstk h16 hW hC hCB k M1
        (fun t1 t2 => sdG env p i L hp hL hnD hdot hstk h16 hW hC hJ k M1 t1 t2 hj1 (hloop M1 t1 t2)
          (htail M1 t1 t2)) R M h

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.sdG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.sdG

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.headG_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.headG_ok
