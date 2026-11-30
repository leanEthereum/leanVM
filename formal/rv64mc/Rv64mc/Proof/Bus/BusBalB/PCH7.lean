/-
  Rv64mc.Proof.Bus.BusBalB.PCH7

  The side loop's head with no abort, its end (template labels 649 to 674, or to 794 with no block):
  `BusBalT.SideD`'s `sd_ok` with `dot`'s no-abort contract (`DotSliceSafeT.PreO`: the first and third tables of one
  length, the framework's placements and the fingerprints, `3`, `3`, `0` by `sizes_at`, so `dot`'s length assertion
  is not reached), and the head's end `headB_ok`: from `LInvB k` at label 477 to `BLInvB … cnt 0` at label 674 or
  `TlInvB` at label 794. At `T3Inv` `HX` becomes `BXJ` at block `0` within `bud k 0` (`bxj_head`: `BXJ` at the
  iteration's start kept by the body, `bxj_keep`), kept across `dot` and the block loop's setup stores
  (`bxj_call`, `bxj_st5`).

  ## Main definitions

  * `DotW`

  ## Main results

  * `bxj_head`, `bxj_call`, `st5_keep`, `bxj_st5`, `sdB`, `headB_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH6

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK BKeep FR RW BLA T3Inv T3Mem BLInv TlInv DMem SlT SlL St5 FRD
  dmem_of dmem_none frd_call slT_keep sd_mem own_tab bodyK_low next_slot)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `dot` with no abort and its heap use (`BoolB2a2.dotSliceW`). -/
def DotW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.DotSliceSafeT.PreO env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`BXJ` at block `0` within `bud k 0`** after the head's tables: `HX`'s `BXJ` at the iteration's start kept by
    the body (`BodyK`). -/
theorem bxj_head {k : Nat} {M1 M : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hK : BodyK env ret top regs m k M1 M)
    (hH : HX env top regs m k M1 headB M) : BXJ env top regs m (bud k 0) k 0 M := by
  obtain ⟨hX, hg, hb⟩ := hH
  have h1 := hX.1.2
  obtain ⟨-, -, hk, f1, f2, -, hn⟩ := id hK
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  refine bxj_keep hX hk (fun b hb => bodyK_low hC hlim hK hb) hg hn ?_ (fun c h1 h2 => f1 c (by omega) (by omega))
    (f2 _ (by omega) (by omega)) (by omega)
  unfold bud; omega

/-- **`BXJ` across a call writing nothing of the caller's and allocating nothing.** -/
theorem bxj_call {c c' k j : Nat} {M X : MachineState} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x12).toNat) (h : BXJ env top regs m c k j M)
    (hk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat ≤ a.toNat + 1008 ∨
      a.toNat + 1048 = top.toNat) → X.getMem a = M.getMem a)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hc : (env.next X).toNat ≤ (env.next m).toNat + c') :
    BXJ env top regs m c' k j X := by
  have fr : ∀ {a b : Nat}, top.toNat - 1000 ≤ a → FR a b M X := fun ha x h1 _ => hk x (.inr (.inl (by omega)))
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  exact bxj_keep h ⟨fr (by omega), fr (by omega), fr (by omega), fr (by omega)⟩ (fun b hb => hk b (.inl hb))
    (hk _ (.inr (.inl (by omega)))) hn hc (fun c h1 _ => hk c (.inr (.inl (by omega))))
    (hk _ (.inr (.inr (by omega)))) (by omega)

/-- **The block loop's setup stores** keep every word but their five slots. -/
theorem st5_keep {X : MachineState} {u v w1 w2 c a : Word} (hlim : 1152 ≤ top.toNat)
    (ha : a.toNat + 1152 ≤ top.toNat ∨ top.toNat ≤ a.toNat + 1008 ∨ a.toNat + 1048 = top.toNat) :
    (St5 top X u v w1 w2 c).getMem a = X.getMem a := by
  have e1 : (top + 18446744073709550480#64).toNat = top.toNat - 1136 := by tn
  have e2 : (top + 18446744073709550488#64).toNat = top.toNat - 1128 := by tn
  have e3 : (top + 18446744073709550584#64).toNat = top.toNat - 1032 := by tn
  have e4 : (top + 18446744073709550576#64).toNat = top.toNat - 1040 := by tn
  have e5 : (top + 18446744073709550600#64).toNat = top.toNat - 1016 := by tn
  simp only [St5]
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e5]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega))]

/-- **`BXJ` across the block loop's setup stores.** -/
theorem bxj_st5 {c k j : Nat} {X : MachineState} {u v w1 w2 cn : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hT : top.toNat ≤ (regs .x12).toNat)
    (hX : (env.next X).toNat ≤ env.heapEnd.toNat) (h : BXJ env top regs m c k j X) :
    BXJ env top regs m c k j (St5 top X u v w1 w2 cn) := by
  have hlay := env.layout
  have hnx : env.next (St5 top X u v w1 w2 cn) = env.next X := by
    simp (disch := decide) only [St5, next_slot hlim]
  refine bxj_call hlim hT h (fun a ha => st5_keep (by omega) ?_) (by rw [hnx]) (by rw [hnx]; exact h.1.2)
  rcases ha with ha | ha <;> omega

set_option rv_sym.heap true in
/-- **`dot` and the block loop's setup with no abort** (labels 649 to 674, or to 794 with no block): `BXJ` at block
    `0` within `bud k 0`. -/
theorem sdB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nD : Nat} (hnD : 1152 + nD ≤ need) (hdot : DotW env p L.dot.idx nD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 : Word)
    (hloop : ∀ t3 cnt R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ t3 R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ HX env top regs m k M1 headB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h13, hT, hT3⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hgT := hC.hT
  have hXJ := bxj_head hC hlim hT.1 hH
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
  have hX := PLift.up (And.intro hD (And.intro hS hXJ))
  clear hB h2 h8 h23 h13 hK hT1 hT3 hD hS hXJ hH hI1
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim] using [hdot]
  · show vecLen M1 (BLA top k) = M.getMem (top + 18446744073709550544#64)
    exact e50.symm
  all_goals
    obtain ⟨hD, hS, hXJ⟩ := hX.down
    obtain ⟨d1, -⟩ := dmem_none hC.tO hlim hD hret1_14 hret1_17 hret1_15 keep1_1
    have fr1 : FRD top M m1 := frd_call keep1_1 (by omega)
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
    exact htail _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩,
      0, Nat.zero_le _, x1⟩
  · rw [s100] at hc_1
    rw [g40] at hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := M1.getMem (BLA top k + 40#64)) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, le_refl _, le_of_lt (BitVec.lt_def.mp hc_1), q1, q2,
      q3⟩, bxj_st5 hlim hgT hn1 x1⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩,
      0, Nat.zero_le _, x1⟩
  · rw [s100] at hc_1 hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := RW top k 32 M1) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, BitVec.le_def.mp hc_1, le_refl _, q1, q2, q3⟩,
      bxj_st5 hlim hgT hn1 x1⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
/-- **The side loop's head with no abort**, function `i` of `p` with `need` bytes of stack: from `LInvB k` at
    label 477 (pc 954) to the block loop's head (`BLInvB … cnt 0`, with `BXJ` at block `0` within `bud k 0`, label
    674, pc 1348) or, with no block, the tail's join (`TlInvB`, label 794, pc 1588). The head's charges, `alloc`,
    `reserve` and `eq_above`'s, are within `headB` (`side_fit`). -/
theorem headB_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nR nE nD : Nat} (hnA : 1152 + nA ≤ need) (hnR : 1152 + nR ≤ need)
    (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need) (hal : AllocW env p L.alloc.idx nA)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx nR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx nE) (hdot : DotW env p L.dot.idx nD) :
    ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
      CtxB env top regs m → ∀ k : Nat,
        (∀ M1 t1 t2 t3 cnt R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩) →
        (∀ M1 t1 t2 t3 R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
        ∀ R M, LInvB env ret top regs m k R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  fun hstk h16 hW hC hCB k hloop htail =>
    side_t3B env p i L hp hL hnA hnR hnE hal hrs heq hstk h16 hW hC hCB k fun M1 t1 t2 =>
      sdB env p i L hp hL hnD hdot hstk h16 hW hC k M1 t1 t2 (hloop M1 t1 t2) (htail M1 t1 t2)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.sdB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.sdB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.headB_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.headB_ok
