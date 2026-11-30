/-
  Rv64mc.Proof.Bus.BusBalB.PCT3

  The side loop's tail with no abort, its middle parts (template labels 822 to 836): `BusBalT.SideE4`'s `ec_ok`,
  `grow_one` on the full totals through its no-abort contract (`ge_sealedB`: the capacity `k` at most `2`, the heap
  holding `tailB` above `NEXT`, which is within `bud k j` of the entry's, `tail_bb`), `BXT` kept across it within
  `tailB` more (`bxt_grow`: the new buffer at or above `NEXT` before); then `BusBalT.SideE6`'s `ed_ok`, which only
  reads (`EQInvB`).

  ## Main definitions

  * `EQInvB`

  ## Main results

  * `bxt_grow`, `ecB`, `edB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCT2

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx FR BKeep BusFormsT GePre GePost EGInv EPInv EQInv dmem_grow slT_keep)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- At label 836: `EQInv` and `BXT` within the side's tail too. -/
def EQInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  EQInv env ret top regs m k M1 t1 t2 t3 R M ∧ ∃ j, j ≤ (shp k).length ∧
    BXT env top regs m (bud k j + tailB) k j M

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`BXT` after `grow_one` on the totals and the new pointer's copy**, within `tailB` more. -/
theorem bxt_grow {c k j : Nat} {M X : MachineState} {r r' : Reg → Word} {v : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BXT env top regs m c k j M)
    (hP : GePost env ret top regs m r M r' X) (hbud : (env.next X).toNat ≤ (env.next M).toNat + tailB)
    (hBF : BusFormsT env M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat) :
    BXT env top regs m (c + tailB) k j (X.setMem (top + 18446744073709550568#64) v) := by
  unfold GePost at hP
  obtain ⟨hBX, hNX, kk, hG, -⟩ := hP
  have hlay := env.layout
  have hnX := hBX.1.1.2.1
  have hgT := hC.hT
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have hN := BusBalT.next_slot (X := X) (v := v) hlim (c := 18446744073709550568#64) (by decide)
  set Y := X.setMem (top + 18446744073709550568#64) v with hY
  have rY : ∀ a : Word, a.toNat ≠ top.toNat - 1048 → Y.getMem a = X.getMem a := fun a h =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have kY : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) →
      a.toNat ≠ top.toNat - 512 → a.toNat ≠ top.toNat - 504 → a.toNat ≠ top.toNat - 1048 →
      Y.getMem a = M.getMem a := fun a h1 h2 h3 h4 =>
    (rY a h4).trans (kk a h1 (fun h => h2 (by rw [h, eT])) fun h => h3 (by rw [h]; tn))
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 1048 ∨ top.toNat - 1040 ≤ a) →
      (b ≤ top.toNat - 512 ∨ top.toNat - 496 ≤ a) → FR a b M Y := fun ha hb hb' x h1 h2 =>
    kY x (.inr (by omega)) (by omega) (by omega) (by omega)
  have kF : BKeep top M Y := ⟨fr (by omega) (.inr (by omega)) (.inl (by omega)),
    fr (by omega) (.inr (by omega)) (.inl (by omega)), fr (by omega) (.inr (by omega)) (.inl (by omega)),
    fr (by omega) (.inr (by omega)) (.inr (by omega))⟩
  have hlow : ∀ c : Word, c.toNat < (env.next M).toNat → Y.getMem c = M.getMem c := fun c hc =>
    kY c (.inl hc) (by omega) (by omega) (by omega)
  have hg : Y.getMem (regs .x12) = M.getMem (regs .x12) :=
    kY _ (.inr (by omega)) (by omega) (by omega) (by omega)
  have hNY : (env.next M).toNat ≤ (env.next Y).toNat := by rw [hY, hN]; exact hNX
  have hc : (env.next Y).toNat ≤ (env.next m).toNat + (c + tailB) := by
    rw [hY, hN]; have := h.1.2; omega
  obtain ⟨-, ⟨hf1, -⟩, -⟩ := hG
  rw [rvPtrAt_eq] at hf1
  have hp : (env.next M).toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat := by
    rw [vecPtr_eq, rY _ (by rw [toNat_add_ofNat (by omega)]; omega)]; exact hf1
  exact bxt_keep h kF hlow hg hNY hc hBF (.inr hp) (by omega)

/-- The heap holds `tailB` above `NEXT` within `c` of the entry's, `c` and `tailB` within the whole budget. -/
theorem fit3 {a b c t d e : Nat} (h1 : a ≤ b + c) (h2 : c + t ≤ d) (h3 : b + d ≤ e) : a + t ≤ e := by omega

set_option rv_sym.heap true in
/-- **`grow_one` on the full totals with no abort** (labels 822 to 827). -/
theorem ecB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nG : Nat} (hnG : 1152 + nG ≤ need) (hgo : GoEW env p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hpush : ∀ R M, EPInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EGInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, hfull, hD, hS, hX⟩, j, hj, hXT⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hgo' := ge_sealedB (ret := ret) hgo hC.tO hlim hW.top_le
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hk2 : (M.getMem (top + 18446744073709551104#64)).toNat ≤ 2 := by
    rw [hfull, BitVec.toNat_ofNat]; omega
  have hfit : (env.next M).toNat + tailB ≤ env.heapEnd.toNat := fit3 hXT.1.2 (tail_bb hk3 hj) hCB.fit
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h23⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hfull hX)))
  have hZ := PLift.up (And.intro hXT (And.intro hj (And.intro hk2 hfit)))
  clear h2 h8 h23 hB hD hS hfull hX hXT hj hk2 hfit
  rv_introT hR
  rv_symT hp stop [1654] with [hL, hlim, h16] using [hgo']
  · obtain ⟨hD, -, -, -⟩ := hY.down
    obtain ⟨-, -, hk2, hfit⟩ := hZ.down
    unfold GePreB GePre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact ⟨⟨trivial, trivial, hT.1, hD.1⟩, hk2, hfit⟩
  · obtain ⟨hD, hS, hfull, hX⟩ := hY.down
    obtain ⟨hXT, hj, -, -⟩ := hZ.down
    unfold GePostB at hret1_16
    obtain ⟨hGP, hbud⟩ := hret1_16
    obtain ⟨M0, -, -, -, -, hP0⟩ := hD.2.2.2.2.2.2.2
    obtain ⟨d, x, hk, fr⟩ := dmem_grow hC.tO hlim hD hfull hk3 hGP rfl hX
    exact hpush _ _ ⟨⟨rfl, rfl, rfl, hk3, hk, d, slT_keep (by omega) fr hS, x⟩, j, hj,
      bxt_grow hC hlim hXT hGP hbud hP0.2.1⟩

set_option rv_sym.heap true in
/-- **The push's address** (labels 827 to 836), `BXT` carried. -/
theorem edB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hnext : ∀ R M, EQInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EPInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, hk, hD, hS, hX⟩, j, hj, hXT⟩
  have hlim := hstk
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h23⟩
  have h68 : M.getMem (top + 18446744073709550568#64) = vecPtr M (top + 18446744073709551104#64) := by
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact hT.2.2.1
  have hf8 : M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4 := hS.2.2.2.2.2.2.2
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX (And.intro hXT hj))))
  clear h2 h8 h23 hD hS hX hXT hj
  rv_introT hR
  rv_symT hp stop [1672] with [hlim, h16]
  obtain ⟨hD, hS, hX, hXT, hj⟩ := hY.down
  refine hnext _ _ ⟨?_, j, hj, hXT⟩
  refine ⟨rfl, rfl, ?_, hk3, ?_, hk, hD, hS, hX⟩
  · show BitVec.ofNat 64 k + 1#64 = _
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · show M.getMem _ + M.getMem _ = _
    rw [h68, hf8]

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.ecB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.ecB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.edB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.edB
