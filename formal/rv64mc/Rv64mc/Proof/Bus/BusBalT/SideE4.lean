/-
  Rv64mc.Proof.Bus.BusBalT.SideE4

  The side loop's tail of `verify_bus_balance`, its third part (template labels 822 to 827), the totals full:
  `grow_one` on them (`ge_sealed`), and the new pointer's copy at `sp + 0x68`. The new buffer is fresh, so above every
  piece of the forms and below nothing the claims read (`pieces_grow`, `dmem_grow`); it has room for one more.

  ## Main results

  * `dmem_grow`, `ec_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideE3

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`DMem` after `grow_one` on the full totals and the pointer's copy**: room for one more, the frame words `SlT`
    reads kept. -/
theorem dmem_grow {k j : Nat} {M1 M X : MachineState} {t1 t2 t3 v : Word} {r r' : Reg → Word}
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hfull : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 k)
    (hk3 : k < 3) (hP : GePost env ret top regs m r M r' X) (hv : v = X.getMem (top + 18446744073709551112#64))
    (hX : XOk env top m j M1 M) :
    DMem env ret top regs m k M1 t1 t2 t3 (X.setMem (top + 18446744073709550568#64) v) ∧
      XOk env top m j M1 (X.setMem (top + 18446744073709550568#64) v) ∧
      k < (vecCap (X.setMem (top + 18446744073709550568#64) v) (top + 18446744073709551104#64)).toNat ∧
      FRD top M (X.setMem (top + 18446744073709550568#64) v) := by
  unfold GePost at hP
  obtain ⟨hBX, hNX, kk, hG, hR⟩ := hP
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0, hCl, hFc, hP⟩ := hD
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hnX := hBX.1.1.2.1
  set Y := X.setMem (top + 18446744073709550568#64) v with hY
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have hN := next_slot (X := X) (v := v) hlim (c := 18446744073709550568#64) (by decide)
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
  have hNY : (env.next M).toNat ≤ (env.next Y).toNat := by rw [hY, hN]; exact hNX
  -- the totals' header after
  obtain ⟨hcap, ⟨hf1, -⟩, -⟩ := hG
  rw [rvCapAt_eq] at hcap
  rw [rvPtrAt_eq] at hf1
  have hT := hP.2.2
  have hlt := Layout.FormReprT.vecT_lt hT.1
  have e0 : Y.getMem (top + 18446744073709551104#64) = X.getMem (top + 18446744073709551104#64) := rY _ (by omega)
  have e8 : Y.getMem (top + 18446744073709551104#64 + 8#64) = X.getMem (top + 18446744073709551104#64 + 8#64) :=
    rY _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have e16 : Y.getMem (top + 18446744073709551104#64 + 16#64) = M.getMem (top + 18446744073709551104#64 + 16#64) :=
    kY _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega)) (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  rw [hfull, ek] at hcap
  have hcY : k + 1 ≤ (vecCap Y (top + 18446744073709551104#64)).toNat := by rw [vecCap_eq, e0]; exact hcap
  have hRY : RawVecT env Y (top + 18446744073709551104#64) 16 := by
    have hlX : (vecLen X (top + 18446744073709551104#64)).toNat ≤
        (vecCap X (top + 18446744073709551104#64)).toNat := by
      have x16 : X.getMem (top + 18446744073709551104#64 + 16#64) =
          M.getMem (top + 18446744073709551104#64 + 16#64) :=
        (rY _ (by rw [toNat_add_ofNat (by omega)]; omega)).symm.trans e16
      have := hT.2.1
      rw [vecLen_eq] at this
      rw [vecLen_eq, vecCap_eq, x16]
      omega
    have hVX : VecT env X (top + 18446744073709551104#64) 16 := ⟨hT.1.1, hR, hlX⟩
    refine (Layout.FormReprT.vecT_keep hVX (by rw [hY, hN]) fun b h1 h2 => rY b (by omega)).2.1
  have hp : (env.next M).toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat := by
    rw [vecPtr_eq, e8]; exact hf1
  have h68 : Y.getMem (top + 18446744073709550568#64) = vecPtr Y (top + 18446744073709551104#64) := by
    rw [hY, MachineState.getMem_setMem_eq, vecPtr_eq, e8, hv, BitVec.add_assoc]; rfl
  have hPY := pieces_grow hP (by have := hS0.1; omega) hNY hlow e16 hRY hcY hp h68
  rw [← (forms_hdr kF hlim).1, ← (forms_hdr kF hlim).2] at hPY
  refine ⟨⟨(base_slot hO hBX hlim (by omega) (by omega)).1, hI, hK.trans kF, by omega, hT1.mono hNY,
    hT2.mono hNY, hT3.mono hNY, M0, hm0, since_add hS0 hNY fun c hc => hlow c (by have := hS0.1; omega), hCl,
    hFc.trans (fr (by omega) (.inr (by omega)) (.inl (by omega))), hPY⟩,
    xok_keep hX hNY hlow (fr (by omega) (.inr (by omega)) (.inl (by omega))) hB.1.1.1 (.inr hp), by omega, ?_⟩
  exact ⟨fr (by omega) (.inl (by omega)) (.inl (by omega)), fr (by omega) (.inr (by omega)) (.inl (by omega))⟩

set_option rv_sym.heap true in
/-- **`grow_one` on the full totals** (labels 822 to 827). -/
theorem ec_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nG : Nat} (hnG : 1152 + nG ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hpush : ∀ R M, EPInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EGInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, hfull, hD, hS, hX⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hgo' := ge_sealed (ret := ret) hgo hC.tO hlim hW.top_le
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h23⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hfull hX)))
  clear h2 h8 h23 hB hD hS hfull hX
  rv_introT hR
  rv_symT hp stop [1654] with [hL, hlim, h16] using [hgo']
  · obtain ⟨hD, -, -, -⟩ := hY.down
    unfold GePre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact ⟨trivial, trivial, hT.1, hD.1⟩
  · obtain ⟨hD, hS, hfull, hX⟩ := hY.down
    obtain ⟨d, x, hk, fr⟩ := dmem_grow hC.tO hlim hD hfull hk3 hret1_16 rfl hX
    exact hpush _ _ ⟨rfl, rfl, rfl, hk3, hk, d, slT_keep (by omega) fr hS, x⟩

end Rv64mc.Proof.Bus.BusBalT
