/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinH

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7b3, the checked query loop after `fold_row`:
  `Subspace::at` (an indirect call) of the subspace at `sp + 0x140` into the slot `sp + 0x1e8` (template steps 737 to
  743, program counters 1474 to 1486).

  ## Main definitions

  * `L3Inv`

  ## Main results

  * `f8_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinG
import Rv64mc.Proof.Whir.SubspaceAtT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **What a call returning a vector at `sp + 0x1e8` writes** (`SretOut 24`): frame words of
    `[top - 248, top - 104)`. -/
theorem sret_slot {top a : Word} {r : Reg → Word} {M : MachineState} (hlim : 704 ≤ top.toNat)
    (h10 : r .x10 = top + 18446744073709551400#64) (ha : Spec.Whir.SretOut Layouts.Vec.byteSize r M a) :
    top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := by
  unfold Spec.Whir.SretOut InRange at ha
  rw [h10] at ha
  have e : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  exact slot_in e ha.1 (by simp only [Layouts.Vec.byteSize] at ha; omega)

/-- **After `Subspace::at`** (step 744): `L2Inv`'s facts and the slot `sp + 0x1e8` a vector of words. -/
def L3Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L2Inv env ret top regs m lv n k R M ∧ VecT env M (top + 18446744073709551400#64) 8

set_option rv_sym.heap true in
/-- **`Subspace::at`** (steps 737 to 743) into `sp + 0x1e8`, to `L3Inv`. -/
theorem f8_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 704 + needA ≤ need)
    (hat : SubspaceAtT.specT env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv n k : Nat}
    (hok : ∀ R M, L3Inv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1488, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L2Inv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1474, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hS, h130, hF⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have e24 : top + 18446744073709551232#64 + 24#64 = top + 18446744073709551256#64 := by
    rw [BitVec.add_assoc]; rfl
  have hV1 := hF.2.1
  have hV2 : VecT env M (top + 18446744073709551232#64 + 24#64) 8 := by rw [e24]; exact hF.2.2
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22 hSl)))))
  clear hF hS h130 h26 h22 hSl hB
  rv_symT hp stop [1488] with [hL, hlim] using [hat]
  · exact hV1.2.2
  · exact hV2.2.2
  obtain ⟨hF, hS, h130, h26, h22, hSl⟩ := hX.down
  have hB := hF.1.base
  have hlay := env.layout
  have V1 : VecT env m1 (top + 18446744073709551400#64) 8 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => by
    have := sret_slot (top := top) (by omega) rfl ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_24 hret1_15
    (fun a ha => .inl (sret_slot (top := top) (by omega) rfl ha)) keep1_1 hT.1 hT.2
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
  have hSl1 := slices_call hSl hret1_14 hB.1.1.2.1 fun a ha h => by
    have := sret_slot (top := top) (by omega) rfl ha
    rcases hSl with h0 | ⟨-, -, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  apply hok
  exact ⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, V1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
