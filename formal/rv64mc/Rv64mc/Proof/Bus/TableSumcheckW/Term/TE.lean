/-
  Rv64mc.Proof.Bus.TableSumcheckW.Term.TE

  `TableSumcheckT.TE` re-run with values: a terminal pass's end (instructions 427 to 449), from the forms' values
  (`S427F`) to the loop's head at the next table (`L6F`) or past the last to the terminal check (`FinF`). `dot` of
  the form powers with the forms' values (`dotV`: it returns only where the mirror's `dotRust` is `some v`), the
  weight times `s + v` (`E::mul`; the code's limb-wise xor is `+` in `E`), added to the accumulator: the mirror's
  `termTail` is then `termRest` at the next table.

  ## Main results

  * `step_limbs`, `te_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Term.Base
import Rv64mc.Proof.Bus.TableSumcheckT.TE

namespace Rv64mc.Proof.Bus.TableSumcheckW.Term

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (tr Ctx BaseM L6 SF S427 RowsOk PointOk PM pm_call)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The accumulator's update on limbs**: `c + w (s + v)`. -/
theorem step_limbs (w v s c : E) :
    ((Model.eMul (Model.limbs w) ((Model.limbs v).1 ^^^ (Model.limbs s).1, (Model.limbs v).2 ^^^ (Model.limbs s).2)).1
        ^^^ (Model.limbs c).1,
      (Model.eMul (Model.limbs w) ((Model.limbs v).1 ^^^ (Model.limbs s).1, (Model.limbs v).2 ^^^ (Model.limbs s).2)).2
        ^^^ (Model.limbs c).2) = Model.limbs (c + w * (s + v)) := by
  have h1 : ((Model.limbs v).1 ^^^ (Model.limbs s).1, (Model.limbs v).2 ^^^ (Model.limbs s).2) =
      Model.limbs (v + s) := Model.eAdd_eq v s
  rw [h1, Model.eMul_eq]
  rw [show (((Model.limbs (w * (v + s))).1 ^^^ (Model.limbs c).1, (Model.limbs (w * (v + s))).2 ^^^ (Model.limbs c).2)
    : Model.Limbs) = Model.limbs (w * (v + s) + c) from Model.eAdd_eq _ _, add_comm (w * _) c, add_comm v s]

/-- The accumulator's update as the code computes it. -/
theorem step_code {w v s c : E} {x0 y0 y1 z0 z1 : Word} (hx0 : x0 = (Model.limbs w).1) (hy0 : y0 = (Model.limbs v).1)
    (hy1 : y1 = (Model.limbs v).2) (hz0 : z0 = (Model.limbs c).1) (hz1 : z1 = (Model.limbs c).2) :
    ((Model.eMul (x0, (Model.limbs w).2) (y0 ^^^ (Model.limbs s).1, y1 ^^^ (Model.limbs s).2)).1 ^^^ z0,
      (Model.eMul (x0, (Model.limbs w).2) (y0 ^^^ (Model.limbs s).1, y1 ^^^ (Model.limbs s).2)).2 ^^^ z1) =
      Model.limbs (c + w * (s + v)) := by
  subst hx0 hy0 hy1 hz0 hz1
  exact step_limbs w v s c

set_option rv_sym.heap true in
/-- **A pass's end with values** (instructions 427 to 449). -/
theorem te_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM : Nat} (hnD : 336 + needD ≤ need) (hnM : 336 + needM ≤ need)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hA : PreA env a regs m) {W RP : Word} {n Z t : Nat}
    {B : Word} {c : Nat} (hZ : Z = min (min (regs .x12).toNat n) (regs .x16).toNat)
    (hnext : ∀ R M, L6F env a ret top regs m W RP n Z (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinF env a ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S427F env a ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩, ws, claim, tc, rs, acc, s, hchk, hG, hT, hCl, hWs,
    hln, hRs, h25, h26, hvals, h18, h80, h88, h78, h23⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hdot' := dotV hdot
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have h10 : M.getMem (top + 18446744073709551296#64) = regs .x29 := hP.2.1.2.2.2.2.2.1
  have h18' : M.getMem (top + 18446744073709551304#64) = regs .x30 := hP.2.1.2.2.2.2.2.2.1
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hX := PLift.up hP
  have hY := PLift.up (And.intro hchk (And.intro hG (And.intro hT (And.intro hCl (And.intro hWs (And.intro hln
    (And.intro hRs (And.intro hvals (And.intro h18 (And.intro h80 (And.intro h88 h78)))))))))))
  have hA' := PLift.up hA
  have hR' := And.intro hR (And.intro h25 (And.intro h26 h23))
  clear hP hchk hG hT hCl hWs hln hRs hvals h18 h80 h88 h78 hA hR h25 h26 h23
  rv_introT hR'
  rv_symT hp stop [660, 914] with [hL, hlim] using [hdot', hmul]
  have hge := hW.next_ge
  · rcases hBo with ⟨h0, hB8⟩ | ⟨-, -, -, -, hB3⟩
    · left; rw [hB8, h27, h0]; simp only [BitVec.toNat_ofNat]; omega
    · left; rw [h27]; omega
  · rcases hBo with ⟨h0, hB8⟩ | ⟨-, -, -, -, hB3⟩
    · rw [hB8, h27, h0]; decide
    · rw [h27]; omega
  · rcases hBo with ⟨h0, -⟩ | ⟨hBw, hBa, -, -, -⟩
    · left; rw [h27, h0]
    · right; rw [h27]; exact ⟨hBw, hBa⟩
  all_goals
    have hP := hX.down
    obtain ⟨hchk, hG, hT, hCl, hWs, hln, hRs, hvals, h18, h80, h88, h78⟩ := hY.down
    have hA := hA'.down
    have hB := hP.1
    obtain ⟨P1, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC hP hlim hret1_14 hret1_17 hret1_15
      (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hx2
    obtain ⟨P2, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC P1 hlim hret2_14 hret2_18 hret2_15
      (fun _ h => h.elim) (fun a h _ => keep2_1 a h) hx2
    have hfp : SliceArgs EListAt M (M.getMem (top + 18446744073709551296#64))
        (M.getMem (top + 18446744073709551304#64)) (a.fps.map Model.limbs) := by
      obtain ⟨⟨hfl, hfe⟩, hfL⟩ := hA.1.1.2.2.2.2.2.2.2.1
      rw [h10, h18']
      refine ⟨hfl, hfe.keep fun b hb => TableSumcheckT.keep_low hC hx2 hB (by omega) (by omega) ?_⟩
      unfold InRange at hb
      unfold Env.Live at hfL
      simp only [List.length_map] at hb
      omega
    have e27 : R .x27 = BitVec.ofNat 64 c :=
      BitVec.eq_of_toNat_eq (by rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h27 ▸ (R .x27).isLt)])
    obtain ⟨v, hv, hv10, hv11⟩ := hret1_16 _ _ hfp (e27 ▸ hvals)
    rw [termTail_some a ws claim rs tc t acc s hv] at hG
    have hst := step_code (w := ws.getD t 0) (s := s) h78 hv10 hv11 h80 h88
    have k12 := (keepV_call hret1_14 (by have := hret1_14.1; have := hret1_14.2.1; omega) hlim (fun _ h => h)
      fun b h _ => keep1_1 b h).trans (keepV_call hret2_14 (by have := hret2_14.1; have := hret2_14.2.1; omega)
        hlim (fun _ h => h) fun b h _ => keep2_1 b h)
    have hV : VF env a top regs m m2 W RP n ws claim tc rs :=
      VF.keep ⟨hT, hCl, hWs, hln, hRs⟩ k12 hC hB hlim hP.2.2.2.2 hP.2.2.2.1
  · have ht1 : t + 1 < Z := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h22, h50]; omega
    refine hnext _ _ ⟨⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ht1, hZL, hZn, hZf, P2⟩, ws, claim, tc, rs, _, hchk, hG,
      hV,
      ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x11]; exact hP.2.1.2.1
    · rw [Tactic.rf_get_x12]; exact hP.2.1.1
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22, toNat_add_ofNat (by omega), h22]
    · rw [Tactic.rf_get_x27]; exact h50
    · rw [Tactic.rf_get_x20]; exact h18
    · rw [Tactic.rf_get_x13]; exact congrArg Prod.fst hst
    · rw [Tactic.rf_get_x14]; exact congrArg Prod.snd hst
  · obtain ⟨hlT, hlF⟩ := preA_lens hA
    have hwl := sliceArgs_len hWs
    have ht1 : t + 1 = Z := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), h22, h50] at this
      exact this
    have hz : (zip4 a.tables rs a.forms ws).length ≤ t + 1 := by rw [zip4_length]; omega
    rw [termRest_end a ws claim rs tc _ hz] at hG
    have hLv : env.Live m2 RP (48 * n) := by
      obtain ⟨h1, -, hnL, -⟩ := hP.2.2.2.1
      have := k12.1.1
      unfold Env.Live
      rcases h1 with h1 | ⟨-, -, -, h1⟩
      · omega
      · have : 48 * n ≤ 48 * (regs .x12).toNat := Nat.mul_le_mul_left _ hnL
        omega
    exact hfin _ _ ⟨⟨rfl, P2.1, P2.2.1.2.2.2.2.2.2.2.1, P2.2.2.1, P2.2.2.2.1⟩, hLv, claim, tc, rs, _, hV.1,
      hV.2.1,
      hV.2.2.2.1, hV.2.2.2.2, congrArg Prod.fst hst, congrArg Prod.snd hst, hG⟩

end Rv64mc.Proof.Bus.TableSumcheckW.Term

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.te_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.te_okF
