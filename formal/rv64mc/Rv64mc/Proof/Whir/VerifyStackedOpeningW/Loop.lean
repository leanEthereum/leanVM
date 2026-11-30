/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.Loop

  `verify_stacked_opening` (66)'s copy loop with values (`VerifyStackedOpeningB.loopB`'s, with `LX`): each pass
  copies claim `j`'s value into the block (`vals_step`); past it, to `sample` with the block holding the values
  (`MInvF`, `mx_of`) or, past `512` claims, to the exit with `29` in `a0`, where the mirror fails (`sPost_big`).

  ## Main results

  * `loopF`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Vals
import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Exit

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM LInv MInv two_fresh)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

-- Raised: `loopB`'s run, its three exits each rebuilding an invariant with the values beside it
-- (`#count_heartbeats` measured, set at about 1.5x).
set_option maxHeartbeats 1370000 in
set_option rv_sym.heap true in
/-- **The copy loop with values** (head step 46, pc 92). -/
theorem loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    (hk : ∀ r' m', HoldsT.post env (PostS env t root cs) VerifyStackedOpeningT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 128 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyStackedOpeningT.PreT env regs m)
    (hsl : InWin env (regs .x14) (80 * (regs .x15).toNat))
    (hsa : (regs .x14).toNat % 8 = 0) (hcs : StackedOpening.ClaimsAt env m (regs .x14) cs)
    (hlen : (regs .x15).toNat = cs.length) {q : Word}
    (hmid : ∀ R M, MInvF env ret top regs m cs q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvF env ret top regs m cs q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvF env ret top regs m cs q) fun k R M ⟨⟨hI, hfit⟩, hX⟩ ih => ?_
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hP' := PLift.up hpre
  have hXL := PLift.up hX
  have hcL := PLift.up hcs
  clear hpre hX hcs
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, hk1, h10, h11, h24, hB, hq0, hq1, hq8⟩ := hI
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBL := PLift.up hB
  have hfL := PLift.up hfit
  clear hB hfit
  have hsw := hsl.lt
  have hge := hW.next_ge
  have hl1 : (R .x11 + 18446744073709551608#64).toNat = (R .x11).toNat - 8 :=
    Runtime.CloneT.toNat_add_neg rfl (by omega)
  have hl2 : (R .x11 + 0#64).toNat = (R .x11).toNat := by rw [BitVec.add_zero]
  have hs1 : (R .x10 + 18446744073709551608#64).toNat = (R .x10).toNat - 8 :=
    Runtime.CloneT.toNat_add_neg rfl (by omega)
  have hs2 : (R .x10 + 0#64).toNat = (R .x10).toNat := by rw [BitVec.add_zero]
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 r12))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  rv_introT hR
  rv_symT hp stop [92, 118, 178] with [hlim, hl1, hl2, hs1, hs2]
  all_goals
    have hpre := hP'.down
    have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    obtain ⟨hB', hn'⟩ := two_fresh (x := R .x10) (v1 := M.getMem (R .x11 + 18446744073709551608#64))
      (v2 := M.getMem (R .x11))
      hBL.down hO hlim (by omega) (by omega)
    have hfit := hfL.down
    obtain ⟨hK', hV'⟩ := vals_step (x := R .x10) (y := R .x11) hXL.down.1 hXL.down.2 hcL.down (by omega)
      (by omega) (by omega) hq0 (by rw [← hlen]; omega) hBe (by omega)
  · have hk0 : k ≠ 0 := by
      rintro rfl
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by omega)]
      omega
    clear hc
    refine ih (k - 1) _ _ (by omega)
      ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, hB', by omega, by rw [hn']; omega,
        hq8⟩, by rw [hn']; exact hfit⟩, hK', ?_⟩
    iterate 12 exact rfl
    · show (R .x10 + 16#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x11 + 80#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · exact h24
    · rw [show (regs .x15).toNat - (k - 1 + 1) = (regs .x15).toNat - (k + 1) + 1 by omega]
      exact hV'
  · have h5 := BitVec.le_def.1 hc
    have hj : (regs .x15).toNat - (k + 1) + 1 = cs.length := by
      have := (env.next M).isLt
      have e := congrArg BitVec.toNat hc_1
      rw [toNat_add_ofNat (by omega)] at e
      omega
    refine hmid _ _
      ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simpa using h5, hB',
        .inr ⟨⟨.inl (by rw [hn']; omega), by omega⟩, .inl ⟨by omega, by omega⟩, hq8⟩⟩,
        by rw [hn']; exact hfit⟩,
        mx_of hK' (hj ▸ hV') (by rw [hn', ← hlen]; omega)⟩
    all_goals simp only [Tactic.rf]
  · have h5 := BitVec.lt_def.1 hc
    refine exit_okF env p i L hp hk hstk hn hal hW hre _ _ ⟨⟨⟨rfl, ?_, ?_, ?_⟩, hB'⟩, ?_⟩
    rotate_left 3
    · simp only [Tactic.rf]
      exact sPost_big (by simp only [BitVec.toNat_ofNat] at h5; omega)
    all_goals simp only [Tactic.rf]

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
