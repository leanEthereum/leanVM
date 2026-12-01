/-
  Rv64mc.Proof.WalkC.S4Sep

  `S5`'s separation `Sep5` at `walk`'s step 570 (`sep5_of`), from what `S4`'s run has there: the ghosts' `FrF` with
  `LKO` (the `Layout` kept by every memory `RelB` to the state, the out-of-domain point's buffer below the column
  claims' buffer), the bus claims (`CCs`) with their points apart from that buffer (`SepQ`), the buffer below `NEXT`
  at `S4`'s entry `M` (`ClaimsV`'s `BufT`), and `table_sumcheck`'s rows fresh since `M` (`RowsT`, `FrX`). A memory `Rl`
  to the state outside the buffer, keeping `W5F`'s words, keeps each: the `Layout` by `LKO`, the frame words by `Rl`'s
  `W5` and `W5F`, the point's and the rows' buffers lying below `NEXT` and outside the buffer, and the claims' words
  where the buffer's first claims are kept.

  ## Main results

  * `evec_keepF`, `ccAt_keepS`, `sep5_of`
-/

import Rv64mc.Proof.WalkC.S4Defs
import Rv64mc.Proof.WalkW.S5WDefs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.WalkW (CCs FrF Gh Sep5 W5F)
open Rv64mc.Spec.Bus (EVecAt ColumnClaimAt EvaluationsAt ResultEvaluationsAt)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A live `Vec<E>` kept** by a memory keeping the heap below `NEXT` from `B` on, its header and its buffer (unless
    empty) from `B` on. -/
theorem evec_keepF {m X : MachineState} {a : Word} {xs : List E} {B : Nat} (h : EVecAt env m a xs)
    (hnx : (env.next m).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → B ≤ b.toNat → X.getMem b = m.getMem b) (hB : B ≤ a.toNat)
    (ha : a.toNat + 24 ≤ (env.next m).toNat) (hf : (vecLen m a).toNat = 0 ∨ B ≤ (vecPtr m a).toNat) :
    EVecAt env X a xs := by
  obtain ⟨p, c, hv, hl⟩ := h
  have hlen := hv.len_eq
  have hle := hv.len_le
  have hct := hv.cap_lt
  rw [hv.ptr_eq] at hf
  rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hf
  unfold Env.Live at hl
  simp only [Layouts.E.byteSize, List.length_map] at hl hle
  refine ⟨p, c, hv.keep (by have := (env.next m).isLt; simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb => by unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; exact hk b (by omega) (by omega))
    (fun he => he.keep fun b hb => ?_), by unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map]; omega⟩
  unfold InRange at hb
  simp only [Layouts.E.byteSize, List.length_map] at hb
  rcases hf with h0 | h0
  · simp only [List.length_map] at h0; omega
  · exact hk b (by omega) (by omega)

/-- **A live column claim kept** by a memory keeping its 48 bytes and its point's buffer. -/
theorem ccAt_keepS {m X : MachineState} {a : Word} {c : ColumnClaim} (h : ColumnClaimAt env m a c)
    (hl : env.Live m a 48) (hnx : (env.next m).toNat ≤ (env.next X).toNat)
    (hw : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → X.getMem b = m.getMem b)
    (hp : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 16 * c.point.length →
      X.getMem b = m.getMem b) : ColumnClaimAt env X a c := by
  unfold ColumnClaimAt at h ⊢
  obtain ⟨h1, h2, ⟨cap, hv⟩, h4, h5⟩ := h
  unfold Env.Live at hl h4
  have hlt := (env.next m).isLt
  simp only [Layouts.ColumnClaim.point, BitVec.add_zero, Layouts.E.byteSize] at hv h4 ⊢
  have ha : ∀ d, d < 48 → (a + BitVec.ofNat 64 d).toNat = a.toNat + d := fun d hd => toNat_add_ofNat (by omega)
  have hv' := hv.keep (by simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb => by unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; exact hw b hb.1 (by omega))
    (fun he => he.keep fun b hb => by
      unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; exact hp b hb.1 hb.2)
  have ep : vecPtr X a = vecPtr m a := hv'.ptr_eq.trans hv.ptr_eq.symm
  refine ⟨?_, h2, ⟨cap, by rw [ep]; exact hv'⟩, by rw [ep]; unfold Env.Live; omega, ?_⟩
  · simp only [Layouts.ColumnClaim.column] at h1 ⊢
    rw [hw _ (by rw [ha 24 (by omega)]; omega) (by rw [ha 24 (by omega)]; omega)]; exact h1
  · refine h5.keep (by simp only [Layouts.ColumnClaim.value, Layouts.E.byteSize]; rw [ha 32 (by omega)]; omega)
      fun b hb => ?_
    unfold InRange at hb
    simp only [Layouts.ColumnClaim.value, Layouts.E.byteSize] at hb
    rw [ha 32 (by omega)] at hb
    exact hw b (by omega) (by omega)

/-- **`Sep5` at step 570** (the rows at the result slot), from the state's facts and `S4`'s entry memory `M`. -/
theorem sep5_of {top c0 q0 : Word} {M m' : MachineState} {bc : Model.BytecodeRust} {g : Gh}
    {bus : Model.BusResultRust} {evs : List (List E × List E)} (hlim : 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hFrF : FrF env bc top m' g)
    (hLK : LKO env bc top m' c0 q0 (m'.getMem (top + 18446744073709550440#64)) g)
    (hCC : CCs env m' q0 (m'.getMem (top + 18446744073709550464#64)) bus.claims)
    (hSQ : SepQ m' q0 c0 (m'.getMem (top + 18446744073709550464#64)).toNat)
    (hBuf : c0.toNat = 0 ∨ q0.toNat + 48 * c0.toNat ≤ (env.next M).toNat)
    (hRT : Bus.TableSumcheckT.RowsT env M m' (WalkW.slot top))
    (hFX : Bus.TableSumcheckB.BF.FrX env M m' (vecPtr m' (WalkW.slot top)) (vecLen m' (WalkW.slot top)).toNat)
    (hRE : ResultEvaluationsAt env m' (WalkW.slot top) (some evs)) :
    Sep5 env bc top m' c0 q0 (vecPtr m' (WalkW.slot top)) (vecLen m' (WalkW.slot top)) g bus evs := by
  intro X hRl hW
  obtain ⟨r1, r2, r3, r4⟩ := hRl
  have hlt := (env.next m').isLt
  have w5 : ∀ b : Word, top.toNat - 1184 ≤ b.toNat → b.toNat < top.toNat - 1152 → X.getMem b = m'.getMem b :=
    fun b h1 h2 => r4 b (.inl ⟨h1, h2⟩)
  -- the heap from `NEXT` at `M` on, below `NEXT` now
  have hkM : ∀ b : Word, b.toNat < (env.next m').toNat → (env.next M).toNat ≤ b.toNat →
      X.getMem b = m'.getMem b := fun b h1 h2 => r2 b h1 (by rcases hBuf with h | h <;> omega)
  refine ⟨?_, ?_, fun hcl => ?_⟩
  · obtain ⟨hBL, hD, hrate, hood, h48, h40⟩ := hFrF
    have e440 := w5 (top + 18446744073709550440#64) (by tn) (by tn)
    have e448 := w5 (top + 18446744073709550448#64) (by tn) (by tn)
    refine ⟨hLK.1 X (WalkB.RelB.of_rl hlim ⟨r1, r2, r3, r4⟩),
      WalkW.S2P.root_keep hD (fun b h1 h2 => hW b (.inr ⟨by omega, by omega⟩)) hlim hal,
      by rw [w5 _ (by tn) (by tn)]; exact hrate, ?_, by rw [hW _ (.inl ⟨by tn, by tn⟩)]; exact h48,
      by rw [hW _ (.inl ⟨by tn, by tn⟩)]; exact h40⟩
    rw [e440, e448]
    obtain ⟨⟨hn, he⟩, hlv⟩ := hood
    have hO := hLK.2
    unfold Env.Live at hlv
    simp only [Layouts.E.byteSize] at hlv
    refine ⟨⟨hn, he.keep fun b hb => ?_⟩, by unfold Env.Live; simp only [Layouts.E.byteSize]; omega⟩
    unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hb
    exact r2 b (by omega) (by rcases hO with h | h <;> omega)
  · obtain ⟨-, p, cap, hv, hl⟩ := hRE
    simp only [Layouts.ResultTableEvaluations.Ok.f0, BitVec.add_zero] at hv
    have ep := hv.ptr_eq
    have hlen := hv.len_eq
    have hle := hv.len_le
    have hct := hv.cap_lt
    have hcap := hv.cap_eq
    unfold Env.Live at hl
    simp only [Layouts.VecEVecE.byteSize] at hl
    have hn : (vecLen m' (WalkW.slot top)).toNat = evs.length := by
      rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨-, hfr, -⟩ := hRT
    rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ep] at hfr
    rw [ep, hn] at hFX
    rw [ep]
    refine ⟨hlen, fun k hk => ?_⟩
    have hr := hv.elems k hk
    rcases hfr with h0 | ⟨hf1, hf2⟩
    · omega
    have e0 : (p + BitVec.ofNat 64 (48 * k)).toNat = p.toNat + 48 * k := toNat_add_ofNat (by omega)
    have e24 : (p + BitVec.ofNat 64 (48 * k) + 24#64).toNat = p.toNat + 48 * k + 24 := by
      rw [toNat_add_ofNat (by omega), e0]
    obtain ⟨f1, f2⟩ := hFX k hk
    simp only [EvaluationsAt, Layouts.VecEVecE.f0, Layouts.VecEVecE.f1, Layouts.VecEVecE.byteSize, BitVec.add_zero]
      at hr ⊢
    refine ⟨evec_keepF hr.1 r1 hkM (by rw [e0]; omega) (by rw [e0]; omega) ?_,
      evec_keepF hr.2 r1 hkM (by rw [e24]; omega) (by rw [e24]; omega) ?_⟩
    · rcases f1 with h | h
      · exact .inl h
      · exact .inr h.1
    · rcases f2 with h | h
      · exact .inl h
      · exact .inr h.1
  · obtain ⟨⟨hn0, hA⟩, hl⟩ := hCC
    unfold Env.Live at hl
    simp only [Layouts.ColumnClaim.byteSize] at hl
    have hn' : (m'.getMem (top + 18446744073709550464#64)).toNat = bus.claims.length := by
      rw [hn0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨rfl, fun k hk => ?_⟩, by unfold Env.Live; simp only [Layouts.ColumnClaim.byteSize]; omega⟩
    have hc := hA k hk
    have ea : (q0 + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k)).toNat = q0.toNat + 48 * k :=
      toNat_add_ofNat (by simp only [Layouts.ColumnClaim.byteSize]; omega)
    have hpt := hc.2.2.2.1
    unfold Env.Live at hpt
    simp only [Layouts.ColumnClaim.point, BitVec.add_zero, Layouts.E.byteSize, Layouts.ColumnClaim.byteSize] at hpt
    have hP := hSQ k (by rw [hn']; exact hk)
    unfold Bus.BusBalBS.PtA at hP
    simp only [Layouts.ColumnClaim.byteSize] at ea hc ⊢
    have hlen' : (vecLen m' (q0 + BitVec.ofNat 64 (48 * k))).toNat = bus.claims[k].point.length := by
      obtain ⟨cp, hv⟩ := hc.2.2.1
      simp only [Layouts.ColumnClaim.point, BitVec.add_zero] at hv
      have h1 := hv.len_le
      have h2 := hv.cap_lt
      rw [List.length_map] at h1
      rw [hv.len_eq, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
    refine ccAt_keepS hc (by unfold Env.Live; rw [ea]; omega) r1
      (fun b h1 h2 => hcl b (by omega) (by omega)) fun b h1 h2 => r2 b (by omega) ?_
    rw [hlen'] at hP
    rcases hP with h | h | h | h <;> omega

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.sep5_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.sep5_of
