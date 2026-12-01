/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.RA

  The first half of a pass of `rows`' loop with values (instructions 241 to 263): `TableSumcheckT.ra_ok` carrying
  `RowsW`. The height `h` read below the entry's `NEXT` is the mirror's `heights[k]` (`height_at`); the code aborts
  unless `h ≤ N`, the point's length; `point[..h].to_vec()` copies the point's first `h` from `P` into what `alloc`
  returned (`EBufW.of_copy`), or with `h = 0` leaves it dangling and empty. Nothing else changes below the entry's
  `NEXT` or in the frame's words carried (`Agree`), so the pass carries `PassW`.

  ## Main definitions

  * `S264F`

  ## Main results

  * `passW_of`, `ra_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Rows.R

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr RowsOk PointOk L5 S264 FR PQ fk ovf16 base_callF base_slot)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env}

/-- The point's length. -/
theorem pt_len {M : MachineState} {P N : Word} {pt : List E} (h : SliceArgs EListAt M P N (pt.map Model.limbs)) :
    pt.length = N.toNat := by
  have := h.2.1
  simp only [Layouts.E.byteSize, List.length_map] at this
  rw [h.1, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]

/-- **`PassW` after the height and the copy**, from `RowsW` before them and an agreement. -/
theorem passW_of {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {P N W RP Qp hw : Word}
    {k : Nat} (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hRW : RowsW env a top regs m P N W RP k M)
    (hRo : RowsOk env m M RP (regs .x12) k) (hL0 : (regs .x12).toNat ≠ 0) (hBX : BaseM env ret top regs m X)
    (hag : Agree env top M X) (hnx : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : hw.toNat = a.heights.getD k 0) (hhN : hw.toNat ≤ N.toNat)
    (hq : ∀ pt : List E, SliceArgs EListAt M P N (pt.map Model.limbs) → hw.toNat ≤ pt.length →
      EListAt X Qp ((pt.take hw.toNat).map Model.limbs)) :
    PassW env a top regs m P N W RP Qp hw k X := by
  obtain ⟨pt, claim, tc, rs, hG, hT, hCl, hl, hH⟩ := hRW
  have hN := pt_len hH.1
  subst hl
  exact ⟨pt, claim, tc, rs, hG, trF_re hA hC hx2 (by omega) hBX hT (hag.keeps_tr hC), hag.claim (by omega) hCl,
    rfl, hH.keep hRo hL0 hnx (fun b hb _ => hag b (.inl hb)), hh, by omega, hq pt hH.1 (by omega)⟩

/-- **Instruction 264 with values**: `S264` and `PassW`, the height in `x20`, the copy below `NEXT`. -/
def S264F (env : Env) (a : Arg) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (P N W RP Qp : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S264 env L ret top regs m P N W RP Qp k R M ∧ PassW env a top regs m P N W RP Qp (R .x20) k M ∧
    Qp.toNat + 16 * (R .x20).toNat ≤ (env.next M).toNat

-- One executor run over the height, `alloc` and `memcpy`, carrying the values besides `ra_ok`'s.
set_option maxHeartbeats 520000 in
set_option rv_sym.heap true in
/-- **The height and the point's copy with values** (instructions 241 to 263). -/
theorem ra_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needC needS : Nat} (hnA : 336 + needA ≤ need) (hnH : 336 + needH ≤ need)
    (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {k : Nat}
    (hok : ∀ Qp R M, S264F env a L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L5F env a L ret top regs m P N W RP k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h23, h25, h11, h18, hk, hB, hF, hPt, hWt, hRH, hRo, hD⟩, hRW⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨l12, l14⟩ := lens hA
  have hkH : k < a.heights.length := by omega
  have hL0 : (regs .x12).toNat ≠ 0 := by omega
  have hh := height_at hA hC hx2 (by omega) hB hkH h11
  obtain h0 | ⟨hHw, hHa⟩ := hC.log
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlH := hHw.lt
  have hX := PLift.up
    (And.intro hB (And.intro hF (And.intro hPt (And.intro hWt (And.intro hRH (And.intro hRo hD))))))
  have hY := PLift.up (And.intro hRW hh)
  have hA := PLift.up hA
  clear hB hF hPt hWt hRH hRo hD hRW hh l12 l14 hkH
  rv_introT hR
  rv_symT hp stop [528] through [520] with [hL, hlim] using [hal', hhe, hcp, hsf]
  all_goals
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD⟩ := hX.down
    obtain ⟨hRW, hh⟩ := hY.down
    have hP : M.getMem (top + 18446744073709551344#64) = P := hF.2.2.2.2.2.2.2.2.2.2.1
    have hN : M.getMem (top + 18446744073709551376#64) = N := hF.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hs, h16h⟩ := ovf16 hc_2
    have hhN : (M.getMem (R .x11)).toNat ≤ N.toNat := by rw [BitVec.le_def, hN] at hc_1; exact hc_1
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have hRo1 := hRo.1
  · have h0 : (M.getMem (R .x11)).toNat = 0 := by
      have := congrArg BitVec.toNat hc_3; rw [hs] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact absurd (BitVec.eq_of_toNat_eq h0) hc
  · have h0 : (M.getMem (R .x11)).toNat = 0 := by
      have := congrArg BitVec.toNat hc_3; rw [hs] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact absurd (BitVec.eq_of_toNat_eq h0) hc
  · obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551408#64) (v := 0#64) hC hB hlim (by tn) (by tn)
    have := hB.1.1.2.1
    have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    refine hok 8#64 _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hk, ?_, ?_, b1,
      TableSumcheckT.Saved.store hF (by decide),
      hPt.mono (by rw [n1]), hWt.mono (by rw [n1]), TableSumcheckT.Saved.store hRH (by decide),
      hRo.keep (by rw [n1]) fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      by rw [Transcript.getMem_setMem_off (by decide)]; exact hD, ?_, .inl ?_⟩,
      passW_of hA.down hC hx2 hlim hRW hRo hL0 b1 (agree_set Agree.refl hlim hnM (by tn) (by tn))
        (by rw [n1]) ?_ ?_ ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact h22
    · exact h23
    · exact h25
    · exact h11
    · exact h18
    · exact hhN
    · exact h16h
    · rw [MachineState.getMem_setMem_eq]; exact hc.symm
    · rw [hc]; rfl
    · exact hh
    · exact hhN
    · intro pt _ _
      rw [hc]
      exact Runtime.EBufW.nil (by decide)
    · rw [n1, hc]
      have := hW.next_ge
      simp only [BitVec.toNat_ofNat]
      omega
  · rw [hs]; omega
  · exact absurd (by rw [hc]; rfl) hc_3
  · rw [hP, hs]
    rcases hPt with h0 | ⟨h, -⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    · have := h.lt; omega
  · intro _ b h1 h2
    rw [hP, hs] at h2
    rw [hs] at h1
    unfold InRange at h1 h2
    rcases hPt with h0 | ⟨-, -, -, h⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    · omega
  · have := hB.1.1.2.1
    have := hret4_14.2.1
    have := hW.next_ge
    have := hW.heapEnd_le
    have hn0' := hB.1.1.1
    rw [hs] at hret4_18 ⊢
    rw [hP]
    rcases hPt with h0 | ⟨hPw, -, hP1, hP2⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    right
    refine ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · have hnM := hB.1.1.2.1
    have hn0' := hB.1.1.1
    have := hW.next_ge
    rw [hs] at hret4_18
    have hn4 := hret4_14.1
    obtain ⟨hB4, -⟩ := base_callF hC hB hlim hret4_14 hret4_19 hret4_15 (fun _ h => h.elim)
      (fun a h _ => keep4_1 a h) hx2
    have hnx4 := hret4_14.2.1
    have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    obtain ⟨b5, n5⟩ := base_slot (a := top + 18446744073709551408#64) (v := M.getMem (R .x11)) hC hB4 hlim
      (by tn) (by tn)
    have hQ : (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ (env.next m4).toNat := by omega
    obtain ⟨hB6, rd6⟩ := base_callF hC b5 hlim hret6_14 hret6_19 hret6_15 (fun a ha => by
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, DwordsOf, InRange] at ha
      rw [toNat_alignToDword, hs] at ha
      have := hret6_14.1
      rw [n5] at this
      exact .inr ⟨by omega, by omega⟩) keep6_1 hx2
    have nd : ∀ a : Word,
        (a.toNat < (r4 .x10).toNat ∨ (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ a.toNat) →
        ¬ CopyOut (updReg (Tactic.rf (r4 .x0) L.s10.hi (top + 18446744073709551280#64) (r4 .x3) (r4 .x4) (r4 .x5)
          (r4 .x6) (r4 .x7) (R .x11) RP (r4 .x10) (M.getMem (top + 18446744073709551344#64))
          (M.getMem (R .x11) <<< 4) (r4 .x13) (r4 .x14) (r4 .x15) (r4 .x16) (r4 .x17) (R .x18) (r4 .x10)
          (M.getMem (R .x11)) (M.getMem (R .x11) <<< 4) (R .x22) (R .x23) 9223372036854775800#64 (R .x25) (R .x26)
          (R .x27) (r4 .x28) (r4 .x29) (r4 .x30) (r4 .x31)) .x1 (L.base + 1056#64))
          (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))) a := fun a ha => by
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      unfold DwordsOf InRange
      rw [hs, toNat_alignToDword]
      omega
    have hst := hW.heapEnd_le
    have hlay := env.layout
    have r4k : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → m4.getMem a = M.getMem a :=
      fun a h1 _ => keep4_1 a (Tactic.le_of_toNat (by omega))
    have r6k : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
        m6.getMem a = (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))).getMem a :=
      fun a h1 _ => rd6 a h1 (nd a (.inr (by omega)))
    obtain ⟨F4, R4, D4⟩ := fk (by omega) r4k hF hRH hD
    obtain ⟨F6, R6, D6⟩ := fk (d := L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (by omega) r6k
      (TableSumcheckT.Saved.store F4 (by decide)) (TableSumcheckT.Saved.store R4 (by decide))
      (by rw [Transcript.getMem_setMem_off (by decide)]; exact D4)
    have hn6 := hret6_14.1
    rw [n5] at hn6
    have hRo6 : RowsOk env m m6 RP (regs .x12) k := hRo.keep (by omega) fun b hb => by
      rw [keep6_2 b (.inl (by rw [n5]; omega)) (nd b (.inl (by omega))),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), keep4_2 b (.inl hb)]
    have q1 : 0x10000000 ≤ (r4 .x10).toNat := by omega
    have q2 : (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ (env.next m6).toNat := by omega
    have hag5 : Agree env top M (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))) :=
      agree_set (agree_call hlim (fun a h => keep4_1 a h) fun b hb => keep4_2 b (.inl hb)) hlim hnM (by tn) (by tn)
    have hag6 : Agree env top M m6 := fun b hb => by
      refine Eq.trans ?_ (hag5 b hb)
      rcases hb with hb | hb | hb
      · exact keep6_2 b (.inl (by rw [n5]; omega)) (nd b (.inl (by omega)))
      · exact rd6 b (by omega) (nd b (.inr (by omega)))
      · exact rd6 b (by omega) (nd b (.inr (by omega)))
    have hNz : N.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
    have hcp := hret6_17
    rw [hs, hP] at hcp
    refine hok (r4 .x10) _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hk, ?_, ?_, hB6, F6,
      hPt.mono (by omega), hWt.mono (by omega), R6, hRo6, D6, ?_, .inr ⟨q1, hret4_17, ?_, q2⟩⟩,
      passW_of hA.down hC hx2 hlim hRW hRo hL0 hB6 hag6 (by omega) ?_ ?_ ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact h22
    · exact h23
    · exact h25
    · exact h11
    · exact h18
    · exact hhN
    · exact h16h
    · rw [r6k _ (by omega) (by omega), MachineState.getMem_setMem_eq]
    · exact hRo1.imp id fun ⟨_, _, _, h⟩ => by omega
    · exact hh
    · exact hhN
    · intro pt hPs hle
      rcases hPt with h0 | ⟨-, hPa, -, hPl⟩
      · exact absurd h0 hNz
      have hsrc : EListAt (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))) P
          ((pt.take (M.getMem (R .x11)).toNat).map Model.limbs) := by
        rw [List.map_take]
        refine (Runtime.EBufW.take hPs.2 _).keep fun b hb => hag5 b (.inl ?_)
        unfold InRange at hb
        simp only [Layouts.E.byteSize, List.length_take, List.length_map] at hb
        have := pt_len hPs
        omega
      refine Runtime.EBufW.of_copy hsrc hret4_17 hPa (by simp only [List.length_map, List.length_take]; omega)
        fun j hj => hcp j ?_
      simp only [List.length_map, List.length_take] at hj
      omega
    · exact q2

end Rv64mc.Proof.Bus.TableSumcheckW.Rows

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.ra_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.ra_okF
