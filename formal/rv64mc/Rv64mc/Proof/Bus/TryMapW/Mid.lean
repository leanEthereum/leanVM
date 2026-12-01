/-
  Rv64mc.Proof.Bus.TryMapW.Mid

  `TryMapT.mid` re-run to `PostR`: from the first clone made (`CloneW`), the values' second element read, the
  second clone (its bytes `memcpy`'s, the source kept by `alloc` and the entry's frame; the first clone's bytes
  kept by both calls), then `fin`.

  ## Main results

  * `mid`
-/

import Rv64mc.Proof.Bus.TryMapW.Fin

namespace Rv64mc.Proof.Bus.TryMapW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bus.TryMapT
open Rv64mc.Gen.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

set_option rv_sym.heap true in
/-- **From the first clone made**: `TryMapT.mid`'s steps to `PostR`. -/
theorem mid {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM needH needP : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need) (hnM : 112 + needM ≤ need)
    (hnH : 112 + needH ≤ need) (hnP : 112 + needP ≤ need)
    (hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {n B S V c1 q1 P w0 w1 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostR env) (fun regs _ => InRange (regs .x10) 96) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 96) (hwin : InWin env (regs .x10) 96) (hal : (regs .x10).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hn63 : 16 * n.toNat < 2 ^ 63)
    (hnm : m.getMem (regs .x11 + 16#64) = n) (hB : B.toNat = 16 * n.toNat)
    (hVw : InWin env V 24) (hV8 : V.toNat % 8 = 0)
    (hVo : V.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ V.toNat)
    (hVb : BufT env m (m.getMem V) (m.getMem (V + 8#64)) 16)
    (hVl : (m.getMem (V + 16#64)).toNat ≤ (m.getMem V).toNat) (hSb : BufT env m n S 16)
    (hX : True → m.getMem (regs .x11 + 8#64) = S ∧ m.getMem (regs .x11 + 24#64) = V ∧ m.getMem (V + 8#64) = P ∧
      w0 = m.getMem (P + BitVec.ofNat 64 (16 * 0)) ∧ w1 = m.getMem (P + BitVec.ofNat 64 (16 * 0 + 8)))
    (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551504#64 ∧ R .x8 = regs .x10 ∧ R .x9 = B ∧ R .x18 = S ∧ R .x19 = q1 ∧
      R .x20 = V ∧ R .x21 = n ∧ R .x24 = c1 ∧ R .x22 = w0 ∧ R .x23 = w1)
    (hK : ∀ a, top + 18446744073709551504#64 ≤ a → M.getMem a = (saved m top ret regs).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (h1 : True → CloneW env m M S n c1 q1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  have h1' := (h1 trivial).1
  have hlay := env.layout
  have hKeep := SpecExtendT.keep_of_frame hF (by omega)
  have hnmM := hF.1
  have hFn := hF.2.1
  have hK' := hK
  simp only [saved] at hK
  rv_introT hR
  rv_symT hp stop [124, 134] with [hL, hKeep] using [hal', hcp, hhe, hpb]
  -- no bytes but a point, or bytes but no point: not reached
  · exfalso; apply hc; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hc_2; rw [hB] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega
  · refine fin (c1 := c1) (q1 := q1) (S := S) (P := P) (w0 := w0) (w1 := w1) hp hn hk hstk hnx hown hwin hal hW h16
      hn63 hnm ?_ _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hK' hF hS hcode h1 ?_
    · obtain ⟨e1, e2, e3, e4, e5⟩ := hX trivial
      intro _
      simp only [Tactic.rf_get_x25, Tactic.rf_get_x26]
      have h2l := ‹2#64 ≤ m.getMem (V + 16#64)›
      rw [BitVec.le_def] at h2l
      exact ⟨e1, by rw [e2, e3], e4, e5, by rw [e3], by rw [e3], by rw [e2]; simpa using h2l⟩
    · have := hW.next_ge
      intro _
      simp only [Tactic.rf_get_x20, Tactic.rf_get_x27]
      have h0 : n.toNat = 0 := by rw [hc]; rfl
      exact ⟨Or.inl ⟨h0, rfl⟩, fun _ => by simp only [BitVec.toNat_ofNat]; omega, fun k hk => by omega⟩
  · exfalso; apply hc_2; apply BitVec.eq_of_toNat_eq
    rw [hB, hc]; rfl
  · have hn0 : n.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hS1, hS2, -⟩ := hSb.resolve_left hn0
    unfold Env.Live at hS2
    have hE := hW.heapEnd_le
    have hq2 : (env.next m).toNat ≤ (r2 .x10).toNat := Nat.le_trans hnmM hret2_16
    have hn2 := hret2_14.2.1
    have hB16 : B.toNat = n.toNat * 16 := by rw [hB]; ring
    rv_symT hp stop [134] with [hL] using [hcp]
    · refine Or.inr ⟨Or.inl ⟨by omega, by omega⟩, Or.inl (by omega), inWindow_iff.2 (Or.inl ⟨by omega, by omega⟩),
        Or.inl (by omega)⟩
    · have hnx1 := hret1_14.1
      have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
      have hD : (r2 .x10).toNat = (r2 .x10).toNat + 16 * 0 := rfl
      have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
        CloneT.toNat_add_neg (k := 112) rfl (by omega)
      refine fin (c1 := c1) (q1 := q1) (c2 := n) (q2 := r2 .x10) (S := S) (P := P) (w0 := w0) (w1 := w1) hp hn hk
        hstk hnx hown hwin hal hW h16 hn63 hnm ?_
        _ m1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ hret1_15
        (hret1_19.trans (hret2_19.trans hcode)) ?_ ?_
      · obtain ⟨e1, e2, e3, e4, e5⟩ := hX trivial
        intro _
        simp only [Tactic.rf_get_x25, Tactic.rf_get_x26]
        have h2l := ‹2#64 ≤ m.getMem (V + 16#64)›
        rw [BitVec.le_def] at h2l
        exact ⟨e1, by rw [e2, e3], e4, e5, by rw [e3], by rw [e3], by rw [e2]; simpa using h2l⟩
      · intro a ha
        have hlo : env.stackLimit.toNat ≤ a.toNat := by rw [BitVec.le_def, t112] at ha; omega
        rw [keep1_1 a ha fun hb => SpecExtendT.not_slot (SpecExtendT.dwords_in (n := B.toNat) hret2_17 hD hb)
          (by omega) hHS hlo,
          keep2_1 a ha]
        exact hK' a ha
      · refine (Tactic.frame_call hF hret2_14 (by omega)).trans hret1_14 (by omega) fun b hb => ?_
        obtain ⟨hb1, hb2⟩ := SpecExtendT.dwords_in (n := B.toNat) hret2_17 hD hb
        rw [Nat.mul_zero, Nat.add_zero] at hb1 hb2
        rw [hret2_18] at hb2
        exact Or.inr (Or.inl ⟨Nat.le_trans hq2 hb1, Nat.lt_of_lt_of_le hb2 hnx1⟩)
      · obtain ⟨hc1, hc2, hc3⟩ := h1 trivial
        intro _
        refine ⟨?_, hc2, fun k hk => ?_⟩
        · rcases hc1 with h | ⟨h1, h2, ⟨h3, h4⟩, h5⟩
          · exact .inl h
          · have := hret2_14.1
            exact .inr ⟨h1, h2, ⟨h3, by omega⟩, h5⟩
        · rcases hc1 with h | ⟨-, -, ⟨h3, h4⟩, -⟩
          · omega
          have hx : (q1 + BitVec.ofNat 64 k).toNat = q1.toNat + k := toNat_add_ofNat (by omega)
          rw [hret1_18 _ (fun hb => by unfold InRange at hb; omega) (Or.inl (by omega)),
            getByte_below hret2_14 hFn (by omega) (fun _ h => h)]
          exact hc3 k hk
      · have := hW.next_ge
        intro _
        refine ⟨.inr ⟨rfl, by omega, ⟨hq2, ?_⟩, hret2_17⟩, fun h => absurd h hn0, fun k hk => ?_⟩
        · rw [← hnm] at hB
          omega
        · have hs : (S + BitVec.ofNat 64 k).toNat = S.toNat + k := toNat_add_ofNat (by omega)
          rw [hret1_17 k (by omega), getByte_below hret2_14 hFn (by omega) (fun _ h => h),
            getByte_below hF hnx (by omega) (fun _ h => h)]

end Rv64mc.Proof.Bus.TryMapW
