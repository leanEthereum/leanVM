/-
  Rv64mc.Proof.Whir.RingWeightW.Outer

  `ring_weight`'s outer loop and its set-up with values (`outer`, `head`): `RingWeightT.outer` and `RingWeightT.head`
  with the total, the pass's product and the copy (`OInvAW`, `PInvW`); each step adds the pass's product to the total
  (`st_step`) and reads the next coefficient (kept since the entry), and the return gives `Model.ringWeightRust`'s
  value.

  ## Main definitions

  * `PInvW`

  ## Main results

  * `st_step`, `outer`, `head`
-/

import Rv64mc.Proof.Whir.RingWeightW.Inner
import Rv64mc.Spec.Whir.RingWeight

namespace Rv64mc.Proof.Whir.RingWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingWeightT (Ctx BufF OInvA LInv PInv shl4 cur_back)
open Rv64mc.Gen.Verifier.RingSwitch.RingWeight (Link tmpl)

/-- One coefficient's pass in the terms the loops carry. -/
theorem st_step {rp cs r : List E} {j : Nat} (hj : j < cs.length) (h : r.length = rp.length) :
    st rp cs r (j + 1) = ((st rp cs r j).1 + prod r.length (cs.getD j 0) (st rp cs r j).2 rp,
      sqList r.length (st rp cs r j).2) := by
  rw [st_succ hj, Model.ringWeightPass, inner_eq (by rw [st_len h]; exact h), st_len h, List.getD_eq_getElem]

/-- Element `j` of an `E` slice, from the address `q + 16 j`. -/
theorem elem_reads {M : MachineState} {q x : Word} {ws : List E} {j : Nat}
    (hE : EListAt M q (ws.map Model.limbs)) (hj : j < ws.length) (hx : x = q + BitVec.ofNat 64 (16 * j)) :
    M.getMem x = (Model.limbs (ws.getD j 0)).1 ∧ M.getMem (x + 8#64) = (Model.limbs (ws.getD j 0)).2 := by
  have hEl := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hEl
  have hxn : x.toNat = q.toNat + 16 * j := by rw [hx, toNat_add_ofNat (by omega)]
  rw [List.getD_eq_getElem _ _ hj]
  refine ⟨?_, ?_⟩
  · have := Runtime.EBufW.get0 hE (k := j) (by simp; omega) (b := x) hxn
    simpa using this
  · have := Runtime.EBufW.get1 hE (k := j) (by simp; omega) (b := x + 8#64) (by rw [toNat_add_ofNat (by omega), hxn])
    simpa using this

set_option rv_sym.heap true in
/-- **The outer loop**, from the step to the next coefficient: the pass's product added, the return with the total
    after the last one, else the coefficient read and the inner loop entered (or skipped when `r` is empty). -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needS : Nat} (hnM : 144 + needM ≤ need) (hnS : 144 + needS ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM) (hsq : Field.ESquareT.specT env p L.square.idx needS)
    {r rp cs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (Spec.Whir.RingWeight.Post r rp cs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) {b : Word}
    (hn : r.length = (regs .x11).toNat) (hnr : rp.length = r.length) (hnc : cs.length = (regs .x15).toNat)
    (hrp : EListAt m (regs .x12) (rp.map Model.limbs)) (hrl : env.Live m (regs .x12) (16 * rp.length))
    (hcs : EListAt m (regs .x14) (cs.map Model.limbs)) (hcl : env.Live m (regs .x14) (16 * cs.length)) :
    ∀ k R M, OInvAW env ret top regs m r rp cs b k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvAW env ret top regs m r rp cs b) fun k R M hIW ih => ?_
  obtain ⟨hI, hpr, htot, hE⟩ := hIW
  have hC' := hC
  obtain ⟨hstk', hal, hW, hnx0, hn16, hrpw, hcsw⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  obtain ⟨-, -, hkc, -, -, -, hF, -⟩ := id hI
  obtain ⟨hcw, hca⟩ := hcsw.resolve_left (by omega)
  have hcl' := hcw.lt
  unfold InWin at hcw
  have hnm := hF.1
  have hnx := hF.2.1
  have hsh := shl4 (regs .x15)
  -- the step's values, hidden from the executor's `omega` calls
  have hst := st_step (rp := rp) (cs := cs) (r := r) (j := (regs .x15).toNat - (k + 1)) (by omega) hnr.symm
  have hcsM := Runtime.EBufW.frame hcs hF hnx0 (by omega)
    ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; unfold Env.Live at hcl; omega),
      by simp only [List.length_map, Layouts.E.byteSize]; omega⟩ fun _ _ h => h
  have hcr : 1 ≤ k → M.getMem (regs .x14 + BitVec.ofNat 64 (16 * ((regs .x15).toNat - (k + 1))) + 16#64) =
      (Model.limbs (cs.getD ((regs .x15).toNat - k) 0)).1 ∧
      M.getMem (regs .x14 + BitVec.ofNat 64 (16 * ((regs .x15).toNat - (k + 1))) + 24#64) =
      (Model.limbs (cs.getD ((regs .x15).toNat - k) 0)).2 := fun hk1 => by
    obtain ⟨a1, a2⟩ := elem_reads hcsM (j := (regs .x15).toNat - k) (by omega)
      (x := regs .x14 + BitVec.ofNat 64 (16 * ((regs .x15).toNat - (k + 1))) + 16#64)
      (by rw [Rv64mc.Proof.Whir.ptr_step, show (regs .x15).toNat - (k + 1) + 1 = (regs .x15).toNat - k by omega])
    refine ⟨a1, ?_⟩
    rw [← a2, BitVec.add_assoc (regs .x14 + BitVec.ofNat 64 (16 * ((regs .x15).toNat - (k + 1)))) 16#64 8#64]
    congr 2
  have hV : True → _ := fun _ => And.intro hst (And.intro hE hcr)
  clear hst hE hcr hcsM
  rv_introT hI
  have hna := hW.nextAddr_ge
  have hj : (regs .x14 + BitVec.ofNat 64 (16 * ((regs .x15).toNat - (k + 1)))).toNat =
      (regs .x14).toNat + 16 * ((regs .x15).toNat - (k + 1)) := toNat_add_ofNat (by omega)
  rv_symT hp stop [84, 106] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hmu, hsq]
  all_goals obtain ⟨hst, hE, hcr⟩ := hV trivial
  all_goals have hr0 : ∀ h : regs .x11 = 0#64, r.length = 0 := fun h => by rw [hn, h]; rfl
  · -- the last coefficient done: the return
    have hk0 : k = 0 := by
      rw [hI_11, Rv64mc.Proof.Whir.ptr_step, hsh] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    subst hk0
    intro v hv
    rw [rust_eq hnr.symm, show cs.length = (regs .x15).toNat - (0 + 1) + 1 by omega, hst] at hv
    obtain rfl := Option.some.inj hv
    rw [limbs_add, ← hpr, ← htot]
    exact ⟨rfl, rfl⟩
  all_goals try rw [hI_11, Rv64mc.Proof.Whir.ptr_step, hsh] at hc
  all_goals try rw [hI_11, Rv64mc.Proof.Whir.ptr_step, hsh] at hc_1
  all_goals try have hk0 : k ≠ 0 := fun h0 => hc (by
    rw [h0, show (regs .x15).toNat - (0 + 1) + 1 = (regs .x15).toNat by omega])
  all_goals try have hk0 : k ≠ 0 := fun h0 => hc_1 (by
    rw [h0, show (regs .x15).toNat - (0 + 1) + 1 = (regs .x15).toNat by omega])
  all_goals try (try rw [Rv64mc.inWindow_iff]); rw [toNat_add_ofNat (by rw [hj]; omega), hj]; omega
  all_goals have hx8 := cur_back (regs .x14) (n := (regs .x15).toNat) hk0 hI_3
  all_goals obtain ⟨a1, a2⟩ := hcr (by omega)
  all_goals have ek : (regs .x15).toNat - (k - 1 + 1) = (regs .x15).toNat - k := by omega
  all_goals have ej : (regs .x15).toNat - k = (regs .x15).toNat - (k + 1) + 1 := by omega
  · -- `r` empty: the next coefficient
    have hrz := hr0 (by rw [← hI_12, hc])
    clear hc hc_1
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_26 => simp only [Tactic.rf]; rw [ek, hrz, prod_zero, a1, a2]
    case refine_27 =>
      simp only [Tactic.rf]; rw [ek, ej, hst, limbs_add, ← hpr, ← htot]
    case refine_28 =>
      rw [ek, ej, hst]; dsimp only; rw [hrz, sqList_zero]; rw [hrz] at hE; exact hE
    all_goals clear hst hE hcr a1 a2 hpr htot hV ih
    all_goals try simp only [Tactic.rf]
    case refine_2 => exact hx8
    case refine_3 => omega
    all_goals rv_closeT
  · -- into the inner loop
    rw [hI_12] at hc
    have hn0 : 1 ≤ (regs .x11).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x11).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    clear hc hc_1
    obtain ⟨hb0, hbn, hba⟩ := hI_10.resolve_left (by omega)
    have hrl' := (hrpw.resolve_left (by omega)).1.lt
    refine inner env p i L hp hL hnM hnS hmu hsq hstk hC (k := k) (b := b) hn hnr hrp hrl
      (fun R M h => ih (k - 1) R M (by omega) h) ((regs .x11).toNat - 1) _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_30 =>
      simp only [Tactic.rf]; rw [show r.length - ((regs .x11).toNat - 1 + 1) = 0 by omega, prod_zero, a1, a2]
    case refine_31 => simp only [Tactic.rf]; rw [ej, hst, limbs_add, ← hpr, ← htot]
    case refine_32 => rw [show r.length - ((regs .x11).toNat - 1 + 1) = 0 by omega, sqList_zero, ej, hst]; exact hE
    all_goals clear hst hE hcr a1 a2 hpr htot hV ih
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [Rv64mc.Proof.Whir.ptr_step,
      show (regs .x15).toNat - (k + 1) + 1 = (regs .x15).toNat - k by omega]
    case refine_3 => omega
    case refine_4 => omega
    case refine_8 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_9 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_10 => omega
    all_goals rv_closeT

/-- The loops' set-up with the copy holding `r`. -/
def PInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : List E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PInv env ret top regs m R M ∧ EListAt M (R .x23) (r.map Model.limbs)

/-- Two stores below the heap's end keep a buffer allocated before. -/
theorem keep2 {env : Env} {M : MachineState} {q a1 a2 v1 v2 : Word} {es : List (Word × Word)} (hE : EListAt M q es)
    (hq : q.toNat + 16 * es.length ≤ env.heapEnd.toNat) (h1 : env.stackLimit.toNat ≤ a1.toNat)
    (h2 : env.stackLimit.toNat ≤ a2.toNat) : EListAt ((M.setMem a1 v1).setMem a2 v2) q es := by
  have hlay := env.layout
  refine hE.keep (Keeps.trans (Keeps.setMem ?_) (Keeps.setMem ?_)) <;>
    simp only [InRange, Layouts.E.byteSize] <;> omega

set_option rv_sym.heap true in
/-- **The set-up**: the slots of `n` and the coefficients' end, the cursors, the first coefficient; into the outer
    loop's first pass. -/
theorem head (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needS : Nat} (hnM : 144 + needM ≤ need) (hnS : 144 + needS ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM) (hsq : Field.ESquareT.specT env p L.square.idx needS)
    {r rp cs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (Spec.Whir.RingWeight.Post r rp cs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m)
    (hn : r.length = (regs .x11).toNat) (hnr : rp.length = r.length) (hnc : cs.length = (regs .x15).toNat)
    (hrp : EListAt m (regs .x12) (rp.map Model.limbs)) (hrl : env.Live m (regs .x12) (16 * rp.length))
    (hcs : EListAt m (regs .x14) (cs.map Model.limbs)) (hcl : env.Live m (regs .x14) (16 * cs.length)) :
    ∀ R M, PInvW env ret top regs m r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hE⟩
  have hC' := hC
  obtain ⟨hstk', hal, hW, hnx0, hn16, hrpw, hcsw⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hna := hW.nextAddr_ge
  obtain ⟨-, -, -, -, -, -, hc1, hF, -, -, hB, -⟩ := id hI
  obtain ⟨hcw, hca⟩ := hcsw.resolve_left (by omega)
  have hcl' := hcw.lt
  unfold InWin at hcw
  have hnm := hF.1
  have hnx := hF.2.1
  have hsh := shl4 (regs .x15)
  have hcsM := Runtime.EBufW.frame hcs hF hnx0 (by omega)
    ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; unfold Env.Live at hcl; omega),
      by simp only [List.length_map, Layouts.E.byteSize]; omega⟩ fun _ _ h => h
  obtain ⟨a1, a2⟩ := elem_reads hcsM (j := 0) (by omega) (x := regs .x14) (by simp)
  have hV : True → _ := fun _ => And.intro hE (And.intro a1 a2)
  clear hE a1 a2 hcsM
  rv_introT hI
  have h128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hN : ∀ v0 v8 : Word, env.next ((M.setMem (top + 18446744073709551488#64) v0).setMem
      (top + 18446744073709551480#64) v8) = env.next M := fun v0 v8 => by
    rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [h136] at this; omega),
      Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [h128] at this; omega)]
  rv_symT hp stop [84, 106] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hmu, hsq]
  all_goals obtain ⟨hE, a1, a2⟩ := hV trivial
  · -- `r` empty: the next coefficient
    have hrz : r.length = 0 := by rw [hn, hc]; rfl
    clear hc
    have e0 : (regs .x15).toNat - ((regs .x15).toNat - 1 + 1) = 0 := by omega
    refine outer env p i L hp hL hnM hnS hmu hsq hk hstk hC (b := R .x23) hn hnr hnc hrp hrl hcs hcl
      ((regs .x15).toNat - 1) _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_26 => simp only [Tactic.rf]; rw [e0, hrz, prod_zero, a1, a2]
    case refine_27 => simp only [Tactic.rf]; rw [e0, st_zero]; exact Model.limbs_zero.symm
    case refine_28 =>
      rw [e0, st_zero, hrz, sqList_zero]
      rw [List.eq_nil_of_length_eq_zero hrz]
      exact Runtime.EBufW.nil (BitVec.isLt _)
    all_goals clear hE a1 a2 hV
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [e0]; simp
    case refine_3 => omega
    case refine_10 =>
      refine hB.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩
      rw [hN]; exact h2
    all_goals rv_closeT
  · -- into the inner loop
    have hn0 : 1 ≤ (regs .x11).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x11).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    clear hc
    obtain ⟨hb0, hbn, hba⟩ := hB.resolve_left (by omega)
    have hrl' := (hrpw.resolve_left (by omega)).1.lt
    have e0 : r.length - ((regs .x11).toNat - 1 + 1) = 0 := by omega
    refine inner env p i L hp hL hnM hnS hmu hsq hstk hC (k := (regs .x15).toNat) (b := R .x23) hn hnr hrp hrl
      (outer env p i L hp hL hnM hnS hmu hsq hk hstk hC (b := R .x23) hn hnr hnc hrp hrl hcs hcl _)
      ((regs .x11).toNat - 1) _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_30 => simp only [Tactic.rf]; rw [e0, Nat.sub_self, prod_zero, a1, a2]
    case refine_31 => simp only [Tactic.rf]; rw [Nat.sub_self, st_zero]; exact Model.limbs_zero.symm
    case refine_32 =>
      rw [e0, sqList_zero, Nat.sub_self, st_zero]
      exact keep2 (env := env) hE (by simp only [List.length_map]; omega) (by omega) (by omega)
    all_goals clear hE a1 a2 hV
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [Nat.sub_self]; simp
    case refine_3 => omega
    case refine_4 => omega
    case refine_8 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_9 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_10 => omega
    case refine_14 => exact .inr ⟨hb0, by rw [hN]; exact hbn, hba⟩
    all_goals rv_closeT

end Rv64mc.Proof.Whir.RingWeightW
