/-
  Rv64mc.Proof.Layout.CloneFormsFTotal

  `<Vec<Form> as Clone>::clone` clones its source's values (`CloneFormsF.SpecF`): the outer loop (`outerF`, each
  source `Form` read, its terms' block allocated, then `CloneFormsFLoop.innerF`) and the entry (`totalF`), as
  `CloneFormsFreshT.outer` and `total` with the values of `CloneFormsF`.

  ## Main results

  * `outerF`
  * `totalF`
-/

import Rv64mc.Proof.Layout.CloneFormsFLoop

namespace Rv64mc.Proof.Layout.CloneFormsF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.CloneUsizeF (CloneSpecF)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq post_ok)
open Rv64mc.Proof.Layout.CloneFormsT hiding PostT SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.CloneFormsFreshT hiding SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn)
open Rv64mc.Proof.Layout.SpecExtendFormVals
open Rv64mc.Gen.Alloc.Vec.VecForm.AsClone.Clone (Link tmpl d_c8_d6dfd6bc_words d_c8_51ab739d_words)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

set_option rv_sym.heap true in
/-- **The outer loop**, from its head to the return: `CloneFormsFreshT.outer` with the clones done. -/
theorem outerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needC needH : Nat} (hnA : 176 + needA ≤ need) (hnC : 176 + needC ≤ need)
    (hnH : 176 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcl : CloneSpecF env p L.clone.idx needC) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hAF : ArgsF env fs lo hi m top regs) {D : Word} :
    ∀ k R M, OInvF env fs m top ret regs D k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env fs m top ret regs D) fun k R M hI ih => ?_
  have hlay := env.layout
  have h78 : 0 < k → ∀ R M, OInvF env fs m top ret regs D (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h => ih (k - 1) R' M'
    (by omega) h
  obtain ⟨⟨⟨hR, h23, j, hjk, h19, h24, h25, hB, hdone, hM⟩, hC⟩, hd⟩ := hI
  rw [show (regs .x12).toNat - (k + 1) = j by omega] at hC hd
  obtain ⟨hstk, hW, h16, -, -, -, hsrc, hforms⟩ := id hAF.1
  have hsrc' : (regs .x11).toNat + 24 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have ha : R .x19 = regs .x11 + BitVec.ofNat 64 (24 * j) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have hFa : FormT env m (R .x19) := ha ▸ hforms j (by omega)
  obtain ⟨f, hf, hFi⟩ := hAF.src (j := j) (by omega)
  rw [← ha] at hFi
  have hfl := (formIn_parts hFi).1
  have hFL40 : (vecLen m (R .x19)).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  have hlt := vecT_lt hFa.1
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have := hW.nextAddr_ge
  have hSt : env.Static M := hM.2.2.1
  have hcM : M.code = m.code := hM.2.2.2
  have ag8 : M.getMem (R .x19 + 8#64) = vecPtr m (R .x19) :=
    hM.2.1.getMem_below_next (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) id
  have ag16 : M.getMem (R .x19 + 16#64) = vecLen m (R .x19) :=
    hM.2.1.getMem_below_next (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) id
  have w8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
  have w16 : (R .x19 + 16#64).toNat = (R .x19).toNat + 16 := toNat_add_ofNat (by omega)
  clear hsrc hforms
  have hJ := joinF hp hL hk hAF hf h78 (Hw := env.next M) (j := j) (k := k)
  have hin := fun T => innerF hp hL hnC hcl hk hstop hneed hAF (a := R .x19) (T := T) (Hw := env.next M) hf h19
    hjk hFa hFi (by have := hB.2.1; omega) h78
  obtain ⟨b1, b2, b3⟩ := id hB
  have hFLn : (M.getMem (R .x19 + 16#64)).toNat * 40 < 2 ^ 63 := by rw [ag16]; exact hFL40
  have hLs : M.getMem (R .x19 + 16#64) = vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j)) := by rw [ag16, ha]
  have hDj : D.toNat + 24 * j < 2 ^ 64 := by omega
  have s40 : (M.getMem (R .x19 + 16#64) <<< 5 + M.getMem (R .x19 + 16#64) <<< 3).toNat =
      40 * (M.getMem (R .x19 + 16#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have sh : M.getMem (R .x19 + 16#64) <<< 3 >>> 3 = M.getMem (R .x19 + 16#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have e176 := es (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have hFLl : True → (M.getMem (R .x19 + 16#64)).toNat = f.terms.length := fun _ => by rw [ag16]; exact hfl
  have hd' : True → DF fs D (regs .x12).toNat (env.next M) j M := fun _ => hd
  clear hd hFi hfl hAF ih hk
  rv_introT hR
  rv_symT hp stop [130, 194, 218] with [hL] using [hal, hhe]
  · -- `x19 = x23`: not reached, `j < n`
    exact absurd (congrArg BitVec.toNat hc) (by rw [h19, h23]; omega)
  · -- no terms, no block
    have hF0 : (M.getMem (R .x19 + 16#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [s40] at this; simp only [BitVec.toNat_ofNat] at this; omega
    clear hc
    exact hJ _ _ ⟨rfl, rfl, rfl, rfl⟩ h19 h24 h25 hjk h23 hFLn (.inl ⟨rfl, hF0⟩) hB b2 (Nat.le_refl _) hdone hM
      hLs hC (hFLl trivial) (hd' trivial)
  · -- after `alloc`, no terms
    have hF0 : (M.getMem (R .x19 + 16#64)).toNat = 0 := by rw [hc]; rfl
    clear hc
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk hM hret2_14 hret2_15 hret2_19 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    exact hJ _ _ ⟨rfl, rfl, rfl, rfl⟩ h19 h24 h25 hjk h23 hFLn (.inl ⟨rfl, hF0⟩) ⟨b1, by omega, b3⟩ b2 hn2
      (DoneT.keep hdone (by omega) (by omega) hn2 fun b hb => hk2 b (.inl (by omega)) (.inl (by omega))) hM2
      hLs (hC.keep hDj fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega))) (hFLl trivial)
      (doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega)))
        fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega)))
  · -- `min(n, n - 1)` is `n`: not reached
    have hF1 : (M.getMem (R .x19 + 16#64)).toNat ≠ 0 := fun h => hc_5 (BitVec.eq_of_toNat_eq h)
    rw [sh, BitVec.lt_def, BitVec.toNat_add] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · -- into the inner loop
    have hF1 : (M.getMem (R .x19 + 16#64)).toNat ≠ 0 := fun h => hc_5 (BitVec.eq_of_toNat_eq h)
    clear hc
    obtain ⟨-, hP2, -⟩ := hFa.foot.resolve_left (by rw [← ag16]; exact hF1)
    rw [← ag8, ← ag16] at hP2
    have e1 : (M.getMem (R .x19 + 16#64) + 18446744073709551615#64).toNat =
        (M.getMem (R .x19 + 16#64)).toNat - 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e22 : (M.getMem (R .x19 + 8#64) + ((M.getMem (R .x19 + 16#64) + 18446744073709551615#64) <<< 5 +
        (M.getMem (R .x19 + 16#64) + 18446744073709551615#64) <<< 3) + 40#64).toNat =
        (M.getMem (R .x19 + 8#64)).toNat + 40 * (M.getMem (R .x19 + 16#64)).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, e1]
      simp only [BitVec.toNat_ofNat]
      have : 2 ^ 5 * ((M.getMem (R .x19 + 16#64)).toNat - 1) + 2 ^ 3 * ((M.getMem (R .x19 + 16#64)).toNat - 1) +
        40 = 40 * (M.getMem (R .x19 + 16#64)).toNat := by omega
      omega
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk hM hret2_14 hret2_15 hret2_19 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have e168 := es (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
    have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    obtain ⟨m3, n3, k3⟩ := frame_store (a := top + 18446744073709551456#64) (v := R .x23) hstk hM2 (by omega)
      (by omega)
    obtain ⟨m4, n4, k4⟩ := frame_store (a := top + 18446744073709551464#64) (v := R .x22) hstk m3 (by omega)
      (by omega)
    obtain ⟨m5, n5, k5⟩ := frame_store (a := top + 18446744073709551448#64) (v := r2 .x10) hstk m4 (by omega)
      (by omega)
    have hN : env.next (((m2.setMem (top + 18446744073709551456#64) (R .x23)).setMem (top + 18446744073709551464#64)
        (R .x22)).setMem (top + 18446744073709551448#64) (r2 .x10)) = env.next m2 := by rw [n5, n4, n3]
    refine hin (r2 .x10) (vecLen m (R .x19)).toNat _ _ ⟨0, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, h24, h25, ag16,
      by rw [← ag16]; exact s40, by rw [← ag8, ← ag16]; exact e22, MachineState.getMem_setMem_eq, ?_, hret2_16,
      by rw [hN, ← ag16]; rw [s40] at hret2_18; omega, hret2_17, ⟨b1, by rw [hN]; omega, b3⟩, ?_, m5, by omega,
      by simp only [Tactic.rf]; rw [← ag8]; omega, by simp only [Tactic.rf]; omega,
      fun t ht => absurd ht (Nat.not_lt_zero _)⟩, ?_⟩, fun s _ hs0 => absurd hs0 (Nat.not_lt_zero _), ?_⟩
    · rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]; exact h23
    · refine DoneT.keep hdone (by omega) (by omega) (by rw [hN]; exact hn2) fun b hb => ?_
      rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))]
      exact hk2 b (.inl (by omega)) (.inl (by omega))
    · refine hC.keep hDj fun b h1 h2 => ?_
      rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))]
      exact hk2 b (.inl (by omega)) (.inl (by omega))
    · refine doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => ?_) fun b h1 h2 => ?_ <;>
        rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))] <;>
        exact hk2 b (.inl (by omega)) (.inl (by omega))

set_option rv_sym.heap true in
/-- **`<Vec<Form> as Clone>::clone` clones its source**: the result holds the source's `Form`s, each in
    `[NEXT at entry, NEXT)`, with 176 bytes of stack beyond its callees', given its two bounds' words in the static
    data. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words), (L.d_c8_51ab739d, d_c8_51ab739d_words)])
    {need needA needC needH : Nat} (hnA : 176 + needA ≤ need) (hnC : 176 + needC ≤ need) (hnH : 176 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcl : CloneSpecF env p L.clone.idx needC)
    (hhe : Aborts env p L.handleError.idx needH) : SpecF env p i need := by
  intro fs
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw1 := hd.words (List.mem_cons_self ..)
  have hw2 := hd.words (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rv_autoT hp stop [78, 226] with [hL, hw1, hw2] using [hal', hhe]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hM0 := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hM0
    have hA : Args env m top regs := ⟨hlim, hpre_14, hpre_13, ⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    obtain ⟨lo, hi, hsrc⟩ := srcEx_elim hpre_12
    have hAF : ArgsF env fs lo hi m top regs := ⟨hA, hsrc⟩
    have hW1 := hpre_14.heapEnd_le
    have hsm : (regs .x12).toNat = 0 ∨ (regs .x11).toNat + 24 * (regs .x12).toNat ≤ 0x78000000 := by
      rcases hpre_10 with h | ⟨-, h2, -⟩
      · exact .inl h
      · unfold Env.Live at h2; exact .inr (by omega)
    have hsm' : 24 * (regs .x12).toNat ≤ 0x78000000 := by rcases hsm with h | h <;> omega
    have s24 : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
  · exact (data_ok hpre_14 hd (List.mem_cons_self ..) (by decide)).1
  · exact (data_ok hpre_14 hd (List.mem_cons_self ..) (by decide)).2
  · -- no `Form`s: the empty vector
    have hn0 : regs .x12 = 0#64 := BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat hc; rw [s24] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega)
    clear hc
    exact exitF hp hL hk hAF (D := 8#64) _ _ ⟨rfl, rfl, rfl, by simp only [Tactic.rf]; exact hn0.symm, rfl⟩ hM0
      (.inl (by rw [hn0]; rfl)) (fun _ h => absurd h (by rw [hn0]; simp))
      fun _ _ h => absurd h (by rw [hn0]; simp)
  · rw [s24]; omega
  · -- `n = 0` after `alloc`: not reached, the empty vector all the same
    obtain ⟨hM1, -, -⟩ := call_keep hlim hM0 hret1_14 hret1_15 hret1_19 (fun b hb => hb.elim)
      (fun a h _ => keep1_2 a h)
    exact exitF hp hL hk hAF (D := r1 .x10) _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hM1 (.inl (by rw [hc]; rfl))
      (fun _ h => absurd h (by rw [hc]; simp)) fun _ _ h => absurd h (by rw [hc]; simp)
  · exact (data_ok hpre_14 hd (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)).1
  · exact (data_ok hpre_14 hd (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)).2
  · -- into the outer loop
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    clear hc
    replace hsm := hsm.resolve_left hn0
    obtain ⟨hM1, hn1, -⟩ := call_keep hlim hM0 hret1_14 hret1_15 hret1_19 (fun b hb => hb.elim)
      (fun a h _ => keep1_2 a h)
    have hnm := hM0.2.1.1
    rw [s24] at hret1_18
    exact outerF hp hL hnA hnC hnH hal' hcl hhe hk hstop hpre_3 hAF ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, by simp only [Tactic.rf]; rw [BitVec.toNat_add, s24]; omega, 0, by omega,
        by simp only [Tactic.rf]; omega, rfl, by simp only [Tactic.rf]; omega,
        ⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, hret1_17⟩,
        fun _ h => absurd h (Nat.not_lt_zero _), hM1⟩, fun _ h => absurd h (by omega)⟩,
        fun _ _ h => absurd h (by omega)⟩

end Rv64mc.Proof.Layout.CloneFormsF

/-- info: 'Rv64mc.Proof.Layout.CloneFormsF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CloneFormsF.totalF
