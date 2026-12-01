/-
  Rv64mc.Proof.Transcript.SumcheckW.Push

  `sumcheck`'s functional parts outside the round's calls: `SumcheckT`'s `ent_ok`, `push_ok`, `err_ok` and `fin_ok`
  re-run with values. The entry (`ent_okW`): no rounds (the run is `Ok` of the empty point, the claim and `t`) or
  the challenges' buffer and the loop's head at round `0`. The push (`push_okW`): the challenge stored after the
  point (`elist_push`), the claim the polynomial at the challenge (`poly_eval`'s value), to the next round or the
  final stores. The returns: `Err` where the run fails (`err_okW`); `Ok` of the point and the claim (`fin_okW`).

  ## Main definitions

  * `PostS`, `PostKW`

  ## Main results

  * `push_keep`, `fresh_keep`, `err_post`, `fin_post`, `ent_okW`, `push_okW`, `err_okW`, `fin_okW`
-/

import Rv64mc.Proof.Transcript.SumcheckW.Parts
import Rv64mc.Proof.Whir.RingCoefficientsW.Fin

namespace Rv64mc.Proof.Transcript.SumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckT (Out Ctx BaseM LInv PInv FInv ERegs Hdr PushStores PostK base_call base_none
  base_slot push_mem rd_hdr hdr_full left_zero left_ne left_step ofNat_step apart24 n_small shl4 bytes24)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rf_simp" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- `Sumcheck.Post`, sealed for the executor. -/
@[irreducible] def PostS (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Sumcheck.Post env t claim eqs regs m r' m'

theorem postS {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs : Reg → Word}
    {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    PostS env t claim eqs regs m r' m' ↔ Sumcheck.Post env t claim eqs regs m r' m' := by unfold PostS; rfl

/-- What the run gives: `SumcheckT.PostK` and the functional postcondition. -/
def PostKW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ PostS env t claim eqs regs m r' m'

/-- **A push's stores keep** a range that is empty, above the challenges' buffer in the heap, or at or above
    `top`. -/
theorem push_keep {env : Env} {M : MachineState} {top b q : Word} {j n k : Nat} {v0 v1 w : Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hb : b.toNat + 16 * n ≤ env.heapEnd.toNat) (hj : j < n)
    (hq : k = 0 ∨ b.toNat + 16 * n ≤ q.toNat ∧ q.toNat + k ≤ env.heapEnd.toNat ∨ top.toNat ≤ q.toNat) :
    Keeps M (PushStores M top b j v0 v1 w) q k := by
  have hlay := env.layout
  have e0 : (b + BitVec.ofNat 64 (16 * j)).toNat = b.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (b + BitVec.ofNat 64 (16 * j) + 8#64).toNat = b.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (k := 8) (by omega), e0]
  have e2 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  have hc : ∀ (N : MachineState) (c v : Word), c.toNat = b.toNat + 16 * j ∨ c.toNat = b.toNat + 16 * j + 8 ∨
      c.toNat = top.toNat - 136 → Keeps N (N.setMem c v) q k := fun N c v h =>
    Keeps.setMem fun h' => by unfold InRange at h'; omega
  exact ((hc _ _ _ (.inl e0)).trans (hc _ _ _ (.inr (.inl e8)))).trans (hc _ _ _ (.inr (.inr e2)))

/-- **A fresh `Vec<E>` in a caller's frame kept** by two stores after its header. -/
theorem fresh_keep {env : Env} {m M : MachineState} {top a : Word} {xs : List E} {v w : Word}
    (h : Spec.Multilinear.FreshVecE env m M a xs) (hta : top.toNat ≤ a.toNat) (ha : a.toNat + 40 < 2 ^ 64)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Spec.Multilinear.FreshVecE env m ((M.setMem (a + 24#64) v).setMem (a + 32#64) w) a xs := by
  have hlay := env.layout
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (a + 32#64).toNat = a.toNat + 32 := toNat_add_ofNat (by omega)
  have hn : ∀ c : Word, a.toNat ≤ c.toNat → c ≠ env.nextAddr := fun c hc he => by rw [he] at hc; omega
  have hnn : env.next ((M.setMem (a + 24#64) v).setMem (a + 32#64) w) = env.next M := by
    rw [Tactic.next_setMem (hn _ (by omega)), Tactic.next_setMem (hn _ (by omega))]
  have hk : ∀ (b : Word) (n : Nat), (n = 0 ∨ b.toNat + n ≤ a.toNat + 24) →
      Keeps M ((M.setMem (a + 24#64) v).setMem (a + 32#64) w) b n := fun b n hb =>
    (Keeps.setMem fun h => by unfold InRange at h; omega).trans (Keeps.setMem fun h => by unfold InRange at h; omega)
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  refine ⟨ptr, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega)
    (hk _ _ (.inr (by simp [Layouts.Vec.byteSize]))) fun he => he.keep (hk _ _ ?_), ?_⟩
  · have hle := hv.len_le
    simp only [List.length_map] at hle
    rcases hfr with h0 | ⟨-, h2⟩
    · left
      simp only [List.length_map, Layouts.E.byteSize]
      omega
    · right
      simp only [List.length_map, Layouts.E.byteSize] at h2 ⊢
      omega
  · rcases hfr with h0 | ⟨h1, h2⟩
    · exact .inl h0
    · exact .inr ⟨h1, by rw [hnn]; exact h2⟩

/-- The result's tag `-1` after the three stores of an `Err` return: `Post`'s `none` branch. -/
theorem err_post {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs r' : Reg → Word}
    {m M : MachineState} {v1 v2 : Word} (hrun : Run0 t claim eqs regs = none)
    (hs : (regs .x10).toNat + 24 < 2 ^ 64) :
    PostS env t claim eqs regs m r'
      (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64)
        v2) := by
  dsimp only [Run0] at hrun
  rw [postS, Sumcheck.Post, hrun]
  simp only [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero]
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq]

/-- **`Ok((point, claim))` in the result after the five final stores**: the point a fresh vector, the claim's
    limbs, the transcript at the run's last state. -/
theorem fin_post {env : Env} {ret top : Word} {t : Model.TState} {claim : E} {eqs : List (Option E)}
    {regs r' R : Reg → Word} {m M : MachineState} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hH : Hdr env top M (regs .x16)) (hF : FW env t claim eqs regs m top R M) :
    PostS env t claim eqs regs m r'
      (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709551464#64))).setMem (regs .x10 + 8#64)
        (M.getMem (top + 18446744073709551472#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709551480#64))).setMem (regs .x10 + 24#64) (R .x22)).setMem
        (regs .x10 + 32#64) (R .x21)) := by
  obtain ⟨pts, cl, tn, hrun, hlen, h22, h21, hT, hpf, hE, hfr⟩ := hF
  obtain ⟨⟨hb, hcap, hl⟩, hlen'⟩ := hH
  have hlay := env.layout
  have hwS := hC.wS
  have hlS := hwS.lt
  have hoS := hC.oS
  have hta : top.toNat ≤ (regs .x10).toNat := by have := hS.2.1.2.1.1; rwa [h2] at this
  have hnx := hB.1.1.2.1
  have hnx' : (env.next M).toNat ≤ env.heapEnd.toNat := hnx
  have hfrV := Whir.RingCoefficientsW.post_of (xs := pts) (top := top) (m := m) (M := M)
    (hwS.sub (Nat.le_refl _) (by omega))
    ⟨hoS.1.imp (fun h => by omega) id, by have := hoS.2; omega⟩ (by omega) hb hcap hl
    (by rcases hfr with h | h; exacts [.inl h, .inr h]) hnx hE (by rw [hlen', hlen])
  dsimp only [Run0] at hrun
  rw [postS, Sumcheck.Post, hrun]
  simp only [Layouts.VecEE.f0, Layouts.VecEE.f1, BitVec.add_zero]
  have e : ∀ k : Nat, k ≤ 32 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  refine ⟨fresh_keep hfrV hta (by omega) (by omega) ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Tactic.next_setMem (hwS.ne_next_add (o := 16) (by omega)), Tactic.next_setMem (hwS.ne_next_add (o := 8)
      (by omega)), Tactic.next_setMem (hwS.ne_next (Nat.le_refl _) (by omega))]
    exact hnx
  · simp only [Layouts.E.c0, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e 24 (by omega), e 32 (by omega)]; omega)),
      MachineState.getMem_setMem_eq, h22]
  · simp only [Layouts.E.c1]
    rw [show regs .x10 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = regs .x10 + 32#64 by rw [BitVec.add_assoc]; rfl,
      MachineState.getMem_setMem_eq, h21]
  · have hapT := hC.apST
    have hapP := hC.apSP
    unfold Apart at hapT hapP
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hapT hapP
    have hk : ∀ (N : MachineState) (c v : Word) (b : Word) (n : Nat), (regs .x10).toNat ≤ c.toNat →
        c.toNat < (regs .x10).toNat + 40 → ((regs .x10).toNat + 40 ≤ b.toNat ∨ b.toNat + n ≤ (regs .x10).toNat) →
        Keeps N (N.setMem c v) b n := fun N c v b n h1 h2 h3 => Keeps.setMem fun h => by unfold InRange at h; omega
    have k5 : ∀ (b : Word) (n : Nat), ((regs .x10).toNat + 40 ≤ b.toNat ∨ b.toNat + n ≤ (regs .x10).toNat) →
        Keeps M (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709551464#64))).setMem (regs .x10 + 8#64)
          (M.getMem (top + 18446744073709551472#64))).setMem (regs .x10 + 16#64)
          (M.getMem (top + 18446744073709551480#64))).setMem (regs .x10 + 24#64) (R .x22)).setMem
          (regs .x10 + 32#64) (R .x21)) b n := fun b n hb =>
      ((((hk _ _ _ b n (Nat.le_refl _) (by omega) hb).trans
        (hk _ _ _ b n (by rw [e 8 (by omega)]; omega) (by rw [e 8 (by omega)]; omega) hb)).trans
        (hk _ _ _ b n (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega)]; omega) hb)).trans
        (hk _ _ _ b n (by rw [e 24 (by omega)]; omega) (by rw [e 24 (by omega)]; omega) hb)).trans
        (hk _ _ _ b n (by rw [e 32 (by omega)]; omega) (by rw [e 32 (by omega)]; omega) hb)
    have h328 := hB.2.2.2.1
    refine hT.keep hS.2.1.1.2 (k5 _ _ (by omega)) (k5 _ _ ?_) ⟨?_, fun b hb => ?_⟩
    · show _ ∨ _
      have : M.getMem (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.proof) = m.getMem (regs .x11 + 328#64) := h328
      rw [this]; omega
    · rw [Tactic.next_setMem (hwS.ne_next_add (o := 32) (by omega)), Tactic.next_setMem (hwS.ne_next_add (o := 24)
        (by omega)), Tactic.next_setMem (hwS.ne_next_add (o := 16) (by omega)),
        Tactic.next_setMem (hwS.ne_next_add (o := 8) (by omega)), Tactic.next_setMem (hwS.ne_next (Nat.le_refl _)
        (by omega))]
    · refine k5 b 1 (.inr (by omega)) b ⟨Nat.le_refl _, by omega⟩

/-- `[]` read anywhere. -/
theorem elist_nil {M : MachineState} (q : Word) : EListAt M q (([] : List E).map Model.limbs) :=
  ⟨by simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact q.isLt,
    fun k hk => absurd hk (by simp)⟩

set_option rv_sym.heap true in
/-- From the prologue (instruction 17): no rounds (the run `Ok` of the empty point, the claim and `t`, to the final
    stores, 82), or the challenges' buffer and the loop's head at round `0` (54). -/
theorem ent_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 160 + needA ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInv env ret top regs m R M ∧ FW env t claim eqs regs m top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, LInv env ret top regs m 0 R M ∧ LW env t claim eqs regs 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ERegs top regs R ∧ BaseM env ret top regs m M) ∧ (R .x14 = regs .x14 ∧
      R .x21 = (Model.limbs claim).2 ∧ R .x22 = (Model.limbs claim).1 ∧ TranscriptAt env M (regs .x11) t) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, h14, h21, h22, hT⟩
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hlim0 : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.2.1.1.1; rwa [h2] at this
  have hY : True → _ := fun _ => hT
  clear hT
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [164, 108] with [hL, hlim] using [hac]
  · have hB := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551464#64) (v := 0#64) hB hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551472#64) (v := 8#64) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551480#64) (v := 0#64) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hl0 : eqs.length = 0 := by rw [← n_eq hS, hc]; rfl
    refine hfin _ _ ⟨⟨rfl, b3, ?_⟩, [], claim, t, by rw [Run0, rest_zero, rest_end (by omega)], by rw [hc]; rfl,
      by rf_simp; exact h22, by rf_simp; exact h21,
      tr_re hS h2 (by omega) b3 (hY trivial) rfl ((keeps_below (by tn)).trans ((keeps_below (by tn)).trans
        (keeps_below (by tn)))), rfl, elist_nil _, .inl ?_⟩
    · simp (disch := decide) only [Hdr, getMem_setMem_off, MachineState.getMem_setMem_eq]
      exact ⟨⟨Or.inl rfl, by decide, Nat.le_refl _⟩, hc.symm⟩
    · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · rw [SumcheckT.shl4 (n_small hC hc).1]
    have := (n_small hC hc).1
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · have hB := hX.down
    obtain ⟨hns, -, -⟩ := n_small hC hc_1
    have h16 := SumcheckT.shl4 hns
    obtain ⟨b0, -⟩ := base_none hB hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
    have hn1 := hret1_14.1
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551464#64) (v := regs .x16) b0 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551472#64) (v := r1 .x10) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551480#64) (v := 0#64) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hpos : 0 < (regs .x16).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x16).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hc_1
      · exact h
    have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
    have hkT : Keeps M m1 (regs .x11) Layouts.Transcript.byteSize :=
      Env.Frame.keeps_above hret1_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun _ _ h => h
    refine hloop _ _ ⟨⟨⟨rfl, rfl, ?_, rfl, rfl, bytes24 hns, rfl⟩, b3, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, [], claim, t, by rw [Run0, rest_zero], rfl, ?_, ?_,
      tr_re hS h2 (by omega) b3 (hY trivial) rfl (hkT.trans ((keeps_below (by tn)).trans ((keeps_below (by tn)).trans
        (keeps_below (by tn))))), rfl, elist_nil _⟩
    · simp [Tactic.rf]
    all_goals try (simp (disch := decide) only [Tactic.rf, getMem_setMem_off, MachineState.getMem_setMem_eq]; done)
    all_goals simp only [Tactic.rf]
    · omega
    · rw [n3, n2, n1]; omega
    · exact hret1_17
    · exact h14
    · exact h22
    · exact h21

set_option rv_sym.heap true in
/-- The challenge pushed after the point (instructions 37 to 42), `poly_eval` of the round polynomial at it (48), the
    claim its value, then the branch on the factors left: none (the run's result, to the final stores, 82) or the
    next round (54). -/
theorem push_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hns : 24 * (regs .x16).toNat ≤ 0xc0000000) (hS : Sumcheck.PreS env t claim eqs regs m)
    (h2 : regs .x2 = top) {j : Nat}
    (hfin : ∀ R M, FInv env ret top regs m R M ∧ FW env t claim eqs regs m top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, LInv env ret top regs m (j + 1) R M ∧ LW env t claim eqs regs (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m j R M ∧ SW env t claim eqs regs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, c, hb, hl⟩, h18', pts, poly, t1, hrun, hlen, hT, hpf, hE, hP, hPl,
    hPf, h23, h24⟩
  have hpeW := peW hpe poly t1.sponge.sample.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next m).toNat := hW.next_ge
  obtain ⟨hk1, hk2, hk3⟩ := hK
  have h160 : 160 ≤ top.toNat := by omega
  have hlim0 : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.2.1.1.1; rwa [h2] at this
  have hjl : j < eqs.length := n_eq hS ▸ hj
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  have hbh : (R .x20).toNat + 16 * (regs .x16).toNat ≤ env.heapEnd.toNat := le_trans hk2 hnM
  have e16 : (R .x20 + BitVec.ofNat 64 (16 * j)).toNat = (R .x20).toNat + 16 * j := toNat_add_ofNat (by omega)
  obtain ⟨b3, n3, r8, r10, r18⟩ := push_mem (v0 := R .x23) (v1 := R .x24) (w := BitVec.ofNat 64 j + 1#64)
    hB hC.tO hlim0 hnx hk1 hk2 hj
  have hE3 : EListAt (PushStores M top (R .x20) j (R .x23) (R .x24) (BitVec.ofNat 64 j + 1#64)) (R .x20)
      ((pts ++ [t1.sponge.sample.1]).map Model.limbs) := by
    have := elist_push (ch := t1.sponge.sample.1) (v0 := R .x23) (v1 := R .x24) hE (by rw [hlen]; omega) h23 h24
    rw [hlen] at this
    refine this.keep (Keeps.setMem fun h => ?_)
    unfold InRange at h
    rw [show (top + 18446744073709551480#64).toNat = top.toNat - 136 by tn] at h
    simp only [List.length_map, List.length_append, List.length_singleton, Layouts.E.byteSize] at h
    have := env.layout
    omega
  have hP3 : EListAt (PushStores M top (R .x20) j (R .x23) (R .x24) (BitVec.ofNat 64 j + 1#64)) (R .x22)
      (poly.map Model.limbs) := by
    refine hP.keep (push_keep hlim0 hbh hj ?_)
    simp only [List.length_map, Layouts.E.byteSize]
    rcases hPf with h0 | ⟨h1, h2⟩
    · exact .inl (by simp [h0])
    · unfold Env.Live at h2; exact .inr (.inl ⟨h1, by omega⟩)
  have hT3 := tr_re hS h2 (by omega) b3 hT hpf (push_keep hlim0 hbh hj (.inr (.inr hta)))
  have hY : True → _ := fun _ => And.intro hrun (And.intro hlen (And.intro hpf (And.intro hE3 (And.intro hP3 hT3))))
  clear hrun hlen hpf hE hP hT hE3 hP3 hT3
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro h10 (And.intro h18 (And.intro hb hl)))))
  clear h8 h10 h18 hb hl hB
  rv_symT hp stop [164, 108] with [hL, hlim] using [hpeW]
  · exact Multilinear.OwnSliceT.OwnSlice.of_bufT (hX.down.2.2.2.2.1.mono (by rw [n3])) hX.down.2.2.2.2.2
      (by rw [n3]; exact hnM)
  · obtain ⟨-, -, -, -, hP3, -⟩ := hY trivial
    rw [peS]
    rf_simp
    exact ⟨⟨by rw [List.length_map]; exact hPl, hP3⟩, h23, h24⟩
  all_goals
    obtain ⟨hB, h8, h10, h18, hb, hl⟩ := hX.down
    obtain ⟨hrun, hlen, hpf, hE3, -, hT3⟩ := hY trivial
    obtain ⟨b4, rd4⟩ := base_none b3 hlim hret1_14 (by assumption) hret1_15 keep1_1 keep1_2
    have hn4 := hret1_14.1
    rw [n3] at hn4
    have hj1 : (BitVec.ofNat 64 j + 1#64) = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add j 1).symm
    rw [left_step hj] at hc
    have hq := hret1_16
    rw [peQ] at hq
    have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
    have hT4 := tr_re hS h2 (by omega) b4 hT3 hpf
      (Env.Frame.keeps_above hret1_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun _ _ h => h)
    have hE4 := elist_call hret1_14 (fun _ h => h.elim) hE3 (Or.inr (by
      simp only [List.length_map, List.length_append, List.length_singleton, hlen]
      rw [n3]; omega))
    obtain ⟨e8, e10, e18⟩ := rd_hdr h160 rd4
  · have hjn := left_zero hns hc
    refine hfin _ _ ⟨⟨rfl, b4, hdr_full (e8.trans (r8.trans h8)) (e10.trans (r10.trans h10))
      (e18.trans (r18.trans hj1)) hjn hj hns (le_trans hge hk1) (le_trans hk2 hn4) hk3⟩,
      pts ++ [t1.sponge.sample.1], Model.polyEvalRust poly t1.sponge.sample.1,
      { t1 with sponge := t1.sponge.sample.2 }, by rw [hrun, rest_end (by have := n_eq hS; omega)],
      by simp only [List.length_append, List.length_singleton, hlen]; omega,
      by rf_simp; exact hq.1, by rf_simp; exact hq.2, hT4, hpf, by rw [e10.trans (r10.trans h10)]; exact hE4,
      .inr (by rw [e10.trans (r10.trans h10)]; exact hk1)⟩
  · refine hloop _ _ ⟨⟨⟨rfl, rfl, ?_, ofNat_step, hj1, left_step hj, rfl⟩, b4, left_ne hc,
      e8.trans (r8.trans h8), e10.trans (r10.trans h10), e18.trans (r18.trans hj1), hk1, le_trans hk2 hn4, hk3⟩,
      by rf_simp; exact h18', pts ++ [t1.sponge.sample.1], Model.polyEvalRust poly t1.sponge.sample.1,
      { t1 with sponge := t1.sponge.sample.2 }, hrun, by simp [hlen], by rf_simp; exact hq.1, by rf_simp; exact hq.2,
      hT4, hpf, hE4⟩
    show regs .x15 + BitVec.ofNat 64 (24 * j) + 24#64 = _
    rw [BitVec.add_assoc, ofNat_step]

set_option rv_sym.heap true in
/-- `Err` of the round polynomial into the result (instruction 92), the return, where the run fails. -/
theorem err_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t claim eqs) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M) ∧ Run0 t claim eqs regs = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hrun⟩
  have hX : True → ∀ r' v1 v2, PostS env t claim eqs regs m r'
      (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) :=
    fun _ _ _ _ => err_post hrun (by have := hC.wS.lt; omega)
  clear hrun
  have hM := hB.1
  have hsT := hB.2.1.1
  have h0 := hB.2.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    rw [h0]
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 40 → Out regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hS := NextScalarsT.sret_spongeT (v0 := 18446744073709551615#64) (v1 := R .x22) (v2 := R .x21)
      (hwS.sub (Nat.le_refl _) (by omega)) hsT (apart24 hC.apST) hlT
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact hS.2.2.1
  · exact hS.2.2.2
  · exact fun h => absurd MachineState.getMem_setMem_eq h
  · exact hX trivial _ _ _

set_option rv_sym.heap true in
/-- `Ok((point, claim))` into the result (instruction 82), the return. -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eqs : List (Option E)}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t claim eqs) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M ∧ FW env t claim eqs regs m top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hH⟩, hF⟩
  have hX : True → ∀ r', PostS env t claim eqs regs m r'
      (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709551464#64))).setMem (regs .x10 + 8#64)
        (M.getMem (top + 18446744073709551472#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709551480#64))).setMem (regs .x10 + 24#64) (R .x22)).setMem
        (regs .x10 + 32#64) (R .x21)) := fun _ _ => fin_post hS h2 hC (by omega) hB hH hF
  clear hF
  obtain ⟨⟨hb, hcap, hl⟩, hlen⟩ := hH
  have hM := hB.1
  have hsT := hB.2.1.1
  have h0 := hB.2.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    rw [h0]
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 40 → Out regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hF := SumcheckT.fin_mem (v := R .x22) (w := R .x21) hwS haS hsT hC.apST hlT hb hcap hl
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0)
      (o 8 (by omega)) (n 8 (by omega))) (o 16 (by omega)) (n 16 (by omega))) (o 24 (by omega)) (n 24 (by omega)))
      (o 32 (by omega)) (n 32 (by omega))
  · exact hF.1.2.2.1
  · exact hF.1.2.2.2
  · exact fun _ => ⟨hF.2.1, MachineState.getMem_setMem_eq.trans hlen⟩
  · exact hX trivial _

end Rv64mc.Proof.Transcript.SumcheckW
