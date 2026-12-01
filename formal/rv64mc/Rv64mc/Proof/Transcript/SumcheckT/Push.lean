/-
  Rv64mc.Proof.Transcript.SumcheckT.Push

  The last parts of `verifier::transcript::sumcheck`'s total proof (`SumcheckT`): the challenge's push with the
  claim's update (`push_ok`, the stores by `push_mem`), the error's return (`err_ok`), the final stores and return
  (`fin_ok`, by `fin_mem`).

  ## Main definitions

  * `PushStores`, `PostK`

  ## Main results

  * `ofNat_step`, `left_step`, `push_mem`, `push_ok`, `apart24`, `fin_mem`, `err_ok`, `fin_ok`
-/

import Rv64mc.Proof.Transcript.SumcheckT.Parts

namespace Rv64mc.Proof.Transcript.SumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV Blk)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `k j + k` is `k (j + 1)`. -/
theorem ofNat_step {k j : Nat} : BitVec.ofNat 64 (k * j) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k * (j + 1)) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ]

/-- The `eq_factors`' bytes left, one round on. -/
theorem left_step {n j : Nat} (hj : j < n) :
    BitVec.ofNat 64 (24 * (n - j)) + 18446744073709551592#64 = BitVec.ofNat 64 (24 * (n - (j + 1))) := by
  rw [show 24 * (n - j) = 24 * (n - (j + 1)) + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 24 + 18446744073709551592#64 = 0#64 from by decide, BitVec.add_zero]

/-- The stores of a push: the challenge's two words into the buffer at `16 j`, the length `w` into the frame. -/
abbrev PushStores (M : MachineState) (top b : Word) (j : Nat) (v0 v1 w : Word) : MachineState :=
  ((M.setMem (b + BitVec.ofNat 64 (16 * j)) v0).setMem (b + BitVec.ofNat 64 (16 * j) + 8#64) v1).setMem
    (top + 18446744073709551480#64) w

/-- **A push's stores** keep `BaseM` and `NEXT`, and the challenges' capacity and pointer in the frame. -/
theorem push_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {b v0 v1 w : Word}
    {j n : Nat} (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hk1 : (env.next m).toNat ≤ b.toNat) (hk2 : b.toNat + 16 * n ≤ (env.next M).toNat) (hj : j < n) :
    BaseM env ret top regs m (PushStores M top b j v0 v1 w) ∧ env.next (PushStores M top b j v0 v1 w) = env.next M ∧
      (PushStores M top b j v0 v1 w).getMem (top + 18446744073709551464#64) =
        M.getMem (top + 18446744073709551464#64) ∧
      (PushStores M top b j v0 v1 w).getMem (top + 18446744073709551472#64) =
        M.getMem (top + 18446744073709551472#64) ∧
      (PushStores M top b j v0 v1 w).getMem (top + 18446744073709551480#64) = w := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hl := (env.next M).isLt
  have e0 : (b + BitVec.ofNat 64 (16 * j)).toNat = b.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (b + BitVec.ofNat 64 (16 * j) + 8#64).toNat = b.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega), e0]
  obtain ⟨f1, n1⟩ := base_fresh (a := b + BitVec.ofNat 64 (16 * j)) (v := v0) hB hO hlim (by omega) (by omega)
  obtain ⟨f2, n2⟩ := base_fresh (a := b + BitVec.ofNat 64 (16 * j) + 8#64) (v := v1) f1 hO hlim (by omega)
    (by rw [n1]; omega)
  obtain ⟨f3, n3⟩ := base_slot (a := top + 18446744073709551480#64) (v := w) f2 hO hlim hnx (by tn) (by tn)
  have ne : ∀ c : Word, 2 ^ 64 - 160 ≤ c.toNat → c.toNat < 2 ^ 64 - 104 →
      ∀ x : Word, x.toNat + 8 ≤ env.heapEnd.toNat → top + c ≠ x := fun c h1 h2 x hx =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  refine ⟨f3, n3.trans (n2.trans n1), ?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [PushStores, getMem_setMem_off (by decide), MachineState.getMem_setMem_ne
      (ne _ (by decide) (by decide) _ (by omega)), MachineState.getMem_setMem_ne
      (ne _ (by decide) (by decide) _ (by omega))]
  · rw [PushStores, getMem_setMem_off (by decide), MachineState.getMem_setMem_ne
      (ne _ (by decide) (by decide) _ (by omega)), MachineState.getMem_setMem_ne
      (ne _ (by decide) (by decide) _ (by omega))]

/-- No `eq_factors` left: the last round was done. -/
theorem left_zero {n j : Nat} (hn : 24 * n ≤ 0xc0000000) (h : BitVec.ofNat 64 (24 * (n - (j + 1))) = 0#64) :
    n ≤ j + 1 := by
  have hl : 24 * (n - (j + 1)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) (by norm_num : (0xc0000000 : Nat) < 2 ^ 64)
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h0] at this
  omega

/-- Some `eq_factors` left: a round remains. -/
theorem left_ne {n j : Nat} (h : ¬ BitVec.ofNat 64 (24 * (n - (j + 1))) = 0#64) : j + 1 < n := by
  refine Nat.lt_of_not_le fun hle => h ?_
  rw [Nat.sub_eq_zero_of_le hle]

/-- The challenges' header's three words in the frame read through a call that keeps the frame below
    `top - 128`. -/
theorem rd_hdr {X M : MachineState} {top : Word} (h : 160 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 160 ≤ a.toNat → a.toNat < top.toNat - 128 → X.getMem a = M.getMem a) :
    X.getMem (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) ∧
      X.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64) ∧
      X.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) :=
  ⟨rd _ (by tn) (by tn), rd _ (by tn) (by tn), rd _ (by tn) (by tn)⟩

/-- The challenges' header after the last push: `(a6, b, a6)` over a buffer of `a6` elements. -/
theorem hdr_full {env : Env} {X : MachineState} {top b nW : Word} {j : Nat}
    (h8 : X.getMem (top + 18446744073709551464#64) = nW) (h10 : X.getMem (top + 18446744073709551472#64) = b)
    (h18 : X.getMem (top + 18446744073709551480#64) = BitVec.ofNat 64 (j + 1)) (hjn : nW.toNat ≤ j + 1)
    (hj : j < nW.toNat) (hns : 24 * nW.toNat ≤ 0xc0000000) (hk1 : 268435456 ≤ b.toNat)
    (hlive : b.toNat + 16 * nW.toNat ≤ (env.next X).toNat) (hk3 : b.toNat % 8 = 0) : Hdr env top X nW := by
  have e : BitVec.ofNat 64 (j + 1) = nW := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : j + 1 ≤ nW.toNat) nW.isLt)]; omega)
  rw [Hdr, h8, h10, h18, e]
  exact ⟨⟨.inr ⟨hk1, by unfold Env.Live; omega, hk3⟩, by omega, Nat.le_refl _⟩, rfl⟩

set_option rv_sym.heap true in
/-- The challenge pushed (instructions 37 to 42: into the buffer at `16 j`, the length `j + 1` into the frame),
    `poly_eval` of the round polynomial at it (48), then the branch on the `eq_factors` left: none (to the final
    stores, 82) or the next round (54). -/
theorem push_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hns : 24 * (regs .x16).toNat ≤ 0xc0000000) {j : Nat}
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, LInv env ret top regs m (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, c, hb, hl⟩
  have hpe' := Multilinear.PolyEvalSafeT.polySafe hpe
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next m).toNat := hW.next_ge
  obtain ⟨hk1, hk2, hk3⟩ := hK
  have h160 : 160 ≤ top.toNat := by omega
  have e16 : (R .x20 + BitVec.ofNat 64 (16 * j)).toNat = (R .x20).toNat + 16 * j := toNat_add_ofNat (by omega)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro h10 (And.intro h18 (And.intro hb hl)))))
  clear h8 h10 h18 hb hl hB
  rv_symT hp stop [164, 108] with [hL, hlim] using [hpe']
  all_goals
    obtain ⟨hB, h8, h10, h18, hb, hl⟩ := hX.down
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
    obtain ⟨b3, n3, r8, r10, r18⟩ := push_mem (v0 := R .x23) (v1 := R .x24) (w := BitVec.ofNat 64 j + 1#64)
      hB hC.tO hlim hnx hk1 hk2 hj
  · exact Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono (by rw [n3])) hl (by rw [n3]; exact hnM)
  all_goals
    obtain ⟨b4, rd4⟩ := base_none b3 hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
    have hn4 := hret1_14.1
    rw [n3] at hn4
    have hj1 : (BitVec.ofNat 64 j + 1#64) = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add j 1).symm
    rw [left_step hj] at hc
  · obtain ⟨e8, e10, e18⟩ := rd_hdr h160 rd4
    refine hfin _ _ ⟨rfl, b4, hdr_full (e8.trans (r8.trans h8)) (e10.trans (r10.trans h10))
      (e18.trans (r18.trans hj1)) (left_zero hns hc) hj hns (le_trans hge hk1) (le_trans hk2 hn4) hk3⟩
  · obtain ⟨e8, e10, e18⟩ := rd_hdr h160 rd4
    refine hloop _ _ ⟨⟨rfl, rfl, ?_, ofNat_step, hj1, left_step hj, rfl⟩, b4, left_ne hc,
      e8.trans (r8.trans h8), e10.trans (r10.trans h10), e18.trans (r18.trans hj1), hk1, le_trans hk2 hn4, hk3⟩
    show regs .x15 + BitVec.ofNat 64 (24 * j) + 24#64 = _
    rw [BitVec.add_assoc, ofNat_step]

/-- What `sumcheck` returns, from which `PostT` follows with the frame: the sponge `SpongeT`, and, unless the result
    holds `Err` (the niche `-1`), the challenges a vector of `a6` elements. -/
def PostK (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x11) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
      VecT env m' (regs .x10) 16 ∧ vecLen m' (regs .x10) = regs .x16)

/-- The result's first 24 bytes apart from the transcript. -/
theorem apart24 {a T : Word} (h : Apart a 40 T Layouts.Transcript.byteSize) :
    Apart a Layouts.ResultVecE.byteSize T Layouts.Transcript.byteSize := by
  unfold Apart at h ⊢
  simp only [Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize] at h ⊢
  omega

/-- The five stores of `Ok((challenges, claim))` into the result: the sponge kept, the challenges a vector. -/
theorem fin_mem {env : Env} {M : MachineState} {a T c q l v w : Word} (hw : InWin env a 40) (ha : a.toNat % 8 = 0)
    (hT : SpongeT env M T) (hap : Apart a 40 T Layouts.Transcript.byteSize) (hlT : T.toNat + 360 < 2 ^ 64)
    (hb : BufT env M c q 16) (hc : c.toNat * 16 < 2 ^ 63) (hl : l.toNat ≤ c.toNat) :
    SpongeT env (((((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l).setMem (a + 24#64) v).setMem
      (a + 32#64) w) T ∧
    VecT env (((((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l).setMem (a + 24#64) v).setMem
      (a + 32#64) w) a 16 ∧
    vecLen (((((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l).setMem (a + 24#64) v).setMem
      (a + 32#64) w) a = l := by
  have hlt := hw.lt
  have hw24 : InWin env a 24 := hw.sub (Nat.le_refl _) (by omega)
  have S3 := NextScalarsT.sret_spongeT (v0 := c) (v1 := q) (v2 := l) hw24 hT (apart24 hap) hlT
  have V3 := NextScalarsT.vecT_stores hw24 ha hb hc hl
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e : ∀ k : Nat, k ≤ 32 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have e24 := e 24 (by omega)
  have e32 := e 32 (by omega)
  have e320 : (T + 320#64).toNat = T.toNat + 320 := toNat_add_ofNat (by omega)
  refine ⟨spongeT_of_get S3 ?_ ?_, Layout.FormReprT.vecT_keep V3 ?_ fun b h1 h2 => ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e32]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega))]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e32, e320]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24, e320]; omega))]
  · rw [Tactic.next_setMem (hw.ne_next_add (o := 32) (by omega)),
      Tactic.next_setMem (hw.ne_next_add (o := 24) (by omega))]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e32]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega))]
  · simp only [vecLen, Layouts.Vec.len]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e32, e 16 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24, e 16 (by omega)]; omega))]
    exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- `Err` of the round polynomial into the result (instruction 92), the return. -/
theorem err_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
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

set_option rv_sym.heap true in
/-- `Ok((challenges, claim))` into the result (instruction 82), the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, ⟨hb, hcap, hl⟩, hlen⟩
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
    have hF := fin_mem (v := R .x22) (w := R .x21) hwS haS hsT hC.apST hlT hb hcap hl
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0)
      (o 8 (by omega)) (n 8 (by omega))) (o 16 (by omega)) (n 16 (by omega))) (o 24 (by omega)) (n 24 (by omega)))
      (o 32 (by omega)) (n 32 (by omega))
  · exact hF.1.2.2.1
  · exact hF.1.2.2.2
  · exact fun _ => ⟨hF.2.1, MachineState.getMem_setMem_eq.trans hlen⟩

end Rv64mc.Proof.Transcript.SumcheckT
