/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Weights

  The weights of `verify_keccak`'s first claim with no abort (labels 114 to 162, `VerifyKeccakT.Weights`'s parts):
  `alloc(0x6400)` (its null branch refuted: under `Fits`, `alloc` returns a block at or above `NEXT`), the header
  `(0x640, block, 0)` and `reserve(0x640)` (`rs_sealedB`, no growth), then the loop over `j < 0x640` (`wl_loopB`;
  the lanes' bounds check refuted: `j >> 6 ≤ 24 < 32`, the lanes' length). Each invariant is `VerifyKeccakT`'s with
  `XK` and the lengths the later parts read (`WL`: the segment's `1`, the point's `n`, the lanes' `32`).

  ## Main definitions

  * `RsPreB`, `RsPostB`, `WL`, `LInvB`, `W162B`

  ## Main results

  * `rs_sealedB`, `wl_store`, `pa_okB`, `wl_loopB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Entry
import Rv64mc.Proof.Keccak.VerifyKeccakT.Last

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT (Ctx BaseM I114 RsPre RsPost LInv W162 WMem F2 frs slot_eq base_post
  sponge_keep fkeep_of vecT_of VecOk vecOk_of bs_slot base_none rd_hi fr_hi rd_fr fr_le wmem_st wmem_none wmem_keep
  next_slot rd_set)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A literal side condition on word offsets. -/
local macro "lit" : tactic => `(tactic| (simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `reserve`'s arguments with no abort, sealed: `RsPre`, the heap holding its budget. -/
@[irreducible] def RsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  RsPre env ret top regs m r M' ∧ (env.next M').toNat + bRs ≤ env.heapEnd.toNat

/-- After `reserve` with no abort, sealed: `RsPost`, `NEXT` within its budget, the tag kept. -/
@[irreducible] def RsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  RsPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bRs ∧
    m'.getMem (regs .x11) = M'.getMem (regs .x11)

/-- **`reserve`'s no-abort contract at its call**, from `RsPreB` to `RsPostB`. -/
theorem rs_sealedB {p : Lprog (Op Reg) Reg} {j needR : Nat}
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p j needR) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needR (RsPreB env ret top regs m) (RsPostB env ret top regs m) GrowOut := by
  have hO := hC.tO
  have hsl : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by tn
  have ec : rvCapAt (top + 18446744073709550448#64) = top + 18446744073709550448#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709550448#64) = top + 18446744073709550456#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709550448#64 + 16#64 = top + 18446744073709550464#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709550448#64 + 8#64 = top + 18446744073709550456#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPreB at hcp
    obtain ⟨hcp, hfit⟩ := hcp
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, hb, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 24) (by omega)
      (by omega)
    unfold Runtime.ReserveB.ReservePreB ReservePre GrowPre Fits Runtime.ReserveB.reserveBudget
    rw [e2, e10, e11, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have own16 : env.Owned M' (top + 18446744073709549072#64) (top + 18446744073709550448#64) 16 :=
      ⟨ho.1.imp (fun h => by omega) id, by have := ho.2; omega⟩
    have hvt := vecT_of hw (by rw [hsl]; omega) h0 (by rw [ep8]) (by rw [el, h16])
      (⟨hb, by decide, by decide⟩ : VecOk env M' _ _ _)
    rw [h24, h16']
    refine ⟨⟨ho, ⟨own16, by decide, by decide, by decide, ?_, by decide⟩, by decide⟩, hvt, by decide, ?_⟩
    · rcases hb with hb | hb
      · exact .inl hb
      · exact .inr hb.2.1
    · unfold bRs at hfit
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPreB at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RsPostB RsPost
    obtain ⟨⟨⟨-, hkp, -⟩, -⟩, hN⟩ := hP
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    unfold Runtime.ReserveB.reserveBudget at hN
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hN
    obtain ⟨k1, k2⟩ := hkp (by decide)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have ho : ∀ a, GrowOut r M' a → top.toNat - 1168 ≤ a.toNat ∧ a.toNat < top.toNat - 1152 := fun a h => by
      unfold GrowOut at h
      rw [e10, ec, ep] at h
      rcases h with h | h <;> rw [h]
      · rw [hsl]; omega
      · have : (top + 18446744073709550456#64).toNat = top.toNat - 1160 := by tn
        rw [this]; omega
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => .inl ⟨by have := ho a h; omega, by have := ho a h; omega⟩)
      (sponge_keep hB hlim (fun a h1 h2 => ?_) fun a h => ⟨by have := ho a h; omega, by have := ho a h; omega⟩),
      fkeep_of (lo := top.toNat - 1168) (hi := top.toNat - 1152) hO hB hlim hf (fun a h => .inl (ho a h)), ?_, k2⟩,
      ?_, tag_call hC hB hlim hf fun a h => ⟨by have := ho a h; omega, by have := ho a h; omega⟩⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · rw [k1, h0]
    · unfold bRs
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN
      omega

/-- The lengths the weights' parts carry: the segment's `1` (`sp + 0x60`), the point's `n` (`sp + 0x78`), the
    lanes' `32` (`sp + 0x90`). -/
def WL (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709549168#64)).toNat = 1 ∧
    (M.getMem (top + 18446744073709549192#64)).toNat = nK regs ∧
    (M.getMem (top + 18446744073709549216#64)).toNat = 32

/-- `WL` kept by a memory reading the three words as before. -/
theorem wl_keep {X : MachineState} (h : WL top regs M)
    (hk : ∀ c : Word, c = 18446744073709549168#64 ∨ c = 18446744073709549192#64 ∨ c = 18446744073709549216#64 →
      X.getMem (top + c) = M.getMem (top + c)) : WL top regs X :=
  ⟨by rw [hk _ (.inl rfl)]; exact h.1, by rw [hk _ (.inr (.inl rfl))]; exact h.2.1,
    by rw [hk _ (.inr (.inr rfl))]; exact h.2.2⟩

/-- The loop's head with `j` products stored: `LInv`, `XK` within `kF`, `WL`. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m q j R M ∧ XK env regs m (kF (nK regs)) M ∧ WL top regs M

/-- After the weights' loop (label 162): `W162`, `XK` within `kF`, `WL`, the weights' `1600` (`s5`). -/
def W162B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  W162 env ret top regs m R M ∧ XK env regs m (kF (nK regs)) M ∧ WL top regs M ∧ (R .x21).toNat = 1600

set_option rv_sym.heap true in
/-- **`alloc`, the header and `reserve` with no abort** (labels 114 to 140): to the loop's head with `j = 0`; the
    `alloc` null branch (to `handle_error`) refuted. -/
theorem pa_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 2544 + needA ≤ need) (hnH : 2544 + needH ≤ need)
    (hnR : 2544 + needR ≤ need) (hal : AlW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hL140 : ∀ q R M, LInvB env ret top regs m q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I114B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h4, hF, h48, v50, h8, h9, v68, v80, hB⟩, hX0, hl60, hl78, hl90⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hrs' := rs_sealedB (ret := ret) hrs hC hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 := ⟨h2, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hfk := fit_kH hCB
  have hxn := hX0.1
  obtain ⟨-, -, -, hkD, -⟩ := k_vals (nK regs) 0
  rw [hkD] at hxn
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h48 (And.intro v50 (And.intro h8 (And.intro h9
    (And.intro v68 (And.intro v80 (And.intro hX0 (And.intro hl60 (And.intro hl78 hl90)))))))))))
  clear hB hF h48 v50 v68 v80 h2 h19 h20 hX0 hl60 hl78 hl90
  rv_introT hR
  rv_symT hp stop [280] with [hL, hlim] using [hal, hhe, hrs']
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  all_goals
    have hn19 := hret1_19
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hn19
  · unfold RsPreB RsPre
    obtain ⟨b1, -⟩ := base_none hX.down.1 hlim hret1_14 hret1_20 hret1_15 keep1_1
    have hn1 := hret1_14.1
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, ?_, by bmf; exact b1⟩, ?_⟩
    · rdf
      refine .inr ⟨by omega, ?_, hret1_17⟩
      unfold Env.Live
      simp (disch := decide) only [next_slot hlim]
      simp only [BitVec.toNat_ofNat] at hret1_18 ⊢
      omega
    · simp (disch := decide) only [next_slot hlim]
      unfold bRs
      omega
  · obtain ⟨hB, hF, h48, v50, -, -, v68, v80, hX0, hl60, hl78, hl90⟩ := hX.down
    unfold RsPostB RsPost at hret3_16
    obtain ⟨⟨b3, f3, e0, e8⟩, hn3', hg3⟩ := hret3_16
    have hn1 := hret1_14.1
    have hn3 := hret3_14.1
    simp (disch := decide) only [next_slot hlim] at hn3 hn3'
    simp only [BitVec.toNat_ofNat] at hret1_18
    have hsl : ∀ c : Word, 18446744073709549072 ≤ c.toNat →
        (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := fun c hc => by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    have e70 : MachineState.getMem m3 (top + 18446744073709550464#64) = 0#64 := by
      rw [f3.hi (by rw [hsl _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [hsl _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [hsl _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega)]
      rdf
    have e68 : MachineState.getMem m3 (top + 18446744073709550456#64) = r1 .x10 := by rw [e8]; rdf
    have km3 : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        c.toNat ≠ 18446744073709549096 →
        MachineState.getMem (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) (top + c) =
        (((((MachineState.setMem m1 (top + 18446744073709549112#64) (R Reg.x9)).setMem
          (top + 18446744073709549120#64) (R Reg.x8)).setMem (top + 18446744073709550448#64) 1600#64).setMem
          (top + 18446744073709550456#64) (r1 Reg.x10)).setMem (top + 18446744073709550464#64) 0#64).getMem
          (top + c) := by
      intro c h1 h2 h5
      rw [rd_fr (d := 18446744073709549096#64) h1 (by decide) h5]
      exact f3.lo (by rw [hsl _ h1]; omega) (by rw [hsl _ h1]; omega) (by omega)
    have kM : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        c.toNat ≠ 18446744073709549112 → c.toNat ≠ 18446744073709549120 → c.toNat ≠ 18446744073709549096 →
        MachineState.getMem (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) (top + c) =
          M.getMem (top + c) := by
      intro c h1 h2 h3 h4 h5
      rw [km3 c h1 h2 h5, rd_fr (d := 18446744073709550464#64) h1 (by decide) (by lit),
        rd_fr (d := 18446744073709550456#64) h1 (by decide) (by lit),
        rd_fr (d := 18446744073709550448#64) h1 (by decide) (by lit),
        rd_fr (d := 18446744073709549120#64) h1 (by decide) h4,
        rd_fr (d := 18446744073709549112#64) h1 (by decide) h3, keep1_1 _ (fr_le hlim h1)]
    have hnf : (env.next M).toNat ≤
        (env.next (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have vk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 24 ≤ 18446744073709550448 →
        c.toNat + 24 ≤ 18446744073709549096 ∨ 18446744073709549128 ≤ c.toNat → VecT env M (top + c) 16 →
        VecT env (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) (top + c) 16 := by
      intro c h1 h2 h3 hv
      have := c.isLt
      refine VerifyLayerT.vec_keep3 hv hnf (kM c h1 (by omega) (by omega) (by omega) (by omega)) ?_ ?_
      · rw [BitVec.add_assoc]
        exact kM _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      · rw [BitVec.add_assoc]
        exact kM _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    have hg1 : m1.getMem (regs .x11) = M.getMem (regs .x11) := keep1_2 _ (tag_lt hC hB hlim)
    obtain ⟨f1, f2, f3', f4⟩ := hF
    rw [e70, e68]
    refine hL140 (r1 .x10) _ _ ⟨⟨rfl, rfl,
      (show 0#64 <<< 4 + r1 .x10 + 8#64 = r1 .x10 + BitVec.ofNat 64 (16 * 0 + 8) by simp), rfl, rfl, by rdf; rfl,
      by rdf; rfl, rfl, rfl, rfl, h4, by decide,
      ⟨(by bmf; exact b3), ⟨by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f1,
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f2,
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f3',
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f4⟩,
      by rw [kM _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h48,
      vk 18446744073709549152#64 (by decide) (by decide) (.inr (by decide)) v50, ?_, ?_,
      vk 18446744073709549176#64 (by decide) (by decide) (.inr (by decide)) v68,
      vk 18446744073709549200#64 (by decide) (by decide) (.inr (by decide)) v80⟩, by rdf, ?_, by omega, ?_, hret1_17⟩,
      ⟨?_, ?_⟩, wl_keep ⟨hl60, hl78, hl90⟩ fun c hc => ?_⟩
    · rw [km3 _ (by decide) (by decide) (by decide), kM _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      rdf; exact h8
    · rw [km3 _ (by decide) (by decide) (by decide), kM _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      rdf; exact h9
    · rdf; rw [e0]; rdf
    · simp (disch := decide) only [next_slot hlim]; omega
    · simp (disch := decide) only [next_slot hlim]
      obtain ⟨-, -, -, -, -, hkF, -⟩ := k_vals (nK regs) 0
      rw [hkF]
      unfold bRs at hn3'
      omega
    · rw [tag_store hC hB hlim (by decide), hg3]
      simp (disch := decide) only [tag_store hC hB hlim]
      rw [hg1]
      exact hX0.2
    · rcases hc with rfl | rfl | rfl <;> exact kM _ (by decide) (by decide) (by decide) (by decide) (by decide)

set_option rv_sym.heap true in
/-- **The weights' loop with no abort** (label 140), `j` of `0x640` products stored: the lanes' element `j >> 6`
    (its bounds check refuted: `j >> 6 ≤ 24` and the lanes hold `32`), two `base_mul`s, the product stored at
    `q + 16 j`, back to the head with `j + 1` or to label 162. The measure is `0x640 - j`. -/
theorem wl_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needP : Nat} (hnB : 2544 + needB ≤ need) (hnP : 2544 + needP ≤ need)
    (hbm : BmW env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (q : Word)
    (hex : ∀ R M, W162B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = 1600 ∧ LInvB env ret top regs m q j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI, hXK, hWL⟩ ih => ?_
  obtain ⟨h2, h8, h9, h11, h21, h22, h23, h24, h19, h20, h4, hj, hP, h18, h560, hq1, hq2, hq8⟩ := hI
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = 1600#64 ∧ R .x9 = q + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x11 = BitVec.ofNat 64 j ∧ R .x21 = BitVec.ofNat 64 j ∧ R .x24 = 1#64 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2, h8, h9, h11, h21, h24, h19, h20⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hb, hlc, -⟩ := vecOk_of hP.2.2.2.2.2.2.2
  have hlanes : (M.getMem (top + 18446744073709549216#64)).toNat = 0 ∨
      (0x10000000 ≤ (M.getMem (top + 18446744073709549208#64)).toNat ∧
        (M.getMem (top + 18446744073709549208#64)).toNat + 16 * (M.getMem (top + 18446744073709549216#64)).toNat ≤
          env.heapEnd.toNat ∧ (M.getMem (top + 18446744073709549208#64)).toNat % 8 = 0) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb hlc
    rcases hb with hb | ⟨b1, b2, b3⟩
    · left; omega
    · right; unfold Env.Live at b2; exact ⟨b1, by omega, b3⟩
  have h23n : (R .x23).toNat = 32 := by rw [h23]; exact hWL.2.2
  rw [← h22, ← h23] at hlanes
  have hsh : (BitVec.ofNat 64 j >>> 6).toNat = j / 64 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hsh4 : ((BitVec.ofNat 64 j >>> 6) <<< 4).toNat = 16 * (j / 64) := by
    rw [BitVec.toNat_shiftLeft, hsh, Nat.shiftLeft_eq]; omega
  have eq1 : (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat = q.toNat + 16 * j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    simp only [BitVec.reduceAdd, BitVec.add_zero]
    rw [toNat_add_ofNat (by omega)]
  have eq2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hP (And.intro h18 (And.intro h560 (And.intro hXK hWL))))
  clear hP h2 h8 h9 h11 h21 h24 h19 h20 h18 h560 hb hlc hXK hWL
  rv_introT hR
  rv_symT hp stop [280, 324] with [hL, hlim] using [hbm, hpb]
  all_goals try (first
    | (refine hW.heapObj ?_ ?_ <;> omega)
    | (have hlt := BitVec.lt_def.1 hc
       rw [hsh] at hlt
       rcases hlanes with h0 | ⟨b1, b2, b3⟩
       · omega
       have ea : (R .x22 + BitVec.ofNat 64 j >>> 6 <<< 4).toNat = (R .x22).toNat + 16 * (j / 64) := by
         rw [BitVec.toNat_add, hsh4]; omega
       have ea8 : (R .x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64).toNat =
           (R .x22).toNat + 16 * (j / 64) + 8 := by
         rw [toNat_add_ofNat (by omega), ea]
       first
         | (refine hW.heapObj ?_ ?_ <;> omega)
         | omega))
  all_goals
    obtain ⟨hP, h18, h560, hXK, hWL⟩ := hX.down
    have hg2 := keep2_2 _ (tag_lt hC hP.1 hlim)
    obtain ⟨w2, k2⟩ := wmem_none hlim hP hret2_14 hret2_18 hret2_15 keep2_1
    have hg3 := keep3_2 _ (tag_lt hC w2.1 hlim)
    obtain ⟨w3, k3⟩ := wmem_none hlim w2 hret3_14 hret3_18 hret3_15 keep3_1
    have n3 : (env.next M).toNat ≤ (env.next m3).toNat := le_trans hret2_14.1 hret3_14.1
    have n3' : (env.next m3).toNat ≤ (env.next M).toNat := by have := hret2_17; have := hret3_17; omega
    obtain ⟨s1, n1⟩ := wmem_st (v := Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
      (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat)) hC.tO hlim w3 (by rw [eq1]; omega) (by rw [eq1]; omega)
    obtain ⟨s2, n2⟩ := wmem_st (v := Model.baseMul (MachineState.getMem M
      (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64)) (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))
      hC.tO hlim s1 (by rw [eq2]; omega) (by rw [eq2, n1]; omega)
    have rdF : ∀ (c v1 v2 : Word), 18446744073709549072 ≤ c.toNat →
        ((m3.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) v1).setMem
          (q + BitVec.ofNat 64 (16 * j + 8)) v2).getMem (top + c) = M.getMem (top + c) := by
      intro c v1 v2 hc'
      rw [rd_hi (a := q + BitVec.ofNat 64 (16 * j + 8)) (fr_hi hlim hc') (by rw [eq2]; omega),
        rd_hi (a := q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (fr_hi hlim hc') (by rw [eq1]; omega),
        k3 c hc',
        k2 c hc']
    have ej : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
    have hXK' : XK env regs m (kF (nK regs)) ((m3.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
        (Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
          (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))).setMem (q + BitVec.ofNat 64 (16 * j + 8))
        (Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64))
          (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))) := by
      refine ⟨by rw [n2, n1]; have := hXK.1; omega, ?_⟩
      rw [tag_fresh hC hlim (by rw [eq2]; omega) (by rw [eq2]; omega),
        tag_fresh hC hlim (by rw [eq1]; omega) (by rw [eq1]; omega), hg3, hg2]
      exact hXK.2
    have hWL' := wl_keep (X := (m3.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
        (Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
          (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))).setMem (q + BitVec.ofNat 64 (16 * j + 8))
        (Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64))
          (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))) hWL fun c hc => by
      rcases hc with rfl | rfl | rfl <;> exact rdF _ _ _ (by decide)
  · have hj1 : j + 1 < 1600 := by
      by_contra h
      exact hc (by rw [ej, show j + 1 = 1600 by omega])
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, ?_, ej, ej,
      by rw [rdF _ _ _ (by decide)]; exact h22, by rw [rdF _ _ _ (by decide)]; exact h23, rfl, rfl, rfl, h4, hj1, s2,
      ?_, ?_, hq1, by rw [n2, n1]; omega, hq8⟩, hXK', hWL'⟩
    · show q + BitVec.ofNat 64 (16 * j + 8) + 16#64 = q + BitVec.ofNat 64 (16 * (j + 1) + 8)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]
    · rw [rdF _ _ _ (by decide)]; exact h18
    · rw [rdF _ _ _ (by decide)]; exact h560
  · have hj1 : j + 1 = 1600 := by
      have := congrArg BitVec.toNat (ej.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    refine hex _ _ ⟨⟨rfl, rfl, rfl, h4, s2, by rw [rdF _ _ _ (by decide)]; exact h22,
      by rw [rdF _ _ _ (by decide)]; exact h23, ?_⟩, hXK', hWL', ?_⟩
    · rw [rdF _ _ _ (by decide), rdF _ _ _ (by decide), h18, h560]
      show VecOk env _ 1600#64 q (BitVec.ofNat 64 j + 1#64)
      rw [ej, hj1]
      refine ⟨.inr ⟨by omega, ?_, hq8⟩, by decide, by decide⟩
      unfold Env.Live
      rw [n2, n1]
      simp only [BitVec.toNat_ofNat]
      omega
    · show (BitVec.ofNat 64 j + 1#64).toNat = 1600
      rw [hc]; rfl

end Rv64mc.Proof.Keccak.VerifyKeccakB
