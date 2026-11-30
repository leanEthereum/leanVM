/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidA

  `verify_keccak`'s functional proof, labels 114 to 140 (`VerifyKeccakT.pa_ok` with values): `alloc(0x6400)` (null
  to `handle_error`), the header `(0x640, block, 0)` at `sp + 0x560`, `reserve(0x640)`, to the weights' loop head
  with no weight stored (`LInvW` at `0`), the values of `I114W` held in the memory at label 114 and agreed with.

  ## Main results

  * `Agree.slot`, `paW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidBase

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A literal side condition on word offsets. -/
local macro "lit" : tactic => `(tactic| (simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`Agree` across a store into the frame** apart from the headers. -/
theorem Agree.slot {M0 : MachineState} {c v : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hn0 : (env.next M0).toNat ≤ env.heapEnd.toNat) (hc1 : 18446744073709549072 ≤ c.toNat)
    (hc : c.toNat < 18446744073709549152 ∨ 18446744073709549224 ≤ c.toNat) (h : Agree env top M0 M) :
    Agree env top M0 (M.setMem (top + c) v) := by
  have := env.layout
  have := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  exact h.store (by omega) (by omega) (by rw [next_slot hlim hc1])

set_option hygiene false in
/-- `Agree` across a chain of stores into the frame apart from the headers. -/
local macro "agf" : tactic =>
  `(tactic| repeat (refine Agree.slot hlim hnM (by decide) (by decide) ?_))

set_option rv_sym.heap true in
/-- **`alloc`, the header and `reserve` with values** (labels 114 to 140): to `handle_error` or the loop's head with
    no weight stored. -/
theorem paW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 2544 + needA ≤ need) (hnH : 2544 + needH ≤ need)
    (hnR : 2544 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hL140 : ∀ q R M, LInvW env ret top regs m t inst output q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I114W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h4, hF, h48, v50, h8, h9, v68, v80, hB⟩, segment, lanePt, tk, hRe, hsg, hlp, w50, w68,
    w80⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim hW.top_le h16
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 := ⟨h2, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hVL : VL env top regs M t inst output segment lanePt tk := ⟨hRe, hsg, hlp, w50, w68, w80⟩
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h48 (And.intro v50 (And.intro h8 (And.intro h9
    (And.intro v68 (And.intro v80 hVL))))))))
  clear hB hF h48 v50 v68 v80 h2 h19 h20 hRe w50 w68 w80 hVL
  have hsp : (top + 18446744073709549072#64).toNat ≤ top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hR
  rv_symT hp stop [280] with [hL, hlim] using [hac, hhe, hrs']
  · unfold RsPre
    obtain ⟨b1, -⟩ := base_none hX.down.1 hlim hret1_14 hret1_19 hret1_15 keep1_1
    have hn1 := hret1_14.1
    refine ⟨rfl, rfl, rfl, by rdf, by rdf, ?_, by bmf; exact b1⟩
    rdf
    refine .inr ⟨by omega, ?_, hret1_17⟩
    unfold Env.Live
    simp (disch := decide) only [next_slot hlim]
    simp only [BitVec.toNat_ofNat] at hret1_18 ⊢
    omega
  · obtain ⟨hB, hF, h48, v50, -, -, v68, v80, hVL⟩ := hX.down
    unfold RsPost at hret3_16
    obtain ⟨b3, f3, e0, e8⟩ := hret3_16
    have hn1 := hret1_14.1
    have hn3 := hret3_14.1
    simp (disch := decide) only [next_slot hlim] at hn3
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
    have a1 : Agree env top M m1 := Agree.frame Agree.refl hret1_14 hsp hlim hnM fun _ h => h.elim
    have hn1x := hret1_14.2.1
    have a2 : Agree env top M ((((((MachineState.setMem m1 (top + 18446744073709549112#64) (R Reg.x9)).setMem
        (top + 18446744073709549120#64) (R Reg.x8)).setMem (top + 18446744073709550448#64) 1600#64).setMem
        (top + 18446744073709550456#64) (r1 Reg.x10)).setMem (top + 18446744073709550464#64) 0#64)) := by
      agf; exact a1
    have a3 : Agree env top M m3 := by
      refine Agree.frame a2 hret3_14 hsp hlim (by nxf; exact hn1x) fun a h => ?_
      have ec : rvCapAt (top + 18446744073709550448#64) = top + 18446744073709550448#64 := by
        simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
      have ep : rvPtrAt (top + 18446744073709550448#64) = top + 18446744073709550456#64 := by
        simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
      unfold GrowOut at h
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, ec, ep] at h
      have := env.layout
      rcases h with h | h <;> rw [h, hsl _ (by decide)] <;> simp only [BitVec.toNat_ofNat] <;> omega
    have a4 : Agree env top M (MachineState.setMem m3 (top + 18446744073709549096#64) (r1 .x10)) := by
      agf; exact a3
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
      vk 18446744073709549200#64 (by decide) (by decide) (.inr (by decide)) v80⟩, by rdf, ?_, by omega, ?_,
      hret1_17⟩, M, segment, lanePt, tk, ⟨hVL, hB, a4⟩, hret1_16, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · rw [km3 _ (by decide) (by decide) (by decide), kM _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      rdf; exact h8
    · rw [km3 _ (by decide) (by decide) (by decide), kM _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      rdf; exact h9
    · rdf; rw [e0]; rdf
    · simp (disch := decide) only [next_slot hlim]; omega

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.slot'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.slot

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.paW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.paW
