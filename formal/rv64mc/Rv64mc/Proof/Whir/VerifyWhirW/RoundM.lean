/-
  Rv64mc.Proof.Whir.VerifyWhirW.RoundM

  The round's challenges, products and push room in `verify_whir::<verify_stacked_opening::{closure#1}>`'s
  functional proof (template steps 164 to 221), the twins of `VerifyWhirB.mul_okB` and `VerifyWhirB.ga_okB` with
  values. The two samples (`SaF`: `SaW` with `Sample.spec`'s value at the transcript's two sponges) take the run
  `afterGc` past its two `TM.sample`s (`run_gc`), the transcript following the sponge (`TranscriptAt.through`); the
  four `E::mul`s give the folded claim's limbs, `roundVal`'s by `Model.eMul_eq` and limb-wise `xor` addition
  (`rv_val`). Memory keeps the heap and the frame's headers (`Ag`), so `RdF` and the run carry over; `grow_one`
  copies `alphas` into a fresh buffer, apart from the rounds' buffer and the glued claims (`gAp_fresh`).

  ## Main definitions

  * `SaQ`, `SaF`, `Ag`

  ## Main results

  * `imp_post`, `saF_of`, `saQ_one`, `saQ_two`, `run_gc`, `xor_fst`, `xor_snd`, `rv_val`
  * `ag_trans`, `ag_zero`, `ag_call`, `ag_store`, `ag_heap`, `hdr_keep`, `tr_keep`
  * `live_sub`, `get_keep`, `vp_keep`, `gwa_keep`, `gca_keep`, `claim_live`, `gvecF_keep`, `wfoot_keep`, `wfoot_live`,
    `gAp_keep`, `gAp_fresh`, `elist_heap`, `evecF_keep`, `rvecF_keep`, `wg_heap`, `elist_grown`
  * `mul_okF`, `ga_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.Defs
import Rv64mc.Proof.Whir.VerifyWhirB.RoundM
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Proof.Runtime.EBufW

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (SInvB MInvB GInvB RB GLen SaW GoW rb_slot rb_frame LOf FOf aOf)
open Rv64mc.Proof.Whir.VerifyWhirT (SInv SM sm_sample sm_none sm_slot sm_grow fr_store)
open Rv64mc.Spec.Whir.GluedWeightEvaluate (GluedWeightAt)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `Sponge::sample` with values -/

/-- **A partial contract's postcondition where its precondition holds**, added to a total contract. -/
theorem imp_post {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre P' : (Reg → Word) → MachineState → Prop}
    {Post Post' Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out Out' : (Reg → Word) → MachineState → Word → Prop} (ht : HoldsT env p f need Pre Post Out Stop)
    (hp : Holds env p f need P' Post' Out') :
    HoldsT env p f need Pre (fun regs m r' m' => Post regs m r' m' ∧ (P' regs m → Post' regs m r' m')) Out
      Stop := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ hstop hk
  by_cases h : P' regs m
  · exact (ht.of_holds hp) Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hP, h⟩, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hR⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hR.1, fun _ => hR.2⟩, hc⟩
  · exact ht Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hR⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hR, fun h' => absurd h' h⟩, hc⟩

/-- `Sponge::sample`'s value where the call's sponge is `r1` or `r2`, sealed. -/
@[irreducible] def SaQ (r1 r2 : Model.SpongeRust) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  (Sample.Pre r1 regs m → Sample.Post r1 regs m r' m') ∧ (Sample.Pre r2 regs m → Sample.Post r2 regs m r' m')

/-- `Sponge::sample` with no abort, its heap use (`SaW`), and its value at the sponges `r1` and `r2`. -/
def SaF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (r1 r2 : Model.SpongeRust) : Prop :=
  HoldsT env p i need (Transcript.SampleT.PreT env)
    (fun r m r' m' => (Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ∧
      SaQ r1 r2 r m r' m') Sample.Out

theorem saF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SaW env p i need)
    (hp : Sample.spec env p i need) (r1 r2 : Model.SpongeRust) : SaF env p i need r1 r2 := by
  unfold SaF
  refine Isa.TContract.mono (imp_post (imp_post h (hp r1)) (hp r2)) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨hb, h1⟩, h2⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, hb, by unfold SaQ; exact ⟨h1, h2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- The sample's value at the first sponge. -/
theorem saQ_one {r1 r2 : Model.SpongeRust} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} {a sp : Word} (h : SaQ r1 r2 regs m r' m') (hs : SpongeAt m a r1) (h10 : regs .x10 = a)
    (h2 : regs .x2 = sp) (hf : InFrame sp a Layouts.Sponge.byteSize) :
    r' .x10 = (Model.limbs r1.sample.1).1 ∧ r' .x11 = (Model.limbs r1.sample.1).2 ∧ SpongeAt m' a r1.sample.2 := by
  unfold SaQ at h
  have := h.1 ⟨h10 ▸ hs, h10 ▸ h2 ▸ hf⟩
  exact h10 ▸ this

/-- The sample's value at the second sponge. -/
theorem saQ_two {r1 r2 : Model.SpongeRust} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} {a sp : Word} (h : SaQ r1 r2 regs m r' m') (hs : SpongeAt m a r2) (h10 : regs .x10 = a)
    (h2 : regs .x2 = sp) (hf : InFrame sp a Layouts.Sponge.byteSize) :
    r' .x10 = (Model.limbs r2.sample.1).1 ∧ r' .x11 = (Model.limbs r2.sample.1).2 ∧ SpongeAt m' a r2.sample.2 := by
  unfold SaQ at h
  have := h.2 ⟨h10 ▸ hs, h10 ▸ h2 ▸ hf⟩
  exact h10 ▸ this

/-! ## The mirror and the values -/

/-- **A round's two samples**: the run of `afterGc` then `k` is `k`'s at the round's value from the sponge sampled
    twice. -/
theorem run_gc (c : E) (tbl : List E) (k : E × FoldRound → Model.TM Unit) (tk : Model.TState) :
    (afterGc c tbl >>= k).run tk =
      (k (roundVal c tbl tk.sponge.sample.1 tk.sponge.sample.2.sample.1)).run
        { { tk with sponge := tk.sponge.sample.2 } with sponge := tk.sponge.sample.2.sample.2 } := rfl

theorem xor_fst (x y : E) : (Model.limbs x).1 ^^^ (Model.limbs y).1 = (Model.limbs (x + y)).1 := by
  rw [← Model.eAdd_eq]; rfl

theorem xor_snd (x y : E) : (Model.limbs x).2 ^^^ (Model.limbs y).2 = (Model.limbs (x + y)).2 := by
  rw [← Model.eAdd_eq]; rfl

/-- **The folded claim's limbs as the code computes them**: `beta * c0`, `u0` and `alpha` times
    `claim + alpha * w + (beta * (c1 + c0) + u0)`, each sum a limb-wise `xor`. -/
theorem rv_val (c : E) (tbl : List E) (a b : E) :
    (Model.limbs (roundVal c tbl a b).1).1 =
        (Model.eMul (Model.limbs b) (Model.limbs (tbl.getD 2 0))).1 ^^^ (Model.limbs (tbl.getD 0 0)).1 ^^^
          (Model.eMul (Model.limbs a)
            ((Model.limbs c).1 ^^^ (Model.eMul (Model.limbs a) (Model.limbs (tbl.getD 1 0))).1 ^^^
              ((Model.eMul (Model.limbs b) ((Model.limbs (tbl.getD 3 0)).1 ^^^ (Model.limbs (tbl.getD 2 0)).1,
                (Model.limbs (tbl.getD 3 0)).2 ^^^ (Model.limbs (tbl.getD 2 0)).2)).1 ^^^
                (Model.limbs (tbl.getD 0 0)).1),
             (Model.limbs c).2 ^^^ (Model.eMul (Model.limbs a) (Model.limbs (tbl.getD 1 0))).2 ^^^
              ((Model.eMul (Model.limbs b) ((Model.limbs (tbl.getD 3 0)).1 ^^^ (Model.limbs (tbl.getD 2 0)).1,
                (Model.limbs (tbl.getD 3 0)).2 ^^^ (Model.limbs (tbl.getD 2 0)).2)).2 ^^^
                (Model.limbs (tbl.getD 0 0)).2))).1 ∧
      (Model.limbs (roundVal c tbl a b).1).2 =
        (Model.eMul (Model.limbs b) (Model.limbs (tbl.getD 2 0))).2 ^^^ (Model.limbs (tbl.getD 0 0)).2 ^^^
          (Model.eMul (Model.limbs a)
            ((Model.limbs c).1 ^^^ (Model.eMul (Model.limbs a) (Model.limbs (tbl.getD 1 0))).1 ^^^
              ((Model.eMul (Model.limbs b) ((Model.limbs (tbl.getD 3 0)).1 ^^^ (Model.limbs (tbl.getD 2 0)).1,
                (Model.limbs (tbl.getD 3 0)).2 ^^^ (Model.limbs (tbl.getD 2 0)).2)).1 ^^^
                (Model.limbs (tbl.getD 0 0)).1),
             (Model.limbs c).2 ^^^ (Model.eMul (Model.limbs a) (Model.limbs (tbl.getD 1 0))).2 ^^^
              ((Model.eMul (Model.limbs b) ((Model.limbs (tbl.getD 3 0)).1 ^^^ (Model.limbs (tbl.getD 2 0)).1,
                (Model.limbs (tbl.getD 3 0)).2 ^^^ (Model.limbs (tbl.getD 2 0)).2)).2 ^^^
                (Model.limbs (tbl.getD 0 0)).2))).2 := by
  simp only [xor_fst, xor_snd, Prod.mk.eta, Model.eMul_eq]
  have e : (roundVal c tbl a b).1 = b * tbl.getD 2 0 + tbl.getD 0 0 +
      a * (c + a * tbl.getD 1 0 + (b * (tbl.getD 3 0 + tbl.getD 2 0) + tbl.getD 0 0)) := by
    simp only [roundVal]; ring
  rw [e]; exact ⟨rfl, rfl⟩

/-! ## Memory kept -/

section Keep

variable {env : Env}

/-- **`Y` keeps `X`'s heap and its words from `top - 416` on**, but `[a, a + n)`, `NEXT` not lower. -/
def Ag (env : Env) (top a : Word) (n : Nat) (X Y : MachineState) : Prop :=
  (env.next X).toNat ≤ (env.next Y).toNat ∧ ∀ b : Word, ¬ InRange a n b →
    b.toNat < (env.next X).toNat ∨ top.toNat - 416 ≤ b.toNat → Y.getMem b = X.getMem b

theorem ag_trans {top a : Word} {n : Nat} {X Y Z : MachineState} (h1 : Ag env top a n X Y)
    (h2 : Ag env top a n Y Z) : Ag env top a n X Z :=
  ⟨h1.1.trans h2.1, fun b hn hb => (h2.2 b hn (hb.imp_left fun h => lt_of_lt_of_le h h1.1)).trans (h1.2 b hn hb)⟩

theorem ag_zero {top a a' : Word} {n : Nat} {X Y : MachineState} (h : Ag env top a 0 X Y) :
    Ag env top a' n X Y :=
  ⟨h.1, fun b _ hb => h.2 b (fun h => by unfold InRange at h; omega) hb⟩

/-- A call from `sp`, at most `top - 416`, writing at most `[a, a + n)`. -/
theorem ag_call {top a sp : Word} {n : Nat} {X Y : MachineState} {out : Word → Prop} (hf : env.Frame sp out X Y)
    (hk : ∀ b : Word, b.toNat < (env.next X).toNat ∨ sp.toNat ≤ b.toNat → ¬ out b → Y.getMem b = X.getMem b)
    (hout : ∀ b, out b → InRange a n b) (hsp : sp.toNat ≤ top.toNat - 416) : Ag env top a n X Y :=
  ⟨hf.1, fun b hn hb => hk b (hb.imp_right fun h => by omega) fun ho => hn (hout b ho)⟩

/-- A store below `top - 416` into the stack. -/
theorem ag_store {top a s v : Word} {n : Nat} {X : MachineState} (hlo : env.stackLimit.toNat ≤ s.toNat)
    (hhi : s.toNat + 416 < top.toNat) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) :
    Ag env top a n X (X.setMem s v) := by
  have := env.layout
  refine ⟨by rw [Env.next_setMem_stack hlo], fun b _ hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)⟩
  omega

theorem ag_heap {top a : Word} {n : Nat} {X Y : MachineState} (h : Ag env top a n X Y)
    (ha : (env.next X).toNat ≤ a.toNat) : HeapKept env X Y :=
  ⟨h.1, fun b hb => h.2 b (fun h => by unfold InRange at h; omega) (.inl hb)⟩

/-- **A vector's header at `top + c` kept.** -/
theorem hdr_keep {top a c : Word} {n : Nat} {X Y : MachineState} (h : Ag env top a n X Y)
    (hc : 18446744073709551200 ≤ c.toNat) (hc2 : c.toNat + 24 ≤ 18446744073709551616) (htop : 416 ≤ top.toNat)
    (hn : ∀ b : Word, (top + c).toNat ≤ b.toNat → b.toNat < (top + c).toNat + 24 → ¬ InRange a n b) :
    vecCap Y (top + c) = vecCap X (top + c) ∧ vecPtr Y (top + c) = vecPtr X (top + c) ∧
      vecLen Y (top + c) = vecLen X (top + c) := by
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
    rw [BitVec.toNat_add]; have := c.isLt; omega
  have g : ∀ k, k < 24 → Y.getMem (top + c + BitVec.ofNat 64 k) = X.getMem (top + c + BitVec.ofNat 64 k) :=
    fun k hk => by
      have e' : (top + c + BitVec.ofNat 64 k).toNat = (top + c).toNat + k := toNat_add_ofNat (by omega)
      exact h.2 _ (hn _ (by omega) (by omega)) (.inr (by omega))
  exact ⟨g 0 (by decide), g 8 (by decide), g 16 (by decide)⟩

theorem live_sub {M : MachineState} {a : Word} {n k j : Nat} (hl : env.Live M a n) (hkj : k + j ≤ n) :
    env.Live M (a + BitVec.ofNat 64 k) j := by
  have := (env.next M).isLt
  unfold Env.Live at hl ⊢; rw [toNat_add_ofNat (by omega)]; omega

theorem get_keep {M X : MachineState} {a : Word} {n : Nat} (hk : HeapKept env M X) (hl : env.Live M a n) (k : Nat)
    (hkn : k + 8 ≤ n) : X.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) := by
  have := (env.next M).isLt
  unfold Env.Live at hl
  exact hk.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)

theorem vp_keep {M X : MachineState} {a : Word} {n : Nat} (hk : HeapKept env M X) (hl : env.Live M a n) (k : Nat)
    (hkn : k + 16 ≤ n) : vecPtr X (a + BitVec.ofNat 64 k) = vecPtr M (a + BitVec.ofNat 64 k) := by
  have := (env.next M).isLt
  unfold Env.Live at hl
  unfold vecPtr
  exact hk.2 _ (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega)]; omega)

/-- **A glued weight kept** by a memory keeping the heap, its `56` bytes live. -/
theorem gwa_keep {M X : MachineState} {a : Word} {w : Model.GluedWeightRust} (h : GluedWeightAt env M a w)
    (hk : HeapKept env M X) (hl : env.Live M a 56) : GluedWeightAt env X a w := by
  have := (env.next M).isLt
  have hl' := hl
  unfold Env.Live at hl'
  cases w with
  | ood point =>
    obtain ⟨h0, ptr, cap, hv, hlv⟩ := h
    refine ⟨by rw [get_keep hk hl _ (by decide)]; exact h0, ptr, cap, hv.keep ?_ (hk.keeps (live_sub hl ?_))
      fun he => keepEList hk he (by rwa [List.length_map]), hk.live hlv⟩
    · simp only [Layouts.Vec.byteSize, Layouts.GluedWeight.Ood.f0]; rw [toNat_add_ofNat (by omega)]; omega
    · decide
  | queries ml qs qw =>
    obtain ⟨h0, ⟨p1, c1, hv1, hl1⟩, p2, c2, hv2, hl2⟩ := h
    refine ⟨by rw [get_keep hk hl _ (by decide)]; exact h0,
      ⟨p1, c1, hv1.keep ?_ (hk.keeps (live_sub hl ?_)) fun he => keepWords hk he hl1, hk.live hl1⟩,
      p2, c2, hv2.keep ?_ (hk.keeps (live_sub hl ?_)) fun he => keepEList hk he (by rwa [List.length_map]),
      hk.live hl2⟩
    · simp only [Layouts.Vec.byteSize, Layouts.GluedWeight.Queries.queries]; rw [toNat_add_ofNat (by omega)]; omega
    · decide
    · simp only [Layouts.Vec.byteSize, Layouts.GluedWeight.Queries.query_weights]
      rw [toNat_add_ofNat (by omega)]; omega
    · decide

/-- **A glued claim kept** by a memory keeping the heap, its `80` bytes live. -/
theorem gca_keep {M X : MachineState} {a : Word} {g : Model.GluedClaimRust} (h : GluedClaimAt env M a g)
    (hk : HeapKept env M X) (hl : env.Live M a 80) : GluedClaimAt env X a g := by
  have := (env.next M).isLt
  have hl' := hl
  unfold Env.Live at hl'
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.keep ?_ (hk.keeps (live_sub hl ?_)), by rw [get_keep hk hl _ (by decide)]; exact h2,
    gwa_keep (a := a) h3 hk (by unfold Env.Live; omega)⟩
  · simp only [Layouts.E.byteSize, Layouts.GluedClaim.scalar]; rw [toNat_add_ofNat (by omega)]; omega
  · decide

/-- A glued claim below a vector's length lies in its live buffer. -/
theorem claim_live {M : MachineState} {hd : Word} {n j : Nat} (hV : VecT env M hd 80)
    (hlen : (vecLen M hd).toNat = n) (hj : j < n) : env.Live M (vecPtr M hd + BitVec.ofNat 64 (80 * j)) 80 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hlc⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with h0 | ⟨-, hlv, -⟩
  · omega
  · exact live_sub hlv (by have : j + 1 ≤ (vecCap M hd).toNat := by omega
                           calc 80 * j + 80 = 80 * (j + 1) := by ring
                             _ ≤ _ := by rw [Nat.mul_comm (vecCap M hd).toNat]; exact Nat.mul_le_mul_left _ this)

theorem gvecF_keep {M X : MachineState} {hd : Word} {gs : List Model.GluedClaimRust} (h : GVecF env M hd gs)
    (hV : VecT env M hd 80) (hk : HeapKept env M X) (hp : vecPtr X hd = vecPtr M hd)
    (hl : vecLen X hd = vecLen M hd) : GVecF env X hd gs := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hl ▸ h1, fun j hj => ?_⟩
  rw [hp]
  exact gca_keep (h2 j hj) hk (claim_live hV h1 hj)

theorem wfoot_keep {M X : MachineState} {a b : Word} {w : Model.GluedWeightRust} (hk : HeapKept env M X)
    (hl : env.Live M a 56) (h : WFoot X a w b) : WFoot M a w b := by
  cases w with
  | ood point =>
    simp only [WFoot] at h ⊢
    rwa [vp_keep hk hl Layouts.GluedWeight.Ood.f0 (by decide)] at h
  | queries ml qs qw =>
    simp only [WFoot] at h ⊢
    rwa [vp_keep hk hl Layouts.GluedWeight.Queries.queries (by decide),
      vp_keep hk hl Layouts.GluedWeight.Queries.query_weights (by decide)] at h

theorem wfoot_live {M : MachineState} {a b : Word} {w : Model.GluedWeightRust} (h : GluedWeightAt env M a w)
    (hb : WFoot M a w b) : b.toNat < (env.next M).toNat := by
  cases w with
  | ood point =>
    obtain ⟨-, ptr, cap, hv, hlv⟩ := h
    simp only [WFoot, InRange] at hb
    unfold Env.Live at hlv
    rw [hv.ptr_eq] at hb
    simp only [Layouts.E.byteSize] at hlv
    omega
  | queries ml qs qw =>
    obtain ⟨-, ⟨p1, c1, hv1, hl1⟩, p2, c2, hv2, hl2⟩ := h
    simp only [WFoot, InRange] at hb
    unfold Env.Live at hl1 hl2
    rw [hv1.ptr_eq, hv2.ptr_eq] at hb
    simp only [Layouts.E.byteSize] at hl2
    omega

theorem gAp_keep {M X : MachineState} {hd x : Word} {n : Nat} {gs : List Model.GluedClaimRust}
    (h : GAp M hd gs x n) (hG : GVecF env M hd gs) (hV : VecT env M hd 80) (hk : HeapKept env M X)
    (hp : vecPtr X hd = vecPtr M hd) : GAp X hd gs x n := by
  intro j hj b hb
  rw [hp] at hb
  have hl := claim_live hV hG.1 hj
  exact h j hj b (hb.imp id fun hw => wfoot_keep hk (by unfold Env.Live at hl ⊢; omega) hw)

/-- **Glued claims apart from a block at or above `NEXT`.** -/
theorem gAp_fresh {M : MachineState} {hd x : Word} {n : Nat} {gs : List Model.GluedClaimRust}
    (hG : GVecF env M hd gs) (hV : VecT env M hd 80) (hx : (env.next M).toNat ≤ x.toNat) : GAp M hd gs x n := by
  intro j hj b hb hin
  have hlt : b.toNat < (env.next M).toNat := by
    rcases hb with hb | hb
    · have := claim_live hV hG.1 hj; unfold InRange at hb; unfold Env.Live at this; omega
    · exact wfoot_live (hG.2 j hj).2.2 hb
  unfold InRange at hin; omega

theorem elist_heap {M X : MachineState} {cap ptr : Word} {es : List (Word × Word)} {sz : Nat}
    (h : EListAt M ptr es) (hb : BufT env M cap ptr sz) (hl : 16 * es.length ≤ cap.toNat * sz)
    (hk : HeapKept env M X) : EListAt X ptr es := by
  refine h.keep fun b hb' => ?_
  simp only [Layouts.E.byteSize] at hb'
  rcases hb with h0 | ⟨-, hlv, -⟩
  · rw [h0] at hl; unfold InRange at hb'; omega
  · exact hk.2 b (by unfold InRange at hb'; unfold Env.Live at hlv; omega)

theorem evecF_keep {M X : MachineState} {hd : Word} {xs : List E} (h : EVecF M hd xs) (hV : VecT env M hd 16)
    (hk : HeapKept env M X) (hp : vecPtr X hd = vecPtr M hd) (hl : vecLen X hd = vecLen M hd) : EVecF X hd xs := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, ⟨-, -, hb, -⟩, hlc⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  refine ⟨hl ▸ h1, ?_⟩
  rw [hp]
  exact elist_heap h2 hb (by simp only [List.length_map]; omega) hk

theorem rvecF_keep {M X : MachineState} {hd : Word} {rs : List FoldRound} (h : RVecF M hd rs)
    (hV : VecT env M hd 32) (hk : HeapKept env M X) (hp : vecPtr X hd = vecPtr M hd)
    (hl : vecLen X hd = vecLen M hd) : RVecF X hd rs := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, ⟨-, -, hb, -⟩, hlc⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  refine ⟨hl ▸ h1, ?_⟩
  rw [hp]
  exact elist_heap h2 hb (by rw [foldWords_length]; omega) hk

/-- **`WG` kept** by a memory keeping the heap, `glued`'s header and the rounds' buffer's, the root, with the glued
    claims apart from `alphas`' buffer in it. -/
theorem wg_heap {top root : Word} {gs : List Model.GluedClaimRust} {rt : List (BitVec 8)} {M X : MachineState}
    (h : WG env top root gs rt M) (hV : VecT env M (hG top) 80) (hk : HeapKept env M X)
    (gp : vecPtr X (hG top) = vecPtr M (hG top)) (gl : vecLen X (hG top) = vecLen M (hG top))
    (gc : vecCap X (hG top) = vecCap M (hG top))
    (hA' : GAp X (hG top) gs (vecPtr X (hA top)) (16 * (vecCap X (hA top)).toNat))
    (rp : vecPtr X (hR top) = vecPtr M (hR top)) (rc : vecCap X (hR top) = vecCap M (hR top))
    (hd : DigestAt X root rt) : WG env top root gs rt X := by
  obtain ⟨h1, -, h3, -⟩ := wg_get h
  refine wg_of (gvecF_keep h1 hV hk gp gl) hA' ?_ hd (gOwn_keep (wg_own h) gp gc fun j hj b hb =>
    wfoot_keep hk (by have := claim_live hV h1.1 hj; unfold Env.Live at this ⊢; omega) hb) (wg_small h)
  rw [rp, rc]
  exact gAp_keep h3 h1 hV hk gp

end Keep

/-! ## The transcript -/

theorem tr_keep {env : Env} {M M' : MachineState} {a top : Word} {t : Model.TState}
    (ht : TranscriptAt env M a t) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hta : top.toNat ≤ a.toNat) (hq : ProofSafe env M top a) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → M'.getMem b = M.getMem b) :
    TranscriptAt env M' a t := by
  refine ht.keep ha (fun b hb => hk b (.inr (by unfold InRange at hb; omega))) (fun b hb => ?_)
    ⟨hn, fun b hb => hk b (.inl hb)⟩
  unfold ProofSafe proofAddr at hq
  rcases hq with hl | hf
  · unfold Env.Live at hl; unfold InRange at hb; exact hk b (.inl (by omega))
  · unfold InRange at hb; exact hk b (.inr (by omega))


/-! ## The products -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- **The challenges and the round's products with values** (steps 164 to 212): from `SInvF` to `MInvF`, the run
    past the two samples, the folded claim's limbs in `sp + 0x110`/`sp + 0x108`, `x22`/`x25` and `x19`/`x11`. -/
theorem mul_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 704 + needS ≤ need) (hnM : 704 + needM ≤ need)
    (hsa : SaW env p L.sample.idx needS) (hsv : Sample.spec env p L.sample.idx needS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv r : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R M, MInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 426, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, hS⟩, hRB, hGL⟩, s, rate, rl, c, al, rs, tbl, hRd, v18, vc2, v22, v25, v19, v20, v26,
    v27, v23, v24, ⟨tk, hGk, hTk⟩, hrt⟩
  have hF := PLift.up (And.intro hRd (And.intro v18 (And.intro vc2 (And.intro v22 (And.intro v25 (And.intro v19
    (And.intro v20 (And.intro v26 (And.intro v27 (And.intro v23 (And.intro v24 (And.intro hGk
    (And.intro hTk hrt)))))))))))))
  clear hRd v18 vc2 v22 v25 v19 v20 v26 v27 v23 v24 hGk hTk hrt
  have hsaF := saF_of hsa hsv tk.sponge tk.sponge.sample.2
  clear hsa hsv
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hS (And.intro hRB hGL))
  clear hS hRB hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [426] with [hL, hlim] using [hsaF, hmu]
  obtain ⟨hS, hRB, hGL⟩ := hX.down
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 704 ≤ top.toNat := by omega
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have S1 := sm_sample hS hO0 hlim htr hro hret1_14 hret1_23 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_1 keep1_2
  have S2 := sm_sample S1 hO0 hlim htr hro hret2_14 hret2_23 hret2_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret2_16, hret2_17, hret2_18, hret2_19⟩ keep2_1 keep2_2
  have S2a := sm_slot S2 hO0 hlim hnx (by tn) (by tn) (a := top + 18446744073709551192#64) (v := R .x25)
  have S3 := sm_none S2a hO0 hlim htr hro hret3_14 hret3_19 hret3_15 keep3_1
  have S3a := sm_slot S3 hO0 hlim hnx (by tn) (by tn) (a := top + 18446744073709551184#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).1)
  have S3b := sm_slot S3a hO0 hlim hnx (by tn) (by tn) (a := top + 18446744073709551176#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).2)
  have S4 := sm_none S3b hO0 hlim htr hro hret4_14 hret4_19 hret4_15 keep4_1
  have S5 := sm_none S4 hO0 hlim htr hro hret5_14 hret5_19 hret5_15 keep5_1
  have S6 := sm_none S5 hO0 hlim htr hro hret6_14 hret6_19 hret6_15 keep6_1
  have nx : ∀ {X : MachineState}, SM env ret top regs m lv r X → (env.next X).toNat ≤ env.heapEnd.toNat :=
    fun h => h.2.2.2.2.2.2.base.1.1.2.1
  have hle7 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → top + 18446744073709550912#64 ≤ a := fun a h =>
    Tactic.le_of_toNat (by rw [e704]; exact h)
  have hle : ∀ a : Word, top.toNat ≤ a.toNat → top + 18446744073709550912#64 ≤ a := fun a h =>
    hle7 a ((Nat.sub_le _ _).trans h)
  have hk7 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → top + 18446744073709550912#64 ≤ a := fun a h =>
    hle7 a ((Nat.sub_le_sub_left (by decide) _).trans h)
  obtain ⟨K, hK⟩ : ∃ K, VerifyWhirB.rk regs m lv r + VerifyWhirB.gaN (LOf regs) = K := ⟨_, rfl⟩
  rw [hK] at hRB
  have R1 := rb_frame (k' := K) hRB hS.2.2.2.2.2.2.g.1 hret1_14 (fun b hb => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at hb; omega)
    (by omega) htop fun a h1 _ _ => keep1_1 a (hk7 a h1) fun ho => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega
  have R2 := rb_frame (k' := K) R1 S1.2.2.2.2.2.2.g.1 hret2_14 (fun b hb => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at hb; omega)
    (by omega) htop fun a h1 _ _ => keep2_1 a (hk7 a h1) fun ho => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega
  have R2a := rb_slot R2 S2.2.2.2.2.2.2.g.1 hlim (nx S2) (b := top + 18446744073709551192#64) (v := R .x25)
    (by tn) (by tn)
  have R3 := rb_frame (k' := K) R2a S2a.2.2.2.2.2.2.g.1 hret3_14 (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack (by tn)]; omega) htop fun a h1 _ _ => keep3_1 a
      (hk7 a h1)
  have R3a := rb_slot R3 S3.2.2.2.2.2.2.g.1 hlim (nx S3) (b := top + 18446744073709551184#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).1) (by tn) (by tn)
  have R3b := rb_slot R3a S3a.2.2.2.2.2.2.g.1 hlim (nx S3a) (b := top + 18446744073709551176#64)
    (v := (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).2) (by tn) (by tn)
  have R4 := rb_frame (k' := K) R3b S3b.2.2.2.2.2.2.g.1 hret4_14 (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn)]; omega) htop fun a h1 _ _ => keep4_1 a
      (hk7 a h1)
  have R5 := rb_frame (k' := K) R4 S4.2.2.2.2.2.2.g.1 hret5_14 (fun _ h => h.elim) (by omega) htop fun a h1 _ _ =>
    keep5_1 a (hk7 a h1)
  have R6 := rb_frame (k' := K) R5 S5.2.2.2.2.2.2.g.1 hret6_14 (fun _ h => h.elim) (by omega) htop fun a h1 _ _ =>
    keep6_1 a (hk7 a h1)
  -- The values: the samples, the memory kept (`Ag`), the transcript, the locals.
  obtain ⟨hRd, v18, vc2, v22, v25, v19, v20, v26, v27, v23, v24, hGk, hTk, hrt⟩ := hF.down
  have hLv := hS.2.2.2.2.2.2
  have hPr := hP.down
  have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
    have := hPr.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
    simp only [Layouts.Transcript.byteSize] at *; omega
  have hsp : (top + 18446744073709550912#64).toNat ≤ top.toNat - 416 := by rw [e704]; omega
  have hfr : InFrame (top + 18446744073709550912#64) (regs .x10) Layouts.Sponge.byteSize :=
    ⟨by rw [e704]; omega, by
      simp only [Layouts.Transcript.byteSize] at ha360; simp only [Layouts.Sponge.byteSize]; omega⟩
  have q1 := saQ_one (a := regs .x10) (sp := top + 18446744073709550912#64) hret1_22
    (by simpa only [Layouts.Transcript.sponge, BitVec.add_zero] using hTk.sponge) (by rg) (by rg) hfr
  have q2 := saQ_two (a := regs .x10) (sp := top + 18446744073709550912#64) hret2_22 q1.2.2 (by rg) (by rg) hfr
  have hout : ∀ {X : MachineState} b, Sample.Out (updReg (Tactic.rf (R Reg.x0) L.s4.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x10)
      (R Reg.x9) (regs Reg.x10) (R Reg.x11) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17)
      (R Reg.x18) (R Reg.x19) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x26)
      (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 668#64)) X b →
      InRange (regs .x10) Layouts.Sponge.byteSize b := fun b h => by
    simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using h
  have A1 : Ag env top (regs .x10) Layouts.Sponge.byteSize M m1 := ag_call hret1_14 keep1_2 hout hsp
  have A2 : Ag env top (regs .x10) Layouts.Sponge.byteSize m1 m2 := ag_call hret2_14 keep2_2 (fun b h => by
    simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using h) hsp
  have A3 : Ag env top (regs .x10) 0 m2 m6 :=
    ag_trans (ag_trans (ag_trans (ag_trans (ag_trans (ag_trans (ag_store (by tn) (by tn) (nx S2))
      (ag_call hret3_14 (fun b h _ => keep3_2 b h) (fun _ h => h.elim) hsp)) (ag_store (by tn) (by tn) (nx S3)))
      (ag_store (by tn) (by tn) (nx S3a))) (ag_call hret4_14 (fun b h _ => keep4_2 b h) (fun _ h => h.elim) hsp))
      (ag_call hret5_14 (fun b h _ => keep5_2 b h) (fun _ h => h.elim) hsp))
      (ag_call hret6_14 (fun b h _ => keep6_2 b h) (fun _ h => h.elim) hsp)
  have A : Ag env top (regs .x10) Layouts.Sponge.byteSize M m6 := ag_trans (ag_trans A1 A2) (ag_zero A3)
  have HK : HeapKept env M m6 := ag_heap A (by omega)
  have nsp : ∀ b : Word, b.toNat < top.toNat → ¬ InRange (regs .x10) Layouts.Sponge.byteSize b :=
    fun b hb h => by unfold InRange at h; omega
  have eA : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  have eG : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have eR : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
  have dA : vecCap m6 (hA top) = vecCap M (hA top) ∧ vecPtr m6 (hA top) = vecPtr M (hA top) ∧
      vecLen m6 (hA top) = vecLen M (hA top) :=
    hdr_keep A (by decide) (by decide) (by omega) fun b _ h2 => nsp b (by omega)
  have dG : vecCap m6 (hG top) = vecCap M (hG top) ∧ vecPtr m6 (hG top) = vecPtr M (hG top) ∧
      vecLen m6 (hG top) = vecLen M (hG top) :=
    hdr_keep A (by decide) (by decide) (by omega) fun b _ h2 => nsp b (by omega)
  have dR : vecCap m6 (hR top) = vecCap M (hR top) ∧ vecPtr m6 (hR top) = vecPtr M (hR top) ∧
      vecLen m6 (hR top) = vecLen M (hR top) :=
    hdr_keep A (by decide) (by decide) (by omega) fun b _ h2 => nsp b (by omega)
  obtain ⟨hpr, hEA, hRR, hlen, hap, hwg, hRt⟩ := hRd
  obtain ⟨-, hwA, -, hdg⟩ := wg_get hwg
  have e184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
  have e176 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
  have e192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  -- the frame words below the scratch slots: the rates' pointer and the rate
  have fk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 448 → m6.getMem a = M.getMem a :=
    fun a h1 h2 => by
      have h7 := hk7 a h1
      rw [keep6_1 _ h7, keep5_1 _ h7, keep4_1 _ h7,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e176]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e184]; omega)), keep3_1 _ h7,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e192]; omega)),
        keep2_1 _ h7 fun ho => by
          simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega,
        keep1_1 _ h7 fun ho => by
          simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega]
  have h70 : m6.getMem (rpSlot top) = M.getMem (rpSlot top) := fk (top + 18446744073709551024#64) (by tn) (by tn)
  have hx15 := hPr.2.2.2.2.2.2.2.1
  have h15a := hPr.2.2.2.2.2.1
  have hd : DigestAt m6 (regs .x15) s.currentRoot := Transcript.digest_keep hdg fun y h1 h2 => A.2 y
    (fun h => by
      unfold InRange at h; unfold Apart at hx15; rw [toNat_alignToDword] at h1
      simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at h hx15; omega)
    (.inr (by rw [toNat_alignToDword] at h1; omega))
  have hRd6 : RdF env top regs cfg lv r s rate rl al rs m6 :=
    ⟨hpr, evecF_keep hEA hLv.aV HK dA.2.1 dA.2.2, rvecF_keep hRR hLv.rV HK dR.2.1 dR.2.2, hlen,
      by unfold VerifyWhirT.ApartV at hap ⊢; rw [dA.1, dA.2.1, dR.1, dR.2.1]; exact hap,
      wg_heap hwg hLv.g.1 HK dG.2.1 dG.2.2 dG.1
        (by rw [dA.1, dA.2.1]; exact gAp_keep hwA (wg_get hwg).1 hLv.g.1 HK dG.2.1) dR.2.1 dR.1 hd,
      show RtAt _ _ (m6.getMem (rpSlot top)) _ _ _ by
        rw [h70]; exact rtAt_heap hRt HK (freshUp_eq dA.1 dA.2.1) (freshUp_eq dG.1 dG.2.1)
          fun _ => .inl ⟨rfl, freshUp_eq dR.1 dR.2.1⟩⟩
  have hq0 : ProofSafe env M top (regs .x10) := hLv.base.2.2.1.2.1
  have T1 := hTk.through (top := top) (s := tk.sponge.sample.2) (by rw [BitVec.add_zero]; exact q1.2.2) ha360 htr
    hq0 hret1_14.1 hnM (by omega) fun b hb hb' => A1.2 b hb (hb'.imp_right fun h => by omega)
  have T2 := T1.through (top := top) (s := tk.sponge.sample.2.sample.2) (by rw [BitVec.add_zero]; exact q2.2.2)
    ha360 htr S1.2.2.2.2.2.2.base.2.2.1.2.1 hret2_14.1 (nx S1) (by omega)
      fun b hb hb' => A2.2 b hb (hb'.imp_right fun h => by omega)
  have T3 := tr_keep T2 ha360 htr S2.2.2.2.2.2.2.base.2.2.1.2.1 A3.1 fun b hb =>
    A3.2 b (fun h => by unfold InRange at h; omega) (hb.imp_right fun h => by omega)
  have mlo : m6.getMem (top + 18446744073709551184#64) =
      (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).1 := by
    rw [keep6_1 _ (hk7 _ (by tn)), keep5_1 _ (hk7 _ (by tn)), keep4_1 _ (hk7 _ (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp only [e184, e176]; omega)),
      MachineState.getMem_setMem_eq]
  have mhi : m6.getMem (top + 18446744073709551176#64) =
      (Model.eMul (r2 Reg.x10, r2 Reg.x11) (R Reg.x26, R Reg.x27)).2 := by
    rw [keep6_1 _ (hk7 _ (by tn)), keep5_1 _ (hk7 _ (by tn)), keep4_1 _ (hk7 _ (by tn)),
      MachineState.getMem_setMem_eq]
  simp only [c2Slot] at vc2
  refine hok _ _ ⟨⟨rfl, S6, hK ▸ R6, ?_, ?_⟩, s, rate, rl, c, al, rs, tbl, tk.sponge.sample.1,
    tk.sponge.sample.2.sample.1, hRd6, ⟨⟨_, by rw [hGk, run_gc], T3⟩, q1.1, q1.2.1, q2.1, q2.2.1, ?_, ?_⟩,
    (fk (top + 18446744073709551088#64) (by tn) (by tn)).trans hrt⟩
  · unfold Ground
    rw [keep6_1 _ (hle _ htr), keep5_1 _ (hle _ htr), keep4_1 _ (hle _ htr),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), keep3_1 _ (hle _ htr),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    exact hret2_20
  · have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
    have h336 := hk7 _ (by rw [e336]; omega)
    unfold GLen at hGL ⊢
    simp only [vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hGL ⊢
    rw [keep6_1 _ h336, keep5_1 _ h336, keep4_1 _ h336,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; tn)), keep3_1 _ h336,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; tn)),
      keep2_1 _ h336 fun ho => by
        simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange, e336] at ho; omega,
      keep1_1 _ h336 fun ho => by
        simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange, e336] at ho; omega]
    exact hGL
  · rw [p1Lo, mlo, Tactic.rf_get_x22, Tactic.rf_get_x19, q1.1, q1.2.1, q2.1, q2.2.1, v18, v19, v20, v22, v23, v24,
      v25, v26, v27, vc2]
    simp only [Prod.mk.eta]
    exact (rv_val c tbl _ _).1
  · rw [p1Hi, mhi, Tactic.rf_get_x25, Tactic.rf_get_x11, q1.1, q1.2.1, q2.1, q2.2.1, v18, v19, v20, v22, v23, v24,
      v25, v26, v27, vc2]
    simp only [Prod.mk.eta]
    exact (rv_val c tbl _ _).2


/-! ## Room in `alphas` -/

/-- **A grown buffer holds its elements** at its new pointer, both pointers 8-aligned. -/
theorem elist_grown {env : Env} {m m' : MachineState} {a : Word} {need : Nat} {es : List (Word × Word)}
    (hg : Grown env m m' a need 16) (hq : (m.getMem (rvPtrAt a)).toNat % 8 = 0)
    (hq' : (m'.getMem (rvPtrAt a)).toNat % 8 = 0) (hle : es.length ≤ (m.getMem (rvCapAt a)).toNat)
    (hb : (m.getMem (rvPtrAt a)).toNat + (m.getMem (rvCapAt a)).toNat * 16 < 2 ^ 64)
    (hb' : (m'.getMem (rvPtrAt a)).toNat + (m.getMem (rvCapAt a)).toNat * 16 < 2 ^ 64)
    (he : EListAt m (m.getMem (rvPtrAt a)) es) : EListAt m' (m'.getMem (rvPtrAt a)) es := by
  obtain ⟨-, he⟩ := he
  refine ⟨by simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := he k hk
  simp only [EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1] at e0 e1 ⊢
  simp only [Transcript.add_ofNat_lit] at e0 e1 ⊢
  refine ⟨?_, ?_⟩
  · rw [Rv64mc.Proof.Runtime.GrownWords.Grown.word hg hq hq' (o := 16 * k + 0) (by omega) (by omega) hb hb']
    exact e0
  · rw [Rv64mc.Proof.Runtime.GrownWords.Grown.word hg hq hq' (o := 16 * k + 8) (by omega) (by omega) hb hb']
    exact e1

section Ga

open Rv64mc.Proof.Whir.VerifyWhirB

set_option rv_sym.heap true in
/-- **`alphas` made room for with values** (steps 213 to 221): `grow_one` when full, which copies `alphas` into a
    fresh buffer, apart from the rounds' buffer and the glued claims; `x20 := x11` moves the folded claim's last
    limb; then step 222 with `GInvF` and `alphas` below its capacity. -/
theorem ga_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need)
    (hgo : GoW env p L.rawVecE_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv r : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R M, GInvF env ret top regs m fp N0 lv r G cfg basis R M ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 426, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, hS, hRB, hg, hGL⟩, s, rate, rl, c, al, rs, tbl, α, β, hRd, hRv⟩
  have hF := PLift.up (And.intro hRd hRv)
  clear hRd hRv
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre hB
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hS (And.intro hRB (And.intro hg hGL)))
  clear hS hRB hg hGL
  rv_symT hp stop [444] with [hL, hlim] using [hgo]
  all_goals
    obtain ⟨hS, hRB, hg, hGL⟩ := hX.down
    obtain ⟨hRd, hRv⟩ := hF.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    obtain ⟨-, ⟨-, -, hb, hb'⟩, hl⟩ := hS.2.2.2.2.2.2.aV
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    simp only [BitVec.reduceAdd] at lM
    have w130 := hS.2.2.2.2.1
    have htop : 704 ≤ top.toNat := by omega
    have hfit := xb_fit hRB.2.2
  · obtain ⟨⟨hrun, v8, v21, v24, v26, vlo, vhi⟩, hrt⟩ := hRv
    refine hok _ _ ⟨⟨⟨rfl, w130, hS, rb_keep hRB hS.2.2.2.2.2.2.g.1 (Nat.le_refl _)
      (Nat.add_le_add_left (Nat.le_add_right _ _) _) htop (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl),
      hg, hGL⟩, s, rate, rl, c, al, rs, tbl, α, β, hRd, ⟨hrun, v8, v21, v24, v26, vlo, vhi⟩, hrt⟩, ?_⟩
    rw [w130] at hc
    have := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [cM] at hl ⊢
    rw [BitVec.lt_def]; exact Nat.lt_of_le_of_ne hl this
  all_goals
    obtain ⟨eC, eP, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    simp only [BitVec.reduceAdd] at eP
    have e296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
    have e304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
    obtain ⟨-, -, hlvL, hcR, -, -, -⟩ := xl_get hRB.1
    have hrF : r < FOf (LOf regs) lv := hcR ▸ hS.1
    have hpre := pre_le (LOf regs) lv hlvL
    have hsum : (DeriveConfigW.foldsOf (LOf regs)).sum + 2 ≤ LOf regs ∧ LOf regs ≤ 30 :=
      sum_le hS.2.2.2.2.2.2.w.2.2.2.2.2.2.2.1
    have hcap : (M.getMem (rvCapAt (top + 18446744073709551296#64))).toNat = aOf (LOf regs) lv + r := by
      rw [eC, ← hc, w130]; exact hRB.2.1
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  all_goals try rw [show Layouts.E.byteSize = 16 from rfl]
  · exact hb.imp id fun ⟨_, h, _⟩ => h
  · exact hb'
  · exact hb
  · exact hb'
  · omega
  · refine le_trans (Nat.add_le_add_left ((grow_le (L := LOf regs)).1 ?_) _)
      ((Nat.add_le_add_left (Nat.le_add_left _ _) _).trans hfit)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    omega
  · have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have e168 : (top + 18446744073709551168#64).toNat = top.toNat - 448 := by tn
    have hk1 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 320 →
        a.toNat ≠ top.toNat - 312 → m1.getMem a = M.getMem a := fun a h1 h2 h3 =>
        keep1_1 a (Tactic.le_of_toNat (by rw [e704]; exact h1)) fun ha => by
          simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
          rcases ha with rfl | rfl
          · exact h2 (by rw [eC, e296])
          · exact h3 (by rw [eP, e304])
    have hF1 : env.Frame top Tactic.F M m1 := Env.Frame.trans (Env.Frame.refl hnM) hret1_14 (by tn) fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      left
      rcases ha with rfl | rfl
      · rw [eC, e296]; omega
      · rw [eP, e304]; omega
    obtain ⟨S', hlt, kl⟩ := sm_grow hS hO0 hlim htr hro hnx hret1_14 hret1_25 hret1_15 (fun a ha => by
      simpa only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha) hret1_16 hret1_17
      ⟨hret1_19, hret1_20, hret1_21, hret1_22⟩ keep1_1 (by rw [← w130, cM]; exact hc)
    have hb24 := le_trans hret1_24 (Nat.add_le_add_left ((grow_le (L := LOf regs)).1 (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)) _)
    clear hret1_24
    set Y := m1.setMem (top + 18446744073709551168#64) (m1.getMem (top + 18446744073709551304#64)) with hY
    have hFY : env.Frame top Tactic.F M Y := fr_store hF1 (by tn) (by tn)
    have hnY : env.next Y = env.next m1 := Env.next_setMem_stack (by tn)
    have kY : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 320 →
        a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 448 → Y.getMem a = M.getMem a :=
        fun a h1 h2 h3 h4 => by
          rw [hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; exact h4))]
          exact hk1 a h1 h2 h3
    have kw : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551296 →
        c.toNat ≠ 18446744073709551304 → c.toNat ≠ 18446744073709551168 →
        Y.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 h2 h3 h4 => by
        have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
          rw [BitVec.toNat_add]; have := c.isLt; omega
        exact kY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
    obtain ⟨-, -, cGY, pGY, lGY⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Y
    obtain ⟨-, -, cGM, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    obtain ⟨-, -, -, pAY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
    simp only [BitVec.reduceAdd] at pGY lGY pGM lGM pAY
    have gc : vecCap Y (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
      rw [cGY, cGM]; exact kw _ (by decide) (by decide) (by decide) (by decide)
    have gp : vecPtr Y (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
      rw [pGY, pGM]; exact kw _ (by decide) (by decide) (by decide) (by decide)
    have gl : vecLen Y (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) := by
      rw [lGY, lGM]; exact kw _ (by decide) (by decide) (by decide) (by decide)
    have ap : vecPtr Y (top + 18446744073709551296#64) = m1.getMem (rvPtrAt (top + 18446744073709551296#64)) := by
      rw [pAY, hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168, e304]; omega)), eP]
    have hgb := buf_frame hS.2.2.2.2.2.2.g.1 hFY fun _ h => h.elim
    have hXY : XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + r) (rk regs m lv r) Y := by
      have hXB := hRB.2.2
      refine xb_of ?_ (fun j hj => ?_) (fun j hj => (folds_frame hXB hFY (fun _ h => h.elim) j hj).trans
        (xb_folds hXB j hj)) (xb_n0 hXB).1 ((xb_n0 hXB).2.trans hFY.1) (.inr ?_) ?_
      · have hfg := xb_fitG hXB
        rw [hnY, gsum_keep hS.2.2.2.2.2.2.g.1 gl gp hgb]
        generalize rk regs m lv r = K at hfit hfg ⊢
        generalize gSum M _ _ = Gs at hfg ⊢
        omega
      · rw [gl] at hj
        rw [gp]
        obtain ⟨-, ⟨-, -, hb2, -⟩, hlc⟩ := hS.2.2.2.2.2.2.g.1
        rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb2
        have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by omega
        rcases hb2 with hb2 | ⟨-, hb2, -⟩
        · omega
        unfold Env.Live at hb2
        have hnx' := env.heapEnd.isLt
        have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
            (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
        refine gOk_of_words (xb_gok hXB j hj) hFY.1 (Nat.le_refl _) fun c hc _ => hgb _ ?_ ?_
        · rw [toNat_add_ofNat (by omega), e]; omega
        · rw [toNat_add_ofNat (by omega), e]; omega
      · rw [ap]; have := hret1_17.1; have := (xb_n0 hXB).2; omega
      · have := xb_freshG hXB
        unfold FreshN at this ⊢
        rw [gc, gp]; exact this
    -- The values: memory kept but `alphas`' header, `alphas` copied, the transcript, the locals.
    obtain ⟨hpr, hEA, hRR, hlen, hap, hwg, hRt⟩ := hRd
    obtain ⟨⟨hrun, v8, v21, v24, v26, vlo, vhi⟩, hrt⟩ := hRv
    have hLv := hS.2.2.2.2.2.2
    have hPr := hP.down
    have hsp : (top + 18446744073709550912#64).toNat ≤ top.toNat - 416 := by rw [e704]; omega
    have A : Ag env top (top + 18446744073709551296#64) 16 M Y :=
      ag_trans (ag_call hret1_14 keep1_2 (fun b ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
        unfold InRange
        rcases ha with rfl | rfl
        · rw [eC, e296]; omega
        · rw [eP, e304, e296]; omega) hsp) (ag_store (by tn) (by tn) hret1_14.2.1)
    have HK : HeapKept env M Y := ag_heap A (by rw [e296]; omega)
    have nsp : ∀ b : Word, top.toNat - 304 ≤ b.toNat → ¬ InRange (top + 18446744073709551296#64) 16 b :=
      fun b hb h => by unfold InRange at h; rw [e296] at h; omega
    have eG : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
    have eR : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
    have dR : vecCap Y (hR top) = vecCap M (hR top) ∧ vecPtr Y (hR top) = vecPtr M (hR top) ∧
        vecLen Y (hR top) = vecLen M (hR top) :=
      hdr_keep A (by decide) (by decide) (by omega) fun b h1 _ => nsp b (by omega)
    obtain ⟨-, hwA, -, hdg⟩ := wg_get hwg
    have hx15 := hPr.2.2.2.2.2.2.2.1
    have h15a := hPr.2.2.2.2.2.1
    have hd : DigestAt Y (regs .x15) s.currentRoot := Transcript.digest_keep hdg fun y h1 h2 => A.2 y
      (by rw [toNat_alignToDword] at h1; exact nsp y (by omega)) (.inr (by rw [toNat_alignToDword] at h1; omega))
    -- `alphas`' new buffer.
    have hfr : (env.next M).toNat ≤ (vecPtr Y (hA top)).toNat := by rw [ap]; exact hret1_17.1
    have hEY : EVecF Y (hA top) al := by
      obtain ⟨hl1, hl2⟩ := hEA
      have hl1' : (vecLen M (top + 18446744073709551296#64)).toNat = al.length := hl1
      have nC : (M.getMem (rvCapAt (top + 18446744073709551296#64))).toNat =
          (vecCap M (top + 18446744073709551296#64)).toNat := by rw [eC, cM]
      refine ⟨by rw [kl]; exact hl1, ?_⟩
      rw [ap]
      rcases Nat.eq_zero_or_pos al.length with h0 | h0
      · rw [List.eq_nil_of_length_eq_zero h0]; exact Runtime.EBufW.nil (BitVec.isLt _)
      · rcases hb with hb0 | ⟨-, hlv, hal⟩
        · omega
        rcases hret1_21 with hy0 | ⟨-, -, hal'⟩
        · have := hret1_16; omega
        unfold Env.Live at hlv
        have hle' := hret1_17.2
        have h16' := hret1_16
        simp only [Layouts.E.byteSize] at hle'
        have := env.heapEnd.isLt
        refine (elist_grown ⟨hret1_16, hret1_17, hret1_18⟩ hal hal' ?_ ?_ ?_ ?_).keep fun b hb3 => ?_
        · simp only [List.length_map]; omega
        · omega
        · omega
        · simpa only [vecPtr_eq, Runtime.GrowOne.rvPtrAt_eq] using hl2
        · rw [hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
          unfold InRange at hb3
          simp only [List.length_map, Layouts.E.byteSize] at hb3
          have := hret1_14.2.1; rw [e168]; omega
    have hApY : VerifyWhirT.ApartV Y (hA top) 16 (hR top) 32 := by
      unfold VerifyWhirT.ApartV
      rw [dR.1, dR.2.1]
      obtain ⟨-, ⟨-, -, hbR, -⟩, -⟩ := hLv.rV
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbR
      rcases hbR with h0 | ⟨-, hlv, -⟩
      · exact .inr (.inl (BitVec.eq_of_toNat_eq h0))
      · unfold Env.Live at hlv
        have hlv' : (vecPtr M (hR top)).toNat + (vecCap M (hR top)).toNat * 32 ≤ (env.next M).toNat := hlv
        exact .inr (.inr (.inr (by omega)))
    have hRdY : RdF env top regs cfg lv r s rate rl al rs Y :=
      ⟨hpr, hEY, rvecF_keep hRR hLv.rV HK dR.2.1 dR.2.2, hlen, hApY,
        wg_heap hwg hLv.g.1 HK gp gl gc (gAp_keep (gAp_fresh (wg_get hwg).1 hLv.g.1 hfr) (wg_get hwg).1 hLv.g.1 HK gp)
          dR.2.1 dR.1 hd,
        show RtAt _ _ (Y.getMem (rpSlot top)) _ _ _ by
          rw [show Y.getMem (rpSlot top) = M.getMem (rpSlot top) from
            kw 18446744073709551024#64 (by decide) (by decide) (by decide) (by decide)]
          exact rtAt_heap hRt HK (.inr hfr) (freshUp_eq gc gp) fun _ => .inl ⟨rfl, freshUp_eq dR.1 dR.2.1⟩⟩
    have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hPr.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    obtain ⟨tk, hGk, hTk⟩ := hrun
    have T := tr_keep hTk ha360 htr hLv.base.2.2.1.2.1 A.1 fun b hb =>
      A.2 b (fun h => by unfold InRange at h; rw [e296] at h; omega) (hb.imp_right fun h => by omega)
    have e184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
    have e176 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have mlo : Y.getMem (p1Lo top) = M.getMem (p1Lo top) := kY _ (by rw [p1Lo, e184]; omega)
      (by rw [p1Lo, e184]; omega) (by rw [p1Lo, e184]; omega) (by rw [p1Lo, e184]; omega)
    have mhi : Y.getMem (p1Hi top) = M.getMem (p1Hi top) := kY _ (by rw [p1Hi, e176]; omega)
      (by rw [p1Hi, e176]; omega) (by rw [p1Hi, e176]; omega) (by rw [p1Hi, e176]; omega)
    refine hok _ _ ⟨⟨⟨rfl, by rw [kl]; exact w130, S', ⟨xl_keep hRB.1 fun c hc => ?_, by rw [kl]; exact hRB.2.1,
      hXY⟩, ?_, by unfold GLen; rw [gl]; exact hGL⟩, s, rate, rl, c, al, rs, tbl, α, β, hRdY, ⟨⟨tk, hGk, T⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (kw 18446744073709551088#64 (by decide) (by decide) (by decide) (by decide)).trans hrt⟩, hlt⟩
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide) (by decide) (by decide)
    · unfold Ground
      rw [hY, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; omega)),
        hk1 _ (by omega) (by omega) (by omega)]
      exact hg
    · exact v8
    · exact v21
    · exact v24
    · exact v26
    · rw [mlo]; exact vlo
    · rw [mhi]; exact vhi

end Ga

end Rv64mc.Proof.Whir.VerifyWhirW
