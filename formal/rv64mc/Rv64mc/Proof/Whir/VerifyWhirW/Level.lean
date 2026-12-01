/-
  Rv64mc.Proof.Whir.VerifyWhirW.Level

  A level's start in `verify_whir::<verify_stacked_opening::{closure#1}>` with values (template steps 51 to 108), the
  twin of `VerifyWhirB.lvl_okB`: from `VInvF` to the round loop's head with `RInvF` at no round. The level's pair is
  `(F, rate)` (`drop_pairs`, from `derive_config`'s shape), so the run is `foldRoundsAcc F` from the level's claim,
  `alphas` and no round, then the tail (`whirLevels_acc`). The claim moves from (`sp + 0x128`, `x23`) to (`x25`,
  `sp + 0x138`); the rounds' vector is fresh from `alloc`, empty, at or above `NEXT`, so it lies apart from `alphas`'
  buffer and the glued claims' bytes, which lie below it (`rdF_new`); the level's call and stores write only the
  frame and above `NEXT`, so the transcript and the root are kept (`runAt_frame`).

  ## Main results

  * `drop_pairs`, `runAt_frame`, `rdF_new`, `lvl_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Level
import Rv64mc.Proof.Whir.VerifyWhirW.Defs
import Rv64mc.Proof.Transcript.SpongeMem

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB (LOf FOf)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)

/-- **The level's pair**: `derive_config`'s folds are `foldsOf L` and its rates as many, so level `lv`'s pair is
    `(FOf L lv, rate)`. -/
theorem drop_pairs {L r lv : Nat} {cfg : Model.WhirConfigRust} (h : Model.deriveConfigRust L r = some cfg)
    (hlv : lv < (foldsOf L).length) :
    (pairsOf cfg).drop lv = (FOf L lv, cfg.logInvRates.getD lv 0) :: (pairsOf cfg).drop (lv + 1) := by
  obtain ⟨hf, hr, -⟩ := DeriveConfigW.shape h
  have h1 := DeriveConfigW.length_foldsOf L
  have h2 := DeriveConfigW.length_ratesOf L r
  have hlen : lv < (pairsOf cfg).length := by
    simp only [pairsOf, List.length_zip, hf, hr]; omega
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  simp only [pairsOf, List.getElem_zip, FOf, hf, hr, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlv, Option.getD_some]
  rw [List.getElem?_eq_getElem (show lv < (DeriveConfigW.ratesOf L r).length by omega), Option.getD_some]

/-- **The run across a frame writing nothing of the caller's**: the transcript in a caller's frame, its proof owned. -/
theorem runAt_frame {env : Env} {M X : MachineState} {top a : Word} {G : Option (Unit × Model.TState)}
    {k : Model.TM Unit} (h : RunAt env M a G k) (hf : env.Frame top Tactic.F M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hO : OwnedT env M top a) (ha : top.toNat ≤ a.toNat) : RunAt env X a G k := by
  obtain ⟨tk, hG, ht⟩ := h
  exact ⟨tk, hG, ht.frameF hf hnx hlim ⟨ha, hO.1.2⟩ hO.2.1⟩

/-- A vector's first `n` bytes of buffer, `n` at most its capacity's, are kept by a memory keeping the heap. -/
private theorem buf_keeps {env : Env} {M X : MachineState} {h : Word} {s n : Nat} (hV : VecT env M h s)
    (hH : HeapKept env M X) (hn : n ≤ s * (vecCap M h).toNat) : Keeps M X (vecPtr M h) n := by
  intro b hb
  obtain ⟨-, ⟨-, -, hb', -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb'
  unfold InRange at hb
  rcases hb' with h0 | ⟨-, hl, -⟩
  · rw [h0, Nat.mul_zero] at hn; omega
  · unfold Env.Live at hl
    rw [Nat.mul_comm] at hn
    exact hH.2 b (by omega)

/-- A vector's buffer lies below `NEXT`, or it has no capacity. -/
private theorem buf_below {env : Env} {M : MachineState} {h : Word} {s : Nat} (hV : VecT env M h s) :
    (vecCap M h).toNat = 0 ∨ (vecPtr M h).toNat + s * (vecCap M h).toNat ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb', -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb'
  rcases hb' with h0 | ⟨-, hl, -⟩
  · exact .inl h0
  · unfold Env.Live at hl; rw [Nat.mul_comm]; exact .inr hl

/-- A vector's header read alike in two memories agreeing on its three words. -/
private theorem hdr_eq {M X : MachineState} {a : Word} (h0 : X.getMem a = M.getMem a)
    (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64)) (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) :
    vecCap X a = vecCap M a ∧ vecPtr X a = vecPtr M a ∧ vecLen X a = vecLen M a := by
  rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq,
    Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
  exact ⟨h0, h8, h16⟩

/-- **A glued claim kept** by a memory keeping its 80 bytes and the heap. -/
private theorem glued_keep {env : Env} {M X : MachineState} {a : Word} {g : Model.GluedClaimRust}
    (h : GluedClaimAt env M a g) (hk : Keeps M X a 80) (ha : a.toNat + 80 < 2 ^ 64) (hH : HeapKept env M X) :
    GluedClaimAt env X a g ∧ ∀ b, WFoot X a g.weight b ↔ WFoot M a g.weight b := by
  have get : ∀ k, k + 8 ≤ 80 → X.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk' => keeps_get hk ha hk'
  have vk : ∀ k, k + 24 ≤ 80 → Keeps M X (a + BitVec.ofNat 64 k) Layouts.Vec.byteSize := fun k hk' =>
    hk.mono (by rw [toNat_add_ofNat (by omega)]; omega)
      (by simp only [Layouts.Vec.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
  have va : ∀ k, k + 24 ≤ 80 → (a + BitVec.ofNat 64 k).toNat + Layouts.Vec.byteSize < 2 ^ 64 := fun k hk' => by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  have pk : ∀ k, k + 24 ≤ 80 → vecPtr X (a + BitVec.ofNat 64 k) = vecPtr M (a + BitVec.ofNat 64 k) :=
      fun k hk' => by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact get (k + 8) (by omega)
  obtain ⟨hs, hf, hw⟩ := h
  refine ⟨⟨hs.keep
    (by simp only [Layouts.GluedClaim.scalar, Layouts.E.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
    (hk.mono (by simp only [Layouts.GluedClaim.scalar]; rw [toNat_add_ofNat (by omega)]; omega)
      (by simp only [Layouts.GluedClaim.scalar, Layouts.E.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)),
    by rw [get _ (by decide)]; exact hf, ?_⟩, fun b => ?_⟩
  · cases hg : g.weight with
    | ood point =>
      rw [hg] at hw
      obtain ⟨ht, ptr, cap, hv, hl⟩ := hw
      exact ⟨by rw [get _ (by decide)]; exact ht, ptr, cap,
        hv.keep (va 8 (by decide)) (vk 8 (by decide)) fun he => he.keep (hH.keeps (by rwa [List.length_map])),
        hH.live hl⟩
    | queries ml qs qw =>
      rw [hg] at hw
      obtain ⟨ht, ⟨p1, c1, hv1, hl1⟩, p2, c2, hv2, hl2⟩ := hw
      exact ⟨by rw [get _ (by decide)]; exact ht,
        ⟨p1, c1, hv1.keep (va 0 (by decide)) (vk 0 (by decide)) fun he => he.keep (hH.keeps hl1), hH.live hl1⟩,
        p2, c2, hv2.keep (va 24 (by decide)) (vk 24 (by decide)) fun he =>
          he.keep (hH.keeps (by rwa [List.length_map])), hH.live hl2⟩
  · cases g.weight with
    | ood point => simp only [WFoot]; rw [pk 8 (by decide)]
    | queries ml qs qw => simp only [WFoot]; rw [pk 0 (by decide), pk 24 (by decide)]

/-- A weight's buffers lie below `NEXT`. -/
private theorem wfoot_lt {env : Env} {M : MachineState} {a b : Word} {w : Model.GluedWeightRust}
    (h : GluedWeightEvaluate.GluedWeightAt env M a w) (hb : WFoot M a w b) : b.toNat < (env.next M).toNat := by
  cases w with
  | ood point =>
    obtain ⟨-, ptr, cap, hv, hl⟩ := h
    unfold WFoot InRange at hb; unfold Env.Live at hl
    rw [hv.ptr_eq] at hb; simp only [Layouts.E.byteSize] at hl; omega
  | queries ml qs qw =>
    obtain ⟨-, ⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩⟩ := h
    unfold WFoot InRange at hb; unfold Env.Live at l1 l2
    rw [v1.ptr_eq, v2.ptr_eq] at hb; simp only [Layouts.E.byteSize] at l2; omega

/-- **The round loop's locals at a level's start**: `alphas` and the glued claims kept by a frame writing nothing of
    the caller's, their headers kept; the rounds' vector empty, its buffer at or above `NEXT`. -/
theorem rdF_new {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {M X : MachineState}
    (hd : (pairsOf cfg).drop lv = (FOf (LOf regs) lv, rate) :: rest)
    (hEA : EVecF M (hA top) s.alphas) (hW : WG env top (regs .x15) s.glued s.currentRoot M)
    (hVA : VecT env M (hA top) 16) (hVG : VecT env M (hG top) 80)
    (hF : env.Frame top Tactic.F M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (h8 : (regs .x15).toNat % 8 = 0)
    (hh : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551312#64 ∨
      c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) →
      X.getMem (top + c) = M.getMem (top + c))
    (hRl : vecLen X (hR top) = 0#64) (hRp : (env.next M).toNat ≤ (vecPtr X (hR top)).toNat) {rp : Word}
    (hRt : RtAt env top rp cfg.logInvRates false M) (h70 : X.getMem (rpSlot top) = rp) :
    RdF env top regs cfg lv 0 s rate rest s.alphas [] X := by
  have hH := HeapKept.of_frame hF hnx fun _ h => h.elim
  have e : ∀ c d : Word, top + c + d = top + (c + d) := fun c d => BitVec.add_assoc top c d
  obtain ⟨ca, pa, na⟩ := hdr_eq (M := M) (X := X) (a := hA top) (hh _ (.inl rfl))
    (by rw [e]; exact hh _ (.inr (.inl (by decide)))) (by rw [e]; exact hh _ (.inr (.inr (.inl (by decide)))))
  obtain ⟨cg, pg, ng⟩ := hdr_eq (M := M) (X := X) (a := hG top) (hh _ (.inr (.inr (.inr (.inl rfl)))))
    (by rw [e]; exact hh _ (.inr (.inr (.inr (.inr (.inl (by decide)))))))
    (by rw [e]; exact hh _ (.inr (.inr (.inr (.inr (.inr (by decide)))))))
  obtain ⟨la, ea⟩ := hEA
  obtain ⟨⟨lg, eg⟩, ga, -, hd'⟩ := wg_get hW
  have lea := hVA.2.2
  have leg := hVG.2.2
  have bA := buf_below hVA
  have bG := buf_below hVG
  refine ⟨hd, ⟨by rw [na]; exact la, by
      rw [pa]
      refine ea.keep (buf_keeps hVA hH ?_)
      simp only [Layouts.E.byteSize, List.length_map]
      rw [← la]; exact Nat.mul_le_mul_left _ lea⟩,
    ⟨by rw [hRl]; rfl, by
      simp only [foldWords, List.flatMap_nil]
      exact ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩⟩,
    rfl, ?_, ?_, show RtAt _ _ (X.getMem (rpSlot top)) _ _ _ by
      rw [h70]; exact rtAt_heap hRt hH (freshUp_eq ca pa) (freshUp_eq cg pg) fun _ => .inr hRp⟩
  · unfold VerifyWhirT.ApartV
    rw [ca, pa]
    rcases bA with h0 | h0
    · exact .inl (BitVec.eq_of_toNat_eq h0)
    · exact .inr (.inr (.inl (by omega)))
  -- the glued claims: each one's 80 bytes in `glued`'s live buffer
  have hc : ∀ j, j < s.glued.length → Keeps M X (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) 80 ∧
      (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)).toNat + 80 < 2 ^ 64 ∧
      (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)).toNat + 80 ≤ (env.next M).toNat := fun j hj => by
    have hcap : 80 * (j + 1) ≤ 80 * (vecCap M (hG top)).toNat := Nat.mul_le_mul_left _ (by omega)
    have hb := buf_keeps hVG hH hcap
    have hlt : (vecPtr M (hG top)).toNat + 80 * (vecCap M (hG top)).toNat ≤ (env.next M).toNat := by
      rcases bG with h0 | h0
      · rw [h0] at hcap; simp at hcap
      · exact h0
    have := (env.next M).isLt
    have e' : (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)).toNat = (vecPtr M (hG top)).toNat + 80 * j :=
      toNat_add_ofNat (by omega)
    exact ⟨hb.mono (by omega) (by rw [e']; omega), by rw [e']; omega, by rw [e']; omega⟩
  have hgk := fun j (hj : j < s.glued.length) => glued_keep (eg j hj) (hc j hj).1 (hc j hj).2.1 hH
  refine wg_of ⟨by rw [ng]; exact lg, fun j hj => by rw [pg]; exact (hgk j hj).1⟩ ?_ ?_ ?_
    (gOwn_keep (wg_own hW) pg cg fun j hj b hb => ((hgk j hj).2 b).1 hb) (wg_small hW)
  · intro j hj b hb
    rw [pg, ca, pa] at *
    refine ga j hj b ?_
    rcases hb with hb | hb
    · exact .inl hb
    · exact .inr (((hgk j hj).2 b).1 hb)
  · intro j hj b hb hr
    rw [pg] at hb
    unfold InRange at hr
    rcases hb with hb | hb
    · unfold InRange at hb; have := (hc j hj).2.2; omega
    · have := wfoot_lt (eg j hj).2.2 (((hgk j hj).2 b).1 hb); omega
  · refine Rv64mc.Proof.Transcript.digest_keep hd' fun y h1 h2 => hF.getMem_above hlim ?_ id
    rw [toNat_alignToDword] at h1; omega

section Lvl

open Rv64mc.Proof.Whir.VerifyWhirB
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM VInv RInv LvM RdW base_slot tr_frame base_call fr_store spill_ok idx8
  shl3 rinv_of)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq, and_self])

set_option hygiene false in
/-- A word of the frame at or above the stack pointer. -/
local macro "tl" : tactic =>
  `(tactic| exact Tactic.le_of_toNat
    (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))

-- `lvl_okB`'s run with the level's run, claim and locals carried.
set_option maxHeartbeats 530000 in
set_option rv_sym.heap true in
/-- **A level's start with values** (step 51): to the round loop's head with no round done. -/
theorem lvl_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 704 + needA ≤ need) (hnH : 704 + needH ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hrl : ∀ R M, RInvF env ret top regs m fp N0 lv 0 G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInvF env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hV, h6, h12L, hg, h27, hXB, h20, hGL⟩, s, hRun, hc1, hx23, hEA, hWG, hRt⟩
  obtain ⟨h2, h21, h19, h18, h26, h11, hlv, h12, hw6, ha6, hw25, ha25, hq, hB, h8, hvA, hlA, hpA, hG, hfA, hfG,
    hAG⟩ := hV
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨-, ld6, al6⟩ := idx8 hw6 ha6 hlv hW
  obtain ⟨e25, ld25, al25⟩ := idx8 hw25 ha25 hlv hW
  have hlvL : lv < (foldsOf (LOf regs)).length := by omega
  have hFv : M.getMem (R .x6 + BitVec.ofNat 64 lv <<< 3) = BitVec.ofNat 64 (FOf (LOf regs) lv) := by
    rw [shl3 hw6 hlv, h6]; exact xb_folds hXB lv hlvL
  have hF46 := folds_le (LOf regs) lv hlvL
  have hlr : lv < cfg.logInvRates.length := by
    rw [(DeriveConfigW.shape hcfg).2.1, DeriveConfigW.length_ratesOf]
    rw [DeriveConfigW.length_foldsOf] at hlvL; exact hlvL
  have hRv : M.getMem (R .x25 + BitVec.ofNat 64 lv <<< 3) = BitVec.ofNat 64 (cfg.logInvRates.getD lv 0) := by
    rw [shl3 hw25 hlv, rtAt_word hRt hlr, List.getD_eq_getElem _ _ hlr]
  have hd := drop_pairs hcfg hlvL
  have hRun' : RunAt env M (regs .x10) G (foldRoundsAcc (FOf (LOf regs) lv - 0) s.claim s.alphas [] >>=
      tailOf regs cfg basis lv (cfg.logInvRates.getD lv 0) ((pairsOf cfg).drop (lv + 1)) s) := by
    rw [Nat.sub_zero]; rw [hd, whirLevels_acc] at hRun; exact hRun
  have hZ := PLift.up (And.intro hRun' (And.intro hc1 (And.intro hx23 (And.intro hEA (And.intro hWG
    (And.intro hd (And.intro hRt hRv)))))))
  clear hRun hRun' hc1 hx23 hEA hWG hd hcfg hRt hRv
  have hR := And.intro h2 (And.intro h21 (And.intro h19 (And.intro h18 (And.intro h26 (And.intro h11 h20)))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro hvA (And.intro hlA (And.intro hpA (And.intro hG
    (And.intro hfA (And.intro hfG (And.intro hAG (And.intro hq (And.intro hXB (And.intro hg h27))))))))))))
  clear hB h8 hvA hlA hpA hG hfA hfG hAG hq hXB hg h27
  rv_symT hp stop [260, 482] with [hL, hlim, al6, al25] using [hal, hhe]
  all_goals try exact ld6
  all_goals
    obtain ⟨hB, h8, hvA, hlA, hpA, hG, hfA, hfG, hAG, hq, hXB, hg, h27⟩ := hX.down
    have hlay := env.layout
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have htop := hW.top_le
    obtain ⟨c1, c2, c3, c4, c5⟩ := fold_words hF46.1 hF46.2
    rw [← hFv] at c1 c2 c3 c4 c5
  -- `32 F` too large: `handle_error`
  · intro _ _ _ _ _ _; exact absurd c1 hc
  -- no fold
  · exact absurd hc c3
  -- `32 F = 0`
  · exact absurd hc_2 c2
  · rw [c4]; omega
  · have hb := xb_fit hXB
    rw [remN_split hlvL (by rw [qs_len hq]; exact hlvL)] at hb
    unfold roundsN at hb
    unfold Runtime.AllocB.allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [c4]
    simp only [show FOf (LOf regs) lv ≠ 0 by omega, ↓reduceIte] at hb
    generalize FOf (LOf regs) lv * (nsN 4 + gaN (LOf regs)) = P at hb
    omega
  -- `alloc` returned null: `handle_error`
  · intro _ _ _ _ _ _; exfalso; have := hret2_16; rw [hc] at this; simp at this; omega
  -- no fold
  · exact absurd hc c3
  -- the rounds' block, the spills, the round loop's head
  · have hF1 : env.Frame top Tactic.F M _ := Env.Frame.trans (by
      repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn) hret2_14 (by tn) (fun _ h => False.elim h)
    have hT := tr_frame (ret := ret) (by
      repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn) hO0 (by tn) (by omega) hret2_14 (fun _ h => False.elim h)
    obtain ⟨b2, -⟩ := base_call (ret := ret) (by
      repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn) hlim htr hro hret2_14 hret2_20 hret2_15 (fun _ h => False.elim h) (fun a h _ => keep2_1 a h)
      hT.1 hT.2
    have hq1 := hret2_14.1
    have hbud := hret2_19
    unfold Runtime.AllocB.allocBudget at hbud
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hbud
    rw [c4] at hbud
    have h704 : 704 ≤ top.toNat := by omega
    gen_mem
    have hFX : env.Frame top Tactic.F M X := by
      rw [← hXe]
      repeat' (first | exact hF1 | refine fr_store ?_ ?_ ?_)
      all_goals tn
    have hnX : env.next X = env.next m2 := by
      rw [← hXe]
      repeat rw [Env.next_setMem_stack (by tn)]
    have hh : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨
        c = 18446744073709551312#64 ∨ c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨
        c = 18446744073709551336#64) → X.getMem (top + c) = M.getMem (top + c) := fun c hc => by
      rw [← hXe]
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (rd; rw [keep2_1 _ (by tl)]; rd)
    refine hrl _ _ ⟨⟨rinv_of (spill_ok b2 hO0 hlim hnx htop h16 hF1 hn0 hvA hpA hG hfA hfG hAG ?_ h8 ?_ ?_ ?_ ?_
      (.inr ⟨by omega, by unfold Env.Live; omega, hret2_17⟩) (by omega) rfl (.inr hret2_16) hlv h12 hw6 ha6 hw25
      ha25 hq (shl3 hw6 hlv) hXe.symm) rfl h8 rfl hlA rfl rfl hc, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      refine (keep2_1 _ ?_).trans ?_
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tl
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd
    iterate 4 exact (keep2_1 _ (by tl)).trans (by rd)
    · obtain ⟨-, -, cX, pX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
      simp only [BitVec.reduceAdd] at pX
      refine xl_of ?_ ?_ hlvL ?_ ?_ rfl ?_
      · rw [← hXe]; rd; rw [keep2_1 _ (by tl)]; rd; exact h6
      · rw [← hXe]; rd; exact h12L
      · rw [cX, ← hXe]; rd; exact c5
      · unfold FreshN; right; rw [pX, ← hXe]; rd; have := (xb_n0 hXB).2; omega
      · rw [← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
    · unfold Ground
      rw [← hXe]
      simp (disch := first | decide | assumption) only [get_slot_hi]
      rw [keep2_1 _ (Tactic.le_of_toNat (by tn))]
      simp (disch := first | decide | assumption) only [get_slot_hi]
      exact hg
    · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
      obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
      simp only [BitVec.reduceAdd] at lX lM
      rw [lX, ← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
      rw [← lM, hlA, h27, Nat.add_zero]
    · have hb := xb_fit hXB
      refine xb_frame hXB hG.1 hFX (fun _ h => h.elim) ?_ (by rw [h27]; omega) hh
      rw [hnX, h27, remN_split hlvL (by rw [qs_len hq]; exact hlvL)]
      unfold roundsN rcN
      simp only [show FOf (LOf regs) lv ≠ 0 by omega, ↓reduceIte, Nat.sub_zero]
      generalize FOf (LOf regs) lv * (nsN 4 + gaN (LOf regs)) = P
      omega
    · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
      obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
      simp only [BitVec.reduceAdd] at lX lM
      unfold GLen at hGL ⊢
      rw [lX, ← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
      rw [← lM]; exact hGL
    · obtain ⟨hRun', hc1, hx23, hEA, hWG, hd, hRt, hRv⟩ := hZ.down
      obtain ⟨-, -, -, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
      simp only [BitVec.reduceAdd] at pX lX
      have hRl : vecLen X (hR top) = 0#64 := by rw [lX, ← hXe]; rd
      have hRp : (env.next M).toNat ≤ (vecPtr X (hR top)).toNat := by
        rw [pX, ← hXe]; rd; have := (xb_n0 hXB).2; omega
      refine ⟨s, _, _, s.claim, s.alphas, [], rdF_new hd hEA hWG hvA hG.1 hFX hnM (by omega) hro
        hpre.2.2.2.2.2.1 hh hRl hRp hRt ?_, runAt_frame hRun' hFX hnM (by omega) hB.2.2.1 htr, ?_, ?_, ?_⟩
      · rw [← hXe]; rd
      · exact hc1
      · rw [← hXe]; rd; exact hx23
      · have hl := rtAt_live hRt
        rw [← hXe]; rd; rw [keep2_1 _ (by tl)]; rd
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e25]; tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e25]; tn))]
        exact hRv

end Lvl

end Rv64mc.Proof.Whir.VerifyWhirW
