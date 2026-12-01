/-
  Rv64mc.Proof.Whir.VerifyWhirW.RoundN

  The round's `next_scalars(4)` in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template
  steps 130 to 137), the twin of `VerifyWhirB.ns_okB`: from `RInvF` to `NInvF`. The round's run is
  `TM.nextScalars 4`, then `afterNs` and `kOf` (`run_ns`); the call's functional contract (`NextScalars.spec`)
  gives the slot's table and the transcript's state where the mirror returns, the `Err` tag where it fails, and the
  open obligation `NsPay` the `Err` payload apart from `Ok`'s niche.

  The round's locals (`RdF`) are kept by any memory agreeing with the old one on the heap below `NEXT`, the three
  headers and the root (`rdF_keep`), as every call and stack store of the round does.

  ## Main definitions

  * `NsPay`, `NsS`, `NsQ`, `NsF`

  ## Main results

  * `nsF_of`, `nsS_of`, `nsQ_read`, `vec_tag`, `run_ns`, `buf_keeps`, `hdr_eq`, `glued_keep`, `rdF_keep`, `slot_ns4`,
    `ns_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundN
import Rv64mc.Proof.Whir.VerifyWhirW.Defs
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Spec.Transcript.NextScalars

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM base_call rinv_call)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `next_scalars`' functional form -/

/-- **A callee obligation, discharged in `Pay`**: where `Transcript::next_scalars` returns `Err`, the
    `VerifierError` it writes at the slot's `+ 8` is not `Result<(), VerifierError>`'s `Ok` niche. -/
def NsPay (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (NextScalars.Pre env t) (fun regs _ _ m' => ErrPay m' (regs .x10))
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `next_scalars`' functional precondition, sealed for the executor. -/
@[irreducible] def NsS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  NextScalars.Pre env t regs m

/-- `next_scalars`' functional postcondition, sealed for the executor. -/
@[irreducible] def NsQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NextScalars.Post env t regs m r' m'

/-- **`next_scalars` with no abort and its values**: `NsW` with the functional contract and `NsPay`. -/
def NsF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need
    (fun regs m => (Transcript.NextScalarsB.PreB env regs m ∧ NsS env t regs m) ∧ NsS env t regs m)
    (fun regs m r' m' => ((Transcript.NextScalarsEB.PostE env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget regs m) ∧
      NsQ env t regs m r' m') ∧ ErrPay m' (regs .x10))
    (NextScalar.Out Layouts.ResultVecE.byteSize)

theorem nsF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : NsW env p i need)
    (hs : NextScalars.spec env p i need) (hP : NsPay env p i need) : NsF env p i need := by
  intro t; unfold NsS NsQ; exact (hB.of_holds (hs t)).of_holds (hP t)

theorem nsS_of {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState}
    (h : NextScalars.Pre env t regs m) : NsS env t regs m := by
  unfold NsS; exact h

/-- **`next_scalars(4)`'s postcondition read**: the `Err` tag where the mirror fails, a fresh vector of its result
    and the transcript at its state where it returns. -/
theorem nsQ_read {env : Env} {t : Model.TState} {r : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} {a T : Word} (h : NsQ env t r m r' m') (h10 : r .x10 = a) (h11 : r .x11 = T)
    (h12 : r .x12 = 4#64) :
    ((Model.TM.nextScalars 4).run t = none → m'.getMem a = 18446744073709551615#64) ∧
      ∀ xs t', (Model.TM.nextScalars 4).run t = some (xs, t') →
        Spec.Multilinear.FreshVecE env m m' a xs ∧ TranscriptAt env m' T t' := by
  unfold NsQ NextScalars.Post at h
  rw [h12, h10, h11, show (4#64 : Word).toNat = 4 from rfl] at h
  refine ⟨fun hn => ?_, fun xs t' hs => ?_⟩
  · rw [hn] at h
    simpa [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag] using h
  · rw [hs] at h; exact h

/-- A slot holding a vector does not hold the `Err` niche in its first word. -/
theorem vec_tag {m : MachineState} {a ptr : Word} {cap : Nat} {xs : List (Word × Word)}
    (h : VecAt EListAt m a ptr cap xs) : m.getMem a ≠ 18446744073709551615#64 := by
  intro e
  have hc := h.cap_eq
  have hl := h.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq, e] at hc
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this; omega

/-! ## The round's run -/

/-- **The round's run from the loop's head**: `next_scalars(4)`, then `afterNs` and what follows the round. -/
theorem run_ns {regs : Reg → Word} {cfg : Model.WhirConfigRust} {basis : List E → Option E} {lv r rate : Nat}
    {rest : List (ℕ × ℕ)} {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound}
    (hr : r < FOf (LOf regs) lv) :
    foldRoundsAcc (FOf (LOf regs) lv - r) c al rs >>= tailOf regs cfg basis lv rate rest s =
      Model.TM.nextScalars 4 >>= fun tbl => afterNs c tbl >>= kOf regs cfg basis lv r rate rest s al rs := by
  rw [show FOf (LOf regs) lv - r = (FOf (LOf regs) lv - (r + 1)) + 1 by omega, acc_succ, foldRound_eq, bind_assoc]

/-! ## The round's locals kept -/

/-- A vector's first `n` bytes of buffer, `n` at most its capacity's, are kept by a memory keeping the heap. -/
theorem buf_keeps {env : Env} {M X : MachineState} {h : Word} {s n : Nat} (hV : VecT env M h s)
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

/-- A vector's header read alike in two memories agreeing on its three words. -/
theorem hdr_eq {M X : MachineState} {a : Word} (h0 : X.getMem a = M.getMem a)
    (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64)) (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) :
    vecCap X a = vecCap M a ∧ vecPtr X a = vecPtr M a ∧ vecLen X a = vecLen M a := by
  rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq,
    Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
  exact ⟨h0, h8, h16⟩

/-- **A glued claim kept** by a memory keeping its 80 bytes and the heap. -/
theorem glued_keep {env : Env} {M X : MachineState} {a : Word} {g : Model.GluedClaimRust} (h : GluedClaimAt env M a g)
    (hk : Keeps M X a 80) (ha : a.toNat + 80 < 2 ^ 64) (hH : HeapKept env M X) :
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

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A word of the three headers, `[top - 320, top - 248)`, read through `hk`. -/
local macro "hdw" : tactic => `(tactic| (
  apply hk <;> simp only [VerifyWhirW.hA, VerifyWhirW.hG, VerifyWhirW.hR, BitVec.add_assoc, BitVec.reduceAdd] <;>
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega))

/-- **The round's locals kept** by a memory agreeing on the heap below `NEXT`, the three headers
    (`[top - 320, top - 248)`), the rates' pointer (`sp + 0x70`) and the root's 32 bytes. -/
theorem rdF_keep {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv r : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {al : List E} {rs : List FoldRound}
    {M X : MachineState} (h : RdF env top regs cfg lv r s rate rest al rs M) (hVA : VecT env M (hA top) 16)
    (hVR : VecT env M (hR top) 32) (hVG : VecT env M (hG top) 80) (hH : HeapKept env M X)
    (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 320 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hrt : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 → X.getMem y = M.getMem y)
    (h8 : (regs .x15).toNat % 8 = 0) (h70 : X.getMem (rpSlot top) = M.getMem (rpSlot top)) :
    RdF env top regs cfg lv r s rate rest al rs X := by
  obtain ⟨hp, ⟨la, ea⟩, ⟨lr, er⟩, hl, hap, hW, hRt⟩ := h
  obtain ⟨⟨lg, eg⟩, ga, gr, hd⟩ := wg_get hW
  obtain ⟨ca, pa, na⟩ := hdr_eq (M := M) (X := X) (a := hA top) (by hdw) (by hdw) (by hdw)
  obtain ⟨cr, pr, nr⟩ := hdr_eq (M := M) (X := X) (a := hR top) (by hdw) (by hdw) (by hdw)
  obtain ⟨cg, pg, ng⟩ := hdr_eq (M := M) (X := X) (a := hG top) (by hdw) (by hdw) (by hdw)
  have lea := hVA.2.2
  have ler := hVR.2.2
  have leg := hVG.2.2
  refine ⟨hp, ⟨by rw [na]; exact la, by
      rw [pa]
      refine ea.keep (buf_keeps hVA hH ?_)
      simp only [Layouts.E.byteSize, List.length_map]
      rw [← la]; exact Nat.mul_le_mul_left _ lea⟩,
    ⟨by rw [nr]; exact lr, by
      rw [pr]
      refine er.keep (buf_keeps hVR hH ?_)
      simp only [Layouts.E.byteSize, foldWords_length]
      rw [← lr]; omega⟩, hl, by unfold VerifyWhirT.ApartV; rw [ca, cr, pa, pr]; exact hap, ?_,
    show RtAt _ _ (X.getMem (rpSlot top)) _ _ _ by
      rw [h70]; exact rtAt_heap hRt hH (freshUp_eq ca pa) (freshUp_eq cg pg) fun _ => .inl ⟨rfl, freshUp_eq cr pr⟩⟩
  -- the glued claims: each one's 80 bytes in `glued`'s live buffer
  have hc : ∀ j, j < s.glued.length → Keeps M X (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)) 80 ∧
      (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)).toNat + 80 < 2 ^ 64 := fun j hj => by
    have hcap : 80 * (j + 1) ≤ 80 * (vecCap M (hG top)).toNat := Nat.mul_le_mul_left _ (by omega)
    have hb := buf_keeps hVG hH hcap
    have hlt : (vecPtr M (hG top)).toNat + 80 * (vecCap M (hG top)).toNat < 2 ^ 64 := by
      obtain ⟨-, ⟨-, -, hb', -⟩, -⟩ := hVG
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
        ← Runtime.VecHdrT.vecPtr_eq] at hb'
      have := (env.next M).isLt
      rcases hb' with h0 | ⟨-, hl', -⟩
      · rw [h0] at hcap; simp at hcap
      · unfold Env.Live at hl'; rw [Nat.mul_comm]; omega
    have e : (vecPtr M (hG top) + BitVec.ofNat 64 (80 * j)).toNat = (vecPtr M (hG top)).toNat + 80 * j :=
      toNat_add_ofNat (by omega)
    exact ⟨hb.mono (by omega) (by rw [e]; omega), by rw [e]; omega⟩
  have hgk := fun j (hj : j < s.glued.length) =>
    glued_keep (eg j hj) (hc j hj).1 (hc j hj).2 hH
  refine wg_of ⟨by rw [ng]; exact lg, fun j hj => by rw [pg]; exact (hgk j hj).1⟩ ?_ ?_ ?_
    (gOwn_keep (wg_own hW) pg cg fun j hj b hb => ((hgk j hj).2 b).1 hb) (wg_small hW)
  · intro j hj b hb
    rw [pg, ca, pa] at *
    refine ga j hj b ?_
    rcases hb with hb | hb
    · exact .inl hb
    · exact .inr (((hgk j hj).2 b).1 hb)
  · intro j hj b hb
    rw [pg, cr, pr] at *
    refine gr j hj b ?_
    rcases hb with hb | hb
    · exact .inl hb
    · exact .inr (((hgk j hj).2 b).1 hb)
  · refine Transcript.digest_keep hd fun y h1 h2 => hrt y ?_ h2
    rw [toNat_alignToDword] at h1; omega

/-- **`next_scalars(4)`'s arguments**: the slot `sp + 0x140` and the transcript as `SlotArgs` places them. -/
theorem slot_ns4 {env : Env} {top : Word} {regs : Reg → Word} {M : MachineState} (r : Reg → Word)
    (hO : OwnedT env M top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (r2 : r .x2 = top + 18446744073709550912#64)
    (r10 : r .x10 = top + 18446744073709551232#64) (r11 : r .x11 = regs .x10) :
    NextScalar.SlotArgs env Layouts.ResultVecE.byteSize r M := by
  have hlay := env.layout
  have hq : ProofSafe env M top (regs .x10) := hO.2.1
  have h1 := hO.1.2
  have e2 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e10 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  unfold NextScalar.SlotArgs InFrame Apart
  rw [r2, r10, r11]
  simp only [Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 ⊢
  refine ⟨⟨by omega, h1⟩, ⟨by omega, by omega⟩, hq.imp_right fun h' => by omega, .inl (by omega), ?_⟩
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq; exact .inr (by omega)
  · exact .inl (by omega)

set_option rv_sym.heap true in
/-- **`next_scalars(4)` with values** (steps 130 to 137) into the slot `sp + 0x140`, from the round loop's head:
    `ns_okB` with the round's run split at the call. -/
theorem ns_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv r : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R M, NInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 276, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩, hXL, hg, hal, hXB, hGL⟩, s, rate, rest', c, al,
    rs, hRdF, ⟨tk, hGk, hTk⟩, h25, hc2, hrt⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hrF : r < FOf (LOf regs) lv := by rw [← (xl_get hXL).2.2.2.1]; exact hr
  have hb4 : (env.next M).toNat + nsN 4 ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    rw [rk_head hrF] at hb
    generalize rk regs m lv r + gaN (LOf regs) = P at hb
    generalize nsN 4 = S at hb ⊢
    omega
  have hSl := fun r r2 r10 r11 => slot_ns4 (M := M) (regs := regs) r hB.2.2.1 hlim htr hnM r2 r10 r11
  have hn := hns tk
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h8 h19)
  rv_introT hR
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h9 (And.intro hr
    (And.intro h18 (And.intro hlr (And.intro hXL (And.intro hal hXB)))))))))
  have hF := PLift.up (And.intro hRdF (And.intro hGk (And.intro hTk (And.intro h25 (And.intro hc2 hrt)))))
  clear hLv hRd h27 h9 hr h18 hlr hXL hal hXB hRdF hGk hTk h25 hc2 hrt
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [276] with [hL, hlim] using [hn]
  · exact hg
  · unfold Fits
    rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    exact hb4
  all_goals try (
    refine nsS_of ⟨by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hF.down.2.2.1,
      hSl _ (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])⟩)
  obtain ⟨hLv, hRd, h27, h9, hr, h18, hlr, hXL, hal, hXB⟩ := hX.down
  obtain ⟨hRdF, hGk, -, h25, hc2, hrt⟩ := hF.down
  have hB := hLv.base
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have hout : ∀ a, NextScalar.Out Layouts.ResultVecE.byteSize (updReg (Tactic.rf (R Reg.x0) L.s2.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x10) (R Reg.x9)
      (top + 18446744073709551232#64) (regs Reg.x10) (4#64) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16)
      (R Reg.x17) (R Reg.x18) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24)
      (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 540#64))
      M a → (top.toNat - 384 ≤ a.toNat ∧ a.toNat < top.toNat - 360) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e384] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  have hlay := env.layout
  obtain ⟨-, rd1⟩ := base_call hB hlim htr hro hret1_14 hret1_36 hret1_15 (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)) keep1_1 hT1 hret1_29
  have hn1 := hret1_33
  rw [nsN_eq (k := 4) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hn1
  -- the round's locals and the claim's second limb kept by the call
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hP.down.2.2.2.2.2.1
  have kfr : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 384 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => rd1 a h1 fun ho => by
      rcases hout a ho with h | h
      · omega
      · unfold InRange at h; omega
  have hRdF1 := rdF_keep hRdF hLv.aV hLv.rV hLv.g.1
    (HeapKept.of_frame hret1_14 hnM fun b hb => by rcases hout b hb with h | h <;> unfold InRange at * <;> omega)
    (by omega) (fun a h1 h2 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => by
      rcases hout a ho with h | h <;> unfold InRange at * <;> omega)
    (fun y h1 h2 => rd1 y (by omega) fun ho => by
      rcases hout y ho with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega) hR8
    (kfr _ (by tn) (by tn))
  have hc21 : m1.getMem (c2Slot top) = (Model.limbs c).2 := by
    rw [rd1 _ (by tn) fun ho => by
      have e : (c2Slot top).toNat = top.toNat - 392 := by tn
      rcases hout _ ho with h | h
      · rw [e] at h; omega
      · unfold InRange at h; rw [e] at h; omega]
    exact hc2
  rw [run_ns hrF] at hGk
  have hQ := nsQ_read (a := top + 18446744073709551232#64) (T := regs .x10) hret1_34
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
  have hF1 : (m1.getMem (nsTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (nsTag top)) ∧
      (m1.getMem (nsTag top) ≠ 18446744073709551615#64 → ∃ tbl : List E,
        (m1.getMem (nsLen top)).toNat = tbl.length ∧ EListAt m1 (m1.getMem (nsPtr top)) (tbl.map Model.limbs) ∧
        RunAt env m1 (regs .x10) G (afterNs c tbl >>= kOf regs cfg basis lv r rate rest' s al rs)) := by
    rcases hrun : (Model.TM.nextScalars 4).run tk with _ | ⟨xs, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (run_none hrun), hret1_35⟩, fun h => absurd (hQ.1 hrun) h⟩
    · obtain ⟨⟨ptr, cap, hv, -⟩, hT'⟩ := hQ.2 xs t' hrun
      refine ⟨fun h => absurd h (vec_tag hv), fun _ => ⟨xs, ?_, ?_, runAt_some
        (f := fun tbl => afterNs c tbl >>= kOf regs cfg basis lv r rate rest' s al rs) hGk hrun hT'⟩⟩
      · have hl := hv.len_eq
        have := hv.len_le
        have := hv.cap_lt
        rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl
        simp only [BitVec.reduceAdd] at hl
        rw [hl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by simp at *; omega)]
      · have hp8 := hv.ptr_eq
        rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp8
        simp only [BitVec.reduceAdd] at hp8
        rw [hp8]; exact hv.elems
  refine hok _ _ ⟨⟨⟨rinv_call ⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩ hO0 hlim htr hro hret1_14
    hret1_36 hret1_15 (fun a ha => by
      rcases hout a ha with h | h
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr h) keep1_1 hT1 hret1_29 h2.symm h8.symm h19.symm rfl rfl rfl, rfl, rfl, rfl, hret1_30⟩, ?_,
    hret1_31, fun h => by
      have := hret1_32 h
      rwa [show top + 18446744073709551232#64 + 16#64 = top + 18446744073709551248#64 by
        rw [BitVec.add_assoc]; rfl] at this, ?_⟩, s, rate, rest', c, al, rs, hRdF1, h25, hc21, hF1.1, hF1.2,
    (kfr _ (by tn) (by tn)).trans hrt⟩
  rotate_left
  · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m1
    obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at lX lM
    unfold GLen at hGL ⊢
    have e : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [lX, rd1 _ (by rw [e]; omega) fun ho => ?_, ← lM]
    · exact hGL
    · rcases hout _ ho with h | h
      · rw [e] at h; omega
      · unfold InRange at h; rw [e] at h; omega
  refine rb_frame ⟨hXL, hal, hXB⟩ hLv.g.1 hret1_14 (fun b hb => ?_) ?_ (by omega) fun a h1 h2 h3 => ?_
  · rcases hout b hb with h | h
    · omega
    · unfold InRange at h; omega
  · rw [rk_head hrF]
    exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · clear hn1 hb4
    refine rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => ?_
    rcases hout a ho with h | h
    · exact h3 ⟨(Nat.sub_le_sub_left (by decide) _).trans h.1,
        lt_of_lt_of_le h.2 (Nat.sub_le_sub_left (by decide) _)⟩
    · unfold InRange at h; omega

end Rv64mc.Proof.Whir.VerifyWhirW
