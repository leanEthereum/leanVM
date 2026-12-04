/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA11

  **Part A11 of `verify_stacked_opening`** (labels 919 to 976, 1301 to 1304): from C8 to C9. The words are freed
  (`a11_s1`, skipped where their capacity is zero), `lambda * ood_value`'s three products stored and `glued`'s
  capacity and length loaded (`a11_s2`), `glued` grown where full (`a11_s3`, `lvG_grow`; `LvG` is `Lv` with room for
  one more claim), and the OOD claim pushed (`a11_s4`, `c9_of` by `lv_push`). Between the steps `GP` keeps the frame
  and the level's blocks the glue reads (`gp_keep`).

  ## Main results

  * `lvG_fit`, `lvG_grow`: room for one more glued claim, without and with `grow_one`.
  * `lv_push`: `Lv` after a claim's push onto `glued`.
  * `gp_keep`: `GP` kept by a step that keeps its slots and blocks.
  * `a11_proof`: `A11Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA13
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA7
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field
open Rv64mc.ProofF.Alloc.Hyps (GrowSpecT oldBlocks growLive hdrCap hdrPtr HdrOk Copied)

/-- **The level's frame, `alphas`, the root and the transcript kept** (`lvParts_keepG` with `glued` for `alphas`) by
a change inside a step's write set and the blocks `own` of `glued`'s buffer, that leaves `lvSlots` but `glued`'s
header alone. -/
theorem lvParts_keepGl {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {root : List (BitVec 8)} {t' : Model.TState} {r r' : Reg → Word} {w : Word}
    {M M' : MachineState} {bV bS bR bF bA own : List Hole} {g : LHeap} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ X.live, b ∈ lv)
    (hown : ∀ b ∈ own, b ∈ lv) (hdis : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ X.live, b ∉ own)
    (hV : VFr X cfg sc r M bV bS bR bF) (l1 : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ)
    (hlA : EVecAtH M (X.at_ 0x260) (al.map Model.limbs) bA)
    (hlAc : M.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = w)
    (hlD : DigestAtH M (X.regs .x11) root) (hT : Tr X M t')
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ lvSlots, o ≠ 0x278 → o ≠ 0x280 → o ≠ 0x288 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ M'.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧
      EVecAtH M' (X.at_ 0x260) (al.map Model.limbs) bA ∧
      M'.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = w ∧
      DigestAtH M' (X.regs .x11) root ∧ Tr X M' t' := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have hlvo : ∀ b ∈ X.live, b ∉ own := fun b hb => hdis b (by simp [hb])
  let W : Word → Prop := fun x => StepW X.env lv (X.regs .x2) x ∨ ∃ b ∈ own, b.Mem x.toNat
  have hkW : FrameW W M M' := fun x hx => hk x (fun h => hx (.inl h)) fun b hb hm => hx (.inr ⟨b, hb, hm⟩)
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
    intro b hb x h1 h2
    have hbl : b ∈ lv := hsub b (by simp only [List.mem_append] at hb ⊢; tauto)
    have h8 := (hAt.1.2.2.1.block b hbl).2.1
    have hm : b.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    exact hk x (nW_of hAt hlo' (.inr (.inl ⟨b, hbl, hm⟩))) (not_own hAt hown hbl (hdis b hb) hm)
  have offW : ∀ {a : Word} {k : Nat}, OffFree X.env X.live a k → ∀ x : Word, a.toNat ≤ x.toNat →
      x.toNat < a.toNat + k → ¬ StepW X.env lv (X.regs .x2) x → ¬ W x := fun hO x t1 t2 hs => by
    rintro (h | ⟨b, hb, hm⟩)
    · exact hs h
    · simp only [Hole.Mem, Hole.stop] at hm
      exact off_not_own hAt.1 hlv hO (hown b hb) (fun h => hlvo b h hb) t1 t2 hm.1 hm.2
  have sl : ∀ o, (o ∈ lvSlots ∧ o ≠ 0x278 ∧ o ≠ 0x280 ∧ o ≠ 0x288) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h => hsl o h.1 h.2.1 h.2.2.1 h.2.2.2
  have hd : ∀ o k, (o + k ∈ lvSlots ∧ o + k ≠ 0x278 ∧ o + k ≠ 0x280 ∧ o + k ≠ 0x288) →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact sl _ h
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, -⟩ := hP
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨hT1, hq⟩ := hT
  refine ⟨⟨⟨h2, (sl _ (by decide)).trans f1,
    (sl _ (by decide)).trans f2,
    (sl _ (by decide)).trans f3, (sl _ (by decide)).trans f4,
    (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8,
    (sl _ (by decide)).trans f9, (sl _ (by decide)).trans f10,
    (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, ?_, ?_, hc.trans hC⟩,
    ⟨⟨(sl _ (by decide)).trans a1, (sl _ (by decide)).trans a2,
      (sl _ (by decide)).trans a3, (sl _ (by decide)).trans a4⟩,
      (sl _ (by decide)).trans a5, (sl _ (by decide)).trans a6⟩, ?_,
    ⟨EVecAtH.agree hsv (hd _ _ (by decide)) (hd _ _ (by decide))
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])),
      (sl _ (by decide)).trans s1, (sl _ (by decide)).trans s2,
      (sl _ (by decide)).trans s3⟩,
    ⟨?_, ?_, by rw [sl 0x98 (by decide)]; exact hcq,
      (sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2,
      (sl _ (by decide)).trans c3, (sl _ (by decide)).trans c4⟩⟩,
    (sl _ (by decide)).trans l1,
    EVecAtH.agree hlA (hd _ _ (by decide)) (hd _ _ (by decide))
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])),
    (hd _ _ (by decide)).trans hlAc, ?_, ?_⟩
  · refine hFW.trans hkW fun a ha => ?_
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with ha | ⟨b, hb, hm⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, List.not_mem_nil, hm⟩⟩))
    · have hbl := hown b hb
      have hk' := hAt.1.2.2.1.block b hbl
      have e1 := hAt.1.1
      have e2 := hAt.1.2.1
      simp only [Hole.Mem, Hole.stop] at hk' hm
      refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b', hb', _, hm'⟩ => hlvo b' hb' ?_⟩))
      rw [hAt.1.2.2.1.eq_of_mem (List.mem_append_right _ (hlv b' hb')) (List.mem_append_right _ hbl) hm'
        (by simp only [Hole.Mem, Hole.stop]; omega)]
      exact hb
  · refine X.env.static_frameW hS hkW fun a ha => ?_
    rcases ha with ha | ⟨b, hb, hm⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · have hk' := hAt.1.2.2.1.block b (hown b hb)
      have e2 := hAt.1.2.1
      simp only [Hole.Mem, Hole.stop] at hk' hm
      omega
  · unfold ValsAt
    rw [sl 0x108 (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide))
      (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide))
      (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb]))
      fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · -- the root, on the caller's stack or in a block in use
    refine ⟨hlD.1, BytesAt.keep hlD.2 fun k hk' => getByte_congr (hkW _ ?_)⟩
    have hk32 : k < 32 := by simpa [hlD.1] using hk'
    have hn := hlD.2.1
    rw [hlD.1] at hn
    simp only [Layouts.Digest.byteSize] at hn
    have e : (alignToDword (X.regs .x11 + BitVec.ofNat 64 k)).toNat = ((X.regs .x11).toNat + k) / 8 * 8 := by
      rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
    have hO32 : OffFree X.env X.live (X.regs .x11) 32 := hO11
    refine offW hO32 _ (by rw [e]; omega) (by rw [e]; omega) (region_nW hAt hlo' hlv (k := 32)
      (by decide) h11a hD11 hO11 ?_ ?_) <;> rw [e] <;> omega
  · -- the transcript, its `Proof` and the proof's blocks
    have hTa := hT1.aligned
    have hTn := hT1.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hTn
    have hTnW : ∀ x : Word, (X.regs .x10).toNat ≤ x.toNat →
        x.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize → ¬ W x :=
      fun x h1 h2 => offW hOT x h1 h2 (region_nW hAt hlo' hlv (by decide) hTa hTP.2.1 hOT h1 h2)
    have hpq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10) := by
      unfold proofAddr
      refine hkW _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
        simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] <;> omega
    refine ⟨TranscriptAtH.keep hT1 hkW hTnW (fun x h1 h2 => ?_) (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
    · rw [hq] at h1 h2
      rintro (hw | ⟨b, hb, hm⟩)
      · exact proof_nW hAt hlo' hlv hae (by decide) hTP.2.2.1 hOP h1 h2 hw
      · obtain ⟨-, h8, h8s, -⟩ := hAt.1.2.2.1.block b (hown b hb)
        simp only [Hole.Mem, Hole.stop] at hm
        simp only [GenF.Layouts.Proof.byteSize] at h1 h2
        exact off_not_own hAt.1 hlv hOP (hown b hb) (fun h => hlvo b h hb)
          (x := max x.toNat (proofAddr X.m (X.regs .x10)).toNat) (by omega)
          (by simp only [GenF.Layouts.Proof.byteSize]; omega) (by omega) (by omega)
    · have hbl := hlv b (hbsl b hb)
      have h8 := (hAt.1.2.2.1.block b hbl).2.1
      rintro (hw | ⟨b', hb', hm⟩)
      · exact nW_of hAt hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)) hw
      · exact not_own hAt hown hbl (hlvo b (hbsl b hb)) (x := x.toNat)
          (by simp only [Hole.Mem, Hole.stop]; omega) b' hb' hm

/-! ## `glued`'s capacities -/

/-- **A push that fits** keeps the capacities a growth passes through. -/
theorem collectCaps_fit {n : Nat} (h : n ≠ collectCap n) (hn : n < 2 ^ 62) : collectCaps (n + 1) = collectCaps n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact absurd rfl h
  have hle := (Transcript.NextScalars.le_collectCap (j := n) hn0 (by omega)).2
  obtain ⟨k, hk, hk1, hk2⟩ := Transcript.NextScalars.exists_k (n := n) (by omega)
  have hc := Transcript.NextScalars.collectCap_eq (by omega) (by omega) hk1 hk2
  rw [Transcript.NextScalars.collectCaps_eq (n := n + 1) (k := k) (by omega) (by omega) (by omega) (by omega),
    Transcript.NextScalars.collectCaps_eq (by omega) (by omega) hk1 hk2]

/-- **A push into a full buffer** adds the new capacity to those a growth passes through. -/
theorem collectCaps_grow {n : Nat} (h : n = collectCap n) (hn : n < 2 ^ 62) :
    collectCaps (n + 1) = collectCaps n ++ [collectCap (n + 1)] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Transcript.NextScalars.collectCap_one]; rfl
  obtain ⟨k, hk, hk1, hk2⟩ := Transcript.NextScalars.exists_k (n := n) (by omega)
  have hc := Transcript.NextScalars.collectCap_eq (by omega) (by omega) hk1 hk2
  have hp : 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by rw [Nat.pow_succ]; ring
  have hk' : k + 1 < 64 := by
    by_contra hc'
    have : 2 ^ 63 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [Transcript.NextScalars.collectCap_eq (n := n + 1) (k := k + 1) (by omega) hk' (Or.inr (by simp; omega))
      (by omega),
    Transcript.NextScalars.collectCaps_eq (n := n + 1) (k := k + 1) (by omega) hk' (Or.inr (by simp; omega))
      (by omega),
    Transcript.NextScalars.collectCaps_eq (by omega) (by omega) hk1 hk2, List.range_succ (n := k + 1), List.map_append]
  rfl

theorem growGluedP_fit {n : Nat} (h : n ≠ collectCap n) (hn : n < 2 ^ 62) :
    collectCap (n + 1) = collectCap n ∧ growGluedP (n + 1) = growGluedP n := by
  unfold growGluedP collectCap; rw [collectCaps_fit h hn]; exact ⟨rfl, rfl⟩

theorem growGluedP_grow {n : Nat} (h : n = collectCap n) (hn : n < 2 ^ 62) :
    growGluedP (n + 1) = growGluedP n + alignSize (GenF.Layouts.GluedClaim.byteSize * collectCap (n + 1)) := by
  unfold growGluedP; rw [collectCaps_grow h hn]; simp

/-! ## A glued claim moved -/

/-- **A `GluedClaim` moved** from `p` to `q`: its ten words at `q` are those at `p`, its blocks kept. -/
theorem GluedClaimAtH.move {M M' : MachineState} {p q : Word} {g : Model.GluedClaimRust} {eb : List Hole}
    (h : GluedClaimAtH M p g eb)
    (hw : ∀ o, o < 80 → o % 8 = 0 → M'.getMem (q + BitVec.ofNat 64 o) = M.getMem (p + BitVec.ofNat 64 o))
    (hb : ∀ b ∈ eb, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    GluedClaimAtH M' q g eb := by
  obtain ⟨hwt, he, hf, hfs⟩ := h
  refine ⟨?_, ?_, hf, (hw 72 (by decide) (by decide)).trans hfs⟩
  · simp only [GenF.Layouts.GluedClaim.weight, BitVec.add_zero] at hwt ⊢
    cases hgw : g.weight with
    | ood pt =>
      rw [hgw] at hwt
      obtain ⟨ht, hv⟩ := hwt
      refine ⟨by simpa using (hw 0 (by decide) (by decide)).trans (by simpa using ht), ?_⟩
      simp only [GenF.Layouts.GluedWeight.Ood.f0] at hv ⊢
      refine EVecAtH.move hv (fun o ho => ?_) hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rw [add_add_ofNat, add_add_ofNat]
      rcases ho with rfl | rfl | rfl <;> exact hw _ (by decide) (by decide)
    | queries ml qs qw =>
      rw [hgw] at hwt
      obtain ⟨hml, bq, bw, rfl, hq, hv, hm⟩ := hwt
      simp only [GenF.Layouts.GluedWeight.Queries.queries, GenF.Layouts.GluedWeight.Queries.query_weights,
        GenF.Layouts.GluedWeight.Queries.message_log, BitVec.add_zero] at hq hv hm ⊢
      refine ⟨hml, bq, bw, rfl, ?_, ?_, (hw 48 (by decide) (by decide)).trans hm⟩
      · unfold U64VecAtH at hq ⊢
        refine PVecAtH.move hq (fun o ho => ?_) (fun x v hx hk he => ?_)
          (fun b hb' => hb b (List.mem_append_left _ hb'))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl
          · simpa using hw 0 (by decide) (by decide)
          · simpa using hw 8 (by decide) (by decide)
          · simpa using hw 16 (by decide) (by decide)
        · simp only [GenF.Layouts.K.byteSize] at hx hk
          exact (hk x (le_refl _) (by omega)).trans he
      · refine EVecAtH.move hv (fun o ho => ?_) (fun b hb' => hb b (List.mem_append_right _ hb'))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rw [add_add_ofNat, add_add_ofNat]
        rcases ho with rfl | rfl | rfl <;> exact hw _ (by decide) (by decide)
  · simp only [GenF.Layouts.GluedClaim.scalar, EAtH, add_add_ofNat, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at he ⊢
    exact ⟨(hw _ (by decide) (by decide)).trans he.1, (hw _ (by decide) (by decide)).trans he.2⟩

/-! ## `Lv` with room for one more glued claim -/

/-- **`Lv` with room for one push onto `glued`**: as `Lv`, but `glued`'s capacity and growth those of
`|glued| + 1` claims. -/
def LvG (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (alphas : List E)
    (glued : List Model.GluedClaimRust) (root : List (BitVec 8)) (more : List Hole) (δ : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ glued, GluedFits X cfg ℓ alphas g) ∧
    ∃ bV bS bR bF bA bG, VFr X cfg sc r M bV bS bR bF ∧ M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧
    EVecAtH M (X.at_ 0x260) (alphas.map Model.limbs) bA ∧
    M.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap alphas.length) ∧
    VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M (X.at_ 0x278) glued bG ∧
    M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (collectCap (glued.length + 1)) ∧
    DigestAtH M (X.regs .x11) root ∧
    Hp X M (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more) (δ + grownP alphas.length (glued.length + 1)) ∧ Tr X M t'

/-- **A push that fits**: `LvG` in the same state. -/
theorem lvG_fit {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (h : Lv X cfg sc ℓ al gl root more δ t' r M)
    (hn : gl.length ≠ collectCap gl.length) (hs : gl.length < 2 ^ 62) :
    LvG X cfg sc ℓ al gl root more δ t' r M := by
  obtain ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hVF, ⟨l1, lA, lAc, lG, lGc, lD⟩, hHp, hTr⟩ := h
  obtain ⟨hc, hp⟩ := growGluedP_fit hn hs
  refine ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hVF, l1, lA, by simpa using lAc, lG, by rw [hc]; exact lGc, lD, ?_, hTr⟩
  unfold grownP at hHp ⊢; rw [hp]; simpa using hHp

/-- **`glued`'s header** in `Lv`: its buffer, at capacity `collectCap |glued|`, and its elements' blocks. -/
theorem glued_hdr {X : Ctx} {M : MachineState} {gl : List Model.GluedClaimRust} {bG : List Hole}
    (h : VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M (X.at_ 0x278) gl bG)
    (hc : M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap gl.length))
    (hs : gl.length < 2 ^ 62) :
    ∃ buf ebs, bG = buf ++ ebs.flatten ∧
      oldBlocks (collectCap gl.length) (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat
        GenF.Layouts.GluedClaim.byteSize = buf ∧
      Layout.ArrH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M
        (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) gl ebs ∧
      (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat +
        GenF.Layouts.GluedClaim.byteSize * collectCap gl.length < 2 ^ 64 ∧
      BufH (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
        (GenF.Layouts.GluedClaim.byteSize * collectCap gl.length) buf := by
  obtain ⟨cap, buf, ebs, hc0, -, hle, hlt, hov, hbuf, harr, hbs⟩ := Layout.VecAtH.arr h
  have hcl := cap_le (n := gl.length) (by omega)
  have hcc : cap = collectCap gl.length := by
    have := congrArg BitVec.toNat (hc0.symm.trans hc)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
  subst hcc
  refine ⟨buf, ebs, hbs, ?_, harr, hov, hbuf⟩
  unfold oldBlocks
  rcases hbuf with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hb1, hb2⟩
  · simp [show collectCap gl.length = 0 by simp only [GenF.Layouts.GluedClaim.byteSize] at h0; omega]
  · simp only [show collectCap gl.length ≠ 0 by simp only [GenF.Layouts.GluedClaim.byteSize] at h0; omega,
      ↓reduceIte, List.cons.injEq, and_true]
    rw [← hb1, ← hb2]

/-- **`LvG` after `glued`'s grow** (labels 1301 to 1304, 1305 to 1308): `glued` full at `collectCap |glued|`, grown
to `collectCap (|glued| + 1)`, its new buffer for the old among the function's blocks, the claims' words copied and
their blocks kept, the growth charged; the other blocks and the frame's slots but `glued`'s capacity and pointer
kept. -/
theorem lvG_grow {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t' : Model.TState}
    {r r' Rg : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA buf : List Hole} {ebs : List (List Hole)}
    {g g' : LHeap} {lv : List Hole} {ptr : Word} {q : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hOk : LvOk X cfg ℓ) (hGF : ∀ g ∈ gl, GluedFits X cfg ℓ al g)
    (hVF : VFr X cfg sc r M bV bS bR bF) (l1 : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ)
    (hlA : EVecAtH M (X.at_ 0x260) (al.map Model.limbs) bA)
    (hlAc : M.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap al.length))
    (hlD : DigestAtH M (X.regs .x11) root)
    (hlw : M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 gl.length)
    (harr : Layout.ArrH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M ptr gl ebs)
    (hov : ptr.toNat + GenF.Layouts.GluedClaim.byteSize * collectCap gl.length < 2 ^ 64)
    (hold : oldBlocks (collectCap gl.length) ptr.toNat GenF.Layouts.GluedClaim.byteSize = buf)
    (hA : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ (buf ++ ebs.flatten) ++ more ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ (buf ++ ebs.flatten) ++ more, b ∉ X.live) (hT : Tr X M t')
    (hfull : gl.length = collectCap gl.length) (hsm : gl.length < 2 ^ 62)
    (hN : Auto.GrowNew X.env g lv (X.τ + (δ + grownP al.length gl.length)) (collectCap gl.length) ptr.toNat
      (collectCap (gl.length + 1)) 8 GenF.Layouts.GluedClaim.byteSize q g' m1)
    (hc1 : memNat m1 (X.sp + 632#64).toNat = collectCap (gl.length + 1))
    (hq1 : memNat m1 ((X.sp + 632#64).toNat + 8) = q)
    (hcp : Copied M m1 ptr.toNat q (GenF.Layouts.GluedClaim.byteSize * collectCap gl.length))
    (hk : ∀ a, ¬ Auto.GrowHdrW X.env lv buf (X.sp + 632#64) Rg M a → m1.getMem a = M.getMem a)
    (hRg : Rg .x2 = X.sp) (hcd : m1.code = M.code) (h2 : r' .x2 = X.sp) :
    LvG X cfg sc ℓ al gl root more δ t' r' m1 ∧ (∀ b ∈ more, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) ∧
      ∀ o, o + 8 ≤ 0x380 → o ≠ 0x278 → o ≠ 0x280 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hSL := X.env.stackLimit.isLt
  have hgp := growGluedP_grow hfull hsm
  have e632 : (X.sp + 632#64).toNat = X.sp.toNat + 632 := toNat_add_ofNat (by omega)
  have e640 : (X.sp + 640#64).toNat = X.sp.toNat + 640 := toNat_add_ofNat (by omega)
  have e8 : (X.sp + 632#64 + 8).toNat = X.sp.toNat + 640 := by rw [BitVec.toNat_add, e632]; simp; omega
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hbl : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ (buf ++ ebs.flatten) ++ more, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hown : ∀ b ∈ buf, b ∈ lv := fun b hb => hbl b (by simp [hb])
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdis : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ ebs.flatten ++ more ++ X.live, b ∉ buf := fun b hb hbB => by
    have hc := List.nodup_iff_count_le_one.1 hnd b
    have h1 := List.count_pos_iff.2 hbB
    have h3 := List.count_pos_iff.2 hb
    simp only [List.count_append] at hc h3
    omega
  have hkS : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ buf, ¬ b.Mem x.toNat) → m1.getMem x = M.getMem x :=
    fun x hs ho => hk x fun hw => by
      unfold Auto.GrowHdrW HeapW MayWriteH at hw
      rw [hRg] at hw
      apply hs
      rcases hw with h | h | h | ⟨h1, h3, hp⟩
      · exact .inl ⟨h.1, by omega⟩
      · rcases h with rfl | rfl
        · exact .inl ⟨by omega, by omega⟩
        · exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp ⟨b, hb, fun hbo => ho b hbo hm, hm⟩⟩))
  have hsl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x278 → o ≠ 0x280 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h1 h3 => hk _ fun hw => by
      have e := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
      unfold Auto.GrowHdrW HeapW MayWriteH at hw
      rw [hRg] at hw
      rcases hw with h | h | h | ⟨h4, h5, -⟩
      · omega
      · rcases h with h | h <;> have := congrArg BitVec.toNat h
        · rw [e632] at this; omega
        · rw [e8] at this; omega
      · omega
      · omega
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 := by decide
  have ag : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ ebs.flatten ++ more,
      ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → m1.getMem y = M.getMem y := fun b hb y h3 h4 => by
    have hbl' : b ∈ lv := hbl b (by
      simp only [List.mem_append] at hb ⊢; rcases hb with (((((h | h) | h) | h) | h) | h) | h <;> simp [h])
    have hbo : b ∉ buf := hdis b (by
      simp only [List.mem_append] at hb ⊢; rcases hb with ((((((h | h) | h) | h) | h) | h) | h) <;> simp [h])
    have hm : b.Mem y.toNat := ⟨h3, h4⟩
    exact hkS y (nW_of hA (by omega) (.inr (.inl ⟨b, hbl', hm⟩))) (not_own hA hown hbl' hbo hm)
  obtain ⟨hV', h0e8, hEV', hEVc', hlD', hT'⟩ := lvParts_keepGl (own := buf) hlo hae hP hA
    (fun b hb => hperm.mem_iff.2 (by
      simp only [List.mem_append] at hb ⊢; rcases hb with (((((h | h) | h) | h) | h) | h) <;> simp [h]))
    hown (fun b hb => hdis b (by
      simp only [List.mem_append] at hb ⊢; rcases hb with (((((h | h) | h) | h) | h) | h) <;> simp [h]))
    hVF l1 hlA hlAc hlD hT hkS
    (fun o ho h1 h3 _ => hsl o (hkey o ho) h1 h3) h2 hcd
  have hq := hN.hi
  have hq8 := hN.al8
  have hcl := cap_le (n := gl.length) (by omega)
  have hal := le_alignSize (GenF.Layouts.GluedClaim.byteSize * collectCap (gl.length + 1))
  have hC1 : collectCap (gl.length + 1) ≤ 2 * gl.length + 6 := cap_le (by omega)
  have hC1' := (Transcript.NextScalars.le_collectCap (j := gl.length + 1) (by omega) (by omega)).2
  simp only [GenF.Layouts.GluedClaim.byteSize] at hal hov hcp hold hq
  have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have hp8 : collectCap gl.length ≠ 0 → ptr.toNat % 8 = 0 := fun hc0 => by
    have hm : (⟨ptr.toNat, alignSize (80 * collectCap gl.length)⟩ : Hole) ∈ lv :=
      hown _ (by rw [← hold]; simp [oldBlocks, hc0])
    have := (hA.1.2.2.1.block _ hm).2.1
    simp only at this
    omega
  have hw : ∀ k, k < gl.length → ∀ o, o < 80 → o % 8 = 0 →
      m1.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o) =
        M.getMem (ptr + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o) := fun k hk o ho ho8 => by
    have hc0 : collectCap gl.length ≠ 0 := by omega
    have hkc : 80 * k + o + 8 ≤ 80 * collectCap gl.length := by omega
    have h := word_of_bytes_nat (d := q) (s := ptr.toNat) (o := 80 * k + o) hq8 (hp8 hc0) (by omega)
      (by omega) (by omega) hkc hcp
    have e1 : BitVec.ofNat 64 q + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o = BitVec.ofNat 64 (q + (80 * k + o)) :=
      BitVec.eq_of_toNat_eq (by
        rw [add_add_ofNat, toNat_add_ofNat (by omega), hqn, BitVec.toNat_ofNat]; omega)
    have e2 : ptr + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o = BitVec.ofNat 64 (ptr.toNat + (80 * k + o)) :=
      BitVec.eq_of_toNat_eq (by rw [add_add_ofNat, toNat_add_ofNat (by omega), BitVec.toNat_ofNat]; omega)
    rw [e1, e2]
    exact h
  have hnb : BufH (BitVec.ofNat 64 q) (GenF.Layouts.GluedClaim.byteSize * collectCap (gl.length + 1))
      [⟨q, alignSize (GenF.Layouts.GluedClaim.byteSize * collectCap (gl.length + 1))⟩] :=
    .inr ⟨by simp only [GenF.Layouts.GluedClaim.byteSize]; omega, _, rfl, hqn.symm, rfl⟩
  have ec : X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = X.sp + 632#64 := by
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; rfl
  have hcw : m1.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (collectCap (gl.length + 1)) := by
    rw [ec]
    apply BitVec.eq_of_toNat_eq
    rw [← memNat_word rfl, hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpw' : m1.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = BitVec.ofNat 64 q := by
    have ea : X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 640#64 := by rw [X.at_add]; rfl
    rw [ea]
    apply BitVec.eq_of_toNat_eq
    rw [← memNat_word (x := (X.sp + 632#64).toNat + 8) (by rw [e640, e632]), hq1, hqn]
  have hlw' : m1.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 gl.length := by
    rw [X.at_add, hsl _ (by decide) (by decide) (by decide), ← X.at_add]; exact hlw
  have hVG : VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH m1 (X.at_ 0x278) gl
      ([⟨q, alignSize (GenF.Layouts.GluedClaim.byteSize * collectCap (gl.length + 1))⟩] ++ ebs.flatten) :=
    Layout.VecAtH.of_arr hcw hpw' hlw' (by omega) (by omega)
      (by rw [hqn]; simp only [GenF.Layouts.GluedClaim.byteSize]; omega) hnb
      ⟨harr.1, fun k hk hk' => GluedClaimAtH.move (harr.2 k hk hk') (fun o ho ho8 => by
        simp only [GenF.Layouts.GluedClaim.byteSize]; exact hw k hk o ho ho8)
        fun b hb y h3 h4 => ag b (by
          have : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb⟩
          simp [this]) y h3 h4⟩
  have hnew : (⟨q, alignSize (GenF.Layouts.GluedClaim.byteSize * collectCap (gl.length + 1))⟩ : Hole) ∉ X.live :=
    fun h => hN.fresh (hlv _ h)
  refine ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, _, hV', h0e8, hEV', hEVc', hVG, hcw, hlD', ⟨g', _, hN.mem, ?_, ?_, ?_⟩,
    hT'⟩, fun b hb x h3 h4 => ?_, hsl⟩
  · rw [List.perm_iff_count]
    intro x
    have hx := List.perm_iff_count.1 hperm x
    unfold growLive
    rw [← hold] at hx
    unfold oldBlocks at hx
    split_ifs at hx ⊢ with hC0
    · simp only [List.count_cons, List.count_append, List.count_nil] at hx ⊢
      split_ifs at hx ⊢ <;> omega
    · simp only [List.count_erase, List.count_cons, List.count_append, List.count_nil] at hx ⊢
      split_ifs at hx ⊢ <;> omega
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (((((hb | hb) | hb) | hb) | hb) | (rfl | hb)) | hb
    all_goals first | exact hnew | exact hfr b (by simp [hb])
  · have := hN.top
    unfold grownP at this ⊢
    rw [hgp]
    omega
  · have hbl' : b ∈ lv := hbl b (by simp [hb])
    have hbo : b ∉ buf := hdis b (by simp [hb])
    have h8 := (hA.1.2.2.1.block b hbl').2.1
    have hm : b.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    exact hkS x (nW_of hA (by omega) (.inr (.inl ⟨b, hbl', hm⟩))) (not_own hA hown hbl' hbo hm)

/-- **A glued claim pushed into room** (labels 957 to 975, 1048 to 1071): the claim `x` written at the end of
`glued`'s buffer, `glued`'s length bumped, the stack below the frame written, nothing else; `x`'s blocks `eb` leave
the level's `more` for `glued`'s. -/
theorem lv_push {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more eb : List Hole} {δ : Nat} {t' : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} {x : Model.GluedClaimRust}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : LvG X cfg sc ℓ al gl root (eb ++ more) δ t' r M) (hsm : gl.length < 2 ^ 62)
    (hfx : GluedFits X cfg ℓ al x)
    (hx : (∀ b ∈ eb, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) →
      GluedClaimAtH M' (M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * gl.length)) x eb)
    (hk : ∀ y : Word, ¬ (X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < (X.regs .x2).toNat) →
      ¬ ((M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * gl.length)).toNat ≤ y.toNat ∧
        y.toNat < (M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * gl.length)).toNat + 80) →
      M'.getMem y = M.getMem y)
    (hsl : ∀ o ∈ lvSlots, o ≠ 0x288 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hlen : M'.getMem (X.at_ 0x288) = BitVec.ofNat 64 (gl.length + 1)) (h2 : r' .x2 = X.sp)
    (hc : M'.code = M.code) :
    Lv X cfg sc ℓ al (gl ++ [x]) root more δ t' r' M' ∧
      ∀ b ∈ eb ++ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, l1, hlA, hlAc, hVG, hGc, hlD, ⟨g, lv, hA, hperm, hfr, hhi⟩, hT⟩ := h
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  obtain ⟨cap, buf, ebs, hc0, hl0, hle, hlt, hov, hbuf, harr, hbs⟩ := Layout.VecAtH.arr hVG
  have hcl := cap_le (n := gl.length + 1) (by omega)
  have hC1' := (Transcript.NextScalars.le_collectCap (j := gl.length + 1) (by omega) (by omega)).2
  have hcc : cap = collectCap (gl.length + 1) := by
    have := congrArg BitVec.toNat (hc0.symm.trans hGc)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
  subst hcc
  subst hbs
  have ep : X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.at_ 0x280 := by rw [X.at_add]; rfl
  rw [ep] at hov hbuf harr
  set ptr := M.getMem (X.at_ 0x280) with hptr
  simp only [GenF.Layouts.GluedClaim.byteSize] at hov hbuf
  obtain ⟨bb, rfl, hba, hbsz⟩ : ∃ bb : Hole, buf = [bb] ∧ bb.addr = ptr.toNat ∧
      bb.size = alignSize (80 * collectCap (gl.length + 1)) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hb1, hb2⟩
    · omega
    · exact ⟨b, rfl, hb1, hb2⟩
  have hal := le_alignSize (80 * collectCap (gl.length + 1))
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hbl : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ ([bb] ++ ebs.flatten) ++ (eb ++ more), b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hbb : bb ∈ lv := hbl bb (by simp)
  have hown : ∀ b ∈ [bb], b ∈ lv := fun b hb => by rw [List.mem_singleton.1 hb]; exact hbb
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdis : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ ebs.flatten ++ (eb ++ more) ++ X.live, b ∉ [bb] :=
    fun b hb hbB => by
      rw [List.mem_singleton] at hbB
      subst hbB
      have hc := List.nodup_iff_count_le_one.1 hnd b
      have h3 := List.count_pos_iff.2 hb
      simp only [List.count_append, List.count_singleton_self] at hc h3
      omega
  have hP0 : (ptr + BitVec.ofNat 64 (80 * gl.length)).toNat = ptr.toNat + 80 * gl.length :=
    toNat_add_ofNat (by omega)
  have hbm := hA.1.2.2.1.mem (List.mem_append_right _ hbb)
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.stop] at hbm
  have hkS : ∀ y, ¬ StepW X.env lv (X.regs .x2) y → (∀ b ∈ [bb], ¬ b.Mem y.toNat) → M'.getMem y = M.getMem y :=
    fun y hs ho => hk y (fun h => hs (StepW.stack h.1 h.2)) fun ⟨h3, h4⟩ => ho bb (by simp) (by
      simp only [Hole.Mem, Hole.stop]; rw [hP0] at h3 h4; omega)
  have ag : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ ebs.flatten ++ (eb ++ more),
      ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y := fun b hb y h3 h4 => by
    have hbl' : b ∈ lv := hbl b (by
      simp only [List.mem_append] at hb ⊢; rcases hb with ((((((h | h) | h) | h) | h) | h) | h) <;> simp [h])
    have hbo : b ∉ [bb] := hdis b (List.mem_append_left _ hb)
    have hm : b.Mem y.toNat := ⟨h3, h4⟩
    exact hkS y (nW_of hA hlo' (.inr (.inl ⟨b, hbl', hm⟩))) (not_own hA hown hbl' hbo hm)
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 := by decide
  obtain ⟨hV', h0e8, hEV', hEVc', hlD', hT'⟩ := lvParts_keepGl (own := [bb]) hlo hae hP hA
    (fun b hb => hperm.mem_iff.2 (by
      simp only [List.mem_append] at hb ⊢; rcases hb with (((((h | h) | h) | h) | h) | h) <;> simp [h]))
    hown (fun b hb => hdis b (by
      simp only [List.mem_append] at hb ⊢; rcases hb with (((((h | h) | h) | h) | h) | h) <;> simp [h]))
    hVF l1 hlA hlAc hlD hT hkS (fun o ho _ _ h3 => hsl o ho h3) h2 hc
  have hA' : AllocAt X.env.alloc M' g lv := Auto.allocAt_frame hA
    (W := fun y => (X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < (X.regs .x2).toNat) ∨
      ((ptr + BitVec.ofNat 64 (80 * gl.length)).toNat ≤ y.toNat ∧
        y.toNat < (ptr + BitVec.ofNat 64 (80 * gl.length)).toNat + 80))
    (fun y hy => hk y (fun h => hy (.inl h)) fun h => hy (.inr h)) fun y hy => by
      rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩
      · rw [hP0] at h3 h4
        exact Auto.keepA_live hA.1 (by omega) hbb (by simp only [Hole.Mem, Hole.stop]; omega)
  have hcw : M'.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (collectCap (gl.length + 1)) := by
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hGc ⊢
    rw [hsl _ (by decide) (by decide)]; exact hGc
  have hpw : M'.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr := by
    rw [ep, hsl _ (by decide) (by decide)]
  have hlw : M'.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.len) =
      BitVec.ofNat 64 (gl ++ [x]).length := by
    rw [X.at_add, List.length_append, List.length_singleton]; exact hlen
  have hold : ∀ k (hk1 : k < gl.length) (hk2 : k < ebs.length),
      GluedClaimAtH M' (ptr + BitVec.ofNat 64 (80 * k)) gl[k] ebs[k] := fun k hk1 hk2 => by
    have hPk : (ptr + BitVec.ofNat 64 (80 * k)).toNat = ptr.toNat + 80 * k := toNat_add_ofNat (by omega)
    refine GluedClaimAtH.move (harr.2 k hk1 hk2) (fun o ho ho8 => ?_) fun b hb y h3 h4 => ag b (by
      have : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem hk2, hb⟩
      simp [this]) y h3 h4
    have hPo : (ptr + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + 80 * k + o := by
      rw [toNat_add_ofNat (by omega), hPk]
    refine hk _ (fun ⟨h3, h4⟩ => by rw [hPo] at h3 h4; omega) fun ⟨h3, h4⟩ => by
      rw [hPo, hP0] at h3 h4; omega
  have hVG' : VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M' (X.at_ 0x278) (gl ++ [x])
      ([bb] ++ (ebs ++ [eb]).flatten) :=
    Layout.VecAtH.of_arr hcw hpw hlw (by simp; omega) hlt (by simp only [GenF.Layouts.GluedClaim.byteSize]; omega)
      (.inr ⟨by simp only [GenF.Layouts.GluedClaim.byteSize]; omega, bb, rfl, hba, hbsz⟩)
      (Layout.ArrH.snoc ⟨harr.1, hold⟩ (hx fun b hb y h3 h4 => ag b (by simp [hb]) y h3 h4))
  refine ⟨⟨hOk, fun c hc' => ?_, bV, bS, bR, bF, bA, _, hV', ⟨h0e8, hEV', by simpa using hEVc', hVG', ?_, hlD'⟩,
    ⟨g, lv, hA', ?_, fun b hb => hfr b ?_, ?_⟩, hT'⟩, fun b hb y h3 h4 => ?_⟩
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact hGF c hc'
    · rw [List.mem_singleton.1 hc']; exact hfx
  · rw [List.length_append, List.length_singleton]; exact hcw
  · refine hperm.trans (List.perm_iff_count.2 fun z => ?_)
    simp only [List.count_append, List.flatten_append, List.flatten_singleton]
    omega
  · simp only [List.mem_append, List.flatten_append, List.flatten_singleton] at hb ⊢
    rcases hb with ((((((h | h) | h) | h) | h) | h | h | h) | h) <;> simp [h]
  · simpa using hhi
  · have hbl' : b ∈ lv := hbl b (List.mem_append_right _ hb)
    have h8 := (hA.1.2.2.1.block b hbl').2.1
    exact ag b (List.mem_append_right _ hb) y (by omega) (by simp only [Hole.stop]; omega)

/-! ## The glue's frame, read from the frame and the level's blocks -/

/-- **A frame slot's bytes** kept with its word. -/
theorem bytes_slot {X : Ctx} {M M' : MachineState} {o : Nat} {bs : List (BitVec 8)}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0) (ho : o + 8 ≤ 0x380) (ho8 : o % 8 = 0) (hlen : bs.length ≤ 8)
    (h : BytesAt M (X.at_ o) bs) (hs : M'.getMem (X.at_ o) = M.getMem (X.at_ o)) : BytesAt M' (X.at_ o) bs := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  refine BytesAt.keep h fun k hk => getByte_congr ?_
  have : alignToDword (X.at_ o + BitVec.ofNat 64 k) = X.at_ o := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, toNat_add_ofNat (by omega), e]
    omega
  rw [this]; exact hs

/-- **The glue's frame but `Lv`**: `rounds`, the subspace, the halves, `high`, the OOD point, the queries and their
weights owning `bRd` to `bW`; `Cf1`, the claim, `next_root`'s words, `RpAt`, `JAt`, `LvlAt`, the OOD value and
`lambda`. -/
def GP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (c : E) (al : List E) (rs : List FoldRound)
    (sub : Model.SubspaceRust) (R : Reads) (bRd bSub bH bHi bO bQ bW : List Hole) (M : MachineState) : Prop :=
  RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    (∃ hv, hv.length = 2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) ∧
    (∃ hi, SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) hi bHi) ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) R.oodPoint bO ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) R.queries bQ ∧ EVecAtH M (X.at_ 0x2e8) (R.qw.map Model.limbs) bW ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ RootWordsAt X M R.nextRoot ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al none (X.logN - al.length) ∧ ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda

/-- The frame slots `GP` reads. -/
def gpSlots : List Nat :=
  [0x290, 0x298, 0x2a0, 0x220, 0x228, 0x230, 0x238, 0x240, 0x248, 0x128, 0x0, 0xa8, 0x158, 0x150, 0x70, 0xc8, 0x68,
    0x38, 0x148, 0x140, 0x2e8, 0x2f0, 0x2f8, 0x78, 0x80, 0xc0, 0x1d0, 0x1c8, 0x48, 0x50, 0x58, 0x30, 0x178, 0x130,
    0x138, 0x40, 0x170, 0x160, 0x8, 0x28, 0x10, 0x18]

theorem eel_keep {M M' : MachineState} : ∀ (p : Word) (x : E), p.toNat + GenF.Layouts.E.byteSize < 2 ^ 64 →
    Agree M M' (p.toNat / 8 * 8) (p.toNat + GenF.Layouts.E.byteSize) → EEl M p x → EEl M' p x := by
  intro p x hp ha he
  simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
  exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
    (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- **`GP` kept** by a memory that keeps `gpSlots` and the blocks. -/
theorem gp_keep {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {c : E} {al : List E} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {R : Reads} {bRd bSub bH bHi bO bQ bW : List Hole} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0) (h : GP X cfg ℓ c al rs sub R bRd bSub bH bHi bO bQ bW M)
    (sl : ∀ o ∈ gpSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hb : ∀ b ∈ bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    GP X cfg ℓ c al rs sub R bRd bSub bH bHi bO bQ bW M' := by
  obtain ⟨hRd, ⟨b1, b2, hr1, hr2, rfl⟩, ⟨hv, hvl, hH⟩, ⟨hi, hHi⟩, hO, hQ, hW, ⟨f1, f2, f3⟩, ⟨c1, c2⟩,
    ⟨hrl, w1, w2, w3, w4⟩,
    hRp, ⟨j1, j2, j3⟩, ⟨v1, -, v3, v4⟩, ⟨o1, o2⟩, ⟨l1, l2⟩⟩ := h
  have ag : ∀ b, b ∈ bRd ++ (b1 ++ b2) ++ bH ++ bHi ++ bO ++ bQ ++ bW → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
    hb
  have hd : ∀ o k, o + k ∈ gpSlots →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact sl _ h
  refine ⟨RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) fun b hb => ag b (by simp [hb]),
    ⟨b1, b2, ?_, ?_, rfl⟩, ⟨hv, hvl, SlotsVecH.agree hH (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h) (fun b hb => ag b (by simp [hb])) eel_keep⟩,
    ⟨hi, SlotsVecH.agree hHi (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb])) eel_keep⟩,
    SlotsVecH.agree hO (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb])) eel_keep,
    SlotsVecH.agree hQ (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb]))
      (fun p x h1 h2 he => (h2 p (by omega) (by omega)).trans he),
    EVecAtH.agree hW (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])),
    ⟨(sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3⟩,
    ⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2⟩, ⟨hrl, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨by rw [sl _ (by decide), sl _ (by decide)]; exact j1, by rw [sl _ (by decide), sl _ (by decide)]; exact j2,
      by rw [sl _ (by decide), sl _ (by decide)]; exact j3⟩,
    ⟨(sl _ (by decide)).trans v1, trivial, (sl _ (by decide)).trans v3, (sl _ (by decide)).trans v4⟩,
    ⟨(sl _ (by decide)).trans o1, (sl _ (by decide)).trans o2⟩,
    ⟨(sl _ (by decide)).trans l1, (sl _ (by decide)).trans l2⟩⟩
  · refine kvec_agree hr1 ?_ ?_ ?_ fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        Ctx.at_add] <;> exact sl _ (by simp [gpSlots])
  · refine kvec_agree hr2 ?_ ?_ ?_ fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        Ctx.at_add] <;> exact sl _ (by simp [gpSlots])
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp) w1 (sl _ (by decide))
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp) w2 (sl _ (by decide))
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp) w3 (sl _ (by decide))
  · exact bytes_slot hlo hhi ha (by decide) (by decide) (by simp [hrl]) w4 (sl _ (by decide))
  · unfold RpAt at hRp ⊢; rw [sl _ (by decide), sl _ (by decide), hRp]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-! ## The words' free (labels 919 to 930) -/

/-- **The level's pure facts** the glue reads: not the last level, `|al|`, `|s.glued|`, `|queries|`, the OOD point's
length. -/
def P11 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (s : Model.WhirLocals) (al : List E) (R : Reads) : Prop :=
  ℓ ≠ cfg.folds.length - 1 ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    R.queries.length = cfg.queries.getD ℓ 0 ∧ R.oodPoint.length = X.logN - al.length

/-- **After the words' free** (label 931): the level's `Lv` owning the OOD point first, then `GP`'s blocks; `GP`,
`P11`, `batched` in `x8`, `x27`, `-1` in `x24`. -/
def N931 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bRd bSub bH bHi bO bQ bW, Lv X cfg sc ℓ al s.glued s.currentRoot (bO ++ (bRd ++ bSub ++ bH ++ bHi ++ (bQ ++ bW)))
      (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧
    GP X cfg ℓ c al rs sub R bRd bSub bH bHi bO bQ bW M) ∧
    P11 X cfg ℓ s al R ∧ EReg r .x8 .x27 b ∧ r .x24 = 0xffffffffffffffff#64

theorem lv_perm {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more more' : List Hole} {δ : Nat} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (h : Lv X cfg sc ℓ al gl root more δ t' r M) (hp : more.Perm more') :
    Lv X cfg sc ℓ al gl root more' δ t' r M := by
  obtain ⟨h1, h2, bV, bS, bR, bF, bA, bG, h3, h4, ⟨g, lv, hA, hperm, hfr, hhi⟩, h5⟩ := h
  exact ⟨h1, h2, bV, bS, bR, bF, bA, bG, h3, h4, ⟨g, lv, hA, hperm.trans ((hp.append_left _).append_right _),
    fun c hc => hfr c ((hp.append_left _).mem_iff.2 hc), hhi⟩, h5⟩

/-- **A block other than the freed one agrees** across `deallocate` and `used -= size`. -/
theorem free_agree {X : Ctx} {M m1 : MachineState} {g : LHeap} {lv : List Hole} {b c : Hole} {w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hA : AllocAt X.env.alloc M g lv) (hb : b ∈ lv) (hc : c ∈ lv) (hbc : c ≠ b)
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a) :
    Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8) (c.addr + c.size) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  intro x t1 t3
  have h8 := (hA.1.2.2.1.block c hc).2.1
  have hm : c.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hnw := nW_of hA hlo' (.inr (.inl ⟨c, hc, hm⟩))
  have hheapW : StepW X.env lv (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  rw [MachineState.getMem_setMem_ne (fun e => hnw (by rw [e]; exact hheapW))]
  refine hk x fun h => (stepW_erase h (by omega)).elim hnw fun hm' => ?_
  exact not_own hA (own := [b]) (by simpa using hb) hc (by simpa using hbc) hm b (by simp) hm'

/-- **`Lv` after a free** of the block `b` heading `more`, the frame's slots and the other blocks kept. -/
theorem lv_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat} {rem : List Hole} {t' : Model.TState}
    {r r2 : Reg → Word} {M m1 : MachineState} {b : Hole} {g g' : LHeap} {lv : List Hole} {w : Word}
    {bV bS bR bF bA bG : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hOk : LvOk X cfg ℓ) (hGF : ∀ c ∈ gl, GluedFits X cfg ℓ al c)
    (hVF : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hA : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ ([b] ++ rem) ++ X.live))
    (hfr : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ ([b] ++ rem), c ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (δ + grownP (al.length + 0) gl.length)) (hTr : Tr X M t')
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a)
    (hA2 : AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b))
    (hc : m1.code = M.code) (h2 : r2 .x2 = X.sp) :
    Lv X cfg sc ℓ al gl root rem δ t' r2 (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) ∧
      (∀ o, o + 8 ≤ 0x380 →
        (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      ∀ c ∈ rem, Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8) (c.addr + c.size) := by
  have hV2 : VFr X cfg sc r2 M bV bS bR bF := by
    obtain ⟨⟨-, hFr⟩, hV⟩ := hVF
    exact ⟨⟨h2, hFr⟩, hV⟩
  have hrk : RK r2 r2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hJ1, hJ2, -⟩ := j13_free (M0 := M) hlo hhi hae hP hOk hGF (r := r2) hV2 hLc hA
    (by simpa using hperm) (by simpa using hfr) hhi' hTr (fun _ _ => rfl) hrk hk hA2 hc h2 hrk
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  refine ⟨hJ1, hJ2, fun c hc => free_agree hlo hae hA (hperm.mem_iff.2 (by simp))
    (hperm.mem_iff.2 (by simp [hc])) ?_ hk⟩
  rintro rfl
  have hc' := List.nodup_iff_count_le_one.1 hnd c
  have h3 := List.count_pos_iff.2 hc
  simp only [List.count_append, List.count_cons_self] at hc' h3
  omega

set_option rv_sym.heap true in
/-- **Labels 919 to 930**: the words (capacity `0x20`, pointer `0x118`) freed. -/
theorem a11_s1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ r M, N931 X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1862 r M)
    (r : Reg → Word) (M : MachineState) (hC : C8At X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 1838 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨-, hne, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, hLv, hRd, hSub, hRA⟩, -, hCf, hcl, hRp, hJ, ⟨v1, -, v3, v4⟩,
    hal, hgl, hq, -, hol, -, -⟩, ⟨b8, b27⟩, -, h24, h28, -, -⟩ := hC
  obtain ⟨hHv, hRW, hHi, hO, hov, hlam, hQ, hWt, ⟨cap, hcap, -, -, hcl', hpov, hbuf, -⟩⟩ := hRA
  simp only [GenF.Layouts.SliceE.byteSize] at hpov hbuf
  have hGP : GP X cfg ℓ c al rs sub R bRd bSub bH bHi bO bQ bW M :=
    ⟨hRd, hSub, hHv, ⟨_, hHi⟩, hO, hQ, hWt, hCf, hcl, hRW, hRp, hJ, ⟨v1, trivial, v3, v4⟩, hov, hlam⟩
  have hP11 : P11 X cfg ℓ s al R := ⟨hne, hal, hgl, hq, hol⟩
  have hLv' := lv_perm hLv (more' := bWd ++ (bO ++ (bRd ++ bSub ++ bH ++ bHi ++ (bQ ++ bW))))
    (List.perm_iff_count.2 fun z => by simp only [List.count_append, List.count_nil]; omega)
  clear hLv hRd hSub hHv hHi hO hQ hWt hCf hcl hRW hRp hJ v1 v3 v4 hov hlam
  have hLv2 := hLv'
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ := hLv2
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have h20 : M.getMem (X.sp + 32#64) = BitVec.ofNat 64 cap := hcap
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcl'' : cap < 2 ^ 64 := hcl'
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro b8 (And.intro b27 (And.intro h24 h28)))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [1862, 1854] with [hL]
    · exact k _ _ ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, lv_regs (by simpa using hLv') rfl, hGP⟩, hP11,
        ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x24 ..⟩
    · exact absurd (by rw [h20, show cap = 0 by omega]) hc
  · have hb : bw ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' hAd
    have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
    have hR := And.intro h2 (And.intro b8 (And.intro b27 (And.intro h24 h28)))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [1862] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl'' (h20.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · exact hba.symm
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [h20, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hJ1, hJ2, hJ3⟩ := lv_free hlo hhi2 hae hP hOk hGF hVF hLc hA hperm hfr hhi hTr hret1_14
        hret1_18.get hret1_19 (Tactic.rf_get_x2 ..)
      exact k _ _ ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, hJ1, gp_keep hlo hhi2 (by have := F.al; rw [hx2]; omega) hGP
        (fun o ho => hJ2 o (by simp only [gpSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega))
        fun c hc => hJ3 c (by
          simp only [List.mem_append] at hc ⊢
          rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true])⟩, hP11,
        ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x27 ..⟩,
        Tactic.rf_get_x24 ..⟩

/-! ## `lambda * ood_value`'s products (labels 931 to 955) -/

/-- **After the three products** (label 956): from `N931` at `r0`, `M0`, the stack below `sp` written and the slots
`0x1c0`, `0x1e8`, `0x1e0`, `0x1d8`, `0x1b8`; `batched` in `x8`, `x27`, `-1` in `x24`, `lambda` in `x19`, `x21` (its
limbs' sum in `x9`), the OOD value in `x20`, `x22`, `LamOodAt`, `glued`'s capacity in `x10` and length in `x23`. -/
def N956 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ r0 M0, N931 X cfg sc ℓ s c al rs sub R b t' r0 M0 ∧
    FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M0 M ∧ M.code = M0.code ∧
    (∀ o, o + 8 ≤ 0x380 → o ∉ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8] → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧
    r .x2 = X.sp ∧ EReg r .x8 .x27 b ∧ r .x24 = 0xffffffffffffffff#64 ∧ EReg r .x19 .x21 R.lambda ∧
    EReg r .x20 .x22 R.oodValue ∧ r .x9 = (Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2 ∧
    LamOodAt X r M R ∧ r .x10 = M.getMem (X.at_ 0x278) ∧ r .x23 = M.getMem (X.at_ 0x288)

set_option rv_sym.heap true in
/-- **The three products** (labels 931 to 952): to `N956`. -/
theorem a11_s2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ r M, N956 X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1912 r M)
    (r : Reg → Word) (M : MachineState) (hC : N931 X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 1862 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hC' := hC
  obtain ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, hLv, hGP⟩, -, ⟨b8, b27⟩, h24⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨o1, o2⟩, ⟨l1, l2⟩⟩ := hGP
  have hV := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  simp only [Ctx.at_] at o1 o2 l1 l2
  have hR := And.intro h2 (And.intro b8 (And.intro b27 h24))
  clear hLv hV
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1912] with [hL] using [F.hCl]
  have hs3 := cw hlo hhi2 hret3_14
  have hs2 := cw hlo hhi2 hret2_14
  have hs1 := cw hlo hhi2 hret1_14
  refine k _ _ ⟨r, M, hC', fun a ha => ?_, ?_, fun o ho hn => ?_, Tactic.rf_get_x2 ..,
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x24 .., ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · have hs : ¬StackW X.env X.sp (fun _ => False) a := fun h => ha (sw_w hlo h)
    simp (disch := omega) only [hret3_14 a hs, hret2_14 a hs, hret1_14 a hs, sm_w hlo hhi2 ha]
  · simp only [hret3_18, hret2_18, hret1_18, MachineState.code_setMem]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp only [Ctx.at_]
    simp (disch := omega) only [hs3, hs2, hs1, sm_off]
  all_goals simp only [Ctx.at_, Pl.get, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19,
    Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x10, Tactic.rf_get_x23]
  all_goals simp (disch := omega) only [hs3, hs2, hs1, sm_off, MachineState.getMem_setMem_eq, o1, o2, l1, l2]
  all_goals simp only [lo128, hi128, BitVec.xor_comm (Model.limbs R.oodValue).2]

/-! ## Room for the OOD claim (labels 956, 1301 to 1304) -/

/-- **The budget after a non-final level's batched queries is within `vsoP`**, with the growth so far. -/
theorem a11_le {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} (hOk : LvOk X cfg ℓ)
    (hna : na ≤ cfg.folds.sum) (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ + grownP na ng ≤ vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : levelP X.logN cfg X.cs ℓ ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP, levelP, muOf]
    split_ifs <;> omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf] at hp hge ⊢
  linarith

theorem a11_na {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) : al.length ≤ cfg.folds.sum := by
  have hl := hOk.2.2.2
  have h1 : aBefore cfg ℓ + foldOf cfg ℓ = (cfg.folds.take (ℓ + 1)).sum := by
    simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, Option.getD_some, List.take_add_one, List.sum_append,
      List.getElem?_eq_getElem hl, Option.toList_some, List.sum_singleton]
  have h2 : (cfg.folds.take (ℓ + 1)).sum ≤ cfg.folds.sum :=
    (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- **`glued`'s grow out of room: no room for `vsoP`** (the stop's disjunct). -/
theorem a11_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1)
    (hgl : gl.length = 2 * ℓ) (hfull : gl.length = collectCap gl.length)
    (h : ¬ Room X.env.alloc (X.τ + (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ +
      grownP al.length gl.length)) (alignSize (80 * collectCap (gl.length + 1)))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hl := hOk.2.2.2
  have hfs := foldsSum_le hOk
  have hna := a11_na hOk hal
  have hb := a11_le hOk hna (ng := gl.length + 1) (by omega)
  have hp := growGluedP_grow hfull (by omega)
  simp only [GenF.Layouts.GluedClaim.byteSize] at hp
  unfold grownP at hb h
  rw [hp] at hb
  unfold Room at h ⊢
  omega

/-- **`N956`'s level and frame at its own memory.** -/
theorem n956_full {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {b : E} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : N956 X cfg sc ℓ s c al rs sub R b t' r M) :
    N931 X cfg sc ℓ s c al rs sub R b t' r M ∧ EReg r .x19 .x21 R.lambda ∧ EReg r .x20 .x22 R.oodValue ∧
      r .x9 = (Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2 ∧ LamOodAt X r M R ∧
      r .x10 = M.getMem (X.at_ 0x278) ∧ r .x23 = M.getMem (X.at_ 0x288) := by
  obtain ⟨r0, M0, ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, hLv, hGP⟩, hP11, -, -⟩, hfw, hcd, hsl, h2, h8, h24, h19, h20, h9,
    hK, h10, h23⟩ := h
  have hgs : ∀ o ∈ gpSlots ++ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8] := by decide
  obtain ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, hHp, hTr⟩ := hLv
  obtain ⟨hN, hT, hag⟩ := lvN_stores (r' := r) hlo hae hP ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, hHp⟩ hTr hfw
    (fun o ho => hsl o (hgs o (by simp [ho])).1 (hgs o (by simp [ho])).2) h2 hcd
  refine ⟨⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, lv_of hN hT, gp_keep hlo hhi ha hGP
    (fun o ho => hsl o (hgs o (by simp [ho])).1 (hgs o (by simp [ho])).2) fun c hc => hag c ?_⟩, hP11, h8, h24⟩,
    h19, h20, h9, hK, h10, h23⟩
  simp only [List.mem_append] at hc ⊢
  rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]

/-- `LamOodAt` kept by a step that keeps its five slots and `x18`. -/
theorem lamOod_keep {X : Ctx} {r r' : Reg → Word} {M M' : MachineState} {R : Reads} (h : LamOodAt X r M R)
    (h18 : r' .x18 = r .x18)
    (hs : ∀ o ∈ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8], M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    LamOodAt X r' M' R := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := h
  simp only [Pl.get] at a1 a2 b1 b2 c1 c2 ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  exact ⟨⟨hs.1.trans a1, hs.2.1.trans a2⟩, ⟨h18.trans b1, hs.2.2.1.trans b2⟩,
    ⟨hs.2.2.2.1.trans c1, hs.2.2.2.2.trans c2⟩⟩

/-- **Room for the OOD claim** (label 957): the level's `LvG` owning the OOD point first, then `GP`'s blocks; `GP`,
`P11`, `batched` in `x8`, `x27`, `-1` in `x24`, `lambda` in `x19`, `x21` (its limbs' sum in `x9`), the OOD value in
`x20`, `x22`, `|s.glued|` in `x23`, `LamOodAt`. -/
def N957 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bRd bSub bH bHi bO bQ bW, LvG X cfg sc ℓ al s.glued s.currentRoot
      (bO ++ (bRd ++ bSub ++ bH ++ bHi ++ (bQ ++ bW))) (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧
    GP X cfg ℓ c al rs sub R bRd bSub bH bHi bO bQ bW M) ∧
    P11 X cfg ℓ s al R ∧ EReg r .x8 .x27 b ∧ r .x24 = 0xffffffffffffffff#64 ∧ EReg r .x19 .x21 R.lambda ∧
    EReg r .x20 .x22 R.oodValue ∧ r .x9 = (Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2 ∧
    r .x23 = BitVec.ofNat 64 s.glued.length ∧ LamOodAt X r M R

set_option maxHeartbeats 520000 in -- one executor run: the test, `glued`'s grow and the two hand-overs
set_option rv_sym.heap true in
/-- **Room for the push** (labels 956, 1301 to 1304): from `N956` to `N957`. -/
theorem a11_s3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ r M, N957 X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1914 r M)
    (r : Reg → Word) (M : MachineState) (hC : N956 X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 1912 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have ha8 : (X.regs .x2).toNat % 8 = 0 := by have := F.al; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, hLv, hGP⟩, hP11, ⟨b8, b27⟩, h24⟩, ⟨h19, h21⟩, ⟨h20, h22⟩, h9, hK, h10,
    h23⟩ := n956_full hlo hhi2 ha8 F.hae hP hC
  obtain ⟨hne, hal, hgl, -, -⟩ := hP11
  have hP11 : P11 X cfg ℓ s al R := hC.choose_spec.choose_spec.1.2.1
  have hLv0 := hLv
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, ⟨l1, hlA, hlAc, hVG, hGc, hlD⟩, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ :=
    hLv
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hfs := foldsSum_le hOk
  have hsm : s.glued.length < 2 ^ 62 := by have := hOk.2.2.2; omega
  have hcl := cap_le (n := s.glued.length) (by omega)
  obtain ⟨buf, ebs, hbG, hold, harr, hov, hbuf⟩ := glued_hdr hVG hGc hsm
  have hlw : M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 s.glued.length :=
    hVG.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  subst hbG
  simp only [Nat.add_zero] at hhi hlAc
  have hAS := Auto.AllocAtS.intro hA
  have hg := F.hGG.siteHdr F.hae (g := g) (lv := lv) hhi (a := X.sp + 632#64) (cap := collectCap s.glued.length)
    (ptr := (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat) (s := 80)
    (n := collectCap (s.glued.length + 1)) hold
  have hsp' : X.sp.toNat = (X.regs .x2).toNat - 0x380 := by rw [hx2]; exact hsp
  have hGc' : M.getMem (X.at_ 0x278) = BitVec.ofNat 64 (collectCap s.glued.length) := by
    simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero] using hGc
  have e632 : (X.sp + 632#64).toNat = X.sp.toNat + 632 := toNat_add_ofNat (by omega)
  have h10' : r .x10 = BitVec.ofNat 64 (collectCap s.glued.length) := by
    rw [h10, ← hGc, X.at_add]; rfl
  have h23' : r .x23 = BitVec.ofNat 64 s.glued.length := by
    rw [h23, ← hlw, X.at_add]; rfl
  have hhc : ∀ r : Reg → Word, r .x10 = X.sp + 632#64 → hdrCap r M = collectCap s.glued.length := fun r h => by
    unfold hdrCap
    rw [h, memNat_word rfl]
    change (M.getMem (X.at_ 0x278)).toNat = _
    rw [hGc', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhp : ∀ r : Reg → Word, r .x10 = X.sp + 632#64 →
      hdrPtr r M = (M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat := fun r h => by
    unfold hdrPtr
    have e : (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr).toNat = (X.sp + 632#64).toNat + 8 := by
      rw [X.at_add, Ctx.at_toNat hlo hhi2 (by simp only [GenF.Layouts.Vec.ptr]; omega), e632]
      simp only [GenF.Layouts.Vec.ptr]
      omega
    rw [h, memNat_word e]
  have hfit : ∀ e : BitVec.ofNat 64 s.glued.length = BitVec.ofNat 64 (collectCap s.glued.length),
      s.glued.length = collectCap s.glued.length := fun e => by
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hR := And.intro h2 (And.intro b8 (And.intro b27 (And.intro h24 (And.intro h19 (And.intro h21 (And.intro h20
    (And.intro h22 (And.intro h9 (And.intro h10' h23')))))))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1914] with [hL] using [hg]
  · refine ⟨rfl, hhc _ rfl, hhp _ rfl, rfl, ?_⟩
    rw [hhc _ rfl]
    exact (caps_grow (hfit hc) hsm).1.symm
  · exact Or.inl ⟨by rw [e632]; omega, by rw [e632]; omega⟩
  · exact fun b hb => hperm.mem_iff.2 (by simp [hb])
  · rintro fr st r' m' ⟨h10, hnr⟩ hacc
    exact hS fr st r' m' ⟨h10, .inl (a11_room hOk hal hne hgl (hfit hc) hnr)⟩ hacc
  · obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    have hG' := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) => lvG_grow (r' := r') hlo hhi2 F.hae hP hOk hGF hVF l1
      hlA hlAc hlD hlw harr hov hold hA hperm hfr hTr (hfit hc) hsm hN hc1 hq1 hcp hret1_14 rfl hret1_17 h2'
    have hG := hG' r h2
    have hgs : ∀ o ∈ gpSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8], o + 8 ≤ 0x380 ∧ o ≠ 0x278 ∧ o ≠ 0x280 := by
      decide
    refine k _ _ ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, (hG' _ (Tactic.rf_get_x2 ..)).1, gp_keep hlo hhi2 ha8 hGP
      (fun o ho => hG.2.2 o (hgs o (by simp [ho])).1 (hgs o (by simp [ho])).2.1 (hgs o (by simp [ho])).2.2)
      fun c hc => hG.2.1 c ?_⟩, hP11, ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x24 ..,
      ⟨Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩, ⟨Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩, Tactic.rf_get_x9 ..,
      Tactic.rf_get_x23 .., lamOod_keep hK (Tactic.rf_get_x18 ..)
      fun o ho => hG.2.2 o (hgs o (by simp [ho])).1 (hgs o (by simp [ho])).2.1 (hgs o (by simp [ho])).2.2⟩
    simp only [List.mem_append] at hc ⊢
    rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]
  · have hn : s.glued.length ≠ collectCap s.glued.length := fun e => hc (by rw [← e])
    exact k _ _ ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, lvG_fit (lv_regs hLv0 (Tactic.rf_get_x2 ..)) hn hsm, hGP⟩, hP11,
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x24 .., ⟨Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩,
      ⟨Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩, Tactic.rf_get_x9 .., Tactic.rf_get_x23 ..,
      lamOod_keep hK (Tactic.rf_get_x18 ..) fun _ _ => rfl⟩

/-! ## The OOD claim's push (labels 957 to 975) -/

/-- **The OOD claim's slot in `glued`'s buffer** at `N957`: 8-aligned, inside the heap. -/
theorem a11_P {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (hb0 : 268435456 ≤ X.env.alloc.bottom)
    (hT0 : X.env.alloc.top ≤ 2013265920) (h : LvG X cfg sc ℓ al gl root more δ t' r M) (hsm : gl.length < 2 ^ 62)
    (P : Word) (hP : P = M.getMem (X.sp + 640#64) +
      (BitVec.ofNat 64 gl.length <<< 6 + BitVec.ofNat 64 gl.length <<< 4)) :
    P.toNat % 8 = 0 ∧ 0x10000000 ≤ P.toNat ∧ P.toNat + 80 ≤ 0x78000000 ∧ (P + 8#64).toNat = P.toNat + 8 ∧
      (P + 16#64).toNat = P.toNat + 16 ∧ (P + 24#64).toNat = P.toNat + 24 ∧ (P + 56#64).toNat = P.toNat + 56 ∧
      (P + 64#64).toNat = P.toNat + 64 ∧ (P + 72#64).toNat = P.toNat + 72 ∧
      P = M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * gl.length) := by
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, -, -, -, -, hVG, hGc, -, ⟨g, lv, hA, hperm, -, -⟩, -⟩ := h
  obtain ⟨cap, buf, ebs, hc0, -, hle, hlt, hov, hbuf, -, hbs⟩ := Layout.VecAtH.arr hVG
  have hcl := cap_le (n := gl.length + 1) (by omega)
  have hC1' := (Transcript.NextScalars.le_collectCap (j := gl.length + 1) (by omega) (by omega)).2
  have hcc : cap = collectCap (gl.length + 1) := by
    have := congrArg BitVec.toNat (hc0.symm.trans hGc)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
  subst hcc hbs
  have ep : X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 640#64 := by rw [X.at_add]; rfl
  rw [ep] at hov hbuf
  simp only [GenF.Layouts.GluedClaim.byteSize] at hov hbuf
  obtain ⟨bb, rfl, hba, hbsz⟩ : ∃ bb : Hole, buf = [bb] ∧ bb.addr = (M.getMem (X.sp + 640#64)).toNat ∧
      bb.size = alignSize (80 * collectCap (gl.length + 1)) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hb1, hb2⟩
    · omega
    · exact ⟨b, rfl, hb1, hb2⟩
  have hal := le_alignSize (80 * collectCap (gl.length + 1))
  have hbb : bb ∈ lv := hperm.mem_iff.2 (by simp)
  have hbm := hA.1.2.2.1.mem (List.mem_append_right _ hbb)
  have h8 := (hA.1.2.2.1.block bb hbb).2.1
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.stop] at hbm
  have e80 : BitVec.ofNat 64 gl.length <<< 6 + BitVec.ofNat 64 gl.length <<< 4 = BitVec.ofNat 64 (80 * gl.length) := by
    rw [shlN, shlN, ← BitVec.ofNat_add]; congr 1; omega
  rw [e80] at hP
  have hP0 : P.toNat = (M.getMem (X.sp + 640#64)).toNat + 80 * gl.length := by
    rw [hP]; exact toNat_add_ofNat (by omega)
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hP]; rfl⟩ <;>
    exact toNat_add_ofNat (by omega)

@[irreducible] def Stash11 (p : Prop) : Prop := p

theorem Stash11.mk {p : Prop} (h : p) : Stash11 p := by unfold Stash11; exact h

theorem Stash11.out {p : Prop} (h : Stash11 p) : p := by unfold Stash11 at h; exact h

/-- **A `Vec<E>` from its slots**, its header copied to `q`, its blocks kept. -/
theorem slots_evec {X : Ctx} {M M' : MachineState} {lc lp ll : Nat} {xs : List E} {bs : List Hole} {q : Word}
    (h : SlotsVecH GenF.Layouts.E.byteSize EEl X M lc lp (some ll) xs bs)
    (h0 : M'.getMem q = M.getMem (X.at_ lc)) (h8 : M'.getMem (q + 8#64) = M.getMem (X.at_ lp))
    (h16 : M'.getMem (q + 16#64) = M.getMem (X.at_ ll))
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    EVecAtH M' q (xs.map Model.limbs) bs := by
  obtain ⟨cap, hc, hl, hle, hcl, hov, hbuf, hel⟩ := h
  simp only [Option.elim] at hl
  simp only [GenF.Layouts.E.byteSize] at hov hbuf hel
  refine ⟨cap, M.getMem (X.at_ lp), bs, List.replicate xs.length [], ?_, ?_, ?_, by simpa using hle, hcl,
    by simp only [GenF.Layouts.E.byteSize]; omega, by simpa only [GenF.Layouts.E.byteSize] using hbuf, by simp,
    fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
  · simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero] using h0.trans hc
  · simpa only [GenF.Layouts.Vec.ptr] using h8
  · simpa only [GenF.Layouts.Vec.len, List.length_map] using h16.trans hl
  · simp only [List.length_map] at hk
    have hmk : 16 * k + 16 ≤ 16 * cap := by omega
    have hx : (M.getMem (X.at_ lp) + BitVec.ofNat 64 (16 * k)).toNat = (M.getMem (X.at_ lp)).toNat + 16 * k :=
      toNat_add_lt (by omega)
    simp only [GenF.Layouts.E.byteSize, List.getElem_map]
    refine EAtH.keep (fun y h1 h2 => ?_) (hel k hk) (by rw [hx]; omega)
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have hal := le_alignSize (16 * cap)
      exact hb b (by simp) y (by rw [hba]; omega) (by simp only [Hole.stop]; rw [hba, hbs]; omega)

theorem mul80 (n : Nat) : BitVec.ofNat 64 n <<< 6 + BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (80 * n) := by
  rw [shlN, shlN, ← BitVec.ofNat_add]; congr 1; omega

/-- **C9 from `N957` and the push's stores** (labels 957 to 975): the OOD claim's ten words at `P`, the end of
`glued`'s buffer, `80 |s.glued|` in `0x1a0`, `|s.glued| + 1` in `glued`'s length. -/
theorem c9_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {b : E} {t' : Model.TState}
    {r0 r : Reg → Word} {M : MachineState} {P v0 v1 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ha : (X.regs .x2).toNat % 8 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hb0 : 268435456 ≤ X.env.alloc.bottom) (hT0 : X.env.alloc.top ≤ 2013265920)
    (hS0 : 2684354560 ≤ X.env.stackLimit.toNat) (hN : N957 X cfg sc ℓ s c al rs sub R b t' r0 M)
    (hRest : Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t')
    (hPRest : PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R,
      R.nextRoot⟩) t')
    (hPe : P = M.getMem (X.sp + 640#64) +
      (BitVec.ofNat 64 s.glued.length <<< 6 + BitVec.ofNat 64 s.glued.length <<< 4))
    (hv0 : v0 = BitVec.ofNat 64 s.glued.length <<< 6 + BitVec.ofNat 64 s.glued.length <<< 4)
    (hv1 : v1 = BitVec.ofNat 64 s.glued.length + 1#64)
    (h2 : r .x2 = X.sp) (h8 : r .x8 = (Model.limbs b).1) (h27 : r .x27 = (Model.limbs b).2)
    (h19 : r .x19 = (Model.limbs R.lambda).1) (h21 : r .x21 = (Model.limbs R.lambda).2)
    (h20 : r .x20 = (Model.limbs R.oodValue).1) (h22 : r .x22 = (Model.limbs R.oodValue).2)
    (h9 : r .x9 = (Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2) (h23 : r .x23 = BitVec.ofNat 64 s.glued.length)
    (h26 : r .x26 = v1) (h25 : r .x25 = M.getMem (X.sp + 368#64)) (h11 : r .x11 = M.getMem (X.sp + 104#64))
    (h18 : r .x18 = r0 .x18) :
    C9At X cfg sc ℓ s c al rs sub R b t' r
      (((((((((M.setMem (X.sp + 416#64) v0).setMem P 18446744073709551615#64).setMem (P + 8#64)
        (M.getMem (X.sp + 112#64))).setMem (P + 16#64) (M.getMem (X.sp + 200#64))).setMem (P + 24#64)
        (M.getMem (X.sp + 104#64))).setMem (P + 56#64) (Model.limbs R.lambda).1).setMem (P + 64#64)
        (Model.limbs R.lambda).2).setMem (P + 72#64) (M.getMem (X.sp + 368#64))).setMem (X.sp + 648#64) v1) := by
  have hN' := hN
  obtain ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, hLv, hGP⟩, ⟨hne, hal, hgl, hq, hol⟩, -, -, -, -, -, -, hK⟩ := hN
  have hsm : s.glued.length < 2 ^ 62 := by have := foldsSum_le hLv.1; have := hLv.1.2.2.2; omega
  obtain ⟨hP8, hPlo, hPhi, hP1, hP2, hP3, hP7, hP8', hP9, hPe'⟩ := a11_P hb0 hT0 hLv hsm P hPe
  rw [mul80] at hv0
  subst hv0 hv1
  have hGP0 := hGP
  obtain ⟨-, -, -, -, ⟨capO, -, hO68, -⟩, -, -, -, -, -, -, -, ⟨hl170, -⟩, -, -⟩ := hGP0
  simp only [Option.elim] at hO68
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have eo : ∀ o, o < 0x380 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have e416 := eo 416 (by decide)
  have e648 := eo 648 (by decide)
  set M' := ((((((((M.setMem (X.sp + 416#64) (BitVec.ofNat 64 (80 * s.glued.length))).setMem P
    18446744073709551615#64).setMem (P + 8#64) (M.getMem (X.sp + 112#64))).setMem (P + 16#64)
    (M.getMem (X.sp + 200#64))).setMem (P + 24#64) (M.getMem (X.sp + 104#64))).setMem (P + 56#64)
    (Model.limbs R.lambda).1).setMem (P + 64#64) (Model.limbs R.lambda).2).setMem (P + 72#64)
    (M.getMem (X.sp + 368#64))).setMem (X.sp + 648#64) (BitVec.ofNat 64 s.glued.length + 1#64) with hM'
  have hfs : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x1a0 → o ≠ 0x288 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
    intro o ho h1 h2
    have e := eo o (by omega)
    unfold Ctx.at_
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne]
  have hPn : (P + 0#64) = P := BitVec.add_zero P
  have g0 : M'.getMem P = 18446744073709551615#64 := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g8 : M'.getMem (P + 8#64) = M.getMem (X.sp + 112#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g16 : M'.getMem (P + 16#64) = M.getMem (X.sp + 200#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g24 : M'.getMem (P + 24#64) = M.getMem (X.sp + 104#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g56 : M'.getMem (P + 56#64) = (Model.limbs R.lambda).1 := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g64 : M'.getMem (P + 64#64) = (Model.limbs R.lambda).2 := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g72 : M'.getMem (P + 72#64) = M.getMem (X.sp + 368#64) := by
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have h1a0 : M'.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 (GenF.Layouts.GluedClaim.byteSize * s.glued.length) := by
    unfold Ctx.at_
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have hlen : M'.getMem (X.at_ 0x288) = BitVec.ofNat 64 (s.glued.length + 1) := by
    unfold Ctx.at_
    rw [hM', MachineState.getMem_setMem_eq]
    exact (BitVec.ofNat_add _ _).symm
  have hk : ∀ y : Word, ¬ (X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < (X.regs .x2).toNat) →
      ¬ ((M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * s.glued.length)).toNat ≤ y.toNat ∧
        y.toNat < (M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * s.glued.length)).toNat + 80) →
      M'.getMem y = M.getMem y := fun y hy1 hy2 => by
    rw [← hPe'] at hy2
    simp (disch := (apply ne_tn'; omega)) only [hM', MachineState.getMem_setMem_ne]
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ≠ 0x1a0 := by decide
  have hgs : ∀ o ∈ gpSlots ++ [0x1c0, 0x1e8, 0x1e0, 0x1d8, 0x1b8], o + 8 ≤ 0x380 ∧ o ≠ 0x1a0 ∧ o ≠ 0x288 := by
    decide
  have hfx : GluedFits X cfg ℓ al ⟨R.lambda, al.length, .ood R.oodPoint⟩ :=
    ⟨le_refl _, fun ml qs qw h => by cases h⟩
  have hx : (∀ b ∈ bO, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) →
      GluedClaimAtH M' (M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * s.glued.length))
        ⟨R.lambda, al.length, .ood R.oodPoint⟩ bO := fun hag => by
    rw [← hPe']
    obtain ⟨-, -, -, -, hO, -⟩ := hGP
    simp only [GluedClaimAtH, GluedWeightAtH, EAtH, GenF.Layouts.GluedClaim.weight, GenF.Layouts.GluedClaim.scalar,
      GenF.Layouts.GluedClaim.fold_start, GenF.Layouts.GluedWeight.tagOffset, GenF.Layouts.GluedWeight.Ood.tag,
      GenF.Layouts.GluedWeight.Ood.f0, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, add_add_ofNat]
    refine ⟨⟨g0, slots_evec hO (by rw [g8]; rfl) ?_ ?_ hag⟩, ⟨g56, g64⟩,
      by have := a11_na hLv.1 hal; have := foldsSum_le hLv.1; omega,
      g72.trans hl170⟩
    · rw [add_add_ofNat, g16]; rfl
    · rw [add_add_ofNat, g24]; rfl
  obtain ⟨hLv', hag⟩ := lv_push (r' := r) hlo hae hP hLv hsm hfx hx hk
    (fun o ho h => hfs o (hkey o ho).1 (hkey o ho).2 h) hlen h2 (by simp only [hM', MachineState.code_setMem])
  have hGP' := gp_keep hlo hhi ha hGP
    (fun o ho => hfs o (hgs o (by simp [ho])).1 (hgs o (by simp [ho])).2.1 (hgs o (by simp [ho])).2.2)
    fun c hc => hag c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true])
  obtain ⟨hRd, hSub, hH, hHi, -, hQ, hW, hCf, hc, hRW, hRp, hJ, hLvl, ho, hl⟩ := hGP'
  refine ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv', hRd, hSub, hH, hHi, .inr ⟨hQ, hW⟩, hCf, hc, hRW, hRp, hJ, hLvl, h1a0,
    hal, hgl, hq, ho, hl⟩, hne, ⟨h19, h21⟩, ⟨h20, h22⟩, ⟨h8, h27⟩, h23, h26.trans (BitVec.ofNat_add _ _).symm,
    h25.trans hl170, ?_, h9, lamOod_keep hK h18 fun o ho =>
      hfs o (hgs o (by simp [ho])).1 (hgs o (by simp [ho])).2.1 (hgs o (by simp [ho])).2.2, hRest, hPRest⟩
  rw [h11, ← hol]
  exact hO68

set_option rv_sym.heap true in
/-- **The OOD claim pushed** (labels 957 to 975): from `N957` to C9. -/
theorem a11_s4 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k : ∀ t' r M, C9At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1952 r M)
    (hRest : Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t')
    (hPRest : PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R,
      R.nextRoot⟩) t')
    (r : Reg → Word) (M : MachineState) (hC : N957 X cfg sc ℓ s c al rs sub R b t' r M) :
    AtV p i Q ret top rest 1914 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have ha8 : (X.regs .x2).toNat % 8 = 0 := by have := F.al; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hC' := hC
  obtain ⟨⟨bRd, bSub, bH, bHi, bO, bQ, bW, hLv, hGP⟩, hP11, ⟨b8, b27⟩, h24, ⟨h19, h21⟩, ⟨h20, h22⟩, h9, h23, hK⟩ := hC
  have hsm : s.glued.length < 2 ^ 62 := by
    have := foldsSum_le hLv.1; have := hLv.1.2.2.2; have := hP11.2.2.1; omega
  obtain ⟨hP8, hPlo, hPhi, hP1, hP2, hP3, hP7, hP8', hP9, hPe⟩ :=
    a11_P hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hLv hsm _ rfl
  have hVF := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 (And.intro b8 (And.intro b27 (And.intro h24 (And.intro h19 (And.intro h21 (And.intro h20
    (And.intro h22 (And.intro h9 h23))))))))
  have stash := Stash11.mk (And.intro hC' <| And.intro hRest <| And.intro hPRest <| And.intro hP <| And.intro hlo <|
    And.intro hhi2 <| And.intro ha8 <| And.intro hS <| And.intro hE <| And.intro hP11 <| hK)
  clear hLv hVF hGP hC' hRest hPRest hP hlo hhi2 ha8 hS hE hP11 hK hFr hPe hsm
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1952] with [hL]
  obtain ⟨hC', hRest, hPRest, hP, hlo, hhi2, ha8, -⟩ := stash.out
  exact k t' _ _ (c9_of hlo hhi2 ha8 F.hae hP hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hwf.1 hC' hRest hPRest rfl rfl rfl
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x25 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x18 ..))

theorem a11_proof : A11Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub R b hH k t' r M hC
  exact a11_s1 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t'
    (a11_s2 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t'
      (a11_s3 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t'
        (a11_s4 X Q ret top rest cfg sc ℓ s c al rs sub R b hH t' k hC.2.2.2.2.2.1 hC.2.2.2.2.2.2))) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a11_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a11_proof
