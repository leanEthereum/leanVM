/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA5

  **Part A5 of `verify_stacked_opening`** (labels 525 to 545, 586 to 589): `alpha` times the inner sum's Karatsuba
  pieces by three calls of `clmul`, then room made for `alpha`'s push: where `alphas` is full, `grow_one` to
  `collectCap (|al| + 1)`.

  ## Main results

  * `caps_fit`, `caps_grow`: `collectCap` and `collectP` at a push that fits, at a grow.
  * `lvParts_keepG`, `lv_grow`: the level kept by `alphas`' grow, with the room.
  * `a5_r1`, `a5_br`: the products (to label 545), the room for the push (to C3c).
  * `a5_proof`: `A5Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA4
import Rv64mcFaithful.ProofF.Transcript.NextScalars.Caps
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field

/-- **At the test** (label 545): C3b's state `M0` and a step from it over the stack below the frame, `alpha` in
`x24`, `x27`, `beta`'s high limb in `x23`, `alpha` times the inner sum's pieces, `alphas`' length and capacity in
`x8`, `x10`. -/
def N545 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ r0 M0, C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r0 M0 ∧
    FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M0 M ∧ M.code = M0.code ∧
    (∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧ r .x2 = X.sp ∧ EReg r .x24 .x27 alpha ∧
    r .x23 = (Model.limbs beta).2 ∧
    KaraAt X r M alpha (innerOf c table alpha beta) (.rg .x9, .rg .x18) (.rg .x21, .rg .x26) (.rg .x20, .rg .x19) ∧
    r .x8 = M.getMem (X.at_ 0x270) ∧ r .x10 = M.getMem (X.at_ 0x260)

/-! ## Capacities -/

open Rv64mc.ProofF.Alloc.Hyps (GrowSpecT oldBlocks growLive hdrCap hdrPtr HdrOk Copied)

/-- `collectCap n` is at most `2 n + 4`. -/
theorem cap_le {n : Nat} (h : n ≤ 2 ^ 62) : collectCap n ≤ 2 * n + 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  obtain ⟨k, hk, h1, h2⟩ := Transcript.NextScalars.exists_k (n := n) (by omega)
  rw [Transcript.NextScalars.collectCap_eq (by omega) (by omega) h1 h2]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    rcases h1 with h1 | h1 <;> omega

/-- **A push that fits** keeps the capacity and the growth. -/
theorem caps_fit {n : Nat} (h : n ≠ collectCap n) (hn : n < 2 ^ 62) :
    collectCap (n + 1) = collectCap n ∧ collectP (n + 1) = collectP n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact absurd rfl h
  have := (Transcript.NextScalars.le_collectCap hn0 (by omega)).2
  exact Transcript.NextScalars.collectCap_succ_lt hn0 (by omega) (by omega)

/-- **A push into a full buffer**: the capacity `grow_one` asks, and its buffer added to the growth. -/
theorem caps_grow {n : Nat} (h : n = collectCap n) (hn : n < 2 ^ 62) :
    collectCap (n + 1) = max (2 * collectCap n) 4 ∧
      collectP (n + 1) = collectP n + alignSize (16 * collectCap (n + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨Transcript.NextScalars.collectCap_one, by
      rw [Transcript.NextScalars.collectP_one, Transcript.NextScalars.collectCap_one]; rfl⟩
  obtain ⟨h1, h2⟩ := Transcript.NextScalars.collectCap_succ_eq hn0 (by omega) h
  have := (Transcript.NextScalars.le_collectCap hn0 (by omega)).1
  exact ⟨by rw [h1]; omega, by rw [h2, h1]⟩

theorem oldBlocks16 {ptr : Word} {cap : Nat} {buf : List Hole} (h : BufH ptr (16 * cap) buf) :
    oldBlocks cap ptr.toNat 16 = buf := by
  unfold oldBlocks
  rcases h with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hb1, hb2⟩
  · simp [show cap = 0 by omega]
  · simp only [show cap ≠ 0 by omega, ↓reduceIte, List.cons.injEq, and_true]
    rw [← hb1, ← hb2]

/-! ## The level kept by a grow of `alphas` -/

/-- **A block in use but the function's `own` meets none of `own`'s** (the blocks in use are disjoint). -/
theorem not_own {X : Ctx} {g : LHeap} {lv own : List Hole} {M : MachineState} (hA : AllocAt X.env.alloc M g lv)
    (hown : ∀ b ∈ own, b ∈ lv) {b : Hole} (hb : b ∈ lv) (hbo : b ∉ own) {x : Nat} (hx : b.Mem x) :
    ∀ b' ∈ own, ¬ b'.Mem x := fun b' hb' hm =>
  hbo (by rw [hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ (hown b' hb')) hx hm]
          exact hb')

/-- **The level's frame, locals but `alphas`, and transcript kept** (`lvParts_keep`) by a change inside a step's
write set and the blocks `own` of `alphas`, that leaves `lvSlots` but `alphas`' capacity and pointer alone. -/
theorem lvParts_keepG {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {t' : Model.TState} {r r' : Reg → Word}
    {M M' : MachineState} {bV bS bR bF bA bG own : List Hole} {g : LHeap} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv)
    (hown : ∀ b ∈ own, b ∈ lv) (hdis : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bG ++ X.live, b ∉ own)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG) (hT : Tr X M t')
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ lvSlots, o ≠ 0x260 → o ≠ 0x268 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ M'.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧
      VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M' (X.at_ 0x278) gl bG ∧
      M'.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap gl.length) ∧
      DigestAtH M' (X.regs .x11) root ∧ Tr X M' t' := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have hlvo : ∀ b ∈ X.live, b ∉ own := fun b hb => hdis b (by simp [hb])
  let W : Word → Prop := fun x => StepW X.env lv (X.regs .x2) x ∨ ∃ b ∈ own, b.Mem x.toNat
  have hkW : FrameW W M M' := fun x hx => hk x (fun h => hx (.inl h)) fun b hb hm => hx (.inr ⟨b, hb, hm⟩)
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bG ++ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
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
  have sl : ∀ o, o ∈ lvSlots → o ≠ 0x260 → o ≠ 0x268 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ lvSlots → o + k ≠ 0x260 → o + k ≠ 0x268 →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h h1 h2 => by rw [X.at_add]; exact hsl _ h h1 h2
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, -⟩ := hP
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨l1, -, -, hlG, hlGc, hlD⟩ := hLc
  obtain ⟨hT1, hq⟩ := hT
  refine ⟨⟨⟨h2, (sl _ (by decide) (by decide) (by decide)).trans f1,
    (sl _ (by decide) (by decide) (by decide)).trans f2,
    (sl _ (by decide) (by decide) (by decide)).trans f3, (sl _ (by decide) (by decide) (by decide)).trans f4,
    (sl _ (by decide) (by decide) (by decide)).trans f5, (sl _ (by decide) (by decide) (by decide)).trans f6,
    (sl _ (by decide) (by decide) (by decide)).trans f7, (sl _ (by decide) (by decide) (by decide)).trans f8,
    (sl _ (by decide) (by decide) (by decide)).trans f9, (sl _ (by decide) (by decide) (by decide)).trans f10,
    (sl _ (by decide) (by decide) (by decide)).trans f11, (sl _ (by decide) (by decide) (by decide)).trans f12,
    (sl _ (by decide) (by decide) (by decide)).trans f13, ?_, ?_, hc.trans hC⟩,
    ⟨⟨(sl _ (by decide) (by decide) (by decide)).trans a1, (sl _ (by decide) (by decide) (by decide)).trans a2,
      (sl _ (by decide) (by decide) (by decide)).trans a3, (sl _ (by decide) (by decide) (by decide)).trans a4⟩,
      (sl _ (by decide) (by decide) (by decide)).trans a5, (sl _ (by decide) (by decide) (by decide)).trans a6⟩, ?_,
    ⟨EVecAtH.agree hsv (hd _ _ (by decide) (by decide) (by decide)) (hd _ _ (by decide) (by decide) (by decide))
      (hd _ _ (by decide) (by decide) (by decide)) (fun b hb => ag b (by simp [hb])),
      (sl _ (by decide) (by decide) (by decide)).trans s1, (sl _ (by decide) (by decide) (by decide)).trans s2,
      (sl _ (by decide) (by decide) (by decide)).trans s3⟩,
    ⟨?_, ?_, by rw [sl 0x98 (by decide) (by decide) (by decide)]; exact hcq,
      (sl _ (by decide) (by decide) (by decide)).trans c1, (sl _ (by decide) (by decide) (by decide)).trans c2,
      (sl _ (by decide) (by decide) (by decide)).trans c3, (sl _ (by decide) (by decide) (by decide)).trans c4⟩⟩,
    (sl _ (by decide) (by decide) (by decide)).trans l1, ?_, (hd _ _ (by decide) (by decide) (by decide)).trans hlGc,
    ?_, ?_⟩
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
    rw [sl 0x108 (by decide) (by decide) (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide) (by decide) (by decide))
      (sl _ (by decide) (by decide) (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide) (by decide) (by decide))
      (sl _ (by decide) (by decide) (by decide))
      (fun o h => by cases h; exact sl _ (by decide) (by decide) (by decide)) (fun b hb => ag b (by simp [hb]))
      fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · exact VecAtH.agree hlG (by decide) (hd _ _ (by decide) (by decide) (by decide))
      (hd _ _ (by decide) (by decide) (by decide)) (hd _ _ (by decide) (by decide) (by decide))
      (fun b hb => ag b (by simp [hb])) fun p x eb h1 h2 h3 he => GluedClaimAtH.agree h1 h2 h3 he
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

/-- **`Lv` after `alphas`' grow** (labels 586 to 589): `alphas` full at `collectCap |al|`, grown to
`collectCap (|al| + 1)`, its new buffer for the old among the function's blocks, the growth charged; the other
blocks and the frame's slots but `alphas`' capacity and pointer kept. -/
theorem lv_grow {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t' : Model.TState}
    {r r' Rg : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG : List Hole} {g g' : LHeap} {lv : List Hole}
    {ptr : Word} {q : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hOk : LvOk X cfg ℓ) (hGF : ∀ g ∈ gl, GluedFits X cfg ℓ al g)
    (hVF : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hA : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, b ∉ X.live) (hT : Tr X M t')
    (hbA : bA = oldBlocks (collectCap al.length) ptr.toNat 16) (hpw : M.getMem (X.at_ 0x268) = ptr)
    (hfull : al.length = collectCap al.length) (hsm : al.length < 2 ^ 62)
    (hN : Auto.GrowNew X.env g lv (X.τ + (δ + grownP al.length gl.length)) (collectCap al.length) ptr.toNat
      (collectCap (al.length + 1)) 8 16 q g' m1)
    (hc1 : memNat m1 (X.sp + 608#64).toNat = collectCap (al.length + 1))
    (hq1 : memNat m1 ((X.sp + 608#64).toNat + 8) = q) (hcp : Copied M m1 ptr.toNat q (16 * collectCap al.length))
    (hk : ∀ a, ¬ Auto.GrowHdrW X.env lv bA (X.sp + 608#64) Rg M a → m1.getMem a = M.getMem a)
    (hRg : Rg .x2 = X.sp) (hcd : m1.code = M.code) (h2 : r' .x2 = X.sp) :
    Lv X cfg sc ℓ al gl root more δ t' r' m1 1 ∧ (∀ b ∈ more, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) ∧
      ∀ o, o + 8 ≤ 0x380 → o ≠ 0x260 → o ≠ 0x268 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hSL := X.env.stackLimit.isLt
  obtain ⟨hc2, hp2⟩ := caps_grow hfull hsm
  have e608 : (X.sp + 608#64).toNat = X.sp.toNat + 608 := toNat_add_ofNat (by omega)
  have e616 : (X.sp + 616#64).toNat = X.sp.toNat + 616 := toNat_add_ofNat (by omega)
  have e8 : (X.sp + 608#64 + 8).toNat = X.sp.toNat + 616 := by rw [BitVec.toNat_add, e608]; simp; omega
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hbl : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hown : ∀ b ∈ bA, b ∈ lv := fun b hb => hbl b (by simp [hb])
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdis : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bG ++ more ++ X.live, b ∉ bA := fun b hb hbA' => by
    have hc := List.nodup_iff_count_le_one.1 hnd b
    have h1 := List.count_pos_iff.2 hbA'
    have h3 := List.count_pos_iff.2 hb
    simp only [List.count_append] at hc h3
    omega
  have hkS : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ bA, ¬ b.Mem x.toNat) → m1.getMem x = M.getMem x :=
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
  have hsl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x260 → o ≠ 0x268 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h1 h3 => hk _ fun hw => by
      have e := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
      unfold Auto.GrowHdrW HeapW MayWriteH at hw
      rw [hRg] at hw
      rcases hw with h | h | h | ⟨h4, h5, -⟩
      · omega
      · rcases h with h | h <;> have := congrArg BitVec.toNat h
        · rw [e608] at this; omega
        · rw [e8] at this; omega
      · omega
      · omega
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 := by decide
  obtain ⟨hV', h0e8, hlG', hlGc', hlD', hT'⟩ := lvParts_keepG (own := bA) hlo hae hP hA
    (fun b hb => hperm.mem_iff.2 (((List.sublist_append_left _ more).append_right X.live).subset hb)) hown
    (fun b hb => hdis b (((List.sublist_append_left _ more).append_right X.live).subset hb)) hVF hLc hT hkS
    (fun o ho h1 h3 => hsl o (hkey o ho) h1 h3) h2 hcd
  obtain ⟨-, ⟨cap, ptr0, buf, ebs, hcw, hpw0, hlw, hle, hlt, hpl, hbuf, hel, hels, hbs⟩, hlAc, -⟩ := hLc
  simp only [Nat.add_zero] at hlAc
  simp only [GenF.Layouts.E.byteSize] at hpl hbuf
  have hcap : cap = collectCap al.length := by
    have := congrArg BitVec.toNat (hcw.symm.trans hlAc)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
  have hptr : ptr0 = ptr := by
    rw [← hpw0, ← hpw, X.at_add]
    rfl
  subst hptr hcap
  have hq := hN.hi
  have hq8 := hN.al8
  have hal16 := le_alignSize (16 * collectCap (al.length + 1))
  have hqlt : q < 2 ^ 64 := by omega
  have hC1 : collectCap (al.length + 1) ≤ 2 ^ 63 := by
    rw [hc2]; rcases Nat.le_total (2 * collectCap al.length) 4 with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega
  have hC1' : al.length + 1 ≤ collectCap (al.length + 1) := by
    rw [hc2]; have := Nat.le_max_left (2 * collectCap al.length) 4; omega
  have hqC : q + 16 * collectCap (al.length + 1) < 2 ^ 64 := by omega
  have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have hw : ∀ o, o % 8 = 0 → o + 8 ≤ 16 * collectCap al.length →
      m1.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 o) = M.getMem (ptr0 + BitVec.ofNat 64 o) := fun o ho hon => by
    have hc0 : collectCap al.length ≠ 0 := by omega
    have hp8 : ptr0.toNat % 8 = 0 := by
      have hm : (⟨ptr0.toNat, alignSize (16 * collectCap al.length)⟩ : Hole) ∈ lv :=
        hown _ (by rw [hbA]; simp [oldBlocks, hc0])
      have := (hA.1.2.2.1.block _ hm).2.1
      simp only at this
      omega
    have h := word_of_bytes_nat (d := q) (s := ptr0.toNat) (o := o) hq8 hp8 (by omega)
      (by omega) ho hon hcp
    have e1 : BitVec.ofNat 64 q + BitVec.ofNat 64 o = BitVec.ofNat 64 (q + o) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), hqn, BitVec.toNat_ofNat]; omega)
    have e2 : ptr0 + BitVec.ofNat 64 o = BitVec.ofNat 64 (ptr0.toNat + o) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat]; omega)
    rw [e1, e2]
    exact h
  have hev : EVecAtH m1 (X.at_ 0x260) (al.map Model.limbs) [⟨q, alignSize (16 * collectCap (al.length + 1))⟩] := by
    refine ⟨collectCap (al.length + 1), BitVec.ofNat 64 q, [⟨q, alignSize (16 * collectCap (al.length + 1))⟩],
      List.replicate al.length [], ?_, ?_, ?_, ?_, by omega, by simp only [GenF.Layouts.E.byteSize]; omega,
      .inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, _, rfl, hqn.symm, rfl⟩,
      by simp, fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
    · have ea : X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = X.sp + 608#64 := by
        simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; rfl
      rw [ea]
      apply BitVec.eq_of_toNat_eq
      rw [← memNat_word rfl, hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · have ea : X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.sp + 616#64 := by
        rw [X.at_add]; rfl
      rw [ea]
      apply BitVec.eq_of_toNat_eq
      rw [← memNat_word (x := (X.sp + 608#64).toNat + 8) (by rw [e616, e608]), hq1, hqn]
    · rw [X.at_add, hsl _ (by decide) (by decide) (by decide), ← X.at_add]
      exact hlw
    · simp only [List.length_map]; omega
    · have e := (hels k hk (by omega)).1
      simp only [List.length_map] at hk
      simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, add_add_ofNat] at e ⊢
      rw [hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
      exact e
  have hnew : (⟨q, alignSize (16 * collectCap (al.length + 1))⟩ : Hole) ∉ X.live := fun h => hN.fresh (hlv _ h)
  refine ⟨⟨hOk, hGF, bV, bS, bR, bF, [⟨q, alignSize (16 * collectCap (al.length + 1))⟩], bG, hV',
    ⟨h0e8, hev, ?_, hlG', hlGc', hlD'⟩, ⟨g', _, hN.mem, ?_, ?_, ?_⟩, hT'⟩, fun b hb x h3 h4 => ?_, hsl⟩
  · have ea : X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = X.sp + 608#64 := by
      simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; rfl
    rw [ea]
    apply BitVec.eq_of_toNat_eq
    rw [← memNat_word rfl, hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [List.perm_iff_count]
    intro x
    have hx := List.perm_iff_count.1 hperm x
    unfold growLive
    rw [hbA] at hx
    unfold oldBlocks at hx
    split_ifs at hx ⊢ with hC0
    · simp only [List.count_cons, List.count_append, List.count_nil] at hx ⊢
      split_ifs at hx ⊢ <;> omega
    · simp only [List.count_erase, List.count_cons, List.count_append, List.count_nil] at hx ⊢
      split_ifs at hx ⊢ <;> omega
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (((((hb | hb) | hb) | hb) | rfl) | hb) | hb
    · exact hfr b (by simp [hb])
    · exact hfr b (by simp [hb])
    · exact hfr b (by simp [hb])
    · exact hfr b (by simp [hb])
    · exact hnew
    · exact hfr b (by simp [hb])
    · exact hfr b (by simp [hb])
  · have := hN.top
    unfold grownP at this ⊢
    rw [hp2]
    omega
  · have hbl' : b ∈ lv := hbl b (by simp [hb])
    have hbo : b ∉ bA := hdis b (by simp [hb])
    have h8 := (hA.1.2.2.1.block b hbl').2.1
    have hm : b.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    exact hkS x (nW_of hA (by omega) (.inr (.inl ⟨b, hbl', hm⟩))) (not_own hA hown hbl' hbo hm)

/-! ## `RoundIn` with room for the push -/

/-- **A push that fits**: `RoundIn` with the room already there. -/
theorem roundIn_fit {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (h : RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M)
    (hc : collectCap (al.length + 1) = collectCap al.length) (hp : collectP (al.length + 1) = collectP al.length) :
    RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M 1 := by
  obtain ⟨hj, htl, ⟨bRd, bT, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hVF, ⟨l1, lA, lAc, lG, lGc, lD⟩, hHp, hTr⟩, hRd, hV⟩,
    hrest⟩ := h
  refine ⟨hj, htl, ⟨bRd, bT, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hVF, ⟨l1, lA, ?_, lG, lGc, lD⟩, ?_, hTr⟩, hRd, hV⟩,
    hrest⟩
  · rw [hc]; simpa using lAc
  · unfold grownP at hHp ⊢; rw [hp]; simpa using hHp

/-- **`RoundIn` after the grow**: the level's `Lv` with the room, the round's blocks and the frame's slots but
`alphas`' capacity and pointer kept. -/
theorem roundIn_grow {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {table : List E} {alpha beta : E} {t' : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} {bRd bT : List Hole}
    (h : RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd)
    (hV : SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT)
    (hLv : Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) t' r' M' 1)
    (hag : ∀ b ∈ bRd ++ bT, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (sl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x260 → o ≠ 0x268 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r' M' 1 := by
  obtain ⟨hj, htl, -, hrl, hRF, ⟨c1, c2⟩, ⟨u1, u2⟩, h178, h1b8, hal, hgl, hRs, hPRs⟩ := h
  refine ⟨hj, htl, ⟨bRd, bT, hLv,
    RdAt.agree hRd (sl _ (by decide) (by decide) (by decide)) (sl _ (by decide) (by decide) (by decide))
      (sl _ (by decide) (by decide) (by decide)) (fun b hb => hag b (List.mem_append_left _ hb)), ?_⟩, hrl,
    rf_keep hRF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide) (by decide),
    ⟨(sl _ (by decide) (by decide) (by decide)).trans c1, (sl _ (by decide) (by decide) (by decide)).trans c2⟩,
    ⟨(sl _ (by decide) (by decide) (by decide)).trans u1, (sl _ (by decide) (by decide) (by decide)).trans u2⟩,
    (sl _ (by decide) (by decide) (by decide)).trans h178, (sl _ (by decide) (by decide) (by decide)).trans h1b8,
    hal, hgl, hRs, hPRs⟩
  refine SlotsVecH.agree hV (by decide) (sl _ (by decide) (by decide) (by decide))
    (sl _ (by decide) (by decide) (by decide)) (fun o h => by cases h) (fun b hb => hag b (List.mem_append_right _ hb))
    fun p x hp ha he => ?_
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
  exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
    (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- `beta c0`'s pieces kept where their slots are. -/
theorem beta_keep {X : Ctx} {r r' : Reg → Word} {M M' : MachineState} {table : List E} {beta : E}
    (h : BetaC0At X r M table beta)
    (sl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x260 → o ≠ 0x268 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    BetaC0At X r' M' table beta := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨d1, d2⟩⟩ := h
  simp only [Pl.get] at a1 a2 b1 b2 d1 d2
  exact ⟨⟨(sl _ (by decide) (by decide) (by decide)).trans a1, (sl _ (by decide) (by decide) (by decide)).trans a2⟩,
    ⟨(sl _ (by decide) (by decide) (by decide)).trans b1, (sl _ (by decide) (by decide) (by decide)).trans b2⟩,
    ⟨(sl _ (by decide) (by decide) (by decide)).trans d1, (sl _ (by decide) (by decide) (by decide)).trans d2⟩⟩

/-- **The alphas after the push are within `Σ folds`.** -/
theorem a5_na {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ j : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hj : j < foldOf cfg ℓ) (hal : al.length = aBefore cfg ℓ + j) : al.length + 1 ≤ cfg.folds.sum := by
  have hl := hOk.2.2.2
  have h1 : aBefore cfg ℓ + foldOf cfg ℓ = (cfg.folds.take (ℓ + 1)).sum := by
    simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, Option.getD_some, List.take_add_one, List.sum_append,
      List.getElem?_eq_getElem hl, Option.toList_some, List.sum_singleton]
  have h2 : (cfg.folds.take (ℓ + 1)).sum ≤ cfg.folds.sum :=
    (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- **`alphas`' grow out of room: no room for `vsoP`** (the stop's disjunct). -/
theorem a5_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ j : Nat} {al : List E} {ng : Nat} (hOk : LvOk X cfg ℓ)
    (hj : j < foldOf cfg ℓ) (hal : al.length = aBefore cfg ℓ + j) (hng : ng ≤ 2 * (cfg.folds.length - 1))
    (hfull : al.length = collectCap al.length)
    (h : ¬ Room X.env.alloc (X.τ + (roundP X cfg ℓ (j + 1) + grownP al.length ng))
      (alignSize (16 * collectCap (al.length + 1)))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hna := a5_na hOk hj hal
  have hb := a3_budget hOk hj hna hng
  have hp := (caps_grow hfull (by have := foldsSum_le hOk; omega)).2
  unfold grownP at hb h
  rw [hp] at hb
  unfold Room at h ⊢
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **The products** (labels 525 to 544): to `N545`. -/
theorem a5_r1 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState)
    (k : ∀ r M, N545 X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1090 r M)
    (r : Reg → Word) (M : MachineState) (hC : C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    AtV p i Q ret top rest 1050 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hC' := hC
  obtain ⟨⟨hj, htl, ⟨bRd, bT, hLv, hRd, hVt⟩, -⟩, ⟨a24, a27⟩, s170, b23, s190, ⟨i19, i20⟩, hB⟩ := hC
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
  have hR := And.intro h2 (And.intro a24 (And.intro a27 (And.intro b23 (And.intro i19 i20))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1090] with [hL] using [F.hCl]
  have hs3 := cw hlo hhi2 hret3_14
  have hs2 := cw hlo hhi2 hret2_14
  have hs1 := cw hlo hhi2 hret1_14
  simp only [Ctx.at_] at s170
  refine k _ _ ⟨r, M, hC', fun a ha => ?_, ?_, fun o ho => ?_, Tactic.rf_get_x2 ..,
    ⟨Tactic.rf_get_x24 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x23 .., ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · have hs : ¬StackW X.env X.sp (fun _ => False) a := fun h => ha (sw_w hlo h)
    simp only [hret3_14 a hs, hret2_14 a hs, hret1_14 a hs]
  · simp only [hret3_18, hret2_18, hret1_18]
  · simp only [Ctx.at_]
    simp only [hs3 o ho, hs2 o ho, hs1 o ho]
  all_goals simp only [Ctx.at_, Pl.get, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x21, Tactic.rf_get_x26,
    Tactic.rf_get_x20, Tactic.rf_get_x19, Tactic.rf_get_x8, Tactic.rf_get_x10]
  all_goals simp only [lo128, hi128]
  all_goals rw [hs2 _ (by omega), hs1 _ (by omega), s170,
    BitVec.xor_comm (Model.limbs (innerOf c table alpha beta)).2]

set_option maxHeartbeats 550000 in -- one executor run: the test, the grow and the two hand-overs
set_option rv_sym.heap true in
/-- **Room for the push** (labels 545, 586 to 589): from `N545` to C3c. -/
theorem a5_br (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState)
    (k : ∀ t' r M, C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1092 r M)
    (r : Reg → Word) (M : MachineState) (hC : N545 X cfg sc ℓ s j c al rs table alpha beta t' r M) :
    AtV p i Q ret top rest 1090 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨r0, M0, hC0, hfr0, hcd0, hsl0, h2, ⟨a24, a27⟩, b23, hK, h8, h10⟩ := hC
  have hRI := hC0.1
  obtain ⟨hj, htl, ⟨bRd, bT, hLv, hRd, hVt⟩, -⟩ := hC0.1
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ := hLv
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal16 := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hcode : M.code = X.m.code := hcd0.trans hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hSt : X.env.Static M := X.env.static_frameW hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfr0 fun a ha =>
    .inr (by have := X.env.layout; omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hRI := roundIn_keep hlo F.hae hP hC0.1 ⟨hfr0, hcd0, fun o ho _ => hsl0 o ho⟩ h2
  have hRI' := hRI
  obtain ⟨hj, htl, ⟨bRd, bT, hLv, hRd, hVt⟩, hrl, -, -, -, -, -, hal, hgl, -⟩ := hRI
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ := hLv
  have hLc' := hLc
  obtain ⟨-, ⟨cap, ptr, buf, ebs, hcw, hpw, hlw, hle, hlt, hpl, hbuf, hel, hels, hbs⟩, hlAc, -⟩ := hLc'
  have hna := a3_na hOk hj hal
  have hfs := foldsSum_le hOk
  have hcap : cap = collectCap al.length := by
    have hcl := cap_le (n := al.length) (by omega)
    simp only [Nat.add_zero] at hlAc
    have := hcw.symm.trans hlAc
    have := congrArg BitVec.toNat this
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
  have hbA : bA = oldBlocks (collectCap al.length) ptr.toNat 16 := by
    have hf : ebs.flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
      exact (hels k (by simp only [List.length_map] at hel ⊢; omega) hk).2
    rw [hbs, hf, List.append_nil, ← hcap]
    exact (oldBlocks16 hbuf).symm
  have hAS := Auto.AllocAtS.intro hA
  have hg := F.hGE.siteHdr F.hae (g := g) (lv := lv) hhi (a := X.sp + 608#64) (cap := collectCap al.length)
    (ptr := ptr.toNat) (s := 16) (n := collectCap (al.length + 1)) hbA.symm
  have hR := And.intro h2 (And.intro a24 (And.intro a27 (And.intro b23 (And.intro h8 h10))))
  have hsp' : X.sp.toNat = (X.regs .x2).toNat - 0x380 := by rw [hx2]; exact hsp
  have hsm : al.length < 2 ^ 62 := by omega
  have hng := a3_ng hOk hgl
  have e608 : (X.sp + 608#64).toNat = X.sp.toNat + 608 := toNat_add_ofNat (by omega)
  simp only [Nat.add_zero, GenF.Layouts.Vec.cap, BitVec.add_zero] at hlAc
  have hhc : ∀ r : Reg → Word, r .x10 = X.sp + 608#64 → hdrCap r M = collectCap al.length := fun r h => by
    have hcl := cap_le (n := al.length) (by omega)
    unfold hdrCap
    rw [h, memNat_word rfl]
    change (M.getMem (X.at_ 0x260)).toNat = _
    rw [hlAc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhp : ∀ r : Reg → Word, r .x10 = X.sp + 608#64 → hdrPtr r M = ptr.toNat := fun r h => by
    unfold hdrPtr
    have e : (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr).toNat = (X.sp + 608#64).toNat + 8 := by
      rw [X.at_add, Ctx.at_toNat hlo hhi2 (by simp only [GenF.Layouts.Vec.ptr]; omega), e608]
      simp only [GenF.Layouts.Vec.ptr]
      omega
    rw [h, memNat_word e, hpw]
  have hlen : M.getMem (X.at_ 624) = BitVec.ofNat 64 al.length := by
    have := hlw
    simp only [GenF.Layouts.Vec.len, X.at_add, List.length_map] at this
    exact this
  have hfit : ∀ e : M.getMem (X.at_ 624) = M.getMem (X.at_ 608), al.length = collectCap al.length := fun e => by
    have hcl := cap_le (n := al.length) (by omega)
    rw [hlen, hlAc] at e
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hsl1 : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x260 → o ≠ 0x268 → M.getMem (X.at_ o) = M0.getMem (X.at_ o) :=
    fun o ho _ _ => hsl0 o ho
  have hB := beta_keep (r' := r) hC0.2.2.2.2.2.2 hsl1
  have s190 : M.getMem (X.at_ 0x190) = (Model.limbs beta).1 := (hsl0 _ (by decide)).trans hC0.2.2.2.2.1
  obtain ⟨⟨k0l, k0h⟩, ⟨k1l, k1h⟩, ⟨k2l, k2h⟩⟩ := hK
  simp only [Pl.get] at k0l k0h k1l k1h k2l k2h
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1092] with [hL] using [hg]
  · have hf := hfit hc
    refine ⟨rfl, hhc _ rfl, hhp _ rfl, rfl, ?_⟩
    rw [hhc _ rfl]
    exact (caps_grow hf hsm).1.symm
  · exact Or.inl ⟨by rw [e608]; omega, by rw [e608]; omega⟩
  · exact fun b hb => hperm.mem_iff.2 (by simp [hb])
  · rintro fr st r' m' ⟨h10, hnr⟩ hacc
    exact hS fr st r' m' ⟨h10, .inl (a5_room hOk hj hal hng (hfit hc) hnr)⟩ hacc
  · obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    have hpw' : M.getMem (X.at_ 0x268) = ptr := by rw [X.at_add] at hpw; exact hpw
    have hG := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) => lv_grow (r' := r') hlo hhi2 F.hae hP hOk hGF hVF hLc
      hA hperm hfr hTr hbA hpw' (hfit hc) hsm hN hc1 hq1 hcp hret1_14 rfl hret1_17 h2'
    have sl := (hG r h2).2.2
    refine k t' _ _ ⟨roundIn_grow hRI' hRd hVt (hG _ (Tactic.rf_get_x2 ..)).1 (hG r h2).2.1 sl,
      ⟨Tactic.rf_get_x24 .., Tactic.rf_get_x27 ..⟩, Tactic.rf_get_x23 ..,
      (sl _ (by decide) (by decide) (by decide)).trans s190,
      (Tactic.rf_get_x8 ..).trans hlen, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, beta_keep hB sl⟩
    all_goals simp only [Pl.get, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x21, Tactic.rf_get_x26,
      Tactic.rf_get_x20, Tactic.rf_get_x19]
    all_goals assumption
  · have hn : al.length ≠ collectCap al.length := fun e => hc (by rw [hlen, hlAc, ← e])
    obtain ⟨hc1, hp1⟩ := caps_fit hn hsm
    have hRf := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) =>
      roundIn_fit (roundIn_keep hlo F.hae hP hRI' ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩ h2') hc1 hp1
    refine k t' _ _ ⟨hRf _ (Tactic.rf_get_x2 ..), ⟨Tactic.rf_get_x24 .., Tactic.rf_get_x27 ..⟩,
      Tactic.rf_get_x23 .., s190, (Tactic.rf_get_x8 ..).trans hlen, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hB⟩
    all_goals simp only [Pl.get, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x21, Tactic.rf_get_x26,
      Tactic.rf_get_x20, Tactic.rf_get_x19]
    all_goals assumption

theorem a5_proof : A5Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH k t' r M hC
  exact a5_r1 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH t'
    (a5_br X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH t' k) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a5_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a5_proof
