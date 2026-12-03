/-
  Rv64mcFaithful.ProofF.Keccak.Open.Keep

  **What `keccak::open`'s cuts keep across stores into its own frame.** A store into the frame (between `sp` and
  the stack top) misses everything outside it: the transcript and the claim on the caller's stack or in blocks in
  use, the heap, the static data. `Mid` is kept by a change inside a region `R` of the frame that misses its slots
  (`Mid.keep`), and `Loop` by a change inside the loops' scratch `FrR` (`Loop.keep`). The frame (`Fr`) is kept by a
  change in the call's write set off the frame (`Fr.keep_gen`, `Fr.keep_heap`): a step's write set (`stepW_fr`), what
  `deallocate` writes (`deallocW_out`), a store into a block new since the entry (`HeapNew`, `heapNew_of`). The
  transcript is kept through T's announced `TranscriptAtH.keep`, as the hypothesis `TrKeepT`
  (`VerifyLayer/ModelB.lean`), the claim from the frame (`claim_fr`).

  ## Main definitions

  * `Geo`, `FrR`, `HeapNew`

  ## Main results

  * `Geo.of`, `block_low`, `live_low`, `hdr_out`, `tr_keep`, `tr_heapNew`, `evec_keep`, `Mid.keep`, `Loop.keep`
  * `block_heap`, `evec_elems`, `claim_len_word`, `claim_keep`, `claim_fr`, `elistAtH_frame`, `elistAtH_keep`,
    `elistAtH_update`
  * `Fr.keep_heap`, `Fr.keep_gen`, `heapNew_of`, `deallocW_out`, `stepW_fr`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Common
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.ProofF.Heap (hole_free StepW)

/-- **The frame's geometry**: `sp` the stack top less `0x770`, the frame above the stack limit, the entry's
`OpenPre`. -/
structure Geo (X : Ctx) : Prop where
  sp : X.sp.toNat = X.top.toNat - 0x770
  lo : X.env.stackLimit.toNat + 0x770 ≤ X.top.toNat
  hi : X.top.toNat ≤ 0xc0000000
  x2 : X.regs .x2 = X.top
  pre : OpenPre X.env X.t X.bs X.c X.bsc X.v X.live [] X.τ X.regs X.m
  heap : HeapPre X.env.alloc X.live [] X.τ X.m

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Rv64mc.GenF.Verifier.Keccak.Open.Link}
  {nS nE nC need : Nat}

theorem Geo.of {X : Ctx} {ret : Word} (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m)
    (hE : Entry X need ret) : Geo X := by
  have h1 := F.roomD
  rw [← he] at h1
  exact ⟨Heap.toNat_neg (k := 0x770) rfl (by omega), by omega, F.win.top_le, hE.x2, hE.pre, hE.heap⟩

section
variable {X : Ctx} (G : Geo X)
include G

theorem Geo.at {o : Nat} (ho : o < 0x770) : (X.at_ o).toNat = X.sp.toNat + o :=
  Rv64mc.toNat_add_ofNat (by have := G.hi; rw [G.sp]; omega)

theorem Geo.at_off {o k : Nat} (ho : o + k < 0x770) : (X.at_ o + BitVec.ofNat 64 k).toNat = X.sp.toNat + o + k := by
  rw [Rv64mc.toNat_add_ofNat (by rw [G.at (by omega)]; have := G.hi; rw [G.sp]; omega), G.at (by omega)]

omit G in
/-- A block in use of an allocator in memory lies below the stack limit. -/
theorem block_low {M : MachineState} {lv : List Hole} {δ : Nat} (hH : Hp X M lv δ) {b : Hole}
    (hb : b ∈ lv) : b.addr + b.size ≤ X.env.stackLimit.toNat := by
  obtain ⟨h, hat, -⟩ := hH
  have hk := hat.1.2.2.1.block b hb
  have e1 := hat.1.2.1
  have hl := X.env.layout
  simp only [Hole.stop] at hk
  omega

/-- A block in use at the entry lies below the stack limit. -/
theorem live_low {b : Hole} (hb : b ∈ X.live) : b.addr + b.size ≤ X.env.stackLimit.toNat := by
  obtain ⟨h, hat, -, hhi⟩ := G.heap
  exact block_low (δ := 0) ⟨h, hat, by omega⟩ hb

/-- **What `HdrAtN` places is outside the frame**: on the caller's stack or in a block in use. -/
theorem hdr_out {a n : Nat} (hh : Drop.Claim.HdrAtN X.live [] X.top a n) :
    (X.top.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨ a + n ≤ X.env.stackLimit.toNat := by
  rcases hh.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h2⟩
  · exact .inl ⟨h1, h3⟩
  · have := live_low G hb; simp only [Hole.stop] at h2; exact .inr (by omega)

/-- **The transcript kept** by a change inside the frame. -/
theorem tr_keep (hTK : TrKeepT) {M M' : MachineState} {t : Model.TState}
    (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs) (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11))
    (hk : FrameW (fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) M M') :
    TranscriptAtH X.env M' (X.regs .x11) t X.bs ∧ proofAddr M' (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
  obtain ⟨-, ⟨-, ⟨-, -, hrq, -⟩, -⟩, -, -, -, -, -, -, -, -⟩ := G.pre
  have h11 : X.top.toNat ≤ (X.regs .x11).toNat := by
    obtain ⟨-, -, -, -, h, -⟩ := G.pre; rw [G.x2] at h; exact h
  have hsp := G.sp
  have hlo := G.lo
  rw [G.x2] at hrq
  unfold ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize] at hrq
  have hpq : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    obtain ⟨hx1, hx2⟩ := hx
    have hnw := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx1 hx2
    simp only [GenF.Layouts.Transcript.proof] at hx1 hx2; omega
  refine ⟨hTK _ _ _ _ _ _ _ hT hk (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · omega
  · rw [hq] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · omega
    · omega
  · have := hT.proof.heap b hb
    have hl := X.env.layout
    unfold InHeapB at this; omega

/-- **An `E`-vector headed in the frame outside the region `R` changed, its blocks in use, is kept.** -/
theorem evec_keep {R : Word → Prop} (hR : ∀ a, R a → X.sp.toNat ≤ a.toNat) {M M' : MachineState} {o : Nat}
    {xs : List (Word × Word)} {bs lv : List Hole} {δ : Nat}
    (hho : ∀ k, k < 24 → ¬ R (X.at_ o + BitVec.ofNat 64 k))
    (hH : Hp X M lv δ) (hs : ∀ b ∈ bs, b ∈ lv) (h : EVecAtH M (X.at_ o) xs bs) (hk : FrameW R M M') :
    EVecAtH M' (X.at_ o) xs bs :=
  EVecAtH.keep h hk ⟨hho 0 (by decide), hho 8 (by decide), hho 16 (by decide)⟩ fun b hb x h1 h2 hx => by
    have := block_low hH (hs b hb); have := hR x hx; have := G.lo; have := G.sp; omega

/-- **`Mid` kept** by a change inside a region of the frame that misses its slots. -/
theorem Mid.keep (hTK : TrKeepT) {R : Word → Prop}
    (hR : ∀ a, R a → (X.sp.toNat + 0x30 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x2d8) ∨
      (X.sp.toNat + 0x2f0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x6f0))
    {slot : List E} {v' : E} {t' : Model.TState} {M M' : MachineState} {bS bSeg bT : List Hole}
    (h : Mid X slot v' t' M bS bSeg bT) (hk : FrameW R M M') : Mid X slot v' t' M' bS bSeg bT := by
  obtain ⟨hrun, hvS, hv1, hv2, hvSeg, hvT, hf1, hf2, hH, hTr, hq, hb1, hb2⟩ := h
  have hsp := G.sp
  have hlo := G.lo
  have hR0 : ∀ a, R a → X.sp.toNat ≤ a.toNat := fun a ha => by rcases hR a ha with h | h <;> omega
  have sl : ∀ o, (o < 0x30 ∨ (0x2d8 ≤ o ∧ o < 0x2f0) ∨ 0x6f0 ≤ o) → o < 0x770 →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 => hk _ fun hx => by
    have := G.at h2; rcases hR _ hx with h | h <;> omega
  have so : ∀ o k, (o + k < 0x30 ∨ (0x2d8 ≤ o + k ∧ o + k < 0x2f0) ∨ 0x6f0 ≤ o + k) → o + k < 0x770 →
      ¬ R (X.at_ o + BitVec.ofNat 64 k) := fun o k h1 h2 hx => by
    have := G.at_off h2; rcases hR _ hx with h | h <;> omega
  have lo : ∀ w : Word, w.toNat < X.env.stackLimit.toNat → M'.getMem w = M.getMem w := fun w h =>
    hk w fun hx => by have := hR0 w hx; omega
  have hs : ∀ b, b ∈ bT ++ bSeg ++ bS ++ X.live → b ∈ bT ++ bSeg ++ bS ++ X.live := fun b hb => hb
  refine ⟨hrun, evec_keep G hR0 (fun k hk => so _ _ (by omega) (by omega)) hH
      (fun b hb => by simp [hb]) hvS hk, (sl 0x10 (by norm_num) (by norm_num)).trans hv1,
    (sl 0x8 (by norm_num) (by norm_num)).trans hv2,
    evec_keep G hR0 (fun k hk => so _ _ (by omega) (by omega)) hH (fun b hb => by simp [hb]) hvSeg hk,
    evec_keep G hR0 (fun k hk => so _ _ (by omega) (by omega)) hH (fun b hb => by simp [hb]) hvT hk,
    hf1, hf2, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hh, hat, hhi⟩ := hH
    exact ⟨hh, Drop.VecVecForm.allocAt_above hat lo, hhi⟩
  · exact (tr_keep G hTK hTr hq (hk.mono fun a ha => ⟨hR0 a ha, by rcases hR a ha with h | h <;> omega⟩)).1
  · exact (tr_keep G hTK hTr hq (hk.mono fun a ha => ⟨hR0 a ha, by rcases hR a ha with h | h <;> omega⟩)).2
  · rw [sl 0x2e0 (by norm_num) (by norm_num)]; exact hb1
  · rw [sl 0x6f8 (by norm_num) (by norm_num)]; exact hb2

/-- **The loops' scratch**: `[sp + 0x88, sp + 0x298)` without the slots `0x98`, `0xa0`, `0x180`, and the row
`[sp + 0x2f0, sp + 0x6f0)`. -/
def FrR (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x88 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x298 ∧ a ≠ X.at_ 0x98 ∧ a ≠ X.at_ 0xa0 ∧
    a ≠ X.at_ 0x180) ∨ (X.sp.toNat + 0x2f0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x6f0)

/-- A frame slot outside the scratch. -/
theorem slot_nfr {o : Nat} (ho : o + 8 ≤ 0x88 ∨ (0x298 ≤ o ∧ o + 8 ≤ 0x2f0) ∨ 0x6f0 ≤ o) (h : o < 0x770) :
    ¬ FrR X (X.at_ o) := by
  have := G.at h
  rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> omega

/-- The weights' and the claim's words, on the caller's stack or below the stack limit, are outside the scratch. -/
theorem out_nfr {w : Word} (h : w.toNat < X.env.stackLimit.toNat ∨ X.top.toNat ≤ w.toNat) : ¬ FrR X w := by
  have := G.lo; have := G.sp
  rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> omega

/-- **`Loop` kept** by a change inside the scratch that keeps the registers it reads. -/
theorem Loop.keep (hTK : TrKeepT) {slot : List E} {v' : E} {t' : Model.TState} {r r' : Reg → Word}
    {M M' : MachineState} (h : Loop X slot v' t' r M) (hk : FrameW (FrR X) M M') (hc : M'.code = M.code)
    (h2 : r' .x2 = X.sp) (h7 : r' .x7 = r .x7) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) : Loop X slot v' t' r' M' := by
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, hFW, hS, hC, hWins⟩,
    ⟨a1, a2⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, ⟨w1, w2, w3, w4⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11,
    m12, m13⟩, ⟨bS, bSeg, bT, hmid⟩, hW⟩ := h
  have hsp := G.sp
  have hlo := G.lo
  have sl : ∀ o, (o + 8 ≤ 0x88 ∨ (0x298 ≤ o ∧ o + 8 ≤ 0x2f0) ∨ 0x6f0 ≤ o) → o < 0x770 →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 => hk _ (slot_nfr G h1 h2)
  have sr : ∀ o, (o = 0x98 ∨ o = 0xa0 ∨ o = 0x180) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
    intro o ho
    refine hk _ fun h => ?_
    have := G.at (o := o) (by rcases ho with rfl | rfl | rfl <;> norm_num)
    rcases h with ⟨-, -, h1, h2, h3⟩ | ⟨h1, h2⟩
    · rcases ho with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
    · rcases ho with rfl | rfl | rfl <;> omega
  have lo : ∀ w : Word, w.toNat < X.env.stackLimit.toNat → M'.getMem w = M.getMem w := fun w h =>
    hk w (out_nfr G (.inl h))
  have hCl := G.pre.2.2.2.2.2.2.2.2.1
  rw [G.x2] at hCl
  have hclw : M'.getMem (X.regs .x14 + 0x38#64) = M.getMem (X.regs .x14 + 0x38#64) := by
    apply hk
    have hnw : (X.regs .x14).toNat + 88 < 2 ^ 64 := by
      have := X.env.stackLimit.isLt
      rcases hdr_out G hCl with h | h <;> simp only [GenF.Layouts.KeccakClaim.byteSize] at h <;> omega
    have e : (X.regs .x14 + 0x38#64).toNat = (X.regs .x14).toNat + 56 := Rv64mc.toNat_add_ofNat (by omega)
    refine out_nfr G ?_
    rcases hdr_out G hCl with h | h <;> simp only [GenF.Layouts.KeccakClaim.byteSize] at h <;> rw [e] <;> omega
  refine ⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hWins⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨bS, bSeg, bT, Mid.keep G hTK (fun a ha => ?_) hmid hk⟩, hW⟩
  · exact (sl 0x768 (by norm_num) (by norm_num)).trans f1
  · exact (sl 0x760 (by norm_num) (by norm_num)).trans f2
  · exact (sl 0x758 (by norm_num) (by norm_num)).trans f3
  · exact (sl 0x750 (by norm_num) (by norm_num)).trans f4
  · exact (sl 0x748 (by norm_num) (by norm_num)).trans f5
  · exact (sl 0x740 (by norm_num) (by norm_num)).trans f6
  · exact (sl 0x738 (by norm_num) (by norm_num)).trans f7
  · exact (sl 0x730 (by norm_num) (by norm_num)).trans f8
  · exact (sl 0x728 (by norm_num) (by norm_num)).trans f9
  · exact (sl 0x720 (by norm_num) (by norm_num)).trans f10
  · exact (sl 0x718 (by norm_num) (by norm_num)).trans f11
  · exact (sl 0x710 (by norm_num) (by norm_num)).trans f12
  · exact (sl 0x708 (by norm_num) (by norm_num)).trans f13
  · exact (sl 0x30 (by norm_num) (by norm_num)).trans f14
  · exact (sl 0x78 (by norm_num) (by norm_num)).trans f15
  · exact (sl 0x80 (by norm_num) (by norm_num)).trans f16
  · intro a ha
    by_cases hR : FrR X a
    · refine absurd (Or.inl ⟨?_, ?_⟩) ha <;> rcases hR with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · rw [G.x2]; omega
      · rw [G.x2]; omega
    · rw [hk a hR]; exact hFW a ha
  · exact X.env.static_frame M M' (fun a h1 h2 => lo a (by have := X.env.layout; omega)) hS
  · exact hc.trans hC
  · exact (sl 0x38 (by norm_num) (by norm_num)).trans a1
  · exact (sl 0x40 (by norm_num) (by norm_num)).trans a2
  · rw [sl 0x58 (by norm_num) (by norm_num), sl 0x2e0 (by norm_num) (by norm_num)]; exact d1
  · rw [sl 0x68 (by norm_num) (by norm_num), sl 0x2e8 (by norm_num) (by norm_num)]; exact d2
  · rw [sr 0x98 (by norm_num), sl 0x6f8 (by norm_num) (by norm_num)]; exact d3
  · rw [sr 0xa0 (by norm_num), sl 0x700 (by norm_num) (by norm_num)]; exact d4
  · rw [sl 0x70 (by norm_num) (by norm_num), hclw]; exact d5
  · exact (sl 0x60 (by norm_num) (by norm_num)).trans d6
  · rw [sl 0x48 (by norm_num) (by norm_num), sl 0x70 (by norm_num) (by norm_num)]; exact d7
  · exact (sl 0x50 (by norm_num) (by norm_num)).trans d8
  · show EListAtH M' (M'.getMem (X.at_ 0x70)) _ ∧ _
    rw [sl 0x70 (by norm_num) (by norm_num)]
    have hl' := X.env.layout
    have hW1 := w1.1
    simp only [List.length_map, GenF.Layouts.E.byteSize] at hW1
    refine ⟨⟨w1.1, fun k hk' => ?_⟩, w2, w3, w4⟩
    simp only [List.length_map] at hk'
    have e : (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat =
        (M.getMem (X.at_ 0x70)).toNat + 16 * k :=
      Rv64mc.toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize]; omega)
    have hkk : 16 * k + 16 ≤ 16 * X.W.length := by omega
    refine EAtH.keep (fun w hw1 hw2 => lo w ?_) (w1.2 k (by simpa using hk')) (by rw [e]; omega)
    rw [e] at hw2; omega
  · exact (sl 0x298 (by norm_num) (by norm_num)).trans m1
  · exact (sl 0x2a0 (by norm_num) (by norm_num)).trans m2
  · exact (sl 0x2a8 (by norm_num) (by norm_num)).trans m3
  · exact (sl 0x2b0 (by norm_num) (by norm_num)).trans m4
  · exact (sl 0x2b8 (by norm_num) (by norm_num)).trans m5
  · exact (sl 0x2c0 (by norm_num) (by norm_num)).trans m6
  · exact (sl 0x2c8 (by norm_num) (by norm_num)).trans m7
  · exact (sl 0x2d0 (by norm_num) (by norm_num)).trans m8
  · exact (sr 0x180 (by norm_num)).trans m9
  · rw [h7]; exact m10
  · rw [h23]; exact m11
  · rw [h24]; exact m12
  · rw [h25]; exact m13
  · rcases ha with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨h1, h2⟩

end

/-- **A block in use lies in the heap**, 8-aligned. -/
theorem block_heap {X : Ctx} {M : MachineState} {lv : List Hole} {δ : Nat} (hH : Hp X M lv δ) {b : Hole}
    (hb : b ∈ lv) : X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨h, hat, -⟩ := hH
  obtain ⟨-, h8, -, h1, h2⟩ := hat.1.2.2.1.block b hb
  have e0 := hat.1.1
  have e1 := hat.1.2.1
  simp only [Hole.stop] at h2
  have h8' := Nat.mod_eq_zero_of_dvd h8
  exact ⟨by omega, by omega, h8'⟩

/-- **An `E`-vector in use, its elements**: the buffer's pointer in the heap, 8-aligned, the `k`-th element at
`ptr + 16 k`. -/
theorem evec_elems {X : Ctx} {M : MachineState} {lv : List Hole} {δ : Nat} (hH : Hp X M lv δ) {a : Word}
    {xs : List (Word × Word)} {bs : List Hole} (hs : ∀ b ∈ bs, b ∈ lv) (h : EVecAtH M a xs bs) (hne : xs ≠ []) :
    let ptr := M.getMem (a + BitVec.ofNat 64 Layouts.Vec.ptr)
    M.getMem (a + BitVec.ofNat 64 Layouts.Vec.len) = BitVec.ofNat 64 xs.length ∧
      X.env.alloc.bottom ≤ ptr.toNat ∧ ptr.toNat + 16 * xs.length ≤ X.env.alloc.top ∧ ptr.toNat % 8 = 0 ∧
      ∀ k (hk : k < xs.length), EAtH M (ptr + BitVec.ofNat 64 (16 * k)) xs[k] := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, -, -, hbuf, hl, hels, rfl⟩ := h
  simp only [hptr]
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · exact absurd (List.eq_nil_of_length_eq_zero (by simp only [GenF.Layouts.E.byteSize] at h0; omega)) hne
  · obtain ⟨h1, h2, h3⟩ := block_heap hH (hs b (by simp))
    have := le_alignSize (GenF.Layouts.E.byteSize * cap)
    simp only [GenF.Layouts.E.byteSize] at this hbs
    refine ⟨hlen, by omega, by omega, by omega, fun k hk => (hels k hk (by omega)).1⟩

/-- **The claim's weights' length word.** -/
theorem claim_len_word {M : MachineState} {a : Word} {c : KeccakClaim} {bs : List Hole}
    (h : KeccakClaimAtH M a c bs) : M.getMem (a + 64#64) = BitVec.ofNat 64 c.weights.length := by
  obtain ⟨bm, bp, bw, -, -, -, hwv, -⟩ := h
  obtain ⟨_, _, _, _, -, -, hl', -⟩ := hwv
  rw [show a + 64#64 = a + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.weights +
    BitVec.ofNat 64 Layouts.Vec.len by rw [BitVec.add_assoc]; rfl, hl']
  simp

/-- **A list in the frame kept** by a change missing its bytes. -/
theorem elistAtH_frame {X : Ctx} (G : Geo X) {R : Word → Prop} {M M' : MachineState} {o : Nat}
    {xs : List (Word × Word)} (hol : o + 16 * xs.length ≤ 0x770)
    (hR : ∀ a, R a → a.toNat < X.sp.toNat + o ∨ X.sp.toNat + o + 16 * xs.length ≤ a.toNat)
    (h : EListAtH M (X.at_ o) xs) (hk : FrameW R M M') : EListAtH M' (X.at_ o) xs := by
  refine ⟨h.1, fun k hk' => ?_⟩
  have e : (X.at_ o + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat = X.sp.toNat + o + 16 * k :=
    G.at_off (by simp only [GenF.Layouts.E.byteSize]; omega)
  refine EAtH.keep (fun w hw1 hw2 => hk w fun hr => ?_) (h.2 k hk')
    (by rw [e]; have := G.hi; rw [G.sp]; omega)
  have := hR w hr
  rw [e] at hw1 hw2
  omega

/-- **The heap outside the entry's blocks in use**: what an inlined store into a new block, or a free, writes. -/
def HeapNew (X : Ctx) (a : Word) : Prop :=
  X.env.alloc.bottom ≤ a.toNat ∧ a.toNat < X.env.alloc.top ∧ ¬ Prot X.live [] a.toNat

/-- **`Fr` kept** by a change in the heap outside the entry's blocks in use. -/
theorem Fr.keep_heap {X : Ctx} (G : Geo X) {r r' : Reg → Word} {M M' : MachineState} (hFr : Fr X r M)
    (hk : FrameW (HeapNew X) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, hFW, hS, hC, hWins⟩ := hFr
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have sl : ∀ o, o < 0x770 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hk _ fun h => by
    have := G.at ho; obtain ⟨-, h2, -⟩ := h; omega
  refine ⟨h2, (sl _ (by norm_num)).trans f1, (sl _ (by norm_num)).trans f2, (sl _ (by norm_num)).trans f3,
    (sl _ (by norm_num)).trans f4, (sl _ (by norm_num)).trans f5, (sl _ (by norm_num)).trans f6,
    (sl _ (by norm_num)).trans f7, (sl _ (by norm_num)).trans f8, (sl _ (by norm_num)).trans f9,
    (sl _ (by norm_num)).trans f10, (sl _ (by norm_num)).trans f11, (sl _ (by norm_num)).trans f12,
    (sl _ (by norm_num)).trans f13, (sl _ (by norm_num)).trans f14, (sl _ (by norm_num)).trans f15,
    (sl _ (by norm_num)).trans f16, fun a ha => ?_, ?_, hc.trans hC, hWins⟩
  · rw [hk a fun h => ha (.inr (.inr (.inr h)))]; exact hFW a ha
  · exact X.env.static_frame M M' (fun a h1 h2 => hk a fun h => by obtain ⟨-, h3, -⟩ := h; omega) hS

/-- **A word of a block in use apart from the entry's** is in the new heap. -/
theorem heapNew_of {X : Ctx} {M : MachineState} {eqb : Hole} {δ : Nat} (hH : Hp X M (eqb :: X.live) δ)
    {a : Word} (h1 : eqb.addr ≤ a.toNat) (h2 : a.toNat < eqb.addr + eqb.size) : HeapNew X a := by
  have hb := block_heap hH (List.mem_cons_self ..)
  obtain ⟨g, hat, -⟩ := hH
  refine ⟨by omega, by omega, fun ⟨b, hb', _, hm⟩ => ?_⟩
  have hd := disj_head hat.1.2.2.1 hb'
  unfold Hole.Mem at hm
  unfold Disj at hd
  simp only [Hole.stop] at hd hm
  omega

/-- **The transcript kept** by a change in the new heap: its words on the caller's stack, its `Proof` off the free
heap (`OffFree`), its blocks in use at the entry. -/
theorem tr_heapNew (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {M M' : MachineState}
    {t : Model.TState} (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) (hk : FrameW (HeapNew X) M M') :
    TranscriptAtH X.env M' (X.regs .x11) t X.bs ∧ proofAddr M' (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
  obtain ⟨-, ⟨hbl, -, -, hoff, -⟩, -, -, h11, -⟩ := G.pre
  rw [G.x2] at h11
  have hlo := G.lo
  have hl := X.env.layout
  have hpq : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    obtain ⟨-, hx2, -⟩ := hx
    have hnw := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx2
    simp only [GenF.Layouts.Transcript.proof] at hx2; omega
  refine ⟨hTK _ _ _ _ _ _ _ hT hk (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · obtain ⟨-, hx2, -⟩ := hx; omega
  · rw [hq] at h1 h2
    obtain ⟨hx1, hx2, hnp⟩ := hx
    simp only [GenF.Layouts.Proof.byteSize] at h2 hoff
    rcases hoff with h0 | ⟨⟨h3 | h3, -⟩⟩ | ⟨b, hb, h3, h4⟩
    · simp at h0
    · omega
    · rw [hae] at h3 hx2; simp only [AllocEnv.image] at h3 hx2; omega
    · have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb).2.2
      exact hnp ⟨b, hb, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩
  · obtain ⟨-, -, hnp⟩ := hx
    have := hT.proof.heap b hb
    unfold InHeapB at this
    exact hnp ⟨b, hbl b hb, List.not_mem_nil, by unfold Hole.Mem; simp only [Hole.stop]; omega⟩

/-- **A claim kept** under a frame missing its 88 bytes and its blocks. -/
theorem claim_keep {W : Word → Prop} {M M' : MachineState} {a : Word} {c : KeccakClaim} {bs : List Hole}
    (h : KeccakClaimAtH M a c bs) (hf : FrameW W M M') (hn : a.toNat + 88 < 2 ^ 64)
    (hh : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → ¬ W x)
    (hb : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    KeccakClaimAtH M' a c bs := by
  obtain ⟨bm, bp, bw, hv, hm, hp, hw, rfl⟩ := h
  have e : ∀ o, o < 88 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o := fun o ho =>
    Rv64mc.toNat_add_ofNat (by omega)
  have e2 : ∀ o k, o + k < 88 → (a + BitVec.ofNat 64 o + BitVec.ofNat 64 k).toNat = a.toNat + o + k :=
    fun o k ho => by rw [Rv64mc.toNat_add_ofNat (by rw [e o (by omega)]; omega), e o (by omega)]
  have hv3 : ∀ o, o + 24 ≤ 88 → ¬ W (a + BitVec.ofNat 64 o + BitVec.ofNat 64 0) ∧
      ¬ W (a + BitVec.ofNat 64 o + BitVec.ofNat 64 8) ∧
      ¬ W (a + BitVec.ofNat 64 o + BitVec.ofNat 64 16) := fun o ho =>
    ⟨hh _ (by rw [e2 o 0 (by omega)]; omega) (by rw [e2 o 0 (by omega)]; omega),
     hh _ (by rw [e2 o 8 (by omega)]; omega) (by rw [e2 o 8 (by omega)]; omega),
     hh _ (by rw [e2 o 16 (by omega)]; omega) (by rw [e2 o 16 (by omega)]; omega)⟩
  refine ⟨bm, bp, bw, EAtH.keep (fun y h1 h2 => hf y (hh y (by rw [e 72 (by omega)] at h1; omega)
      (by rw [e 72 (by omega)] at h2; omega))) hv (by rw [e 72 (by omega)]; omega),
    EVecAtH.keep hm hf (hv3 0 (by omega)) fun b hb' => hb b (by simp [hb']),
    EVecAtH.keep hp hf (hv3 24 (by omega)) fun b hb' => hb b (by simp [hb']),
    EVecAtH.keep hw hf (hv3 48 (by omega)) fun b hb' => hb b (by simp [hb']), rfl⟩

/-- **The claim at a cut**, from the frame: its header and blocks lie outside the call's write set. -/
theorem claim_fr {X : Ctx} (G : Geo X) {r : Reg → Word} {M : MachineState} (hFr : Fr X r M) :
    KeccakClaimAtH M (X.regs .x14) X.c X.bsc := by
  obtain ⟨-, -, -, -, -, -, hcl, hbl, hCl, -, -, hA1, hA2, -⟩ := G.pre
  rw [G.x2] at hCl
  have hFW := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -⟩ := hwin
  have hlo := G.lo
  have hl := X.env.layout
  have hsl := X.env.stat_le_stack
  have hst := X.env.stackLimit.isLt
  have hd := hdr_out G hCl
  simp only [GenF.Layouts.KeccakClaim.byteSize] at hd
  obtain ⟨-, -, h10, -, h11, -⟩ := G.pre
  rw [G.x2] at h10 h11
  unfold Spec.Transcript.Apart at hA1 hA2
  simp only [GenF.Layouts.KeccakClaim.byteSize, GenF.Layouts.ResultLayerOut.byteSize,
    GenF.Layouts.Transcript.byteSize] at hA1 hA2
  refine claim_keep hcl hFW (by rcases hd with ⟨-, h⟩ | h <;> omega) (fun x h1 h2 hw => ?_) fun b hb x h1 h2 hw => ?_
  · rcases hw with ⟨h3, h4⟩ | hw | ⟨h3, h4⟩ | ⟨h3, h4, hnp⟩
    · rw [G.x2] at h4; rcases hd with ⟨h, -⟩ | h <;> omega
    · unfold OpenOut TrOut at hw
      simp only [GenF.Layouts.ResultLayerOut.byteSize, GenF.Layouts.Transcript.byteSize] at hw
      rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · have hok := X.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rcases hCl.2 with ⟨h5, -⟩ | ⟨b, hb, -, h5, h6⟩
      · omega
      · have := block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb
        simp only [Hole.stop, GenF.Layouts.KeccakClaim.byteSize] at h6; omega
    · rcases hCl.2 with ⟨h5, -⟩ | ⟨b, hb, -, h5, h6⟩
      · omega
      · exact hnp ⟨b, hb, List.not_mem_nil, by omega, by simp only [GenF.Layouts.KeccakClaim.byteSize] at h6; omega⟩
  · have hbl' := live_low G (hbl b hb)
    rcases hw with ⟨h3, h4⟩ | hw | ⟨h3, h4⟩ | ⟨h3, h4, hnp⟩
    · omega
    · unfold OpenOut TrOut at hw
      simp only [GenF.Layouts.ResultLayerOut.byteSize, GenF.Layouts.Transcript.byteSize] at hw
      rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · have hok := X.env.alloc_ok
      unfold AllocEnv.Ok at hok
      have := block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) (hbl b hb)
      omega
    · exact hnp ⟨b, hbl b hb, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩

/-- **`Fr` kept** by a change inside the call's write set, below `sp` or from the stack top on, off the static
data. -/
theorem Fr.keep_gen {X : Ctx} (G : Geo X) {W : Word → Prop} {r r' : Reg → Word} {M M' : MachineState}
    (hFr : Fr X r M) (hk : FrameW W M M') (hW : ∀ a, W a → X.Wr a ∧ (a.toNat < X.sp.toNat ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat))
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, hFW, hS, hC, hWins⟩ := hFr
  have hsp := G.sp
  have hlo := G.lo
  have sl : ∀ o, o < 0x770 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hk _ fun h => by
    have := G.at ho; have := (hW _ h).2.1; omega
  refine ⟨h2, (sl _ (by norm_num)).trans f1, (sl _ (by norm_num)).trans f2, (sl _ (by norm_num)).trans f3,
    (sl _ (by norm_num)).trans f4, (sl _ (by norm_num)).trans f5, (sl _ (by norm_num)).trans f6,
    (sl _ (by norm_num)).trans f7, (sl _ (by norm_num)).trans f8, (sl _ (by norm_num)).trans f9,
    (sl _ (by norm_num)).trans f10, (sl _ (by norm_num)).trans f11, (sl _ (by norm_num)).trans f12,
    (sl _ (by norm_num)).trans f13, (sl _ (by norm_num)).trans f14, (sl _ (by norm_num)).trans f15,
    (sl _ (by norm_num)).trans f16, fun a ha => ?_, ?_, hc.trans hC, hWins⟩
  · rw [hk a fun h => ha (hW a h).1]; exact hFW a ha
  · exact X.env.static_frame M M' (fun a h1 h2 => hk a fun h => by have := (hW a h).2.2; omega) hS

/-- **What `deallocate` of a block in use writes**: its stack, the allocator's `HoleList` word, the heap. -/
theorem deallocW_out {env : EnvH} {g : LHeap} {lv : List Hole} {b : Hole} {regs : Reg → Word} {M : MachineState}
    {a : Word} (hg : GhostOk env.alloc g lv) (hb : b ∈ lv) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size) (hw : Alloc.Hyps.DeallocW env g.list regs M a) :
    (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨ a = regs .x10 + 8 ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := by
  have hk := hg.2.2.1.block b hb
  have e1 := hg.1
  have e2 := hg.2.1
  rcases hw with h | h | ⟨c, hc, hm⟩ | hm | ⟨l', hl', c, hc, hm⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have := hole_free hg hc hm; exact .inr (.inr ⟨this.1, this.2.1⟩)
  · unfold Alloc.Hyps.freed Hole.Mem at hm
    simp only [Hole.stop, h11, h13] at hm hk
    exact .inr (.inr ⟨by omega, by omega⟩)
  · obtain ⟨l'', hd, hc', hb', ht'⟩ := deallocate_canon g.list lv b hg.2.2.1 hb
    rw [h11, h13, hd, Option.some.injEq] at hl'
    subst hl'
    have := hc'.hole c hc
    unfold Hole.Mem at hm
    simp only [Hole.stop] at hm this
    exact .inr (.inr ⟨by omega, by omega⟩)

/-- **A step's write set is the call's**, below `sp`, off the static data. -/
theorem stepW_fr {X : Ctx} (G : Geo X) {a : Word} (h : StepW X.env X.live X.sp a) :
    X.Wr a ∧ (a.toNat < X.sp.toNat ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨.inl ⟨h1, by rw [G.x2]; omega⟩, .inl h2, .inr (by omega)⟩
  · exact h.elim
  · exact ⟨.inr (.inr (.inl ⟨h1, h2⟩)), .inl (by omega), by omega⟩
  · exact ⟨.inr (.inr (.inr ⟨h1, h2, h3⟩)), .inl (by omega), .inl (by omega)⟩

/-- **A list in memory kept** where its words are. -/
theorem elistAtH_keep {M M' : MachineState} {p : Word} {xs : List (Word × Word)} (h : EListAtH M p xs)
    (hk : ∀ k, k < xs.length → ∀ c, c < 16 → M'.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c) =
      M.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c)) : EListAtH M' p xs := by
  refine ⟨h.1, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk'
  refine ⟨?_, ?_⟩
  · have := hk k hk' 0 (by decide)
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.byteSize] at e0 ⊢
    rw [this]; exact e0
  · have := hk k hk' 8 (by decide)
    simp only [GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at e1 ⊢
    rw [this]; exact e1

/-- **A list in memory with one element replaced**: the other elements kept, the new one at its place. -/
theorem elistAtH_update {M M' : MachineState} {p : Word} {xs : List (Word × Word)} {k : Nat} {v : Word × Word}
    (h : EListAtH M p xs) (hk : k < xs.length)
    (hv : EAtH M' (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) v)
    (hj : ∀ j (hj : j < xs.length), j ≠ k → EAtH M' (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) xs[j]) :
    EListAtH M' p (xs.set k v) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun j hj' => ?_⟩
  rw [List.length_set] at hj'
  by_cases e : j = k
  · subst e; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm e)]; exact hj j hj' e

end Rv64mc.ProofF.Keccak.Open
