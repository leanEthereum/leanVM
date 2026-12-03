/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

  **The transcript and proof representations' lemmas** (review wt2-contracts R1-6): a memory agreeing with the old
  one on a range of numbers (`Agree`), or a frame missing the bytes read (`FrameW`), keeps a `Vec`, a Merkle path, a
  phase, a `Proof` and a transcript; a transcript method's sponge and stream offset update the transcript; a caller's
  `TranscPre` and `TranscSlotPre` carry over to its next transcript call; blocks in use lie in the heap; a sub-slice and
  a slice kept. A proof's blocks are compared from their address rounded down to a doubleword, as a byte read reads its
  doubleword.

  ## Main definitions

  * `Agree`

  ## Main results

  * `VecAtH.agree`, `PVecAtH.agree`, `EVecAtH.agree`, `PathAtH.agree`, `PhaseAtH.agree`, `ProofAtH.agree`,
    `TranscriptAtH.update`: kept or updated where the memory agrees
  * `VecAtH.keep`, `ProofAtH.keep`, `TranscriptAtH.keep`: kept under a frame missing the bytes read
  * `TranscriptAtH.of_sponge`: the update every transcript method makes, under a frame
  * `trKeepT`, `trSpongeT`: `TranscriptAtH.keep` and `TranscriptAtH.of_sponge` as closed statements
  * `DstOk.of_sp_le`, `ReadOk.of_sp_le`, `TranscPre.callee`: at a callee's lower stack pointer
  * `OffFree.mono`, `OffFree.of_block`, `InHeapB.of_canon`: blocks in use
  * `TranscSlotPre.next`: the next heap-using transcript call's `TranscSlotPre`
  * `Contracts.ESliceH.sub`, `SliceEAt.keep`: a sub-slice, a slice kept
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript (SpongeAt)

/-- **`M'` has `M`'s doubleword at every address whose number is in `[lo, hi)`.** -/
def Agree (M M' : MachineState) (lo hi : Nat) : Prop :=
  ∀ x : Word, lo ≤ x.toNat → x.toNat < hi → M'.getMem x = M.getMem x

theorem Agree.mono {M M' : MachineState} {lo hi lo' hi' : Nat} (h : Agree M M' lo hi) (hl : lo ≤ lo')
    (hh : hi' ≤ hi) : Agree M M' lo' hi' := fun x h1 h2 => h x (by omega) (by omega)

/-- **A `Vec` kept**, its header's three words and its blocks agreeing, each element kept where its bytes and its
blocks agree. -/
theorem VecAtH.agree {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    {M M' : MachineState} {a : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz El M a xs bs) (hsz : 0 < sz)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hel : ∀ (p : Word) (x : α) (eb : List Hole), p.toNat + sz < 2 ^ 64 →
      Agree M M' (p.toNat / 8 * 8) (p.toNat + sz) → (∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) →
      El M p x eb → El M' p x eb) :
    VecAtH sz El M' a xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, hc.trans hcap, hp.trans hptr, hl.trans hlen, hle, hlt, hw, hbuf, hebl,
    fun k hk hk' => ?_, rfl⟩
  have hkc : sz * k + sz ≤ sz * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hel _ _ _ (by omega) ?_ (fun b hb' => hb b (List.mem_append_right _
    (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩))) (he k hk hk')
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show 1 ≤ cap by omega); omega)
  · have := le_alignSize (sz * cap)
    refine (hb bl (by simp)).mono ?_ ?_ <;> rw [hpk] <;> omega

/-- **A `Vec` of plain elements kept**, each element read from its own bytes. -/
theorem PVecAtH.agree {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M M' : MachineState}
    {a : Word} {xs : List α} {bs : List Hole} (h : PVecAtH sz El M a xs bs) (hsz : 0 < sz)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hel : ∀ (p : Word) (x : α), p.toNat + sz < 2 ^ 64 → Agree M M' (p.toNat / 8 * 8) (p.toNat + sz) →
      El M p x → El M' p x) :
    PVecAtH sz El M' a xs bs :=
  VecAtH.agree h hsz hc hp hl hb fun p x _ h1 h2 _ he => ⟨hel p x h1 h2 he.1, he.2⟩

/-- **A `Vec<E>` kept.** -/
theorem EVecAtH.agree {M M' : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a es bs)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : EVecAtH M' a es bs :=
  PVecAtH.agree h (by decide) hc hp hl hb fun p _ h1 h2 he => by
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h2 ⊢
    exact ⟨(h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).trans he.1,
      (h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).trans he.2⟩

/-- The three header words of a `Vec` at `a`, inside a range that agrees. -/
private theorem hdr_agree {M M' : MachineState} {a : Word} {lo hi : Nat} (h : Agree M M' lo hi)
    (hlo : lo ≤ a.toNat) (hj : a.toNat + 24 ≤ hi) (ha : a.toNat + 24 < 2 ^ 64) :
    M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧
      M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) := by
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
  refine ⟨h _ ?_ ?_, h _ ?_ ?_, h _ ?_ ?_⟩ <;> rw [toNat_add_ofNat (by omega)] <;> omega

/-- **A Merkle path kept**, its 56 bytes and its blocks agreeing. -/
theorem PathAtH.agree {M M' : MachineState} {a : Word} {o : Opening} {bs : List Hole} (h : PathAtH M a o bs)
    (ha : a.toNat + GenF.Layouts.MerklePath.byteSize < 2 ^ 64)
    (hag : Agree M M' (a.toNat / 8 * 8) (a.toNat + GenF.Layouts.MerklePath.byteSize))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : PathAtH M' a o bs := by
  simp only [GenF.Layouts.MerklePath.byteSize] at ha hag
  obtain ⟨bl, bsib, hl, hs, hi, rfl⟩ := h
  have h24 : (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.siblings).toNat = a.toNat + 24 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.MerklePath.siblings]; omega)
  have h0 : a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf = a := by simp [GenF.Layouts.MerklePath.leaf]
  obtain ⟨l1, l2, l3⟩ := hdr_agree (a := a) hag (by omega) (by omega) (by omega)
  obtain ⟨s1, s2, s3⟩ := hdr_agree (a := a + BitVec.ofNat 64 GenF.Layouts.MerklePath.siblings) hag (by omega)
    (by omega) (by omega)
  rw [← h0] at l1 l2 l3
  refine ⟨bl, bsib, PVecAtH.agree hl (by decide) l1 l2 l3 (fun b hb' => hb b (List.mem_append_left _ hb'))
      fun p _ _ h2 he => (h2 p (by omega) (by simp only [GenF.Layouts.K.byteSize]; omega)).trans he,
    PVecAtH.agree hs (by decide) s1 s2 s3 (fun b hb' => hb b (List.mem_append_right _ hb'))
      fun p d h1 h2 hd => ⟨hd.1, hd.2.keep fun k hk => getByte_congr ?_⟩, ?_, rfl⟩
  · have hd1 := hd.1
    simp only [Layouts.Digest.byteSize, GenF.Layouts.Digest.byteSize] at hd1 hk h1 h2
    have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := toNat_add_ofNat (by omega)
    refine h2 _ ?_ ?_ <;> rw [toNat_alignToDword, hpk] <;> omega
  · simp only [GenF.Layouts.MerklePath.leaf_index]
    rw [hag _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hi

/-- **A phase of openings kept.** -/
theorem PhaseAtH.agree {M M' : MachineState} {a : Word} {ph : List Opening} {bs : List Hole}
    (h : PhaseAtH M a ph bs)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : PhaseAtH M' a ph bs :=
  VecAtH.agree h (by decide) hc hp hl hb fun _ _ _ h1 h2 h3 he => PathAtH.agree he h1 h2 h3

/-- **A `Proof` kept**, its 48 bytes and its blocks agreeing. -/
theorem ProofAtH.agree {env : EnvH} {M M' : MachineState} {q : Word} {pf : Proof} {bs : List Hole}
    (h : ProofAtH env M q pf bs) (hq : Agree M M' q.toNat (q.toNat + GenF.Layouts.Proof.byteSize))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : ProofAtH env M' q pf bs := by
  obtain ⟨hn, hal, ⟨bst, bop, hs, ho, rfl⟩, hh, hnd⟩ := h
  simp only [GenF.Layouts.Proof.byteSize] at hn hq
  have h24 : (q + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings).toNat = q.toNat + 24 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Proof.merkle_openings]; omega)
  have h0 : (q + BitVec.ofNat 64 GenF.Layouts.Proof.stream).toNat = q.toNat :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Proof.stream]; omega)
  obtain ⟨s1, s2, s3⟩ := hdr_agree (a := q + BitVec.ofNat 64 GenF.Layouts.Proof.stream) hq (by omega) (by omega)
    (by omega)
  obtain ⟨o1, o2, o3⟩ := hdr_agree (a := q + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings) hq (by omega)
    (by omega) (by omega)
  refine ⟨hn, hal, ⟨bst, bop, EVecAtH.agree hs s1 s2 s3 (fun b hb' => hb b (List.mem_append_left _ hb')),
    VecAtH.agree ho (by decide) o1 o2 o3 (fun b hb' => hb b (List.mem_append_right _ hb'))
      fun p _ _ h1 h2 h3 he => ?_, rfl⟩, hh, hnd⟩
  simp only [GenF.Layouts.Vec.byteSize] at h1 h2
  obtain ⟨e1, e2, e3⟩ := hdr_agree (a := p) h2 (by omega) (by omega) (by omega)
  exact PhaseAtH.agree he e1 e2 e3 h3

/-- **A transcript updated**: its sponge `s` and its stream offset `o` (within the stream) in the new memory, its
proof's reference, opening offset and `checked` doublewords, its proof's 48 bytes and its blocks agreeing. -/
theorem TranscriptAtH.update {env : EnvH} {M M' : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    (h : TranscriptAtH env M a t bs) {s : Model.SpongeRust} {o : Nat}
    (hs : SpongeAt M' (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s) (ho : o ≤ t.proof.stream.length)
    (hso : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) = BitVec.ofNat 64 o)
    (hpr : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) =
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof))
    (hoo : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset) =
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset))
    (hck : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked) =
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked))
    (hq : Agree M M' (proofAddr M a).toNat ((proofAddr M a).toNat + GenF.Layouts.Proof.byteSize))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    TranscriptAtH env M' a { t with sponge := s, streamOffset := o } bs := by
  have hpa : proofAddr M' a = proofAddr M a := hpr
  refine ⟨h.aligned, h.nowrap, ho, h.opening_le, hs, hpa ▸ ProofAtH.agree h.proof hq hb, hpa ▸ h.proof_apart, hso,
    hoo.trans h.openingOffset, ?_⟩
  have hn := h.nowrap
  have ha := h.aligned
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hal : alignToDword (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked) =
      a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.checked]; omega)]
    simp only [GenF.Layouts.Transcript.checked]; omega
  exact (getByte_congr (m := M) (m' := M') (by rw [hal]; exact hck)).trans h.checked

/-! ## Frames -/

/-- Agreement from a frame missing the range. -/
theorem Agree.of_frame {W : Word → Prop} {M M' : MachineState} {lo hi : Nat} (hf : FrameW W M M')
    (h : ∀ x : Word, lo ≤ x.toNat → x.toNat < hi → ¬ W x) : Agree M M' lo hi :=
  fun x h1 h2 => hf x (h x h1 h2)

/-- **A `Vec` kept under a frame** that misses its header's three words and its blocks' bytes, given that each
element is kept where the frame misses its `sz` bytes and its own blocks: for elements owning blocks (the openings),
beside `Repr/Vec.lean`'s `PVecAtH.keep`. -/
theorem VecAtH.keep {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    {M M' : MachineState} {a : Word} {xs : List α} {bs : List Hole} {W : Word → Prop} (h : VecAtH sz El M a xs bs)
    (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x)
    (hel : ∀ (p : Word) (x : α) (eb : List Hole), p.toNat + sz < 2 ^ 64 →
      (∀ o, o < sz → ¬ W (p + BitVec.ofNat 64 o)) →
      (∀ b ∈ eb, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) → El M p x eb →
      El M' p x eb) :
    VecAtH sz El M' a xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hw, hb, hlen, he, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, (hf _ hhdr.1).trans hc, (hf _ hhdr.2.1).trans hp, (hf _ hhdr.2.2).trans hl, hle, hlt,
    hw, hb, hlen, fun k hk hk' => ?_, rfl⟩
  have hkc : sz * k + sz ≤ sz * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hel _ _ _ (by omega) (fun o ho => ?_) (fun b hb' => hbs b (List.mem_append_right _
    (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩))) (he k hk hk')
  rcases hb with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show k + 1 ≤ cap by omega); rw [Nat.mul_succ] at this; omega)
  · have hx : (ptr + BitVec.ofNat 64 (sz * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + sz * k + o := by
      rw [toNat_add_ofNat (by omega), hpk]
    have := le_alignSize (sz * cap)
    exact hbs bl (by simp) _ (by omega) (by omega)

/-- **A `Proof` kept under a frame** missing its 48 bytes and every block it owns (digests are read byte by byte, so
from each block's address rounded down). -/
theorem ProofAtH.keep {env : EnvH} {M M' : MachineState} {q : Word} {pf : Proof} {bs : List Hole}
    {W : Word → Prop} (h : ProofAtH env M q pf bs) (hf : FrameW W M M')
    (hq : ∀ x : Word, q.toNat / 8 * 8 ≤ x.toNat → x.toNat < q.toNat + GenF.Layouts.Proof.byteSize → ¬ W x)
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    ProofAtH env M' q pf bs :=
  h.agree (Agree.of_frame hf fun x h1 => hq x (by omega)) fun b hb => Agree.of_frame hf (hbs b hb)

/-- **The update every transcript method makes**, under a frame: the sponge `s` and the stream offset `o` (within
the stream) read from `M'`, where the frame misses the transcript's words from its proof reference on (the proof
reference, the two offsets, `checked`), the `Proof`'s 48 bytes and the proof's blocks. -/
theorem TranscriptAtH.of_sponge {env : EnvH} {M M' : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    {s : Model.SpongeRust} {o : Nat} {W : Word → Prop} (h : TranscriptAtH env M a t bs)
    (hs : SpongeAt M' (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s)
    (ho : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) = BitVec.ofNat 64 o)
    (hf : FrameW W M M')
    (hw : ∀ x : Word, a.toNat + GenF.Layouts.Transcript.proof ≤ x.toNat →
      x.toNat < a.toNat + GenF.Layouts.Transcript.byteSize → ¬ W x)
    (hq : ∀ x : Word, (proofAddr M a).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize → ¬ W x)
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x)
    (hle : o ≤ t.proof.stream.length) : TranscriptAtH env M' a { t with sponge := s, streamOffset := o } bs := by
  have hn := h.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn hw
  have word : ∀ k, GenF.Layouts.Transcript.proof ≤ k → k + 8 ≤ 360 →
      M'.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) := fun k h1 h2 =>
    hf _ (hw _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
  exact h.update hs hle ho (word _ (by decide) (by decide)) (word _ (by decide) (by decide))
    (word _ (by decide) (by decide)) (Agree.of_frame hf fun x h1 => hq x (by omega))
    fun b hb => Agree.of_frame hf (hbs b hb)

/-- **A transcript kept under a frame** missing its 360 bytes, its `Proof`'s 48 bytes and the blocks the proof owns
(each from its address rounded down to a doubleword). -/
theorem TranscriptAtH.keep {env : EnvH} {M M' : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    {W : Word → Prop} (h : TranscriptAtH env M a t bs) (hf : FrameW W M M')
    (ha : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + GenF.Layouts.Transcript.byteSize → ¬ W x)
    (hq : ∀ x : Word, (proofAddr M a).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize → ¬ W x)
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    TranscriptAtH env M' a t bs := by
  have hn := h.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn ha
  have h0 : a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = a := by simp [GenF.Layouts.Transcript.sponge]
  have hs := h.sponge
  rw [h0] at hs
  have hs' : SpongeAt M' a t.sponge := hs.keep (by simp only [Layouts.Sponge.byteSize]; omega)
    fun x hx => hf x (ha x hx.1 (by have := hx.2; simp only [Layouts.Sponge.byteSize] at this; omega))
  have hso : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) =
      BitVec.ofNat 64 t.streamOffset := by
    refine (hf _ (ha _ ?_ ?_)).trans h.streamOffset <;>
      rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)] <;>
      simp only [GenF.Layouts.Transcript.stream_offset] <;> omega
  exact h.of_sponge (by rw [h0]; exact hs') hso hf (fun x h1 => ha x (by omega)) hq hbs h.stream_le

/-- `TranscriptAtH.keep` as a closed statement (track K's `TrKeepT`). -/
theorem trKeepT : ∀ (env : EnvH) (M M' : MachineState) (a : Word) (t : Model.TState) (bs : List Hole)
    (W : Word → Prop),
    TranscriptAtH env M a t bs → FrameW W M M' →
    (∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + GenF.Layouts.Transcript.byteSize → ¬ W x) →
    (∀ x : Word, (proofAddr M a).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize → ¬ W x) →
    (∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) →
    TranscriptAtH env M' a t bs :=
  fun _ _ _ _ _ _ _ h hf ha hq hbs => h.keep hf ha hq hbs

/-- `TranscriptAtH.of_sponge` as a closed statement (track K's `TrSpongeT`). -/
theorem trSpongeT : ∀ (env : EnvH) (M M' : MachineState) (a : Word) (t : Model.TState) (bs : List Hole)
    (s : Model.SpongeRust) (o : Nat) (W : Word → Prop),
    TranscriptAtH env M a t bs → SpongeAt M' (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s →
    M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) = BitVec.ofNat 64 o → FrameW W M M' →
    (∀ x : Word, a.toNat + GenF.Layouts.Transcript.proof ≤ x.toNat →
      x.toNat < a.toNat + GenF.Layouts.Transcript.byteSize → ¬ W x) →
    (∀ x : Word, (proofAddr M a).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize → ¬ W x) →
    (∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) →
    o ≤ t.proof.stream.length → TranscriptAtH env M' a { t with sponge := s, streamOffset := o } bs :=
  fun _ _ _ _ _ _ _ _ _ h hs ho hf hw hq hbs hle => h.of_sponge hs ho hf hw hq hbs hle

/-! ## Stack pointers and blocks in use -/

theorem DstOk.of_sp_le {env : EnvH} {sp sp' a : Word} {n : Nat} (h : DstOk env sp a n)
    (hsp : sp'.toNat ≤ sp.toNat) : DstOk env sp' a n := by
  unfold DstOk at *; omega

theorem ReadOk.of_sp_le {env : EnvH} {sp sp' a : Word} {n : Nat} (h : ReadOk env sp a n)
    (hsp : sp'.toNat ≤ sp.toNat) : ReadOk env sp' a n := by
  unfold ReadOk at *
  rcases h with h | ⟨hw, h | h⟩
  · exact .inl h
  · exact .inr ⟨hw, .inl h⟩
  · exact .inr ⟨hw, .inr (by omega)⟩

/-- **A caller's `TranscPre` at its callee's lower stack pointer.** -/
theorem TranscPre.callee {env : EnvH} {sp sp' a : Word} {t : Model.TState} {bs : List Hole} {m : MachineState}
    (h : TranscPre env sp a t bs m) (hsp : sp'.toNat ≤ sp.toNat) : TranscPre env sp' a t bs m :=
  ⟨h.1, h.2.1.of_sp_le hsp, h.2.2.1.of_sp_le hsp, h.2.2.2⟩

/-- **Off the free heap, after a call that adds blocks.** -/
theorem OffFree.mono {env : EnvH} {live live' : List Hole} {a : Word} {n : Nat} (h : OffFree env live a n)
    (hl : ∀ b ∈ live, b ∈ live') : OffFree env live' a n := by
  rcases h with h | h | ⟨b, hb, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hl b hb, h⟩)

/-- **Inside a block in use, off the free heap.** -/
theorem OffFree.of_block {env : EnvH} {live : List Hole} {b : Hole} {a : Word} {n : Nat} (hb : b ∈ live)
    (hlo : b.addr ≤ a.toNat) (hhi : a.toNat + n ≤ b.addr + b.size) : OffFree env live a n :=
  .inr (.inr ⟨b, hb, hlo, hhi⟩)

/-- **A block in use lies in the heap, 8-aligned** (`Canon.block`). -/
theorem InHeapB.of_canon {env : EnvH} {M : MachineState} {h : LHeap} {live : List Hole} {b : Hole}
    (hat : Rv64mc.Heap.AllocAt env.alloc M h live) (hb : b ∈ live) : InHeapB env b := by
  obtain ⟨⟨hbot, htop, hc, -⟩, -⟩ := hat
  obtain ⟨-, h8, -, h1, h2⟩ := hc.block b hb
  simp only [Hole.stop] at h2
  exact ⟨hbot ▸ h1, htop ▸ h2, by omega⟩

/-- **The next heap-using transcript call's `TranscSlotPre`**, for a caller chaining transcript calls
(`next_scalar`, `next_scalars`, `sumcheck`): from the previous call's `TranscSlotPre` (at `live`, `sp`, `m`), the
transcript `t'` at `m'` owning the same blocks with the same proof reference (a `some` post, kept by the caller's
own stores with `TranscriptAtH.keep`), a live set `live'` keeping `live` (from `live'.Perm (bufs ++ live)` by
`List.Perm.subset`), a stack pointer `sp'` at most `sp`, and the new slot's facts: writable at `sp'`, 8-aligned, off
the free heap at `live'`, apart from the transcript, the `Proof` (its address before the call) and the proof's
blocks. -/
theorem TranscSlotPre.next {env : EnvH} {live live' bs : List Hole} {sp sp' a slot slot' : Word} {n n' : Nat}
    {t t' : Model.TState} {m m' : MachineState} (h : TranscSlotPre env live bs sp a slot n t m)
    (hT : TranscriptAtH env m' a t' bs) (hq : proofAddr m' a = proofAddr m a) (hl : ∀ b ∈ live, b ∈ live')
    (hsp : sp'.toNat ≤ sp.toNat) (hd : DstOk env sp' slot' n') (hal : slot'.toNat % 8 = 0)
    (hof : OffFree env live' slot' n') (hat : Apart slot' n' a GenF.Layouts.Transcript.byteSize)
    (haq : Apart slot' n' (proofAddr m a) GenF.Layouts.Proof.byteSize)
    (hab : ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size slot' n') :
    TranscSlotPre env live' bs sp' a slot' n' t' m' := by
  obtain ⟨hbs, ⟨-, hd0, hr0, hap⟩, hoa, hoq, -⟩ := h
  rw [← hq] at hr0 hoq haq
  exact ⟨fun b hb => hl b (hbs b hb), ⟨hT, hd0.of_sp_le hsp, hr0.of_sp_le hsp, hap⟩, hoa.mono hl, hoq.mono hl, hd,
    hal, hof, hat, haq, hab⟩

/-! ## Slices -/

/-- **A slice kept across the stores that build the next entries of a slice table**: the frame misses its two words
and its elements' bytes. -/
theorem SliceEAt.keep {env : EnvH} {sp : Word} {M M' : MachineState} {a : Word} {xs : List E} {W : Word → Prop}
    (h : SliceEAt env sp M a xs) (hf : FrameW W M M')
    (ha : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.SliceE.len))
    (he : ∀ x : Word, (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat ≤ x.toNat →
      x.toNat < (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat + GenF.Layouts.E.byteSize * xs.length →
      ¬ W x) :
    SliceEAt env sp M' a xs := by
  unfold SliceEAt at h ⊢
  rw [hf _ ha.1, hf _ ha.2]
  generalize M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr) = ptr at h he ⊢
  obtain ⟨hl, ⟨hb, hel⟩, hne⟩ := h
  refine ⟨hl, ⟨hb, fun j hj => ?_⟩, hne⟩
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb hj he
  obtain ⟨h0, h1⟩ := hel j (by simpa using hj)
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at h0 h1 ⊢
  have hpj : (ptr + BitVec.ofNat 64 (16 * j)).toNat = ptr.toNat + 16 * j := toNat_add_ofNat (by omega)
  refine ⟨(hf _ (he _ ?_ ?_)).trans h0, (hf _ (he _ ?_ ?_)).trans h1⟩ <;>
    rw [toNat_add_ofNat (by omega), hpj] <;> omega

end Rv64mc.ProofF.Shared

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 LeanVM.Parameters Rv64mc.ProofF.Shared

/-- **A sub-slice `&v[k..]`.** -/
theorem ESliceH.sub {env : EnvH} {sp ptr len : Word} {xs : List E} {M : MachineState} {k : Nat}
    (h : ESliceH env sp ptr len xs M) (hk : k ≤ xs.length) :
    ESliceH env sp (ptr + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 (xs.length - k)) (xs.drop k) M := by
  obtain ⟨-, ⟨hb, he⟩, hne⟩ := h
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb he hne
  have hpk : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  refine ⟨by simp, ⟨by simp only [List.length_map, List.length_drop, GenF.Layouts.E.byteSize]; omega,
    fun j hj => ?_⟩, ?_⟩
  · simp only [List.length_map, List.length_drop] at hj
    have hadd : ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) =
        ptr + BitVec.ofNat 64 (16 * (k + j)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize]; omega
    rw [hadd]
    simpa [List.getElem_drop] using he (k + j) (by omega)
  · rcases hne with h0 | ⟨hal, hw, hst⟩
    · exact .inl (by simp [h0])
    · by_cases hkl : k = xs.length
      · exact .inl (by simp [hkl])
      · refine .inr ⟨by rw [hpk]; omega, ?_, ?_⟩
        · rw [inWindow_iff] at hw ⊢
          simp only [List.length_drop, GenF.Layouts.E.byteSize, hpk]; omega
        · simp only [List.length_drop, GenF.Layouts.E.byteSize, hpk]; omega

end Rv64mc.ProofF.Shared.Contracts

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Shared.Agree.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Agree.mono

/-- info: 'Rv64mc.ProofF.Shared.VecAtH.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.VecAtH.agree

/-- info: 'Rv64mc.ProofF.Shared.PVecAtH.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.PVecAtH.agree

/-- info: 'Rv64mc.ProofF.Shared.EVecAtH.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.EVecAtH.agree

/-- info: 'Rv64mc.ProofF.Shared.PathAtH.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.PathAtH.agree

/-- info: 'Rv64mc.ProofF.Shared.PhaseAtH.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.PhaseAtH.agree

/-- info: 'Rv64mc.ProofF.Shared.ProofAtH.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.ProofAtH.agree

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.update

/-- info: 'Rv64mc.ProofF.Shared.Agree.of_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Agree.of_frame

/-- info: 'Rv64mc.ProofF.Shared.VecAtH.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.VecAtH.keep

/-- info: 'Rv64mc.ProofF.Shared.ProofAtH.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.ProofAtH.keep

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.of_sponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.of_sponge

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.keep

/-- info: 'Rv64mc.ProofF.Shared.trKeepT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.trKeepT

/-- info: 'Rv64mc.ProofF.Shared.trSpongeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.trSpongeT

/-- info: 'Rv64mc.ProofF.Shared.DstOk.of_sp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.DstOk.of_sp_le

/-- info: 'Rv64mc.ProofF.Shared.ReadOk.of_sp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.ReadOk.of_sp_le

/-- info: 'Rv64mc.ProofF.Shared.TranscPre.callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscPre.callee

/-- info: 'Rv64mc.ProofF.Shared.OffFree.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.OffFree.mono

/-- info: 'Rv64mc.ProofF.Shared.OffFree.of_block' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.OffFree.of_block

/-- info: 'Rv64mc.ProofF.Shared.InHeapB.of_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.InHeapB.of_canon

/-- info: 'Rv64mc.ProofF.Shared.TranscSlotPre.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscSlotPre.next

/-- info: 'Rv64mc.ProofF.Shared.SliceEAt.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.SliceEAt.keep

/-- info: 'Rv64mc.ProofF.Shared.Contracts.ESliceH.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Contracts.ESliceH.sub
