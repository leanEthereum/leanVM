/-
  Rv64mcFaithful.ProofF.Keccak.Pending

  **Cross-track callee contracts that wave K2 takes as hypotheses, flagged for reconciliation** (`WFcommon.md`
  section 7). Each is to be replaced by its owner's statement at the merge, every use re-pointed; until then they
  live in this namespace so that merging the owners' modules causes no clash.

  * **Verbatim** (the owner's text, character for character, checked against `formal/rv64mc-faithful-wf2`'s head
    `41e3b5c64`): `PolyEvalC` (`Shared/Contracts/Multilinear.lean`, last changed in `b9be43ce5`), `EMulC`
    (`Shared/Contracts/Field.lean`, last changed in `0402fd1e6`), over F's `EListAtH` and `ESliceH`, which
    `Keccak/Callees.lean` copies and this namespace re-exports. `DuplexC` is track W's draft for T2
    (`formal/rv64mc-faithful-ww1`, `Whir/Pending.lean`), verbatim.
  * **Drafted here, not yet stated by their owners** (the owner must check each against its own statement):
    `TranscriptAtH` and its pieces (T, `waves.md` 2.2), `SampleC`, `GrindCheckC` (T2), `NextScalarsC` (T3),
    `SumcheckC` (T4), `EqKernelC` (F4).

  **The transcript.** `TranscriptAtBH env m a t bs` is the legacy `Spec.Transcript.TranscriptAt` over `EnvH`: the
  sponge (`Spec.Transcript.SpongeAt`, Env-free, reused), the two offsets, `checked`, and the `Proof` its reference
  points to, whose stream is an `EVecAtH` and whose openings a `Vec<Vec<MerklePath>>` of `VecAtH`s
  (`Shared/Repr/Vec.lean`), owning exactly the heap blocks `bs`, all in the heap and apart from the transcript and
  the `Proof`. `TranscriptAtH` forgets `bs` (it is determined by the memory); `TrLiveH` says that every such `bs` is
  in use and not owned by the callee, so that a heap contract's frame (`HeapW`) misses it. `TranscriptAtBH.keep`: a
  call that keeps the transcript's 360 bytes, the `Proof`'s 48 and every word of `bs` keeps the transcript.

  ## Main definitions

  * `InBlocks`, `PathAtH`, `PhaseAtH`, `ProofAtBH`, `TranscriptAtBH`, `TranscriptAtH`, `TrLiveH`, `TrFoot`
  * `EMulC`, `PolyEvalC`, `DuplexC` (verbatim); `EListAtH`, `ESliceH` re-exported from `Keccak/Callees.lean`
  * `SampleC`, `GrindCheckC`, `NextScalarsC`, `SumcheckC`, `EqKernelC` (drafts)

  ## Main results

  * `VecAtH.keep`, `TranscriptAtBH.keep`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Spec.Field.EMul
import Rv64mc.Spec.Multilinear.PolyEval
import Rv64mc.Model.Merkle
import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs
import Rv64mcFaithful.ProofF.Keccak.Callees

namespace Rv64mc.ProofF.Keccak.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.Spec.Field Rv64mc.Spec.Multilinear
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)
open Rv64mc.ProofF.Drop.Claim (HdrAtN)
open Rv64mc.GenF (Layouts.Vec.cap Layouts.Vec.ptr Layouts.Vec.len)

/-! ## The transcript -/

/-- `w` lies in one of the blocks `bs`. -/
def InBlocks (bs : List Hole) (w : Word) : Prop := ∃ b ∈ bs, b.addr ≤ w.toNat ∧ w.toNat < b.addr + b.size

/-- A `Digest` (32 bytes) at a doubleword boundary, so that its bytes' doublewords are its own. -/
def DigestAtH (M : MachineState) (a : Word) (d : List (BitVec 8)) : Prop := a.toNat % 8 = 0 ∧ DigestAt M a d

/-- **A `MerklePath` at `a` is the opening `o`'s** (`MerklePathRust.ofOpening`), owning its leaf's and its
siblings' buffers `bs`. -/
def PathAtH (M : MachineState) (a : Word) (o : LeanVM.Protocol.Compile.Opening) (bs : List Hole) : Prop :=
  ∃ b₁ b₂, KVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf) (Model.MerklePathRust.ofOpening o).leaf b₁ ∧
    PVecAtH GenF.Layouts.Digest.byteSize DigestAtH M (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.siblings)
      (Model.MerklePathRust.ofOpening o).siblings b₂ ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf_index) = (Model.MerklePathRust.ofOpening o).leafIndex ∧
    bs = b₁ ++ b₂

/-- A phase of openings: a `Vec<MerklePath>`. -/
def PhaseAtH (M : MachineState) (a : Word) (phase : List LeanVM.Protocol.Compile.Opening) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.MerklePath.byteSize PathAtH M a phase bs

/-- **The `Proof` at `q` is `pf`**, owning `bs`: its stream's buffer, then the openings' blocks. -/
def ProofAtBH (M : MachineState) (q : Word) (pf : LeanVM.Protocol.Compile.Proof) (bs : List Hole) : Prop :=
  q.toNat % 8 = 0 ∧ q.toNat + GenF.Layouts.Proof.byteSize < 2 ^ 64 ∧
    ∃ b₁ b₂, EVecAtH M (q + BitVec.ofNat 64 GenF.Layouts.Proof.stream) (pf.stream.map Model.limbs) b₁ ∧
      VecAtH GenF.Layouts.Vec.byteSize PhaseAtH M (q + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings)
        pf.openings b₂ ∧ bs = b₁ ++ b₂

/-- The address of the `Proof` the transcript at `a` reads. -/
def proofAddrH (m : MachineState) (a : Word) : Word := m.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof)

/-- `[x, x + n)` and the block `b` apart. -/
def ApartB (x : Word) (n : Nat) (b : Hole) : Prop := x.toNat + n ≤ b.addr ∨ b.addr + b.size ≤ x.toNat

/-- **The transcript at `a` is `t`, its proof owning `bs`**: the sponge, the proof (in the heap or the stack, apart
from the transcript; its blocks in the heap, apart from both), the offsets within the proof, `checked`. -/
structure TranscriptAtBH (env : EnvH) (m : MachineState) (a : Word) (t : Model.TState) (bs : List Hole) :
    Prop where
  stream_le : t.streamOffset ≤ t.proof.stream.length
  opening_le : t.openingOffset ≤ t.proof.openings.length
  aligned : a.toNat % 8 = 0
  nowrap : a.toNat + GenF.Layouts.Transcript.byteSize < 2 ^ 64
  sponge : Spec.Transcript.SpongeAt m (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) t.sponge
  proof : ProofAtBH m (proofAddrH m a) t.proof bs
  proof_apart : Spec.Transcript.Apart (proofAddrH m a) GenF.Layouts.Proof.byteSize a GenF.Layouts.Transcript.byteSize
  blocks_heap : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top
  blocks_apart : ∀ b ∈ bs, ApartB a GenF.Layouts.Transcript.byteSize b ∧
    ApartB (proofAddrH m a) GenF.Layouts.Proof.byteSize b
  streamOffset : m.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) = BitVec.ofNat 64 t.streamOffset
  openingOffset :
    m.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset) = BitVec.ofNat 64 t.openingOffset
  checked : m.getByte (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked) = Spec.Transcript.boolByte t.checked
  /-- Every block 8-aligned: the code reads the stream and the openings by doublewords (`WFcommon.md` 3). -/
  blocks_aligned : ∀ b ∈ bs, b.addr % 8 = 0

/-- **The transcript at `a` is `t`.** -/
def TranscriptAtH (env : EnvH) (m : MachineState) (a : Word) (t : Model.TState) : Prop :=
  ∃ bs, TranscriptAtBH env m a t bs

/-- **The transcript's proof is kept by a heap callee**: every block it owns is in use and not the callee's. -/
def TrLiveH (env : EnvH) (live own : List Hole) (m : MachineState) (a : Word) (t : Model.TState) : Prop :=
  ∀ bs, TranscriptAtBH env m a t bs → ∀ b ∈ bs, b ∈ live ∧ b ∉ own

/-- The words the transcript at `a` reads: its own 360 bytes, the `Proof`'s 48 at `q`, the blocks `bs`. -/
def TrFoot (a q : Word) (bs : List Hole) (w : Word) : Prop :=
  (a.toNat ≤ w.toNat ∧ w.toNat < a.toNat + GenF.Layouts.Transcript.byteSize) ∨
    (q.toNat ≤ w.toNat ∧ w.toNat < q.toNat + GenF.Layouts.Proof.byteSize) ∨ InBlocks bs w

/-! ## Keeping a `Vec` -/

section Keep

variable {M M' : MachineState}

theorem toNat_add_lt {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
  Rv64mc.toNat_add_ofNat h

theorem InBlocks.mono {bs cs : List Hole} (h : ∀ b ∈ bs, b ∈ cs) {w : Word} (hw : InBlocks bs w) :
    InBlocks cs w := by
  obtain ⟨b, hb, h1⟩ := hw
  exact ⟨b, h b hb, h1⟩

theorem alignSize_ge (x : Nat) : x ≤ alignSize x := by
  unfold alignSize alignUp
  have := Nat.le_max_left x minSize
  have := Nat.div_mul_le_self (max x minSize + 8 - 1) 8
  omega

/-- **A `Vec` is kept** by a change that keeps its header, every word of its blocks, and whose elements are kept
by such a change over their own `sz` bytes and blocks. -/
theorem VecAtH.keep {α : Type} {sz : Nat} {E : MachineState → Word → α → List Hole → Prop} {a : Word} {xs : List α}
    {bs : List Hole} (h : VecAtH sz E M a xs bs)
    (h0 : M'.getMem (a + BitVec.ofNat 64 Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 Layouts.Vec.cap))
    (h1 : M'.getMem (a + BitVec.ofNat 64 Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 Layouts.Vec.ptr))
    (h2 : M'.getMem (a + BitVec.ofNat 64 Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 Layouts.Vec.len))
    (hb : ∀ w, InBlocks bs w → M'.getMem w = M.getMem w)
    (hel : ∀ (e : Word) (x : α) (eb : List Hole), E M e x eb → e.toNat + sz < 2 ^ 64 →
      (∀ w, (e.toNat ≤ w.toNat ∧ w.toNat < e.toNat + sz) ∨ InBlocks eb w → M'.getMem w = M.getMem w) → E M' e x eb) :
    VecAtH sz E M' a xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hnw, hbuf, hl, hels, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, h0 ▸ hcap, h1 ▸ hptr, h2 ▸ hlen, hle, hlt, hnw, hbuf, hl, fun k hk hk' => ?_, rfl⟩
  have hc : sz * k + sz ≤ sz * cap := by
    have : k + 1 ≤ cap := by omega
    calc sz * k + sz = sz * (k + 1) := by ring
      _ ≤ sz * cap := Nat.mul_le_mul_left _ this
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_lt (by omega)
  refine hel _ _ _ (hels k hk hk') (by rw [hpk]; omega) fun w hw => hb w ?_
  rcases hw with ⟨hw1, hw2⟩ | hw
  · rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · have : sz * cap = 0 := h0'
      omega
    · refine ⟨b, List.mem_append_left _ (List.mem_singleton_self b), ?_, ?_⟩
      · rw [hpk] at hw1; omega
      · have := alignSize_ge (sz * cap); rw [hpk] at hw2; omega
  · exact InBlocks.mono (fun b hb' => List.mem_append_right _
      (List.mem_flatten.2 ⟨ebs[k], List.getElem_mem hk', hb'⟩)) hw

/-- A word kept at a constant offset inside a kept range. -/
theorem keep_off {a : Word} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (hk : k + 8 ≤ n)
    (h : ∀ w : Word, a.toNat ≤ w.toNat ∧ w.toNat < a.toNat + n → M'.getMem w = M.getMem w) :
    M'.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) :=
  h _ (by rw [toNat_add_lt (by omega)]; omega)

theorem EAtH.keep {e : Word} {x : Word × Word} (h : EAtH M e x) (he : e.toNat + GenF.Layouts.E.byteSize < 2 ^ 64)
    (hk : ∀ w : Word, e.toNat ≤ w.toNat ∧ w.toNat < e.toNat + GenF.Layouts.E.byteSize → M'.getMem w = M.getMem w) :
    EAtH M' e x := by
  obtain ⟨h0, h1⟩ := h
  exact ⟨by rw [keep_off he (by decide) hk]; exact h0, by rw [keep_off he (by decide) hk]; exact h1⟩

theorem DigestAtH.keep {e : Word} {d : List (BitVec 8)} (h : DigestAtH M e d)
    (hk : ∀ w : Word, e.toNat ≤ w.toNat ∧ w.toNat < e.toNat + GenF.Layouts.Digest.byteSize →
      M'.getMem w = M.getMem w) : DigestAtH M' e d := by
  obtain ⟨hal, hl, hnw, hb⟩ := h
  refine ⟨hal, hl, hnw, fun k hk2 => ?_⟩
  rw [getByte_congr (m := M) (m' := M')]
  · exact hb k hk2
  · have hlen : d.length = 32 := hl
    have hek : (e + BitVec.ofNat 64 k).toNat = e.toNat + k := toNat_add_lt (by omega)
    apply hk
    rw [toNat_alignToDword, hek]
    simp only [GenF.Layouts.Digest.byteSize]
    omega

/-- **A `Vec` header's three words** at `x + o` are kept where `[x, x + n)` is, `o + 24 ≤ n`. -/
theorem hdr_keep {x : Word} {o n : Nat} (hx : x.toNat + n < 2 ^ 64) (hon : o + 24 ≤ n)
    (h : ∀ w : Word, x.toNat ≤ w.toNat ∧ w.toNat < x.toNat + n → M'.getMem w = M.getMem w) :
    M'.getMem (x + BitVec.ofNat 64 o + BitVec.ofNat 64 Layouts.Vec.cap) =
        M.getMem (x + BitVec.ofNat 64 o + BitVec.ofNat 64 Layouts.Vec.cap) ∧
      M'.getMem (x + BitVec.ofNat 64 o + BitVec.ofNat 64 Layouts.Vec.ptr) =
        M.getMem (x + BitVec.ofNat 64 o + BitVec.ofNat 64 Layouts.Vec.ptr) ∧
      M'.getMem (x + BitVec.ofNat 64 o + BitVec.ofNat 64 Layouts.Vec.len) =
        M.getMem (x + BitVec.ofNat 64 o + BitVec.ofNat 64 Layouts.Vec.len) := by
  have add : ∀ j k, x + BitVec.ofNat 64 j + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (j + k) := fun j k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  simp only [Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, add]
  exact ⟨keep_off hx (by omega) h, keep_off hx (by omega) h, keep_off hx (by omega) h⟩

/-- **A `MerklePath` is kept.** -/
theorem PathAtH.keep {e : Word} {o : LeanVM.Protocol.Compile.Opening} {eb : List Hole} (h : PathAtH M e o eb)
    (he : e.toNat + GenF.Layouts.MerklePath.byteSize < 2 ^ 64)
    (hk : ∀ w, (e.toNat ≤ w.toNat ∧ w.toNat < e.toNat + GenF.Layouts.MerklePath.byteSize) ∨ InBlocks eb w →
      M'.getMem w = M.getMem w) : PathAtH M' e o eb := by
  obtain ⟨b₁, b₂, hl, hs, hi, rfl⟩ := h
  unfold KVecAtH at hl
  unfold PVecAtH at hl hs
  have hin : ∀ w : Word, e.toNat ≤ w.toNat ∧ w.toNat < e.toNat + GenF.Layouts.MerklePath.byteSize →
      M'.getMem w = M.getMem w := fun w hw => hk w (.inl hw)
  obtain ⟨l0, l1, l2⟩ := hdr_keep (o := GenF.Layouts.MerklePath.leaf) he (by decide) hin
  obtain ⟨s0, s1, s2⟩ := hdr_keep (o := GenF.Layouts.MerklePath.siblings) he (by decide) hin
  refine ⟨b₁, b₂, VecAtH.keep hl l0 l1 l2 (fun w hw => hk w (.inr (InBlocks.mono (fun b hb =>
      List.mem_append_left _ hb) hw))) ?_, VecAtH.keep hs s0 s1 s2 (fun w hw => hk w (.inr (InBlocks.mono
      (fun b hb => List.mem_append_right _ hb) hw))) ?_, ?_, rfl⟩
  · rintro e' x eb' ⟨hx, heb⟩ - hk'
    refine ⟨?_, heb⟩
    show M'.getMem e' = x
    rw [hk' e' (.inl ⟨le_refl _, ?_⟩)]
    · exact hx
    · simp only [GenF.Layouts.K.byteSize]; omega
  · rintro e' x eb' ⟨hx, heb⟩ - hk'
    exact ⟨hx.keep fun w hw => hk' w (.inl hw), heb⟩
  · rw [keep_off he (by decide) hin]; exact hi

/-- **A phase is kept.** -/
theorem PhaseAtH.keep {e : Word} {ph : List LeanVM.Protocol.Compile.Opening} {eb : List Hole} (h : PhaseAtH M e ph eb)
    (he : e.toNat + GenF.Layouts.Vec.byteSize < 2 ^ 64)
    (hk : ∀ w, (e.toNat ≤ w.toNat ∧ w.toNat < e.toNat + GenF.Layouts.Vec.byteSize) ∨ InBlocks eb w →
      M'.getMem w = M.getMem w) : PhaseAtH M' e ph eb :=
  VecAtH.keep h (keep_off he (by decide) fun w hw => hk w (.inl hw))
    (keep_off he (by decide) fun w hw => hk w (.inl hw)) (keep_off he (by decide) fun w hw => hk w (.inl hw))
    (fun w hw => hk w (.inr hw)) fun _ _ _ hx he' hk' => hx.keep he' hk'

end Keep

/-- **A transcript is kept** by a change that keeps its footprint: its 360 bytes, its `Proof`'s 48, its blocks. -/
theorem TranscriptAtBH.keep {env : EnvH} {m m' : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    (h : TranscriptAtBH env m a t bs) (hk : ∀ w, TrFoot a (proofAddrH m a) bs w → m'.getMem w = m.getMem w) :
    TranscriptAtBH env m' a t bs := by
  obtain ⟨hs1, hs2, hal, hnw, hsp, ⟨hqa, hqn, b₁, b₂, hst, hop, rfl⟩, hap, hbh, hba, ho1, ho2, hch, hbal⟩ := h
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize, TrFoot] at hnw hk hqn
  have hin : ∀ k, k + 8 ≤ 360 → m'.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk' => keep_off (n := 360) hnw hk' fun w hw => hk w (.inl hw)
  have hq : proofAddrH m' a = proofAddrH m a := hin _ (by decide)
  have hqk : ∀ k, k + 8 ≤ 48 → m'.getMem (proofAddrH m a + BitVec.ofNat 64 k) =
      m.getMem (proofAddrH m a + BitVec.ofNat 64 k) := fun k hk' =>
    keep_off (n := 48) (by omega) hk' fun w hw => hk w (.inr (.inl hw))
  have add : ∀ (x : Word) j k, x + BitVec.ofNat 64 j + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (j + k) :=
    fun x j k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  refine ⟨hs1, hs2, hal, by simpa using hnw, ?_, ?_, hq ▸ hap, hbh, hq ▸ hba, by rw [hin _ (by decide)]; exact ho1,
    by rw [hin _ (by decide)]; exact ho2, ?_, hbal⟩
  · have h0 : (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge).toNat = a.toNat :=
      toNat_add_lt (k := 0) (by omega)
    refine hsp.keep (by rw [h0]; simp only [Layouts.Sponge.byteSize]; omega) fun w hw => hk w (.inl ?_)
    obtain ⟨h1, h2⟩ := hw
    rw [h0] at h1 h2
    simp only [Layouts.Sponge.byteSize] at h2
    omega
  · rw [hq]
    refine ⟨hqa, hqn, b₁, b₂, ?_, ?_, rfl⟩
    · unfold EVecAtH PVecAtH at hst ⊢
      refine VecAtH.keep hst ?_ ?_ ?_ (fun w hw => hk w (.inr (.inr (InBlocks.mono (fun b hb =>
        List.mem_append_left _ hb) hw)))) fun e x eb ⟨hx, heb⟩ he hk' =>
          ⟨EAtH.keep hx he fun w hw => hk' w (.inl hw), heb⟩
      all_goals (rw [add, hqk _ (by decide), ← add])
    · refine VecAtH.keep hop ?_ ?_ ?_ (fun w hw => hk w (.inr (.inr (InBlocks.mono (fun b hb =>
        List.mem_append_right _ hb) hw)))) fun _ _ _ hx he hk' => hx.keep he hk'
      all_goals (rw [add, hqk _ (by decide), ← add])
  · rw [Rv64mc.getByte_congr]
    · exact hch
    · apply hk; left
      have h352 : (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked).toNat = a.toNat + 352 :=
        toNat_add_lt (k := 352) (by omega)
      rw [toNat_alignToDword, h352]; omega

/-! ## Track F's contracts, verbatim (`formal/rv64mc-faithful-wf2` at `41e3b5c64`) -/

-- F's `EListAtH` and `ESliceH` (`b9be43ce5`), as `Keccak/Callees.lean` copies them, under this namespace too.
export Rv64mc.ProofF.Keccak.Callees (EListAtH ESliceH)

/-- **`<E as Mul>::mul(self, rhs)`** (F's `EMulC`, verbatim). -/
def EMulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) EMul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`poly_eval(coefficients, point)`** (F's `PolyEvalC`, verbatim). -/
def PolyEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs pt, HoldsTH env p i need
    (fun regs m => ESliceH env (regs .x2) (regs .x10) (regs .x11) cs m ∧
      regs .x12 = (Model.limbs pt).1 ∧ regs .x13 = (Model.limbs pt).2)
    (PolyEval.Post cs pt) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`Sponge::duplex(&mut self)`** (W's draft for T2, `Whir/Pending.lean`, verbatim). -/
def DuplexC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r : Model.SpongeRust, HoldsTH env p i need
    (fun regs m => Rv64mc.Spec.Transcript.SpongeAt m (regs .x10) r ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.Sponge.byteSize)
    (fun regs _ _ m' => Rv64mc.Spec.Transcript.SpongeAt m' (regs .x10) r.duplex)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Sponge.byteSize) a)

/-! ## Drafts for tracks T and F -/

/-- **A transcript argument** at `a` for a callee whose stack pointer is `sp`: the transcript `t` (`TranscriptAtH`),
writable (`DstOk`, the callee stores its sponge and offsets), its `Proof` readable outside the callee's stack. -/
def TrArg (env : EnvH) (sp a : Word) (t : Model.TState) (m : MachineState) : Prop :=
  TranscriptAtH env m a t ∧ DstOk env sp a GenF.Layouts.Transcript.byteSize ∧
    ReadOk env sp (proofAddrH m a) GenF.Layouts.Proof.byteSize

/-- **Where the transcript lies** (wave K2, phase 2's finding on `verify_layer`): its 360 bytes and its `Proof`'s 48
each on the caller's stack or inside a block in use, so that no allocation during a heap call hands them out and no
store into a fresh block reaches them. -/
def TrHomeH (live : List Hole) (sp a : Word) (m : MachineState) : Prop :=
  Drop.Claim.HdrAtN live [] sp a.toNat GenF.Layouts.Transcript.byteSize ∧
    Drop.Claim.HdrAtN live [] sp (proofAddrH m a).toNat GenF.Layouts.Proof.byteSize

/-- **A region an allocating callee writes, or reads across its allocations** (`WFcommon.md` 3, `OffFree`): 8-aligned,
and on the caller's stack or inside a block in use (`Drop.Claim.HdrAtN live [] sp`), or wholly outside the heap
(a constant slice in the static data, as `verify_layer`'s `&[None; LOCAL_BITS]`) and apart from the allocator's
static, so that no allocation hands it out and no allocator call writes it. To be reconciled with track T's `OffFree`
when it lands. -/
def OffFreeH (env : EnvH) (live : List Hole) (sp a : Word) (n : Nat) : Prop :=
  Drop.Claim.HdrAtN live [] sp a.toNat n ∨
    (a.toNat % 8 = 0 ∧ (a.toNat + n ≤ env.alloc.bottom ∨ env.alloc.top ≤ a.toNat) ∧
      (a.toNat + n ≤ env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat))

/-- What a transcript callee writes of it: the sponge and the two offsets (`checked` and the proof reference kept). -/
def TrOut (a w : Word) : Prop :=
  a.toNat ≤ w.toNat ∧ w.toNat < a.toNat + GenF.Layouts.Transcript.proof ∨
    w = a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset ∨
    w = a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset

/-- **`Transcript::sample(&mut self)`** (T2): the transcript at `a0` (`TrArg`); `a0`, `a1` the limbs of
`Model.TM.sample`'s value, the transcript its next state; it writes its stack and the sponge, and never stops. -/
def SampleC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsTH env p i need (fun regs m => TrArg env (regs .x2) (regs .x10) t m)
    (fun regs m r' m' => r' .x10 = (Model.limbs t.sponge.sample.1).1 ∧ r' .x11 = (Model.limbs t.sponge.sample.1).2 ∧
      TranscriptAtH env m' (regs .x10) { t with sponge := t.sponge.sample.2 } ∧
      proofAddrH m' (regs .x10) = proofAddrH m (regs .x10))
    (fun regs _ a => StackW env (regs .x2) (fun w => (regs .x10).toNat ≤ w.toNat ∧
      w.toNat < (regs .x10).toNat + GenF.Layouts.Sponge.byteSize) a)

/-- **`Transcript::grind_check(&mut self, bits)`** (T2): the transcript at `a0`, `bits < 2^32` in `a1`. The result
(`Result<(), VerifierError>` in `a0`, `a1`) is `Ok` (`a0` the niche) with the transcript at its next state exactly
where `Model.TM.grindCheck` succeeds, and an error (`a0` not the niche) exactly where it fails; it writes its stack,
the sponge and the stream offset, and never stops. -/
def GrindCheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsTH env p i need (fun regs m => TrArg env (regs .x2) (regs .x10) t m ∧ (regs .x11).toNat < 2 ^ 32)
    (fun regs m r' m' => proofAddrH m' (regs .x10) = proofAddrH m (regs .x10) ∧
      match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ TranscriptAtH env m' (regs .x10) t'
      | none => r' .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag)
    (fun regs _ a => StackW env (regs .x2) (TrOut (regs .x10)) a)

/-- **The result slot** of `size` bytes at `s` for a callee whose stack pointer is `sp`: 8-aligned, writable, apart
from the transcript at `a`. -/
def SlotArg (env : EnvH) (sp s a : Word) (size : Nat) : Prop :=
  s.toNat % 8 = 0 ∧ DstOk env sp s size ∧ Spec.Transcript.Apart s size a GenF.Layouts.Transcript.byteSize

/-- A returned buffer: fresh, its blocks `bufs` added to the live set. -/
def FreshH (live live' bufs : List Hole) : Prop := live' = bufs ++ live ∧ ∀ b ∈ bufs, b ∉ live

/-- `next_scalars`' peak and drift for `n` scalars: the vector grows by doubling from 4 (`GenericShunt` collects
with no size hint), so its last capacity is below `2 n + 4`, and its regrowths' buffers, each freed only after the
next is allocated, lie end to end below the last one's end: at most twice the last capacity in all. -/
def nsD (n : Nat) : Nat := alignSize (GenF.Layouts.E.byteSize * (4 * n + 8))

def nsP (n : Nat) : Nat := nsD n

/-- **`Transcript::next_scalars(&mut self, count)`** (T3): the slot (`Result<Vec<E>, VerifierError>`, 24 bytes) at
`a0`, the transcript at `a1` (its proof's blocks in use, not owned: `TrLiveH`), `count` in `a2`, owning nothing.
Where `Model.TM.nextScalars count` succeeds the slot is `Ok` (its first word not the niche) with a fresh `Vec<E>` of
the scalars, the transcript at its next state; where it fails, the slot's tag is `Err` and nothing is left
allocated. It writes its stack, the slot, the transcript's sponge and offsets, and stops only without room. -/
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ TrArg env (regs .x2) (regs .x11) t m ∧ TrLiveH env live own m (regs .x11) t ∧
      TrHomeH live (regs .x2) (regs .x11) m ∧
      SlotArg env (regs .x2) (regs .x10) (regs .x11) GenF.Layouts.ResultVecE.byteSize ∧
      OffFreeH env live (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs m _ m' live' => proofAddrH m' (regs .x11) = proofAddrH m (regs .x11) ∧
      TrHomeH live' (regs .x2) (regs .x11) m' ∧ match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (xs, t') => m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
          (∃ bufs, FreshH live live' bufs ∧ EVecAtH m' (regs .x10) (xs.map Model.limbs) bufs) ∧
          TranscriptAtH env m' (regs .x11) t' ∧ TrLiveH env live' [] m' (regs .x11) t'
      | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧ live' = live)
    (fun regs _ w => (regs .x10).toNat ≤ w.toNat ∧ w.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize ∨
      TrOut (regs .x11) w)
    (fun regs _ => nsP (regs .x12).toNat) (fun regs _ => nsD (regs .x12).toNat)

/-- `Option<E>`s laid end to end from `ptr` (the legacy `Spec.Transcript.OptionEAt`, Env-free, reused). -/
def OptionsAtH (m : MachineState) (ptr : Word) (es : List (Option E)) : Prop :=
  ptr.toNat + GenF.Layouts.OptionE.byteSize * es.length < 2 ^ 64 ∧
    ∀ k (h : k < es.length), Spec.Transcript.OptionEAt m (ptr + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
      es[k]

/-- **A slice `&[Option<E>]` at `(ptr, len)`**, in `ESliceH`'s form (F's current one): the length, the elements, and
only for a nonempty slice an 8-aligned pointer readable outside the callee's stack. -/
def OptSliceH (env : EnvH) (sp ptr len : Word) (es : List (Option E)) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 es.length ∧ OptionsAtH m ptr es ∧
    (es = [] ∨ (ptr.toNat % 8 = 0 ∧ ReadOk env sp ptr (GenF.Layouts.OptionE.byteSize * es.length)))

/-- `sumcheck`'s drift: the point's buffer (`Vec::with_capacity(equalities.len())`). -/
def scD (n : Nat) : Nat := alignSize (GenF.Layouts.E.byteSize * n)

/-- `sumcheck`'s peak for `n` rounds of degree `count`: the point, and one round's transients (`next_scalars`'
vector and its regrowth, the message `concat` of `count` scalars and its two parts). -/
def scP (count n : Nat) : Nat := scD n + nsP count + 3 * alignSize (GenF.Layouts.E.byteSize * (count + 1))

/-- **`sumcheck(transcript, claim, count, equalities)`** (T4): the slot (`Result<(Vec<E>, E), VerifierError>`, 40
bytes) at `a0`, the transcript at `a1`, the claim's limbs in `a2`, `a3`, `count` in `a4` (`2 ≤ count < 2^32`: the
callers' degrees, which keep the `count - 2` of `sumcheck_round_poly` from wrapping), the equalities' slice at
`(a5, a6)`, owning nothing. Where `Model.TM.sumcheck` succeeds the slot is `Ok` with a fresh `Vec<E>` of the point
and the final claim's limbs, the transcript at its next state; where it fails, `Err` and nothing left allocated. It
writes its stack, the slot, the transcript's sponge and offsets, and stops only without room. -/
def SumcheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ TrArg env (regs .x2) (regs .x11) t m ∧ TrLiveH env live own m (regs .x11) t ∧
      TrHomeH live (regs .x2) (regs .x11) m ∧
      SlotArg env (regs .x2) (regs .x10) (regs .x11) GenF.Layouts.ResultVecEE.byteSize ∧
      regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧
      2 ≤ (regs .x14).toNat ∧ (regs .x14).toNat < 2 ^ 32 ∧ OptSliceH env (regs .x2) (regs .x15) (regs .x16) eqs m ∧
      OffFreeH env live (regs .x2) (regs .x10) GenF.Layouts.ResultVecEE.byteSize ∧
      (eqs = [] ∨ OffFreeH env live (regs .x2) (regs .x15) (GenF.Layouts.OptionE.byteSize * eqs.length)))
    (fun live _ _ regs m _ m' live' => proofAddrH m' (regs .x11) = proofAddrH m (regs .x11) ∧
      TrHomeH live' (regs .x2) (regs .x11) m' ∧ match (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t with
      | some ((pt, c), t') => m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
          (∃ bufs, FreshH live live' bufs ∧
            EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (pt.map Model.limbs) bufs) ∧
          EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH env m' (regs .x11) t' ∧ TrLiveH env live' [] m' (regs .x11) t'
      | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧ live' = live)
    (fun regs _ w => (regs .x10).toNat ≤ w.toNat ∧ w.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize ∨
      TrOut (regs .x11) w)
    (fun regs _ => scP (regs .x14).toNat (regs .x16).toNat) (fun regs _ => scD (regs .x16).toNat)

/-- The `Scaled` table `eq_kernel` builds for a round of 256 multiplications or more (`(2 * 11) << 6` `E`s). -/
def scaledBytes : Nat := alignSize (GenF.Layouts.E.byteSize * ((2 * 11) <<< 6))

/-- `eq_kernel`'s drift for a point of `n` coordinates: the table of `2^n` `E`s. -/
def ekD (n : Nat) : Nat := alignSize (GenF.Layouts.E.byteSize * 2 ^ n)

/-- `eq_kernel`'s peak: the table, and one `Scaled` table at a time from the round of `256` multiplications on. -/
def ekP (n : Nat) : Nat := ekD n + if 9 ≤ n then scaledBytes else 0

/-- **`eq_kernel(point) -> Vec<E>`** (F4): the slot (24 bytes, 8-aligned, writable) at `a0`, the point's slice at
`(a1, a2)` with fewer than `59` coordinates (from `59` on, `16 << len` overflows `isize` and the code panics, which
the Model does not mirror), owning nothing. It returns a fresh `Vec<E>` of `Model.eqKernelRust point`; it writes its
stack and the slot, and stops only without room. -/
def EqKernelC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ (regs .x10).toNat % 8 = 0 ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧ ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m ∧
      pt.length < 59 ∧ OffFreeH env live (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧
      (pt = [] ∨ OffFreeH env live (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * pt.length)))
    (fun live _ _ regs _ _ m' live' => ∃ bufs, FreshH live live' bufs ∧
      EVecAtH m' (regs .x10) ((Model.eqKernelRust pt).map Model.limbs) bufs)
    (fun regs _ w => (regs .x10).toNat ≤ w.toNat ∧ w.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize)
    (fun regs _ => ekP (regs .x12).toNat) (fun regs _ => ekD (regs .x12).toNat)

end Rv64mc.ProofF.Keccak.Pending

/--
info: 'Rv64mc.ProofF.Keccak.Pending.TranscriptAtBH.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.Pending.TranscriptAtBH.keep
