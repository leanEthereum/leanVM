/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep

  **The transcript's fields, and the steps of `Transcript::sample` and `next_scalar` at the memory level**, for the
  callers that inline them (`verify_bus_balance`, `verify_layer`, `open`, WHIR): each field of
  `TranscriptAtH env M a t bs` read in terms of `t`, and each store or call the inlined code makes taking
  `TranscriptAtH` to the Model's next state (`Model.TM.sample`, `Model.TM.nextScalar`), with no executor.

  Offsets are `GenF.Layouts`' (the transcript's sponge at `0x0`), written as the literals the executor produces
  (`layout_offsets` pins them to the layout's names): the ground challenge's tag at `0x0` and its limbs at
  `0x8`, `0x10`; the lanes from `0x18`; the absorb buffer at `0xe0` (slots of 24 bytes: the limbs, then the tag); the
  count at `0x140`; the proof reference at `0x148` (`proofAddr`), the stream cursor at `0x150`, the opening offset at
  `0x158`, the `checked` byte at `0x160` (the last three are `TranscriptAtH`'s fields `streamOffset`, `openingOffset`,
  `checked`).

  `base`, `base_lt`, `run_some`, `run_none`, `sponge0`, `ground_word`, `elem`, `stream_none` were
  `Transcript/NextScalar/Defs.lean`'s, lifted here unchanged (that module re-exports them). The legacy
  `Proof/Transcript/Common`'s `pushMem`, `SpongeAt.push`, `SpongeAt.clearGround`, `Proof/Transcript/Sample`'s
  `sample_none`, `sample_some`, `with_none`, `challenge_at` and the Model's `samples_snoc` (`Model/Extra/Samples`: a
  `samples` loop is one `sample` step at a time) are reused.

  ## Main definitions

  * `TranscriptStep.base`: the sponge `absorb` pushes onto

  ## Main results

  * `TranscriptStep.run_some`, `run_none`, `run_grounded`, `sample_run`, `base_four`, `base_ne`, `base_lt'`: the
    Model's steps
  * `layout_offsets`: the literal offsets the statements use are `GenF.Layouts`'
  * `slotPre_shrink`: `TranscSlotPre` of a 40-byte slot gives it of the slot's first 24 bytes
  * `TranscriptAtH.ground_cases`, `lane`, `slot`, `count`, `streamLen`: the fields, read
  * `TranscriptAtH.of_inside`: a memory changed only inside the transcript
  * `TranscriptAtH.setCursor`, `push`, `clearGround`, `of_duplex`: one store, `absorb`'s four, the tag cleared,
    `duplex`'s call
  * `TranscriptStep.nextScalar_cursor`, `nextScalar_duplex`, `nextScalar_noDuplex`, `nextScalar_push`,
    `nextScalar_exhausted`, `slot_addr`: `next_scalar`'s steps in the code's order, its exhausted stream
  * `TranscriptAtH.sample_take`, `take_none`, `sample_squeeze`: `sample`'s cached challenge, the tag cleared where
    none waits, the squeeze after `duplex`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.Sample
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Model.Extra.Samples

namespace Rv64mc.ProofF.Shared.TranscriptStep

open RiscvZkvm.Rv64 LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)

/-! ## The Model -/

/-- **The sponge `absorb` pushes onto**: permuted first where four scalars wait. -/
def base (r : Model.SpongeRust) : Model.SpongeRust := if r.nPending = 4 then r.duplex else r

theorem base_lt {r : Model.SpongeRust} (h : r.Inv) : (base r).nPending < 4 := by
  unfold base; have := h.2.2; split <;> simp_all; omega

/-- `base`'s queue has room wherever `base`'s sponge keeps the invariant (as a `SpongeAt` of it says). -/
theorem base_lt' {r : Model.SpongeRust} (h : (base r).Inv) : (base r).nPending < 4 := by
  have := h.2.2; unfold base at *; split <;> simp_all; omega

theorem base_four {r : Model.SpongeRust} (h : r.nPending = 4) : base r = r.duplex := by simp [base, h]

theorem base_ne {r : Model.SpongeRust} (h : r.nPending ≠ 4) : base r = r := by simp [base, h]

/-- **`next_scalar` where a scalar is left and no ground challenge waits.** -/
theorem run_some {t : Model.TState} {v : E} (ht : t.proof.stream[t.streamOffset]? = some v)
    (hg : t.sponge.ground = none) :
    Model.TM.nextScalar.run t =
      some (v, { t with streamOffset := t.streamOffset + 1, sponge := (base t.sponge).push (v, 1#64) }) := by
  simp only [StateT.run, Model.TM.nextScalar, ht, Model.SpongeRust.observe, Model.SpongeRust.absorb, hg,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_some, base, Model.dsObserveR]

/-- **`next_scalar` where the stream is exhausted.** -/
theorem run_none {t : Model.TState} (ht : t.proof.stream[t.streamOffset]? = none) :
    Model.TM.nextScalar.run t = none := by
  simp only [StateT.run, Model.TM.nextScalar, ht]

/-- **`next_scalar` where a scalar is left and a ground challenge waits**: `absorb`'s assertion fails. -/
theorem run_grounded {t : Model.TState} {v e : E} (ht : t.proof.stream[t.streamOffset]? = some v)
    (hg : t.sponge.ground = some e) : Model.TM.nextScalar.run t = none := by
  simp [StateT.run, Model.TM.nextScalar, ht, Model.SpongeRust.observe, Model.SpongeRust.absorb, hg]

/-- **`sample`**, in the shape `Model.samples_snoc` appends. -/
theorem sample_run (t : Model.TState) :
    Model.TM.sample.run t = some (t.sponge.sample.1, { t with sponge := t.sponge.sample.2 }) := rfl

/-! ## Reading the transcript (lifted from `NextScalar/Defs.lean`) -/

/-- The sponge at the transcript's first field. -/
theorem sponge0 {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env M a t bs) : SpongeAt M a t.sponge := by
  simpa using hT.sponge

/-- **The ground challenge's tag word** (offset `0x0`): zero where none waits, one where one does. -/
theorem ground_word {M : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt M a r) :
    (r.ground = none ∧ M.getMem a = 0#64) ∨ (r.ground ≠ none ∧ M.getMem a = 1#64) := by
  have hg := h.ground
  cases hr : r.ground with
  | none =>
    rw [hr] at hg
    simp only [Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.None.tag] at hg
    exact .inl ⟨rfl, by simpa using hg⟩
  | some e =>
    rw [hr] at hg
    simp only [Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.Some.tag] at hg
    exact .inr ⟨by simp, by simpa using hg.1⟩

/-- **The stream's scalar at the offset**, where the offset (`0x150`) is below the length (the proof's word `0x10`):
its limbs at the element's address as the code computes it, 8-aligned and inside the heap. -/
theorem elem {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (a + 336#64) < M.getMem (M.getMem (a + 328#64) + 16#64)) :
    ∃ v, t.proof.stream[t.streamOffset]? = some v ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4).toNat =
        (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat + 16 * t.streamOffset ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat % 8 = 0 ∧
      env.alloc.bottom ≤ (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat + 16 * t.proof.stream.length ≤ env.alloc.top ∧
      M.getMem (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4) = (Model.limbs v).1 ∧
      M.getMem (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4 + 8#64) =
        (Model.limbs v).2 := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, hbs⟩, hh, -⟩ := hT.proof
  have hoff := hT.streamOffset
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.stream_offset,
    GenF.Layouts.Proof.stream] at hs hoff hh
  rw [BitVec.add_zero] at hs
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hs
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.length_map] at hptr hlen hle hw he
  rw [hoff, hlen] at hc
  have hlen64 : t.proof.stream.length < 2 ^ 64 := by omega
  have hoff' : t.streamOffset < t.proof.stream.length :=
    (Proof.Transcript.ofNat_lt_iff (by have := hT.stream_le; omega) hlen64).1 hc
  refine ⟨t.proof.stream[t.streamOffset], by simp [hoff'], ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · have : GenF.Layouts.E.byteSize = 16 := rfl
    rw [this] at h0; omega
  obtain ⟨hb1, hb2, hb3⟩ := hh b (by rw [hbs]; simp)
  have hsz : 16 * cap ≤ b.size := by rw [hbsz]; exact le_alignSize _
  have hw' : ptr.toNat + 16 * cap < 2 ^ 64 := hw
  have hk := (he t.streamOffset (by simpa using hoff') (by rw [hebl]; simpa using hoff')).1
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.getElem_map] at hk
  rw [hptr, hoff, Proof.Transcript.shl4]
  rw [BitVec.add_zero] at hk
  exact ⟨toNat_add_ofNat (by omega), by omega, by omega, by omega, hk.1, hk.2⟩

/-- **The stream exhausted**, where the offset (`0x150`) is at least the length (the proof's word `0x10`). -/
theorem stream_none {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (M.getMem (a + 328#64) + 16#64) ≤ M.getMem (a + 336#64)) :
    t.proof.stream[t.streamOffset]? = none := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, -⟩, -, -⟩ := hT.proof
  have hoff := hT.streamOffset
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.stream_offset,
    GenF.Layouts.Proof.stream] at hs hoff
  rw [BitVec.add_zero] at hs
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, hle, hlt, -⟩ := hs
  simp only [GenF.Layouts.Vec.len, List.length_map] at hlen hle
  rw [hoff, hlen, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
  have := hT.stream_le
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact List.getElem?_eq_none (by omega)

/-- **`next_scalar` on an exhausted stream fails**, read off the cursor word (`0x150`) and the proof's length word. -/
theorem nextScalar_exhausted {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState}
    {bs : List Heap.Llff.Hole} (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (M.getMem (a + 328#64) + 16#64) ≤ M.getMem (a + 336#64)) : Model.TM.nextScalar.run t = none :=
  run_none (stream_none hT hc)

end Rv64mc.ProofF.Shared.TranscriptStep

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 LeanVM.Parameters
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Shared.TranscriptStep (base base_lt' sponge0 ground_word run_some)

variable {env : EnvH} {M M' : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}

/-! ## The fields -/

/-- **The literal offsets below are `GenF.Layouts`'**: the ground challenge's tag and limbs, the lanes, the absorb
buffer's slots and tags, the count, the proof reference, the cursor, the opening offset, `checked`, the proof's
stream pointer and length, and the sponge's and the transcript's sizes. -/
theorem layout_offsets :
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.ground + GenF.Layouts.OptionE.tagOffset = 0 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.ground + GenF.Layouts.OptionE.Some.f0 + GenF.Layouts.E.c0 =
      8 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.ground + GenF.Layouts.OptionE.Some.f0 + GenF.Layouts.E.c1 =
      16 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.state = 24 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.pending + GenF.Layouts.E.c0 = 224 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.pending + GenF.Layouts.E.c1 = 232 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.pending + Spec.Transcript.pendingTag = 240 ∧
    Spec.Transcript.pendingSlot = 24 ∧
    GenF.Layouts.Transcript.sponge + GenF.Layouts.Sponge.n_pending = 320 ∧
    GenF.Layouts.Transcript.proof = 328 ∧ GenF.Layouts.Transcript.stream_offset = 336 ∧
    GenF.Layouts.Transcript.opening_offset = 344 ∧ GenF.Layouts.Transcript.checked = 352 ∧
    GenF.Layouts.Proof.stream + GenF.Layouts.Vec.ptr = 8 ∧ GenF.Layouts.Proof.stream + GenF.Layouts.Vec.len = 16 ∧
    GenF.Layouts.Sponge.byteSize = 328 ∧ GenF.Layouts.Transcript.byteSize = 360 := by
  decide

/-- **The ground challenge** (`Option<E>` at `0x0`, `Transcript.sponge + Sponge.ground`): its tag word `0` where
none waits; `1` where `e` waits, with `e`'s limbs at `0x8`, `0x10` (`OptionE.Some.f0` plus `E.c0`, `E.c1`). -/
theorem TranscriptAtH.ground_cases (h : TranscriptAtH env M a t bs) :
    (t.sponge.ground = none ∧ M.getMem a = 0#64) ∨
    ∃ e, t.sponge.ground = some e ∧ M.getMem a = 1#64 ∧ M.getMem (a + 8#64) = (Model.limbs e).1 ∧
      M.getMem (a + 16#64) = (Model.limbs e).2 := by
  have hS := sponge0 h
  rcases Proof.Transcript.Sample.ground_tag hS with ⟨-, hg⟩ | ⟨e, -, hg, h8, h16⟩
  · rcases ground_word hS with h0 | h1
    · exact .inl h0
    · exact absurd hg h1.1
  · rcases ground_word hS with h0 | h1
    · rw [hg] at h0; cases h0.1
    · exact .inr ⟨e, hg, h1.2, h8, h16⟩

/-- **Lane `k` of the state** (`k < 25`), at `0x18 + 8 k` (`Transcript.sponge + Sponge.state`). -/
theorem TranscriptAtH.lane (h : TranscriptAtH env M a t bs) {k : Nat} (hk : k < 25) :
    M.getMem (a + BitVec.ofNat 64 (24 + 8 * k)) = t.sponge.state.getD k 0 := by
  have hS := sponge0 h
  have hl := hS.inv.1
  have h0 := hS.state.2 k (by omega)
  simp only [Layouts.Sponge.state] at h0
  rw [List.getD_eq_getElem _ _ (by omega), ← h0, Proof.Transcript.add_ofNat_lit]

/-- **Slot `k` of the absorb buffer** (`k` below the count), at `0xe0 + 24 k` (`Transcript.sponge + Sponge.pending`,
slots of `pendingSlot` bytes): the waiting scalar's limbs, then its tag at `0xe0 + 24 k + 0x10` (`pendingTag`), at
the addresses `Proof.Transcript.pushMem` writes. -/
theorem TranscriptAtH.slot (h : TranscriptAtH env M a t bs) {k : Nat} (hk : k < t.sponge.nPending) :
    ∃ p, t.sponge.pending[k]? = some p ∧
      M.getMem (a + BitVec.ofNat 64 (24 * k + 224)) = (Model.limbs p.1).1 ∧
      M.getMem (a + BitVec.ofNat 64 (24 * k + 232)) = (Model.limbs p.1).2 ∧
      M.getMem (a + BitVec.ofNat 64 (24 * k + 240)) = p.2 := by
  have hS := sponge0 h
  have hi := hS.inv
  have hk4 : k < t.sponge.pending.length := by have := hi.2.1; have := hi.2.2; omega
  obtain ⟨⟨h0, h1⟩, h2⟩ := hS.pending k (by simp; omega)
  simp only [List.getElem_take, Spec.Transcript.pendingSlot, Spec.Transcript.pendingTag, Layouts.Sponge.pending,
    Layouts.Sponge.n_pending, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, Proof.Transcript.add_ofNat_lit]
    at h0 h1 h2
  refine ⟨t.sponge.pending[k], by simp [hk4], ?_, ?_, ?_⟩
  · rw [← h0, show 224 + 24 * k = 24 * k + 224 by omega]
  · rw [← h1, show 224 + 24 * k + 8 = 24 * k + 232 by omega]
  · rw [← h2, show 224 + (24 * k + 16) = 24 * k + 240 by omega]

/-- **The count of waiting scalars** (at `0x140`, `Transcript.sponge + Sponge.n_pending`), at most four. -/
theorem TranscriptAtH.count (h : TranscriptAtH env M a t bs) :
    M.getMem (a + 320#64) = BitVec.ofNat 64 t.sponge.nPending ∧ t.sponge.nPending ≤ 4 :=
  ⟨by have := (sponge0 h).nPending; simpa using this, (sponge0 h).inv.2.2⟩

/-- **The stream's length**: the `len` word (`0x10`, `Proof.stream + Vec.len`) of the proof at the reference (`0x148`,
`Transcript.proof`). -/
theorem TranscriptAtH.streamLen (h : TranscriptAtH env M a t bs) :
    M.getMem (M.getMem (a + 328#64) + 16#64) = BitVec.ofNat 64 t.proof.stream.length := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, -⟩, -, -⟩ := h.proof
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, -⟩ := hs
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.stream, GenF.Layouts.Vec.len,
    List.length_map, BitVec.add_zero] at hlen
  exact hlen

/-! ## A memory changed inside the transcript -/

/-- **A memory changed only inside the transcript's 360 bytes**: the sponge `s` and the cursor `o` (within the
stream) in the new memory, the words past the sponge but the cursor kept; the proof's blocks apart from the
transcript. -/
theorem TranscriptAtH.of_inside (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (hout : ∀ x : Word, x.toNat < a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ x.toNat →
      M'.getMem x = M.getMem x)
    {s : Model.SpongeRust} {o : Nat} (hs : SpongeAt M' (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s)
    (ho : o ≤ t.proof.stream.length)
    (hso : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) = BitVec.ofNat 64 o)
    (hpr : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) =
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof))
    (hoo : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset) =
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset))
    (hck : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked) =
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked)) :
    TranscriptAtH env M' a { t with sponge := s, streamOffset := o } bs := by
  have hpa := h.proof_apart
  refine h.update hs ho hso hpr hoo hck (fun x h1 h2 => hout x (by omega)) fun b hb x h1 h2 => hout x ?_
  have := (h.proof.heap b hb).2.2
  have := hbs b hb
  omega

/-- The transcript's words past the sponge, but `j`, kept by a store at `j` (all inside the 360 bytes). -/
private theorem setMem_word {a : Word} {j k : Nat} {v : Word} (ha : a.toNat + 360 < 2 ^ 64) (hj : j < 360)
    (hk : k < 360) (h : j ≠ k) : (M.setMem (a + BitVec.ofNat 64 j) v).getMem (a + BitVec.ofNat 64 k) =
      M.getMem (a + BitVec.ofNat 64 k) :=
  MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add ha hk hj (Ne.symm h))

/-- **The cursor stored** (at `0x150`, `Transcript.stream_offset`), within the stream. The code stores `ofNat o + 1`
(`Proof.Transcript.ofNat_succ` rewrites it). -/
theorem TranscriptAtH.setCursor (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    {o : Nat} (ho : o ≤ t.proof.stream.length) :
    TranscriptAtH env (M.setMem (a + 336#64) (BitVec.ofNat 64 o)) a { t with streamOffset := o } bs := by
  have hn := h.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn hbs
  have hst : ∀ x : Word, x.toNat < a.toNat + 336 ∨ a.toNat + 344 ≤ x.toNat →
      (M.setMem (a + 336#64) (BitVec.ofNat 64 o)).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [show (336#64 : Word) = BitVec.ofNat 64 336 from rfl, toNat_add_ofNat (by omega)]; omega))
  have hout : ∀ x : Word, x.toNat < a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ x.toNat →
      (M.setMem (a + 336#64) (BitVec.ofNat 64 o)).getMem x = M.getMem x := fun x hx =>
    hst x (by simp only [GenF.Layouts.Transcript.byteSize] at hx; omega)
  refine h.of_inside (by simpa using hbs) hout ?_ ho MachineState.getMem_setMem_eq ?_ ?_ ?_
  · have hk : Keeps M (M.setMem (a + 336#64) (BitVec.ofNat 64 o)) a 328 := fun x hx => hst x (by
      unfold InRange at hx; omega)
    simpa using (sponge0 h).keep (by simp only [Layouts.Sponge.byteSize]; omega) hk
  all_goals exact setMem_word (by omega) (by decide) (by decide) (by decide)

/-- **`absorb`'s four stores** (`Proof.Transcript.pushMem`: the slot's limbs and tag at `0xe0 + 24 n`, then the
count at `0x140`), where the queue has room: the sponge `t.sponge.push (e, tag)`. -/
theorem TranscriptAtH.push (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (hn : t.sponge.nPending < 4) (e : E) (tag : Word) :
    TranscriptAtH env (Proof.Transcript.pushMem M a t.sponge.nPending (Model.limbs e).1 (Model.limbs e).2 tag) a
      { t with sponge := t.sponge.push (e, tag) } bs := by
  have hn' := h.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn' hbs
  have hst : ∀ x : Word, x.toNat < a.toNat + 224 ∨ a.toNat + 328 ≤ x.toNat →
      (Proof.Transcript.pushMem M a t.sponge.nPending (Model.limbs e).1 (Model.limbs e).2 tag).getMem x =
        M.getMem x := fun x hx => by
    have e : ∀ j, j < 360 → (a + BitVec.ofNat 64 j).toNat = a.toNat + j := fun j hj => toNat_add_ofNat (by omega)
    simp only [Proof.Transcript.pushMem]
    rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega)]; omega))]
  have word : ∀ j, 328 ≤ j → j < 360 →
      (Proof.Transcript.pushMem M a t.sponge.nPending (Model.limbs e).1 (Model.limbs e).2 tag).getMem
        (a + BitVec.ofNat 64 j) = M.getMem (a + BitVec.ofNat 64 j) := fun j h1 h2 =>
    hst _ (by rw [toNat_add_ofNat (by omega)]; omega)
  refine h.of_inside (by simpa using hbs)
    (fun x hx => hst x (by simp only [GenF.Layouts.Transcript.byteSize] at hx; omega))
    ?_ h.stream_le ((word 336 (by decide) (by decide)).trans h.streamOffset)
    (word _ (by decide) (by decide)) (word _ (by decide) (by decide)) (word _ (by decide) (by decide))
  rw [show a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = a from BitVec.add_zero a]
  exact (sponge0 h).push (by omega) hn e tag

/-- **The ground challenge's tag cleared** (a zero stored at `0x0`, `Transcript.sponge + Sponge.ground`). -/
theorem TranscriptAtH.clearGround (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr) :
    TranscriptAtH env (M.setMem a 0#64) a { t with sponge := { t.sponge with ground := none } } bs := by
  have hn' := h.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn' hbs
  have hst : ∀ x : Word, x.toNat ≠ a.toNat → (M.setMem a 0#64).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hx)
  have word : ∀ j, 328 ≤ j → j < 360 → (M.setMem a 0#64).getMem (a + BitVec.ofNat 64 j) =
      M.getMem (a + BitVec.ofNat 64 j) := fun j h1 h2 => hst _ (by rw [toNat_add_ofNat (by omega)]; omega)
  refine h.of_inside (by simpa using hbs)
    (fun x hx => hst x (by simp only [GenF.Layouts.Transcript.byteSize] at hx; omega))
    ?_ h.stream_le ((word 336 (by decide) (by decide)).trans h.streamOffset)
    (word _ (by decide) (by decide)) (word _ (by decide) (by decide)) (word _ (by decide) (by decide))
  rw [show a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = a from BitVec.add_zero a]
  exact (sponge0 h).clearGround (by omega)

/-- **`Sponge::duplex`'s call** (`DuplexC`, the sponge at the transcript's address): its post `SpongeAt M' a s` and
its frame (its stack below `sp`, the sponge's 328 bytes); the transcript and the `Proof` off the callee's stack. -/
theorem TranscriptAtH.of_duplex (h : TranscriptAtH env M a t bs) {sp : Word} {s : Model.SpongeRust}
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (hs : SpongeAt M' a s)
    (hf : FrameW (StackW env sp fun x => a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + GenF.Layouts.Sponge.byteSize) M M')
    (ha : a.toNat + GenF.Layouts.Transcript.byteSize ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat)
    (hq : (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize ≤ env.stackLimit.toNat ∨
      sp.toNat ≤ (proofAddr M a).toNat) :
    TranscriptAtH env M' a { t with sponge := s } bs := by
  have hn' := h.nowrap
  have hl := env.layout
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize, GenF.Layouts.Sponge.byteSize]
    at hn' hbs ha hq hf
  have hW : ∀ x : Word, ¬ (x.toNat < a.toNat + 328 ∧ a.toNat ≤ x.toNat) →
      (x.toNat < env.stackLimit.toNat ∨ sp.toNat ≤ x.toNat) → M'.getMem x = M.getMem x := fun x h1 h2 =>
    hf x (by simp only [StackW]; omega)
  have h336 := hW (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset)
    (by simp only [GenF.Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega)
    (by simp only [GenF.Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega)
  refine h.of_sponge (W := StackW env sp fun x => a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 328) ?_
    (h336.trans h.streamOffset) hf ?_ ?_ ?_ h.stream_le
  · rw [show a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = a from BitVec.add_zero a]; exact hs
  · intro x h1 h2
    simp only [StackW, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] at h1 h2 ⊢
    omega
  · have := h.proof.aligned
    intro x h1 h2
    simp only [StackW, GenF.Layouts.Proof.byteSize] at h1 h2 ⊢
    have := h.proof_apart
    simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at this
    omega
  · intro b hb x h1 h2
    have := h.proof.heap b hb
    have := hbs b hb
    unfold InHeapB at *
    simp only [StackW]
    omega

end Rv64mc.ProofF.Shared

namespace Rv64mc.ProofF.Shared.TranscriptStep

open RiscvZkvm.Rv64 LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)

variable {env : EnvH} {M M' : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}

/-! ## `next_scalar` -/

/-- **`next_scalar`'s cursor store** (`0x150`, before the ground check and the push): the code stores the loaded
cursor plus one, where a scalar is left. -/
theorem nextScalar_cursor {v : E} (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (hv : t.proof.stream[t.streamOffset]? = some v) :
    TranscriptAtH env (M.setMem (a + 336#64) (BitVec.ofNat 64 t.streamOffset + 1#64)) a
      { t with streamOffset := t.streamOffset + 1 } bs := by
  rw [Proof.Transcript.ofNat_succ]
  exact h.setCursor hbs (List.getElem?_eq_some_iff.1 hv).1

/-- **`next_scalar`'s `duplex`, four scalars waiting** (the count at `0x140` is `4`): after `duplex`'s call
(`TranscriptAtH.of_duplex`'s hypotheses), the sponge is `base t.sponge`. -/
theorem nextScalar_duplex {o : Nat} {sp : Word} (h : TranscriptAtH env M a { t with streamOffset := o } bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (h4 : t.sponge.nPending = 4) (hs : SpongeAt M' a t.sponge.duplex)
    (hf : FrameW (StackW env sp fun x => a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + GenF.Layouts.Sponge.byteSize) M M')
    (ha : a.toNat + GenF.Layouts.Transcript.byteSize ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat)
    (hq : (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize ≤ env.stackLimit.toNat ∨
      sp.toNat ≤ (proofAddr M a).toNat) :
    TranscriptAtH env M' a { t with streamOffset := o, sponge := base t.sponge } bs := by
  rw [base_four h4]
  exact h.of_duplex hbs hs hf ha hq

/-- **`next_scalar` with room in the queue** (the count at `0x140` is not `4`): the sponge is already
`base t.sponge`. -/
theorem nextScalar_noDuplex {o : Nat} (h : TranscriptAtH env M a { t with streamOffset := o } bs)
    (h4 : t.sponge.nPending ≠ 4) :
    TranscriptAtH env M a { t with streamOffset := o, sponge := base t.sponge } bs := by
  rw [base_ne h4]
  exact h

/-- **A slot's address as the code computes it** (`n <<< 4` plus `n <<< 3`, then the field's offset), in
`Proof.Transcript.pushMem`'s form. -/
theorem slot_addr (a : Word) (n c : Nat) :
    a + ((BitVec.ofNat 64 n <<< 4) + (BitVec.ofNat 64 n <<< 3)) + BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (24 * n + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **`next_scalar`'s push**: from the transcript with the cursor past `v` and the sponge `base t.sponge` (permuted
where four scalars waited: `TranscriptAtH.of_duplex`, `base_four`; else `base_ne`), `absorb`'s four stores of `v`
with `DS_OBSERVE` (`1`) give the Model's next transcript. -/
theorem nextScalar_push {v : E}
    (h : TranscriptAtH env M a { t with streamOffset := t.streamOffset + 1, sponge := base t.sponge } bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (hv : t.proof.stream[t.streamOffset]? = some v) (hg : t.sponge.ground = none) :
    Model.TM.nextScalar.run t =
      some (v, { t with streamOffset := t.streamOffset + 1, sponge := (base t.sponge).push (v, 1#64) }) ∧
    TranscriptAtH env (Proof.Transcript.pushMem M a (base t.sponge).nPending (Model.limbs v).1 (Model.limbs v).2 1#64)
      a { t with streamOffset := t.streamOffset + 1, sponge := (base t.sponge).push (v, 1#64) } bs :=
  ⟨run_some hv hg, h.push hbs (base_lt' (sponge0 h).inv) v 1#64⟩

end Rv64mc.ProofF.Shared.TranscriptStep

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 LeanVM.Parameters
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Shared.TranscriptStep (sponge0)

variable {env : EnvH} {M M' : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}

/-! ## `sample` -/

/-- **`sample` taking the cached challenge**: read from `0x8`, `0x10` before the tag at `0x0` is cleared (offsets as in
`ground_cases`), the transcript after the store is the Model's next (`TranscriptStep.sample_run`). -/
theorem TranscriptAtH.sample_take (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr) {e : E}
    (hg : t.sponge.ground = some e) :
    t.sponge.sample.1 = e ∧
    M.getMem (a + 8#64) = (Model.limbs t.sponge.sample.1).1 ∧
    M.getMem (a + 16#64) = (Model.limbs t.sponge.sample.1).2 ∧
    TranscriptAtH env (M.setMem a 0#64) a { t with sponge := t.sponge.sample.2 } bs := by
  rw [Proof.Transcript.Sample.sample_some hg]
  rcases h.ground_cases with ⟨h0, -⟩ | ⟨e', he, -, h8, h16⟩
  · rw [hg] at h0; cases h0
  · rw [hg, Option.some.injEq] at he
    subst he
    exact ⟨rfl, h8, h16, h.clearGround hbs⟩

/-- **`sample`'s tag cleared where no challenge waits** (the code clears it before `duplex`): the transcript is
unchanged. -/
theorem TranscriptAtH.take_none (h : TranscriptAtH env M a t bs)
    (hbs : ∀ b ∈ bs, b.addr + b.size ≤ a.toNat ∨ a.toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr)
    (hg : t.sponge.ground = none) :
    TranscriptAtH env (M.setMem a 0#64) a t bs := by
  have := h.clearGround hbs
  rwa [Proof.Transcript.Sample.with_none hg] at this

/-- **`sample`'s squeeze**: where no challenge waited, after `duplex` (`TranscriptAtH.of_duplex`), the challenge is
lanes `0` and `1` (`0x18`, `0x20`: `Transcript.sponge + Sponge.state`, plus `8`) and the transcript the Model's
next (`TranscriptStep.sample_run`). -/
theorem TranscriptAtH.sample_squeeze (hg : t.sponge.ground = none)
    (h : TranscriptAtH env M a { t with sponge := t.sponge.duplex } bs) :
    M.getMem (a + 24#64) = (Model.limbs t.sponge.sample.1).1 ∧
    M.getMem (a + 32#64) = (Model.limbs t.sponge.sample.1).2 ∧
    TranscriptAtH env M a { t with sponge := t.sponge.sample.2 } bs := by
  rw [Proof.Transcript.Sample.sample_none hg]
  have hc := Proof.Transcript.Sample.challenge_at (sponge0 h)
  exact ⟨hc.1, hc.2, h⟩

open Rv64mc.Heap Rv64mc.Heap.Llff in
/-- **`TranscSlotPre` of a 40-byte slot gives it of the slot's first 24 bytes.** -/
theorem slotPre_shrink {env : EnvH} {live bs : List Hole} {sp a slot : Word} {t : Model.TState}
    {m : MachineState} (h : TranscSlotPre env live bs sp a slot 40 t m) :
    TranscSlotPre env live bs sp a slot 24 t m := by
  obtain ⟨hbl, hTP, hoT, hoQ, hdS, hs8, hoS, hapA, hapQ, hapB⟩ := h
  refine ⟨hbl, hTP, hoT, hoQ, ?_, hs8, ?_, ?_, ?_, fun b hb => ?_⟩
  · rcases hdS with h | h | h
    · omega
    · exact .inr (.inl ⟨h.1, by omega⟩)
    · exact .inr (.inr ⟨h.1, by omega⟩)
  · rcases hoS with h | h | ⟨b, hb, h⟩
    · omega
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr ⟨b, hb, h.1, by omega⟩)
  · unfold Rv64mc.Spec.Transcript.Apart at *; omega
  · unfold Rv64mc.Spec.Transcript.Apart at *; omega
  · have := hapB b hb; unfold Rv64mc.Spec.Transcript.Apart at *; omega

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.base_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.base_lt

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.base_lt'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.base_lt'

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.base_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.base_four

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.base_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.base_ne

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.run_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.run_some

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.run_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.run_none

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.run_grounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.run_grounded

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.sample_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.sample_run

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.sponge0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.sponge0

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.ground_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.ground_word

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.elem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.elem

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.stream_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.stream_none

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_exhausted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_exhausted

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_cursor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_cursor

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_duplex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_duplex

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_noDuplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_noDuplex

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.slot_addr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.slot_addr

/-- info: 'Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_push'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.TranscriptStep.nextScalar_push

/-- info: 'Rv64mc.ProofF.Shared.layout_offsets' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.layout_offsets

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.ground_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.ground_cases

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.lane

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.slot

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.count

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.streamLen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.streamLen

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.of_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.of_inside

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.setCursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.setCursor

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.push

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.clearGround' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.clearGround

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.of_duplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.of_duplex

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.sample_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.sample_take

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.take_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.take_none

/-- info: 'Rv64mc.ProofF.Shared.TranscriptAtH.sample_squeeze'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.TranscriptAtH.sample_squeeze
