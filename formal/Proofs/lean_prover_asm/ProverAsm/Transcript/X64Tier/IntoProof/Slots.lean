module

public import ProverAsm.Transcript.X64Tier.IntoProof.Loads

/-!
# `into_proof`: the openings at the entry

Opening `c < N`'s `Vec<u8>` is the header at `hdrAt h c`, in the openings' block (`Ctx.hdr_in`),
holding its bytes in its block, one of the state's (`Ctx.slot_vec`, `Ctx.slot_blocks`). Its bytes
are in its block, which does not wrap and is not at `0` (`Ctx.slot_byte`).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Opening `c`'s header. -/
def slotOf (h : PsHeap) (c : Nat) : VecHdr := h.slots.getD c ⟨0, 0⟩

theorem getD_of_lt {α : Type} {l : List α} {n : Nat} (d : α) (h : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem slotPtr_eq (h : PsHeap) (c : Nat) : slotPtr h c = (slotOf h c).ptr := rfl

/-- A pointer into a block that does not wrap and is not at `0` is not `0` before its end. -/
theorem add_ne_zero_of_lt {b : BitVec 64} {n j : Nat} (hb : b ≠ 0) (hnw : NoWrap b n) (hj : j < n) :
    b + BitVec.ofNat 64 j ≠ 0 := by
  intro h0
  have hbt : b.toNat ≠ 0 := fun h' => hb (BitVec.eq_of_toNat_eq (by simpa using h'))
  unfold NoWrap at hnw
  have := congrArg BitVec.toNat h0
  rw [toNat_add_ofNat _ _ (by omega)] at this
  simp at this
  omega

/-- Two offsets into a block that does not wrap at the same address are equal. -/
theorem add_inj {b : BitVec 64} {n j j' : Nat} (hnw : NoWrap b n) (hj : j ≤ n) (hj' : j' ≤ n)
    (hn : b.toNat + n < 2 ^ 64 ∨ (j < n ∧ j' < n))
    (h : b + BitVec.ofNat 64 j = b + BitVec.ofNat 64 j') : j = j' := by
  unfold NoWrap at hnw
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- An offset `j ≤ n` into a block at `b ≠ 0` that does not wrap at address `0`: `j = n`. -/
theorem eq_of_add_eq_zero {b : BitVec 64} {n j : Nat} (hb : b ≠ 0) (hnw : NoWrap b n) (hj : j ≤ n)
    (h : b + BitVec.ofNat 64 j = 0) : j = n ∧ b.toNat + n = 2 ^ 64 := by
  have hbt : b.toNat ≠ 0 := fun h' => hb (BitVec.eq_of_toNat_eq (by simpa using h'))
  unfold NoWrap at hnw
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this
  have hb' := b.isLt
  by_cases hj64 : j < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hj64] at this
    have : b.toNat + j = 2 ^ 64 := by
      rcases Nat.lt_or_ge (b.toNat + j) (2 ^ 64) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at this; omega
      · omega
    omega
  · omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

theorem Ctx.slots_len : h.slots.length = O.length := hc.psAt.2.2.2.2.1

/-- **Opening `c`'s `Vec<u8>` at the entry.** -/
theorem Ctx.slot_vec {c : Nat} (hcN : c < O.length) :
    BytesVecAt σ0 m0.dmem (hdrAt h c) (slotOf h c) (O.getD c []) := by
  have hs := hc.slots_len
  have := hc.psAt.2.2.2.2.2.1 c hcN (by omega)
  unfold slotOf hdrAt
  rw [getD_of_lt _ (by omega), getD_of_lt _ hcN]
  simpa [vecSize] using this

theorem Ctx.slot_blocks {c : Nat} (hcN : c < O.length) {b : Region} (hb : b ∈ (slotOf h c).block 1) :
    b ∈ h.blocks := by
  have hs := hc.slots_len
  unfold slotOf at hb
  rw [getD_of_lt _ (by omega)] at hb
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap]
  exact .inr ⟨_, List.getElem_mem (by omega), hb⟩

/-- **A byte of opening `c`**: in its block, one of the state's. -/
theorem Ctx.slot_byte {c j : Nat} (hcN : c < O.length) (hj : j < lenAt O c) :
    ∃ b ∈ (slotOf h c).block 1, b.1 = slotPtr h c ∧ b ∈ h.blocks ∧ NoWrap b.1 b.2 ∧
      lenAt O c ≤ b.2 ∧ b.1 ≠ 0 := by
  have hv := hc.slot_vec hcN
  have hle := hv.1.2.2.2
  have hcap : (slotOf h c).cap ≠ 0 := cap_ne_of_lt (n := j) (by unfold lenAt at hj; omega)
  refine ⟨_, by rw [block_eq hcap]; exact List.mem_singleton_self _, rfl,
    hc.slot_blocks hcN (by rw [block_eq hcap]; exact List.mem_singleton_self _), ?_, ?_, ?_⟩
  · exact hc.blockNw (hc.slot_blocks hcN (by rw [block_eq hcap]; exact List.mem_singleton_self _))
  · unfold lenAt; simpa using hle
  · exact hc.nonNull _ (hc.slot_blocks hcN (by rw [block_eq hcap]; exact List.mem_singleton_self _))

/-- The state's blocks other than the proof's: the openings' and each opening's. -/
def restBlocks (h : PsHeap) : List Region := h.openings.block vecSize ++ h.slots.flatMap (·.block 1)

/-- **The openings' blocks are no source and not the function's own memory.** -/
theorem Ctx.rd_not_src {p : BitVec 64} (hp : InRegions (restBlocks h) p) :
    ¬OwnSrc σ0 h m0 [] p ∧ ¬Ours S m0 p ∧ InRegions h.blocks p := by
  obtain ⟨b, hb, hin⟩ := hp
  have hbB : b ∈ h.blocks := by
    simp only [PsHeap.blocks, List.mem_append]; simp only [restBlocks, List.mem_append] at hb; tauto
  have hnw := hc.blockNw hbB
  have hpw := hc.aparts.2.2.2.2.2.2
  have hlive : b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 := by
    simp only [restBlocks, List.mem_append, List.mem_flatMap] at hb
    rcases hb with hb | ⟨v, hv, hb⟩
    · exact ⟨(hc.psAt.2.2.2.1 b hb).1, (hc.psAt.2.2.2.1 b hb).2.1⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hs := hc.slots_len
      have := (hc.psAt.2.2.2.2.2.1 i (by omega) hi).2.1 b hb
      exact ⟨this.1, this.2.1⟩
  have hnw' := hnw
  unfold NoWrap at hnw'
  rw [inRange_iff hnw'] at hin
  obtain ⟨i, hi, hpi⟩ : ∃ i < b.2, p = b.1 + BitVec.ofNat 64 i := ⟨p.toNat - b.1.toNat, by omega, by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  subst hpi
  refine ⟨?_, hc.block_not_ours hbB hi, ⟨b, hbB, inRange_self_add _ hi (by omega)⟩⟩
  rintro (h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, -⟩)
  · exact hc.rtPre.2.2.1.1 b hlive.1 i hi h1
  · have := hlive.2 i hi
    unfold Unm at h1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this
  · have hap : Apart r.1 r.2 b.1 b.2 := by
      unfold PsHeap.blocks at hpw
      rw [List.append_assoc, List.pairwise_append] at hpw
      exact hpw.2.2 r hr b (by simpa [restBlocks] using hb)
    have hrw := hc.blockNw (by simp [PsHeap.blocks, hr] : r ∈ h.blocks)
    exact apart_not_both hrw hnw hap h1 (inRange_self_add _ hi (by omega))
  · cases hr

/-- **An opening's header is in the openings' block.** -/
theorem Ctx.hdr_in {c i : Nat} (hcN : c < O.length) (hi : i < 24) :
    InRegions (restBlocks h) (hdrAt h c + BitVec.ofNat 64 i) := by
  have hv := hc.psAt.2.2.1
  have hle := hv.2.2.2
  have hcap : h.openings.cap ≠ 0 := cap_ne_of_lt (n := c) (by omega)
  have hb : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
    simp [PsHeap.blocks, block_eq hcap]
  have hnw := hc.blockNw hb
  unfold NoWrap at hnw
  simp only [vecSize] at hnw
  refine ⟨(h.openings.ptr, vecSize * h.openings.cap.toNat),
    by simp [restBlocks, block_eq hcap], ?_⟩
  unfold hdrAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 : 24 * c + i < 24 * h.openings.cap.toNat := by omega
  exact inRange_self_add _ (by simp only [vecSize]; exact h1) (by omega)

/-- An opening's header's address, as `toNat`, and it does not wrap. -/
theorem Ctx.hdr_toNat {c : Nat} (hcN : c < O.length) :
    (hdrAt h c).toNat = h.openings.ptr.toNat + 24 * c ∧ NoWrap (hdrAt h c) 24 := by
  have hv := hc.psAt.2.2.1
  have hle := hv.2.2.2
  have hcap : h.openings.cap ≠ 0 := cap_ne_of_lt (n := c) (by omega)
  have hb : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
    simp [PsHeap.blocks, block_eq hcap]
  have hnw := hc.blockNw hb
  unfold NoWrap at hnw ⊢
  simp only [vecSize] at hnw
  have h1 : 24 * c + 24 ≤ 24 * h.openings.cap.toNat := by omega
  have e : (hdrAt h c).toNat = h.openings.ptr.toNat + 24 * c := by
    unfold hdrAt
    rw [toNat_add_ofNat _ _ (by omega)]
  exact ⟨e, by omega⟩

/-- **An opening's header's words**, in memory that agrees with the entry's on the openings'
blocks. -/
theorem Ctx.hdr_words {d : MachineData} (hr : Rd h m0 d) {c : Nat} (hcN : c < O.length) :
    wordOf d.dmem (hdrAt h c) 8 = (slotOf h c).cap.toNat ∧
      wordOf d.dmem (hdrAt h c + BitVec.ofNat 64 8) 8 = (slotPtr h c).toNat ∧
      wordOf d.dmem (hdrAt h c + BitVec.ofNat 64 16) 8 = lenAt O c := by
  obtain ⟨⟨w0, w8, w16, -⟩, -, -⟩ := hc.slot_vec hcN
  have e : ∀ o, o + 8 ≤ 24 → wordOf d.dmem (hdrAt h c + BitVec.ofNat 64 o) 8 =
      wordOf m0.dmem (hdrAt h c + BitVec.ofNat 64 o) 8 := fun o ho =>
    wordOf_congr fun i hi => by
      rw [add_off]
      exact hr _ (hc.hdr_in hcN (i := o + i) (by omega))
  refine ⟨?_, (e 8 (by omega)).trans w8.2, (e 16 (by omega)).trans w16.2⟩
  have := e 0 (by omega)
  simp only [BitVec.add_zero] at this
  exact this.trans w0.2

/-- **A byte of an opening is in its block.** -/
theorem Ctx.byte_in {c j : Nat} (hcN : c < O.length) (hj : j < lenAt O c) :
    InRegions (restBlocks h) (slotPtr h c + BitVec.ofNat 64 j) := by
  obtain ⟨b, hb, hb1, -, hnw, hle, -⟩ := hc.slot_byte hcN hj
  have hs := hc.slots_len
  refine ⟨b, ?_, ?_⟩
  · simp only [restBlocks, List.mem_append, List.mem_flatMap]
    refine .inr ⟨slotOf h c, ?_, hb⟩
    unfold slotOf
    rw [getD_of_lt _ (by omega)]
    exact List.getElem_mem _
  · rw [← hb1]
    unfold NoWrap at hnw
    exact inRange_self_add _ (by omega) (by omega)

/-- Bytes of the openings' blocks are data memory where memory agrees with the entry's on them. -/
theorem Ctx.rest_mapped {d : MachineData} (hr : Rd h m0 d) {p : BitVec 64}
    (hp : InRegions (restBlocks h) p) : (d.dmem.get? p).isSome := by
  rw [hr p hp]
  have := (hc.rd_not_src hp).1
  unfold OwnSrc Unm at this
  cases h0 : m0.dmem.get? p with
  | none => exact absurd (.inr (.inl (by rw [h0]; rfl))) this
  | some _ => rfl

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
