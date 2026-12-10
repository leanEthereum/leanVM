module

public import NativeVm.Entry.Data
public import NativeVm.Transcript.Mem
public import NativeRustcVm.Mem

/-!
# The rustc verifier's caller-supplied memory

`leanvm_verify(ctx)` (`lib.rs`) reads ten context words (`ContextAt`): the proof's address and
byte count, the prepared program's address and word count, the public input's four words, the
working area's address and word count. The caller's contract (`EntryPre`) is the context and the
areas readable, each area apart from the context, the working area apart from the proof and the
program, and none wrapping around the address space. The verifier itself checks the counts
(`CountsOk`) and the areas' addresses (`AreasOk`), and returns `0` unless they hold; on the path
where they hold, the contract narrows to the words it may use (`CheckedEntryPre`,
`EntryPre.checked`).
-/

@[expose] public section

namespace NativeVm.Entry

open NativeRustcVm (wordView BytesAt NoWrap Apart)
open NativeVm.Transcript (wd Fits Disj)

/-- The caller's areas: the proof bytes', the prepared program's and the working area's
addresses, and the working area's word count. -/
structure Areas where
  proof : UInt64
  program : UInt64
  work : UInt64
  workCount : UInt64

/-- The ten context words. -/
structure ContextAt (mem : Mem 64) (ctx : UInt64) (a : Areas) (bytes : List UInt8)
    (words : List UInt64) (pub : Vector UInt64 4) : Prop where
  ctxSome : ∀ k < ctxWords, (wordView mem (wd ctx k)).isSome
  proofPtr : wordView mem (wd ctx 0) = some a.proof
  proofLen : wordView mem (wd ctx 1) = some bytes.length.toUInt64
  programPtr : wordView mem (wd ctx 2) = some a.program
  programLen : wordView mem (wd ctx 3) = some words.length.toUInt64
  pubWords : ∀ i (h : i < 4), wordView mem (wd ctx (4 + i)) = some pub[i]
  workPtr : wordView mem (wd ctx 8) = some a.work
  workCount : wordView mem (wd ctx 9) = some a.workCount
  L64 : bytes.length < 2 ^ 64
  n64 : words.length < 2 ^ 64
  fitCtx : Fits ctx ctxWords
  ctxAligned : ctx.toNat % 8 = 0
  ctxNonzero : ctx ≠ 0

/-- The size checks `leanvm_verify` performs, not caller obligations: the proof's bytes and the
program's words below `2^32`, the working area at least `workWords`. -/
def CountsOk (a : Areas) (L n : Nat) : Prop :=
  L < 2 ^ 32 ∧ n < 2 ^ 32 ∧ workWords ≤ a.workCount.toNat

/-- The address checks `leanvm_verify` performs, not caller obligations: the working area and the
program nonzero and 8-byte aligned, the proof nonzero unless empty. -/
def AreasOk (a : Areas) (L : Nat) : Prop :=
  a.work ≠ 0 ∧ a.work.toNat % 8 = 0 ∧ a.program ≠ 0 ∧ a.program.toNat % 8 = 0 ∧
    (0 < L → a.proof ≠ 0)

/-- The Rust safety contract: the proof's bytes, the program's words, the working area readable
over its count, apart from the context and from the inputs. -/
structure EntryPre (mem : Mem 64) (ctx : UInt64) (a : Areas) (bytes : List UInt8)
    (words : List UInt64) (pub : Vector UInt64 4) : Prop
    extends ContextAt mem ctx a bytes words pub where
  proofBytes : BytesAt mem a.proof.toBitVec bytes
  programWords : ∀ i (h : i < words.length), wordView mem (wd a.program i) = some words[i]
  workSome : ∀ k < a.workCount.toNat, (wordView mem (wd a.work k)).isSome
  fitProof : NoWrap a.proof.toBitVec bytes.length
  fitProgram : Fits a.program words.length
  fitWork : Fits a.work a.workCount.toNat
  disjCtxProof : 0 < bytes.length → Apart ctx.toBitVec (8 * ctxWords) a.proof.toBitVec bytes.length
  disjCtxProgram : 0 < words.length → Disj ctx ctxWords a.program words.length
  disjCtxWork : 0 < a.workCount.toNat → Disj ctx ctxWords a.work a.workCount.toNat
  disjProofWork : 0 < bytes.length → 0 < a.workCount.toNat →
    Apart a.proof.toBitVec bytes.length a.work.toBitVec (8 * a.workCount.toNat)
  disjProgramWork : 0 < words.length → 0 < a.workCount.toNat →
    Disj a.program words.length a.work a.workCount.toNat

/-- The successful-check path's memory, narrowed to the words it may use. -/
structure CheckedEntryPre (mem : Mem 64) (ctx : UInt64) (a : Areas) (bytes : List UInt8)
    (words : List UInt64) (pub : Vector UInt64 4) : Prop
    extends ContextAt mem ctx a bytes words pub where
  workLen : ∃ v, wordView mem (wd ctx 9) = some v ∧ workWords ≤ v.toNat
  proofBytes : BytesAt mem a.proof.toBitVec bytes
  programWords : ∀ i (h : i < words.length), wordView mem (wd a.program i) = some words[i]
  workSome : ∀ k < workWords, (wordView mem (wd a.work k)).isSome
  L32 : bytes.length < 2 ^ 32
  n32 : words.length < 2 ^ 32
  areas : AreasOk a bytes.length
  fitProof : NoWrap a.proof.toBitVec bytes.length
  fitProgram : Fits a.program words.length
  fitWork : Fits a.work workWords
  disjCtxProof : 0 < bytes.length → Apart ctx.toBitVec (8 * ctxWords) a.proof.toBitVec bytes.length
  disjCtxProgram : 0 < words.length → Disj ctx ctxWords a.program words.length
  disjCtxWork : Disj ctx ctxWords a.work workWords
  disjProofWork : 0 < bytes.length →
    Apart a.proof.toBitVec bytes.length a.work.toBitVec (8 * workWords)
  disjProgramWork : 0 < words.length → Disj a.program words.length a.work workWords

theorem EntryPre.checked {mem : Mem 64} {ctx : UInt64} {a : Areas} {bytes : List UInt8}
    {words : List UInt64} {pub : Vector UInt64 4} (h : EntryPre mem ctx a bytes words pub)
    (hc : CountsOk a bytes.length words.length) (ha : AreasOk a bytes.length) :
    CheckedEntryPre mem ctx a bytes words pub := by
  obtain ⟨hL, hn, hw⟩ := hc
  have hwpos : 0 < a.workCount.toNat := by
    have : 0 < workWords := by rw [workWords_val]; omega
    omega
  refine ⟨h.toContextAt, ⟨a.workCount, h.workCount, hw⟩, h.proofBytes, h.programWords,
    (fun k hk ↦ h.workSome k (by omega)), hL, hn, ha, h.fitProof, h.fitProgram, ?_,
    h.disjCtxProof, h.disjCtxProgram, ?_, ?_, ?_⟩
  all_goals
    try intro hpos
    have hfw := h.fitWork
    have hcw := h.disjCtxWork hwpos
    have hpw := fun hp ↦ h.disjProofWork hp hwpos
    have hgw := fun hp ↦ h.disjProgramWork hp hwpos
    unfold Fits Disj Apart at *
    omega

end NativeVm.Entry
