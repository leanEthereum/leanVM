module

public import NativeRustcVm.Whir.Rep
public import NativeRustcVm.Transcript.Update
public import NativeRustcVm.MemLemmas
public meta import NativeRustcVm.Transcript.Merkle
public meta import NativeRustcVm.Whir.Rep

/-!
# WHIR's state across changes (x86-64)

Memory agreeing with an earlier one on an area's bytes but at the offsets `W`
(`NativeRustcVm.Transcript.Agree`) keeps a representation over bytes outside `W`
(`bytesAt_of_agree`, `bufEWAt_of_agree`, `gluedAt_of_agree`, each from `agree_sub`).
`WhirStateAt.fold` appends a plain sumcheck's challenges; `WhirStateAt.glue`
commits the pending record. Both preserve the parts of the state they do not write.
-/

namespace NativeRustcVmX64.Whir

open NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (WordAt EWAt EWsAt BufEWAt BufWordsAt)
open NativeRustcVm.Transcript (off off_off off_zero Agree)

public section

variable {d d' : Mem 64}

/-- Part of an agreement: the `k` bytes at `o`, none written. -/
theorem agree_sub {a : BitVec 64} {n o k : Nat} {W : Nat → Prop} (h : Agree d d' a n W)
    (hle : o + k ≤ n) (hW : ∀ i < k, ¬ W (o + i)) : Agree d d' (off a o) k (fun _ ↦ False) :=
  fun j hj _ ↦ by rw [off_off]; exact h (o + j) (by omega) (hW j hj)

theorem bytesAt_of_agree {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : Agree d d' a n (fun _ ↦ False)) (hle : bs.length ≤ n) (hb : NativeRustcVm.BytesAt d a bs) :
    NativeRustcVm.BytesAt d' a bs :=
  fun i hi ↦ (h i (by omega) id).trans (hb i hi)

theorem wordAt_of_agree {a : BitVec 64} {n : Nat} {w : UInt64}
    (h : Agree d d' a n (fun _ ↦ False)) (hle : 8 ≤ n) (hb : WordAt d a w) : WordAt d' a w :=
  bytesAt_of_agree (bs := NativeRustcVm.wordBytes w) h
    (by rw [NativeRustcVm.length_wordBytes]; exact hle) hb

theorem ewAt_of_agree {a : BitVec 64} {n : Nat} {x : EW}
    (h : Agree d d' a n (fun _ ↦ False)) (hle : 24 ≤ n) (hb : EWAt d a x) : EWAt d' a x :=
  bytesAt_of_agree (bs := NativeRustcVm.ewBytes x) h
    (by rw [NativeRustcVm.length_ewBytes]; exact hle) hb

theorem bufEWAt_of_agree {a : BitVec 64} {n N : Nat} {xs : List EW}
    (h : Agree d d' a n (fun _ ↦ False)) (hle : 8 + 24 * N ≤ n) (hb : BufEWAt d a N xs) :
    BufEWAt d' a N xs := by
  obtain ⟨hl, hw, he⟩ := hb
  refine ⟨hl, wordAt_of_agree h (by omega) hw, ?_⟩
  have h8 : Agree d d' (off a 8) (24 * N) (fun _ ↦ False) := agree_sub h (by omega) fun _ _ ↦ id
  exact bytesAt_of_agree (bs := xs.flatMap NativeRustcVm.ewBytes) h8
    (by rw [NativeRustcVm.length_ewsBytes]; omega) he

theorem bufWordsAt_of_agree {a : BitVec 64} {n N : Nat} {xs : List UInt64}
    (h : Agree d d' a n (fun _ ↦ False)) (hle : 8 + 8 * N ≤ n) (hb : BufWordsAt d a N xs) :
    BufWordsAt d' a N xs := by
  obtain ⟨hl, hw, he⟩ := hb
  refine ⟨hl, wordAt_of_agree h (by omega) hw, ?_⟩
  have h8 : Agree d d' (off a 8) (8 * N) (fun _ ↦ False) := agree_sub h (by omega) fun _ _ ↦ id
  exact bytesAt_of_agree (bs := xs.flatMap NativeRustcVm.wordBytes) h8
    (by rw [NativeRustcVm.length_wordsBytes]; omega) he

/-- The two glued weights share one record, whose fields are preserved together. -/
theorem gluedAt_of_agree {q : BitVec 64} {g : GluedClaimW}
    (h : Agree d d' q gluedBytes (fun _ ↦ False)) (hg : GluedAt d q g) : GluedAt d' q g := by
  have hs : ∀ o k, o + k ≤ gluedBytes → Agree d d' (off q o) k (fun _ ↦ False) :=
    fun o k hle ↦ agree_sub h hle fun _ _ ↦ id
  obtain ⟨hl, hf, h24, hp, hqs⟩ := hg
  exact ⟨ewAt_of_agree h (by native_decide) hl, hf, wordAt_of_agree (hs 24 8 (by native_decide)) le_rfl h24,
    bufEWAt_of_agree (hs 32 728 (by native_decide)) (by native_decide) hp,
    bufWordsAt_of_agree (hs 760 queryBufBytes (by native_decide)) (by native_decide) hqs⟩

variable {p : BitVec 64} {w : WhirStateW}

private theorem record_end {i : Nat} (hi : i < gluedCap) :
    gluedOff + 8 + gluedBytes * i + gluedBytes ≤ stateBytes := by
  rw [stateBytes_eq]
  simp only [gluedCap, gluedBytes] at hi ⊢
  omega

private theorem old_glued {W : Nat → Prop} (h : WhirStateAt d p w)
    (hA : Agree d d' p stateBytes W)
    (hkeep : ∀ j, gluedOff + 8 ≤ j → j < gluedOff + 8 + gluedBytes * w.glued.size → ¬ W j)
    (i : Nat) (hi : i < w.glued.size) :
    GluedAt d' (off p (gluedOff + 8 + gluedBytes * i)) w.glued[i] := by
  have hb : i < gluedCap := hi.trans_le h.glued_le
  refine gluedAt_of_agree (agree_sub hA (record_end hb) ?_) (h.glued i hi)
  intro j hj
  apply hkeep <;> unfold gluedBytes at hj ⊢ <;> omega

/-- The entire state is kept when no byte in it changes. -/
theorem WhirStateAt.agree (h : WhirStateAt d p w)
    (hA : Agree d d' p stateBytes (fun _ ↦ False)) : WhirStateAt d' p w where
  claim := ewAt_of_agree hA (by native_decide) h.claim
  alphas := bufEWAt_of_agree (agree_sub hA (o := alphasOff) (k := 728) (by native_decide) fun _ _ ↦ id)
    (by native_decide) h.alphas
  glued_le := h.glued_le
  glued_len := wordAt_of_agree (agree_sub hA (o := gluedOff) (k := 8) (by native_decide) fun _ _ ↦ id)
    le_rfl h.glued_len
  glued := old_glued h hA fun _ _ _ ↦ id

/-- The claim, alpha count, and newly appended challenge slots may change during a fold. -/
@[expose] def foldWrites (w : WhirStateW) (n i : Nat) : Prop :=
  i < 32 ∨ (32 + 24 * w.alphas.size ≤ i ∧ i < 32 + 24 * (w.alphas.size + n))

/-- The sumcheck updates the claim and appends its challenges, leaving the glued claims intact. -/
theorem WhirStateAt.fold (h : WhirStateAt d p w) {c : EW} {xs : Array EW}
    (hl : w.alphas.size + xs.size ≤ stackCap)
    (hA : Agree d d' p stateBytes (foldWrites w xs.size))
    (hc : EWAt d' p c)
    (hn : WordAt d' (off p alphasOff) (w.alphas.size + xs.size).toUInt64)
    (hx : EWsAt d' (off p (32 + 24 * w.alphas.size)) xs.toList) :
    WhirStateAt d' p { w with claim := c, alphas := w.alphas ++ xs } := by
  refine ⟨hc, ⟨by simpa using hl, by simpa using hn, ?_⟩, h.glued_le, ?_, ?_⟩
  · have hbase : off p alphasOff + 8#64 = off p 32 := off_off p 24 8
    have he := h.alphas.2.2
    rw [hbase] at he ⊢
    rw [Array.toList_append, NativeRustcVm.ewsAt_append_iff]
    refine ⟨bytesAt_of_agree (agree_sub hA (o := 32) (k := 24 * w.alphas.size) ?_ ?_) ?_ he, ?_⟩
    · simp only [stateBytes, stackCap] at hl ⊢
      omega
    · intro j hj
      unfold foldWrites
      omega
    · rw [NativeRustcVm.length_ewsBytes]; simp
    · rw [NativeRustcVm.Transcript.off_add, Array.length_toList]
      exact hx
  · apply wordAt_of_agree (agree_sub hA (o := gluedOff) (k := 8) (by native_decide) ?_) le_rfl h.glued_len
    intro j hj
    simp only [foldWrites, gluedOff, stackCap] at hl ⊢
    omega
  · apply old_glued h hA
    intro j hj _
    simp only [foldWrites, gluedOff, stackCap] at hl hj ⊢
    omega

/-- The claim, glue count, and pending record's header (λ and the shared suffix position)
are the only writes of a glue call. -/
@[expose] def glueWrites (w : WhirStateW) (i : Nat) : Prop :=
  i < 24 ∨ (gluedOff ≤ i ∧ i < gluedOff + 8) ∨
    (gluedOff + 8 + gluedBytes * w.glued.size ≤ i ∧ i < gluedOff + 40 + gluedBytes * w.glued.size)

/-- Both glued claims are installed together, without changing earlier records or challenges. -/
theorem WhirStateAt.glue (h : WhirStateAt d p w) (hroom : w.glued.size < gluedCap)
    {c : EW} {g : GluedClaimW} (hA : Agree d d' p stateBytes (glueWrites w))
    (hc : EWAt d' p c) (hn : WordAt d' (off p gluedOff) (w.glued.size + 1).toUInt64)
    (hg : GluedAt d' (off p (gluedOff + 8 + gluedBytes * w.glued.size)) g) :
    WhirStateAt d' p { w with claim := c, glued := w.glued.push g } := by
  refine ⟨hc, ?_, by simpa using Nat.succ_le_of_lt hroom, by simpa using hn, ?_⟩
  · apply bufEWAt_of_agree (agree_sub hA (o := alphasOff) (k := 728) (by native_decide) ?_)
      (by native_decide) h.alphas
    intro j hj
    unfold glueWrites alphasOff gluedOff gluedBytes
    omega
  · intro i hi
    change GluedAt d' (off p (gluedOff + 8 + gluedBytes * i)) ((w.glued.push g)[i]'hi)
    rw [Array.getElem_push]
    split
    · rename_i hlt
      refine old_glued h hA (fun j hj hj' ↦ ?_) i hlt
      simp only [glueWrites, gluedOff, gluedBytes] at hj hj' ⊢
      omega
    · have he : i = w.glued.size := by simp at hi; omega
      rw [he]
      exact hg

end

end NativeRustcVmX64.Whir
