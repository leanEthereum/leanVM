/-
  LeanVM.Guest.HonestFree

  The honest pushes on the streams of the `KECCAK` hinted values are two words each.
-/

module

public import LeanVM.Guest.Hints
public import LeanVM.Guest.EndExecYAdv

/-!
# The hinted values' pushes

`honestPushes_free`: every honest push on a stream of `freeStreams` is two words, a value's cells
(`valueCells`) or a counter's (`sp_ctr`). The other pushes are on other streams (`NoFree`); the
signatures' hints put the values (`FreeTwo`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest LeanVM.Guest.Hints

@[expose] public section

/-- No push of `l` is on a stream of `freeStreams`. -/
def NoFree (l : List (String × Entry)) : Prop := ∀ q ∈ l, freeStreams.contains q.1 = false

/-- Every push of `l` on a stream of `freeStreams` is two words. -/
def FreeTwo (l : List (String × Entry)) : Prop := ∀ q ∈ l, freeStreams.contains q.1 = true → q.2.length = 2

variable {l l' : List (String × Entry)}

theorem NoFree.freeTwo (h : NoFree l) : FreeTwo l := fun q hq h' => by rw [h q hq] at h'; cases h'

theorem NoFree.append (h : NoFree l) (h' : NoFree l') : NoFree (l ++ l') := fun q hq => by
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · exact h' q hq

theorem FreeTwo.append (h : FreeTwo l) (h' : FreeTwo l') : FreeTwo (l ++ l') := fun q hq => by
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · exact h' q hq

theorem NoFree.flatMap {α : Type} {f : α → List (String × Entry)} {xs : List α} (h : ∀ x ∈ xs, NoFree (f x)) :
    NoFree (xs.flatMap f) := fun q hq => by
  obtain ⟨x, hx, hq⟩ := List.mem_flatMap.mp hq
  exact h x hx q hq

theorem FreeTwo.flatMap {α : Type} {f : α → List (String × Entry)} {xs : List α} (h : ∀ x ∈ xs, FreeTwo (f x)) :
    FreeTwo (xs.flatMap f) := fun q hq => by
  obtain ⟨x, hx, hq⟩ := List.mem_flatMap.mp hq
  exact h x hx q hq

theorem nf {n : String} {e : Entry} (h : freeStreams.contains n = false) : freeStreams.contains (n, e).1 = false := h

theorem not_free {n : String} {e : Entry} (h : freeStreams.contains n = false)
    (h' : freeStreams.contains (n, e).1 = true) : False := by rw [nf h] at h'; cases h'

theorem NoFree.cons {n : String} {e : Entry} (h : freeStreams.contains n = false) (hl : NoFree l) :
    NoFree ((n, e) :: l) := fun q hq => by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact hl q hq

theorem FreeTwo.cons {n : String} {e : Entry} (h : freeStreams.contains n = false) (hl : FreeTwo l) :
    FreeTwo ((n, e) :: l) := fun q hq hf => by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact (not_free h hf).elim
  · exact hl q hq hf

theorem cellsOfBytes_length (b : List UInt8) : (cellsOfBytes b).length = b.length / 16 := by
  simp [cellsOfBytes, Prover.cellsOfBytes]

theorem valueCells_length (v : HashSig.Digest) : (valueCells v).length = 2 := by
  simp [valueCells, Prover.valueCells, Prover.cellsOfBytes, HashSig.littleEndianBytes]

theorem listPushes_noFree {item : String} (hi : freeStreams.contains item = false) (es : List Entry) :
    NoFree (listPushes item es) := by
  intro q hq
  simp only [listPushes, Prover.listPushes, List.mem_append, List.mem_map] at hq
  rcases hq with hq | ⟨e, -, rfl⟩
  · split at hq
    · cases hq
    · rw [List.mem_singleton] at hq; subst hq; exact nf (by decide)
  · exact hi

theorem childSlotPushes_noFree (os : List ℕ) : NoFree (childSlotPushes os) := by
  intro q hq
  simp only [childSlotPushes, Prover.childSlotPushes] at hq
  split at hq
  · cases hq
  · simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact nf (by decide)
    split at hq <;> simp only [List.mem_cons, List.mem_map] at hq <;>
      rcases hq with rfl | ⟨_, -, rfl⟩ <;> exact nf (by decide)

theorem batchPushes_noFree (h : BatchingHints) : NoFree (batchPushes h) := by
  intro q hq
  simp only [batchPushes, Prover.batchPushes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact nf (by decide)

theorem daHints_noFree (c : DaClaim) (w : Da.MatrixWitness) : NoFree (daHints c w) := by
  intro q hq
  simp only [daHints, Prover.daHints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hq
  rcases hq with (rfl | rfl) | ⟨_, -, _, -, rfl⟩ <;> exact nf (by decide)

theorem positionPushes_noFree (first : Bool) (zeros pathDepth : ℕ) (before : Option ℕ)
    (p : Opening × ℕ × List ℕ) : NoFree (positionPushes first zeros pathDepth before p) := by
  intro q hq
  simp only [positionPushes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hq
  rcases hq with ((rfl | rfl) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> exact nf (by decide)

theorem levelHintsAt_noFree (first : Bool) (zeros depth count : ℕ) (phase : List Opening) :
    NoFree (levelHintsAt first zeros depth count phase) := by
  unfold levelHintsAt
  refine fun q hq => ?_
  simp only [List.cons_append, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact nf (by decide)
  rcases List.mem_append.mp hq with hq | hq
  · exact NoFree.flatMap (fun p _ => positionPushes_noFree _ _ _ _ _) q hq
  · simp only [capPushes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact nf (by decide)

theorem merkleHints_noFree : ∀ (first : Bool) (zeros : ℕ) (os : List (List Opening)),
    NoFree (merkleHints first zeros os)
  | _, _, [] => fun _ h => by cases h
  | first, zeros, o :: os => by
    unfold merkleHints
    exact (levelHintsAt_noFree _ _ _ _ _).append (merkleHints_noFree false 0 os)

theorem childHints_noFree (bytecode : List K) (iv : Digest256) (c : Child) :
    NoFree (childHints bytecode iv c) := by
  unfold childHints
  split
  · refine NoFree.append (fun q hq => ?_) (merkleHints_noFree _ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact nf (by decide)
  · exact fun _ h => by cases h

theorem xmssHints_freeTwo (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (σ : LeanXmss.SignatureFields) :
    FreeTwo (xmssHints pk m σ) := by
  unfold Prover.xmssHints
  dsimp only
  refine FreeTwo.append (FreeTwo.append (fun q hq hf => ?_) (fun q hq _ => ?_)) (fun q hq _ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
    · exact valueCells_length _
    · exact (not_free (by decide) hf).elim
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact valueCells_length _
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact valueCells_length _

theorem sphincsLayer_freeTwo (pS : HashSig.PublicParameter) (idx : Sphincs.Index) (σ : Sphincs.SignatureFields)
    (layer : Sphincs.Layer) (d : HashSig.Digest) : FreeTwo (sphincsLayer pS idx σ layer d).1 := by
  unfold Prover.sphincsLayer
  dsimp only
  refine FreeTwo.append (FreeTwo.append (fun q hq hf => ?_) (fun q hq _ => ?_)) (fun q hq _ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp [Prover.cellsOfBytes, HashSig.bigEndianBytes]
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact valueCells_length _
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact valueCells_length _

/-- A walk of layers keeps its pushes' free entries two words, each layer's being. -/
theorem foldl_freeTwo {β γ : Type} (g : β → γ → List (String × Entry) × γ) (hg : ∀ b c, FreeTwo (g b c).1) :
    ∀ (bs : List β) (acc : List (String × Entry) × γ), FreeTwo acc.1 →
      FreeTwo (bs.foldl (fun acc b => ((acc.1 ++ (g b acc.2).1), (g b acc.2).2)) acc).1
  | [], _, h => h
  | b :: bs, acc, h => foldl_freeTwo g hg bs _ (h.append (hg b acc.2))

theorem sphincsHints_freeTwo (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (σ : Sphincs.SignatureFields) :
    FreeTwo (sphincsHints pk m σ) := by
  unfold Prover.sphincsHints
  dsimp only
  refine FreeTwo.append (FreeTwo.append (FreeTwo.append (NoFree.freeTwo fun q hq => ?_) ?_)
    (NoFree.freeTwo fun q hq => ?_)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nf (by decide)
  · refine FreeTwo.flatMap fun c _ q hq _ => ?_
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨_, -, rfl⟩
    · exact valueCells_length _
    · exact valueCells_length _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact nf (by decide)
  · exact foldl_freeTwo _ (fun b c => sphincsLayer_freeTwo _ _ _ b c) _ _ (fun _ h => by cases h)

/-- **Every honest push on a stream of `freeStreams` is two words.** -/
theorem honestPushes_free (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    FreeTwo (honestPushes bytecode iv s w) := by
  unfold honestPushes
  refine FreeTwo.append (FreeTwo.append (FreeTwo.append (FreeTwo.append (FreeTwo.append (FreeTwo.append
    (FreeTwo.append (FreeTwo.append (FreeTwo.append (NoFree.freeTwo ?_) (listPushes_noFree (by decide) _).freeTwo)
    (listPushes_noFree (by decide) _).freeTwo) (NoFree.freeTwo ?_)) ?_) ?_) ?_) ?_) ?_) (NoFree.freeTwo ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact nf (by decide)
  · intro q hq
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact nf (by decide)
  · exact FreeTwo.flatMap fun ⟨_, _⟩ _ => FreeTwo.cons (by decide) (xmssHints_freeTwo _ _ _)
  · exact FreeTwo.flatMap fun ⟨_, _⟩ _ => FreeTwo.cons (by decide) (sphincsHints_freeTwo _ _ _)
  · refine NoFree.freeTwo (NoFree.flatMap fun ⟨⟨_, _⟩, _⟩ _ => ?_)
    refine NoFree.append (NoFree.append (NoFree.append (NoFree.cons (by decide) (childSlotPushes_noFree _))
      (childSlotPushes_noFree _)) (fun q hq => ?_)) (childHints_noFree _ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact nf (by decide)
  · split
    · exact NoFree.freeTwo fun q hq => by rw [List.mem_singleton.mp hq]; exact nf (by decide)
    · exact (batchPushes_noFree _).freeTwo
  · cases w.daMatrix with
    | none => exact fun _ h => by cases h
    | some c => exact (daHints_noFree _ _).freeTwo
  · intro q hq
    rw [List.mem_singleton.mp hq]; exact nf (by decide)

end

end LeanVM.Guest.EndExec
