module

public import LeanVM.Cost.DecoderSize
public import LeanVM.Machine.Simulate
import LeanVM.Machine.Encode

/-!
# The translated guest decoder program: covered, and its size, by evaluation

A firewall, as `Cost/DecoderSize.lean`: the kernel evaluations over the compiled guest decoder, in
a module of their own. The translation covers it (`decoderProgram_supported`), and its
translation's size is the program's, what its bodies' translations add and the helpers' and
dispatchers' (`size_translate`); the frame cells' packed literal keeps its size.

The kernel never reads the frame cells' literal: the program's entries are its bodies and literal
`0`s (`mem_toList_ofList`), the literal's body is covered as any table of numbers is
(`supported_natArrays`), and the other bodies by evaluation, reading the literal's index alone, as
`otherBodiesSize`.
-/

namespace LeanVM.Machine

open LeanVM.Cost LeanVM.Cost.Decoder

public section

/-- An entry of a program built by `MachineProgram.ofList`: one of its bodies or the literal `0`. -/
theorem mem_toList_ofList {l : List (ℕ × Cost.Term)} {t : Cost.Term}
    (h : t ∈ (MachineProgram.ofList l).toList) : t = .literal (.nat 0) ∨ ∃ p ∈ l, p.2 = t := by
  have key : ∀ (l' : List (ℕ × Cost.Term)) (A : MachineProgram), (∀ p ∈ l', p ∈ l) →
      (∀ u ∈ A, u = .literal (.nat 0) ∨ ∃ p ∈ l, p.2 = u) →
      ∀ u ∈ l'.foldl (fun P p ↦ P.setIfInBounds p.1 p.2) A,
        u = .literal (.nat 0) ∨ ∃ p ∈ l, p.2 = u := by
    intro l'
    induction l' with
    | nil => intro A _ hA; exact hA
    | cons q l' ih =>
      intro A hl hA
      refine ih _ (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) fun u hu ↦ ?_
      rcases Array.mem_or_eq_of_mem_setIfInBounds hu with hu | rfl
      · exact hA u hu
      · exact Or.inr ⟨q, hl q List.mem_cons_self, rfl⟩
  exact key l _ (fun _ hp ↦ hp) (fun u hu ↦ Or.inl (Array.mem_replicate.1 hu).2) t
    (Array.mem_toList_iff.1 h)

/-- A table of numbers' literal is covered. Stated for any table: on the guest's, a ground term,
`simp` would evaluate it. -/
theorem supported_natArrays (L : List (List ℕ)) :
    supported (.literal (MachineValue.array
      (L.map fun r ↦ MachineValue.array (r.map encodeValue).toArray).toArray)) = true := by
  show closureFree _ = true
  simp only [closureFree_array, List.mem_toArray, List.mem_map]
  rintro _ ⟨r, -, rfl⟩
  simp only [closureFree_array, List.mem_toArray, List.mem_map]
  rintro _ ⟨x, -, rfl⟩
  rfl

/-- The bodies but the frame cells' literal are covered (reading the literal's index alone). -/
theorem decoderProgram_otherBodies_supported :
    ((decoderProgramBodiesOf decTopC.costIdx decTopC.costDeps).filter
        fun p ↦ !(p.1 == guestLocsTableC.costIdx)).all (fun p ↦ supported p.2) = true := by
  decide +kernel

theorem decoderProgram_supported : Supported compiledGuestWitnessDecoder := by
  unfold Supported compiledGuestWitnessDecoder decoderProgramOf
  rw [List.all_eq_true]
  intro t ht
  rcases mem_toList_ofList ht with rfl | ⟨p, hp, rfl⟩
  · rfl
  cases hi : p.1 == guestLocsTableC.costIdx
  · exact List.all_eq_true.1 decoderProgram_otherBodies_supported p
      (List.mem_filter.2 ⟨hp, by rw [hi]; rfl⟩)
  · have h : p ∈ (decoderProgramBodiesOf decTopC.costIdx decTopC.costDeps).filter
        (fun p ↦ p.1 == guestLocsTableC.costIdx) := List.mem_filter.2 ⟨hp, hi⟩
    rw [decoderProgramBodies_filter_locs, List.mem_singleton] at h
    have hb : guestLocsTableC.costBody = Cost.Term.literal (MachineValue.array
        (guestLanesList.map fun r ↦ MachineValue.array (r.map encodeValue).toArray).toArray) :=
      rfl
    rw [h, hb]
    exact supported_natArrays _

theorem decoderProgram_extraSize :
    (compiledGuestWitnessDecoder.toList.map extraSize).sum = 1436 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The dispatchers' size (the kernel recurses deeply through the layout's `dedup`). -/
theorem decoderProgram_dispatchSize :
    ((Layout.ofProgram compiledGuestWitnessDecoder).arities.map fun n ↦
      ((Layout.ofProgram compiledGuestWitnessDecoder).keys.map fun k ↦ k.2 + n + 1).sum + 2).sum =
      1957 := by
  decide +kernel

/-- **The translated guest decoder's size**: at most `239963`. -/
theorem translate_decoderProgram_size_le :
    (translate compiledGuestWitnessDecoder).size ≤ 239963 := by
  have h := size_translate compiledGuestWitnessDecoder
  have h1 := decoderProgram_extraSize
  have h2 := decoderProgram_dispatchSize
  have h3 := decoderProgram_size_le
  omega

/-- **The guest decoder's program**: the compiled guest decoder, translated. -/
@[expose] def guestWitnessDecoderProgram : Program := translate compiledGuestWitnessDecoder

/-- **The program's size is within `guestWitnessDecoderSizeBound`.** -/
theorem guestWitnessDecoderProgram_size_le :
    guestWitnessDecoderProgram.size ≤ LeanVM.Node.guestWitnessDecoderSizeBound :=
  translate_decoderProgram_size_le.trans (by decide)

end

end LeanVM.Machine
