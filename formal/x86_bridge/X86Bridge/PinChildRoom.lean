module

public import X86Bridge.PinChildRoomH
public import X86Bridge.PinChild

/-!
# C0p: a machine holding an accepted child's values (`Pin.ChildRoom`)

`childRoom`: for a child `childOf` accepts whose siblings are 32 bytes, `roomM (lay ..)` (the image loaded, the values
written from `2 ^ 42`, `EndGate`'s input address) holds its values at slot 0. The layout fits (`fits_of`) by
`childOf_sizes`: the stream within `STREAM_CAP`, at most six phases of at most 256 paths, 128 leaf words and 64
siblings each.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (ProofV)
open X86.Pilot.FvPModel (proofV ProofW)
open X86Bridge.Wit (eV SibsW)

theorem phK_mem (pv : ProofV) (k : ℕ) : phK pv k = [] ∨ phK pv k ∈ pv.phases := by
  unfold phK
  rw [List.getD_eq_getElem?_getD]
  cases h : pv.phases[k]? with
  | none => exact .inl rfl
  | some ph => exact .inr (List.mem_of_getElem? h)

theorem pthK_mem (pv : ProofV) (k j : ℕ) :
    pthK pv k j = ⟨0, [], []⟩ ∨ ∃ ph ∈ pv.phases, pthK pv k j ∈ ph := by
  unfold pthK
  rw [List.getD_eq_getElem?_getD]
  cases h : (phK pv k)[j]? with
  | none => exact .inl rfl
  | some p =>
    rcases phK_mem pv k with e | e
    · rw [e] at h
      simp at h
    · exact .inr ⟨_, e, List.mem_of_getElem? h⟩

/-- **The layout fits a proof `childOf` accepts.** -/
theorem fits_of {q : ProofW} (hsib : SibsW (proofV q))
    (hst : (EndDecode.proofOf q).toProof.proof.stream.length ≤ 8192)
    (hn : (EndDecode.proofOf q).toProof.proof.openings.length ≤ 6)
    (hb : ∀ ph ∈ (EndDecode.proofOf q).toProof.proof.openings, PhB ph) : Fits (proofV q) := by
  have hb' : ∀ ph' ∈ q.openings, PhB (ph'.map fun p => (EndDecode.pathOf p).toOpening) := fun ph' h' =>
    hb _ (by
      simp only [Decode.ProofW.toProof, EndDecode.proofOf, List.map_map, List.mem_map]
      exact ⟨ph', h', by simp [Function.comp_def]⟩)
  have hph : ∀ ph ∈ (proofV q).phases, ph.length ≤ 256 ∧
      ∀ p ∈ ph, p.leaf.length ≤ 128 ∧ p.sibs.length ≤ 64 ∧ p.idx < 2 ^ 64 := by
    intro ph h
    obtain ⟨ph', h', rfl⟩ := List.mem_map.mp h
    obtain ⟨l1, l2⟩ := hb' ph' h'
    refine ⟨by simpa using l1, fun p hp => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨e1, e2⟩ := l2 _ (List.mem_map_of_mem hp')
    simp only [Decode.PathW.toOpening, EndDecode.pathOf, List.length_map] at e1 e2
    exact ⟨e1, e2, BitVec.isLt _⟩
  have hdef : ∀ k j, pthK (proofV q) k j = ⟨0, [], []⟩ ∨
      ((pthK (proofV q) k j).leaf.length ≤ 128 ∧ (pthK (proofV q) k j).sibs.length ≤ 64 ∧
        (pthK (proofV q) k j).idx < 2 ^ 64 ∧ ∀ s ∈ (pthK (proofV q) k j).sibs, s.length = 32) := fun k j => by
    rcases pthK_mem (proofV q) k j with e | ⟨ph, h, hp⟩
    · exact .inl e
    · exact .inr ⟨((hph ph h).2 _ hp).1, ((hph ph h).2 _ hp).2.1, ((hph ph h).2 _ hp).2.2,
        hsib ph h _ hp⟩
  refine ⟨by simpa [proofV, Decode.ProofW.toProof, EndDecode.proofOf] using hst,
    by have : (proofV q).phases.length ≤ 6 := by simpa [proofV, Decode.ProofW.toProof, EndDecode.proofOf] using hn
       omega, fun k => ?_, fun k j => ?_, fun k j => ?_, fun k j s => ?_, fun k j s hs => ?_, fun k j => ?_⟩
  · rcases phK_mem (proofV q) k with e | e
    · rw [e]
      simp
    · exact (hph _ e).1
  · rcases hdef k j with e | e
    · rw [e]
      simp
    · exact e.1
  · rcases hdef k j with e | e
    · rw [e]
      simp
    · exact e.2.1
  · rw [List.getD_eq_getElem?_getD]
    cases h : (pthK (proofV q) k j).sibs[s]? with
    | none => simp
    | some b =>
      rcases hdef k j with e | e
      · rw [e] at h
        simp at h
      · simp only [Option.getD_some]
        exact (e.2.2.2 b (List.mem_of_getElem? h)).le
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    rcases hdef k j with e | e
    · rw [e] at hs
      simp at hs
    · exact e.2.2.2 _ (List.getElem_mem hs)
  · rcases hdef k j with e | e
    · rw [e]
      simp
    · exact e.2.2.1

/-- **C0p, `ChildRoom`**: an accepted child with 32-byte siblings has a machine holding its values, for a bytecode
length and `kbc` below `2 ^ 64` and a 32-byte IV. -/
theorem childRoom {bytecode : List K} {table : Array K} {seed : Digest} {nT : ℕ} {iv : List UInt8} {kb : ℕ}
    (hnT : nT < 2 ^ 64) (hiv : iv.length = 32) (hkb : kb < 2 ^ 64) :
    ChildRoom X86.NonVacuity.codeXHost bytecode table seed nT iv kb := by
  intro cl q pi x hsib hx hpi
  obtain ⟨h1, h2, h3⟩ := childOf_sizes hx
  have hf := fits_of hsib h1 h2 h3
  have hpl : pi.length = 2 := by
    have := congrArg List.length hpi
    simpa [eV, digestCells] using this
  exact ⟨(roomM (lay nT iv kb pi (proofV q)), 0), holds_room (hHost := X86.NonVacuity.codeXHost)
    (X86.Pilot.EndGate.imgW_loaded _) (roomM_rdi _) (roomM_at (lay_len nT iv kb pi hiv hf)) hnT hiv hkb hpl hf⟩

end X86Bridge.Pin

end
