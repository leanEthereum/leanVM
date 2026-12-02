module

public import X86Bridge.PinChildHintsMhCap
public import X86Bridge.PinChildHintsChild
public import X86.Model.Aggregation.NodeChildRead3

/-!
# C13: `merkle_hints` is `formal/`'s `merkleHints` (`Pin.mhPin`)

`NewCall0CModel.mh` pushes each level's hints in turn (`level`); `formal/`'s `merkleHints true (qsOf O) O` is the
levels' `levelHints` in turn, the first flagged (`merkleHints_eq`). On paths related to the openings (`OpRel`, every
level's path count the phase's), `mh_eq` by `level_eq`. On a machine holding a decoded proof whose siblings are 32
bytes (`Node.Holds`, `Wit.SibsW`), the proof's paths are its openings' (`Holds.phases`, `Holds.pl`, `Holds.path`;
a sibling's bytes are `digestBytes` of its `digestOfBytes`), so `mhPin : MhPin hHost`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open LeanVM.Protocol.Compile (Opening)
open X86.Pilot.NewCall0CModel (CP mh level oc pl cIn)
open X86.Pilot.ADCallees (Strm)
open X86Bridge.Wit (strmE pushFrom pushFrom_append SibsW)
open X86.Pilot.FvPModel (proofV ProofW pathT)
open X86.Model.Aggregation.Node (Holds)

/-- A phase's height, as `qsOf` reads it. -/
def dOf (ph : List Opening) : Nat := (ph.head?.map (·.path.length)).getD 0

/-- **`merkleHints`** is every level's `levelHints`, the first one flagged. -/
theorem merkleHints_eq : ∀ (O : List (List Opening)) (first : Bool), merkleHints first (qsOf O) O =
    (List.range O.length).flatMap fun l => levelHints (first && decide (l = 0)) (dOf (O.getD l []))
      (O.getD l []).length (O.getD l [])
  | [], _ => by simp [qsOf, merkleHints]
  | ph :: O, first => by
    have e : qsOf (ph :: O) = (dOf ph, ph.map (·.leafIndex)) :: qsOf O := rfl
    rw [e, merkleHints, merkleHints_eq O false, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.length_map]
    simp only [decide_true, Bool.and_true, List.getD_cons_zero, Bool.false_and, Bool.and_false,
      Nat.succ_ne_zero, decide_false, List.getD_cons_succ]

/-- **`merkle_hints`** pushes `merkleHints` of openings its levels' paths are related to. -/
theorem mh_eq (P : CP) (O : List (List Opening)) (hoc : oc P = O.length)
    (hpl : ∀ l (hl : l < O.length), pl P l = O[l].length)
    (hop : ∀ l (hl : l < O.length) j (hj : j < O[l].length), OpRel P l j O[l][j]) (hs : List Strm) :
    strmE (mh P hs) = pushFrom (strmE hs) (merkleHints true (qsOf O) O) := by
  rw [merkleHints_eq]
  unfold mh
  rw [hoc]
  suffices h : ∀ n ≤ O.length, strmE ((List.range n).foldl (level P) hs) = pushFrom (strmE hs)
      ((List.range n).flatMap fun l => levelHints (true && decide (l = 0)) (dOf (O.getD l []))
        (O.getD l []).length (O.getD l [])) from h O.length le_rfl
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hg : O.getD n [] = O[n] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.flatMap_append, pushFrom_append,
      ← ih (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.true_and, hg]
    exact level_eq P n O[n] (hpl n (by omega)) (hop n (by omega)) _

/-- The decoded proof's openings: its paths, read by `PathW.toOpening`. -/
theorem openings_eq (q : ProofW) : (EndDecode.proofOf q).toProof.proof.openings =
    q.openings.map fun ph => ph.map fun p => (EndDecode.pathOf p).toOpening := by
  simp [EndDecode.proofOf, Decode.ProofW.toProof, List.map_map]

/-- **C13** (`MhPin`): on a machine holding a proof whose siblings are 32 bytes, `merkle_hints` is `formal/`'s. -/
theorem mhPin (hHost : X86.XHost) : MhPin hHost := by
  intro m i nT iv kb pi q hH hS hs
  have hph := hH.phases
  have hpv : (proofV q).phases = q.openings.map (·.map pathT) := rfl
  have hlen : (proofV q).phases.length = (EndDecode.proofOf q).toProof.proof.openings.length := by
    rw [hpv, openings_eq, List.length_map, List.length_map]
  apply mh_eq
  · rw [← hlen, hph, List.length_map, List.length_range]
    rfl
  · intro l hl
    rw [hH.pl (by rw [hlen]; exact hl)]
    simp [hpv, openings_eq]
  · intro l hl j hj
    have hl' : l < (proofV q).phases.length := by rw [hlen]; exact hl
    have hj' : j < ((proofV q).phases[l]'hl').length := by
      simp only [openings_eq, List.getElem_map, List.length_map] at hj
      simp [hpv, hj]
    have hp := hH.path hl' hj'
    obtain ⟨p, hq, ho⟩ : ∃ p, ((proofV q).phases[l]'hl')[j]'hj' = pathT p ∧
        ((EndDecode.proofOf q).toProof.proof.openings[l]'hl)[j]'hj = (EndDecode.pathOf p).toOpening :=
      ⟨(q.openings[l]'(by simpa [hpv] using hl'))[j]'(by simpa [hpv] using hj'), by simp [hpv],
        by simp [openings_eq]⟩
    have h32 : ∀ s ∈ p.siblings, s.length = 32 := by
      have := hS _ (List.getElem_mem hl') _ (List.getElem_mem hj')
      rw [hq] at this
      exact this
    have e : X86.Pilot.ToBytes.pathAt (cIn m i).z.d (X86.Pilot.NewCall0CModel.pA (cIn m i) l j) = pathT p :=
      hp.trans hq
    rw [ho]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [X86.Model.Aggregation.Node.leafW_eq, e]
      rfl
    · rw [X86.Model.Aggregation.Node.lIdx_eq, e]
      rfl
    · rw [X86.Model.Aggregation.Node.nSib_eq, e]
      simp [pathT, EndDecode.pathOf, Decode.PathW.toOpening]
    · intro h hh
      have hn : h < X86.Pilot.NewCall0CModel.nSib (cIn m i) l j := by
        rw [X86.Model.Aggregation.Node.nSib_eq, e]
        simpa [pathT, EndDecode.pathOf, Decode.PathW.toOpening] using hh
      rw [X86.Model.Aggregation.Node.sib_eq _ _ _ _ hn]
      simp only [e, pathT, EndDecode.pathOf, Decode.PathW.toOpening, List.getElem_map]
      exact (X86Bridge.Wire.digestBytes_digestOfBytes _ (h32 _ (List.getElem_mem _))).symm

end X86Bridge.Pin

end
