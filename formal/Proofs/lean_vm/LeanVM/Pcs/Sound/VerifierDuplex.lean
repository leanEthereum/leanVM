module

public import LeanVM.Pcs.Sound.Verifier
public import LeanVM.Protocol.Rpm.Duplex

/-!
# The duplex discipline of leanPCS's verifier

`pcsV_duplex`: every direct permutation call of the verifier over the calls keeps the capacity
lanes of the zero state or of an earlier answer (`LeanVM.RpmVcv.DuplexVm`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-! ## The sponge over leanPCS's calls -/

theorem duplexP_duplexPcs {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexP (duplex callPermutation sp) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [duplex]
  exact (duplexP_query_bind (D := Digest320) (.inr _) _ _ _).mpr
    ⟨admissibleVm_duplexInput hs, fun y ↦ List.mem_cons_self⟩

theorem duplexP_absorbPcs {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (x : E)
    (tag : ℕ) :
    DuplexP (Compile.absorb callPermutation sp x tag) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [Compile.absorb]
  split
  · exact (duplexP_duplexPcs hs).bind fun sp' h' hsp ↦ hsp
  · exact hs

theorem duplexP_squeezePcs {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexP (squeeze callPermutation sp) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [squeeze]
  split
  · exact hs
  · exact (duplexP_duplexPcs hs).bind fun sp' h' hsp ↦ hsp

theorem duplexP_absorbNoncePcs {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (n : E) :
    DuplexP (absorbNonce callPermutation sp n) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [absorbNonce]
  exact (duplexP_absorbPcs hs _ _).bind fun sp' h' hsp ↦ (duplexP_duplexPcs hsp).bind
    fun sp'' h'' hsp' ↦ hsp'

/-! ## The hashes -/

theorem hOnly_callShake (x : Bytes) : HOnly (callShake x) :=
  hOnly_query (D := Digest320) _

theorem hOnly_callKeccak (x : Bytes) : HOnly (callKeccak x) := by
  rw [callKeccak, map_eq_bind_pure_comp]
  exact (hOnly_query (D := Digest320) _).bind fun _ ↦ hOnly_pure _

/-- An opening queries the hash only. -/
theorem hOnly_openWithHashC (root : Digest320) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    HOnly (openWithHashC callShake root height width row complete ps bytes) :=
  openWithHashC_induction callShake (fun {_} c (_ : ℕ) ↦ HOnly c) (fun _ ↦ trivial)
    (fun _ _ _ _ hx hf ↦ hx.bind hf) (fun _ _ _ _ h ↦ h) root height width row complete ps bytes
    (fun _ _ _ _ ↦ hOnly_callShake _) (fun _ _ ↦ hOnly_callShake _)

/-- The out-of-domain point queries the hash only. -/
theorem hOnly_oodPointWithHash (shape : Shape) (root : Digest320) :
    HOnly (oodPointWithHash callKeccak shape root) :=
  hOnly_mapM _ (fun _ ↦ (hOnly_callKeccak _).bind fun _ ↦ hOnly_pure _) _

/-- The seed: the hash of the claim, then the permutation of `seedInput`, an answer. -/
theorem duplexP_claimSeedWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (h : List KeccakState) :
    DuplexP (claimSeedWithHash callShake callPermutation shape commitment claim) h
      fun seed h' ↦ seed ∈ h' := by
  simp only [claimSeedWithHash]
  refine ((hOnly_callShake _).duplexP h).bind fun iv h' hh ↦ ?_
  subst hh
  exact (duplexP_query_bind (D := Digest320) (.inr _) _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩

/-- **The run keeps the discipline**, from a sponge whose state is an earlier answer. -/
theorem duplexP_runWithHashC {α : Type} (P : VerifierProgram α) :
    ∀ (s : RunState 5) (hh : List Ev) (h : List KeccakState), s.sponge.state ∈ h →
      DuplexP (runWithHashC kit Completion.stock callShake callPermutation P s hh) h
        fun _ _ ↦ True := by
  induction P with
  | ret a => intro s hh h _; trivial
  | fail => intro s hh h _; trivial
  | read k ih =>
    intro s hh h hs
    simp only [runWithHashC]
    split
    · exact (duplexP_absorbPcs hs _ _).bind fun sp h' hsp ↦ ih _ _ _ _ hsp
    · trivial
  | sample k ih =>
    intro s hh h hs
    simp only [runWithHashC]
    exact (duplexP_squeezePcs hs).bind fun r h' hr ↦ ih _ _ _ _ hr
  | grind bits k ih =>
    intro s hh h hs
    simp only [runWithHashC]
    split
    · refine (duplexP_absorbNoncePcs hs _).bind fun r h' hr ↦ ?_
      split
      · exact ih _ _ _ hr
      · trivial
    · trivial
  | commit height width row k ih =>
    intro s hh h hs
    simp only [runWithHashC]
    split
    · refine (duplexP_absorbPcs hs _ _).bind fun sp h' hsp ↦ ?_
      exact (duplexP_absorbPcs hsp _ _).bind fun sp' h'' hsp' ↦ ih _ _ _ hsp'
    · trivial
  | query i ps k ih =>
    intro s hh h hs
    simp only [runWithHashC]
    split
    · refine ((hOnly_openWithHashC _ _ _ _ _ _ _).duplexP h).bind fun r h' he ↦ ?_
      subst he
      split
      · exact ih _ _ _ _ hs
      · trivial
    · trivial

/-- **leanPCS's verifier follows the duplex discipline.** -/
theorem pcsV_duplex (z : ExtractionInput) : DuplexVm (pcsV z) [] := by
  rw [duplexVm_iff_duplexP]
  unfold pcsV verifyWithHash verifyFoldsWithHash
  split
  · refine DuplexP.bind (Q := fun _ _ ↦ True) (R := fun _ _ ↦ True) ?_ fun _ _ _ ↦ trivial
    refine ((hOnly_oodPointWithHash _ _).duplexP []).bind fun _ h' hh ↦ ?_
    subst hh
    refine DuplexP.bind (duplexP_claimSeedWithHash z.shape z.commitment z.claim []) fun seed h' hs ↦ ?_
    refine (duplexP_runWithHashC _ _ _ h' hs).bind fun r _ _ ↦ ?_
    split <;> trivial
  · trivial

end LeanPcs

end
