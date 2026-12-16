module

public import LeanVM.Pcs.Sound.Rpm.WithHash
public import LeanVM.Protocol.Rpm.Duplex

/-!
# The duplex discipline of leanPCS's verifier

The transfer from the random-oracle model to the random-permutation model
(`LeanVM.RpmVcv.detRun_le_rom`) asks of the verifier's direct permutation calls the duplex
discipline (`LeanVM.RpmVcv.DuplexVm`): each keeps lanes `16..24` of the zero state or of an earlier
answer. leanPCS's verifier follows it, as leanVM's does (`LeanVM.RpmVcv.duplexVm_verifier`): its
seed is the permutation of `seedInput`, zero from lane `8` on, and every later call permutes the
sponge (`duplexInput`). Its other hashes are Keccak-256 calls, outside the sponge: the claim's IV
(the hash of the claim's bytes), the `2n` coordinates of the out-of-domain points (hashes of
`47`-byte inputs, `oodInput`) and the Merkle hashes of the openings.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

/-- A climb of the Merkle levels queries the hash only. -/
theorem hOnly_climbLevelsWithHash : ∀ (height : Nat) (nodes : List (Nat × Digest256))
    (bytes : Bytes), HOnly (climbLevelsWithHash callKeccak256 height nodes bytes)
  | 0, _, _ => trivial
  | height + 1, nodes, bytes => by
    simp only [climbLevelsWithHash]
    split
    · trivial
    · refine (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦
        (hOnly_climbLevelsWithHash height _ _).bind fun r ↦ ?_
      split <;> trivial

/-- An opening queries the hash only. -/
theorem hOnly_openWithHash (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    HOnly (openWithHash callKeccak256 root height width row complete ps bytes) := by
  unfold openWithHash
  generalize readCompletedLeaves width row complete ps bytes = r
  rcases r with _ | ⟨leaves, b⟩
  · trivial
  · refine (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦
      (hOnly_climbLevelsWithHash _ _ _).bind fun r ↦ ?_
    split
    · trivial
    · split <;> trivial

/-- **The run keeps the discipline**, from a sponge whose state is an earlier answer. -/
theorem duplexP_runWithHash {A : Type} (P : PcsProgram A) :
    ∀ (s : VerifierProgramState) (h : List KeccakState), s.sponge.state ∈ h →
      DuplexP (runWithHash callKeccak256 callKeccakF1600 P s) h fun _ _ ↦ True := by
  induction P with
  | ret a => intro s h _; trivial
  | fail => intro s h _; trivial
  | read k ih =>
    intro s h hs
    simp only [runWithHash]
    split
    · exact (duplexP_absorb hs _ _).bind fun sp h' hsp ↦ ih _ _ _ hsp
    · trivial
  | sample k ih =>
    intro s h hs
    simp only [runWithHash]
    exact (duplexP_squeeze hs).bind fun r h' hr ↦ ih _ _ _ hr
  | grind bits k ih =>
    intro s h hs
    simp only [runWithHash]
    split
    · refine (duplexP_absorbNonce hs _).bind fun r h' hr ↦ ?_
      split
      · exact ih _ _ hr
      · trivial
    · trivial
  | commit height width row k ih =>
    intro s h hs
    simp only [runWithHash]
    split
    · refine (duplexP_absorb hs _ _).bind fun sp h' hsp ↦ ?_
      exact (duplexP_absorb hsp _ _).bind fun sp' h'' hsp' ↦ ih _ _ hsp'
    · trivial
  | query i ps c k ih =>
    intro s h hs
    simp only [runWithHash]
    split
    · refine ((hOnly_openWithHash _ _ _ _ _ _ _).duplexP h).bind fun r h' hh ↦ ?_
      subst hh
      split
      · exact ih _ _ _ hs
      · trivial
    · trivial

/-- The out-of-domain points query the hash only. -/
theorem hOnly_oodPointsWithHash (shape : Shape) (root : Digest256) :
    HOnly (oodPointsWithHash callKeccak256 shape root) := by
  simp only [oodPointsWithHash]
  exact (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦
    (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦ trivial

/-- The seed: the IV's hash, then the permutation of `seedInput`, an answer. -/
theorem duplexP_claimSeedWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (h : List KeccakState) :
    DuplexP (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim) h
      fun seed h' ↦ seed ∈ h' := by
  simp only [claimSeedWithHash]
  refine ((hOnly_queryH _).duplexP h).bind fun iv h' hh ↦ ?_
  subst hh
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩

/-- **leanPCS's verifier follows the duplex discipline.** -/
theorem duplexVm_pcsVerifier (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : DuplexVm (pcsVerifierWithHash shape commitment claim proof) [] := by
  rw [duplexVm_iff_duplexP, pcsVerifierWithHash, verifyWithHash]
  split
  · refine ((hOnly_oodPointsWithHash _ _).duplexP []).bind fun _ h' hh ↦ ?_
    subst hh
    refine (duplexP_claimSeedWithHash _ _ _ []).bind fun seed h' hs ↦ ?_
    refine (duplexP_runWithHash _ _ h' hs).bind fun r _ _ ↦ ?_
    split <;> trivial
  · trivial

end LeanPcs

end
