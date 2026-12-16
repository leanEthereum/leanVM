module

public import LeanVM.Pcs.Complete.WithHash
public import LeanVM.Protocol.Rpm.Duplex

/-!
# The duplex discipline of leanPCS's verifier over the two calls

Each of the verifier's direct permutation calls keeps lanes `16..24` of the zero state or of an
earlier answer: the seed is the permutation of `seedInput`, and every later call permutes the
sponge. Its other hashes are calls of the hash.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

theorem hOnly_climb : ∀ (height : Nat) (nodes : List (Nat × Digest256)) (bytes : Bytes),
    HOnly (climbLevelsWithHash callKeccak256 height nodes bytes)
  | 0, _, _ => trivial
  | height + 1, nodes, bytes => by
    simp only [climbLevelsWithHash]
    split
    · trivial
    · refine (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦
        (hOnly_climb height _ _).bind fun r ↦ ?_
      split <;> trivial

theorem hOnly_open (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    HOnly (openWithHash callKeccak256 root height width row complete ps bytes) := by
  unfold openWithHash
  dsimp only
  split
  · trivial
  · refine (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦
      (hOnly_climb _ _ _).bind fun r ↦ ?_
    split
    · trivial
    · split <;> trivial

/-- **The run keeps the discipline**, from a sponge whose state is an earlier answer. -/
theorem duplexP_run {A : Type} (P : PcsProgram A) :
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
    · refine ((hOnly_open _ _ _ _ _ _ _).duplexP h).bind fun r h' hh ↦ ?_
      subst hh
      split
      · exact ih _ _ _ hs
      · trivial
    · trivial

theorem hOnly_ood (shape : Shape) (root : Digest256) :
    HOnly (oodPointsWithHash callKeccak256 shape root) := by
  simp only [oodPointsWithHash]
  exact (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦
    (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_pure _) _).bind fun _ ↦ trivial

/-- The seed: the IV's hash, then the permutation of `seedInput`, an answer. -/
theorem duplexP_seed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (h : List KeccakState) :
    DuplexP (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim) h
      fun seed h' ↦ seed ∈ h' := by
  simp only [claimSeedWithHash]
  refine ((hOnly_queryH _).duplexP h).bind fun iv h' hh ↦ ?_
  subst hh
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩

end LeanPcs.Complete

end
