/-
  Zkvm.EndToEnd.Complete.Public

  The honest prover of the verifier program's public-input step: the challenge, after which the
  verifier's three memory claims, computed from the public digest, are true of a stack whose
  public lines hold.
-/

module

public import Zkvm.EndToEnd.Complete.Claims
public import Iop.RoundByRound.Script
public import Snark.M3.PublicInput
import Snark.Sponge.KeccakHash
import Zkvm.Statement.LeanVmSpec
import Zkvm.Statement.LeanVm
import Zkvm.Statement.CostMachine
import Zkvm.Statement.CompletenessChoice
import Zkvm.Facts.Verifier
import Common.Statement.Fast.Keccak
import FastFields.QuadExt
import FastFields.FieldWords
import Isa.Semantics.Lemmas
public import Snark.Sponge.Prover
public import Pcs.Whir.NovelBasis
public import Zkvm.FiatShamir.RunWithHash

/-!
# The public input

Step 5 of `verify_execution` (`publicInputPhase`, `crates/verifier/src/lib.rs` at
leanVM): sample `r`, and claim of memory column `ℓ` at
`(r, 0, …, 0)` the line through limb `ℓ` of the halves `(h₀, h₁)` of the public-input digest,
`(1 + r)·h₀,ℓ + r·h₁,ℓ`. The prover sends nothing.

* `publicInputDigest input`: the digest of a public input, its four lanes as `u64` words, so that
  its two halves are the public input's two memory words
  (`digestScalars_publicDigest`); the inverse of the soundness side's reading
  `PublicInput.ofDigest`.
* `hPub`: the honest prover receives `r` and sends nothing; it returns the claims at the
  extensions of the two memory limbs at `(r, 0, …, 0)`, the lines through their cells `0, 1`
  (`PublicInput.eval₂Mle_linePoint`).
* `follows_publicInputPhase`: on a stack satisfying `Holds`, its public lines (`MEMORY_0` holds
  `input₀, input₂`, `MEMORY_1` holds `input₁, input₃`) make the verifier's
  claims those values, so they are true claims (`TrueClaim`).
-/

open Iop Snark

namespace LeanVM.Protocol.EndToEnd.Complete

open Iop.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Common
  Common.Parameters
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open Iop.Prover (Commits Follows)
open Common.KeccakHash Snark.PublicInput CompPoly CMlPolynomialEval

@[expose] public section

/-! ## The digest of a public input -/

export LeanVM (publicInputDigest)

/-- **The digest names the public input.** -/
theorem publicDigest_injective : Function.Injective publicInputDigest := by
  intro a b h
  have hl : ∀ i : Fin 4, a.lanes i = b.lanes i := by
    intro i
    have hw : (publicInputDigest a)[i.val] = (publicInputDigest b)[i.val] := by rw [h]
    rw [← K.ofLane_lane (a.lanes i), ← K.ofLane_lane (b.lanes i)]
    fin_cases i <;> simp_all [publicInputDigest]
  cases a; cases b
  simp only [PublicInput.mk.injEq]
  exact funext hl

/-- The digest's two halves are the public input's two memory words. -/
theorem digestScalars_publicDigest (input : PublicInput) :
    digestHalves (publicInputDigest input) = (input.word0, input.word1) := by
  simp [digestHalves, publicInputDigest, PublicInput.word0, PublicInput.word1, K.ofLane_lane]

/-! ## The honest prover -/

/-- The public point `(r, 0, …, 0)` the program claims the memory columns at. -/
def publicPoint (layout : Verifier.Layout) (r : E) : List E :=
  r :: List.replicate ((layout.placement memory0).variableCount - 1) 0

/-- Claims of the two memory columns at the public point after the challenge `r`, at the given
values. -/
def publicClaims (layout : Verifier.Layout) (r : E) (limbs : List E) : List Verifier.ColumnClaim :=
  List.zipWith (fun column value ↦ ⟨column, publicPoint layout r, value⟩)
    [memory0, memory1] limbs

/-- The true value of memory limb `i` on the line through its cells `0, 1`. -/
def memLine (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) (i : Fin 3) (r :
    E) : E :=
  colEval prog s q (memCol i) (linePoint s.logMem_pos r)

/-- **The honest prover of the public input**: receive `r` and send nothing; return the claims
at the true values of the two memory limbs on their lines, which are the program's. -/
def hPub (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) :
    Script (List Verifier.ColumnClaim) :=
  Script.sampleE.bind fun r ↦
    .ret (publicClaims (verifierLayout prog s) r
      [memLine prog s q 0 r, memLine prog s q 1 r])

/-! ## Completeness -/

/-- The public point at the verifier's layout is the line point of the memory columns. -/
theorem publicPoint_eq (prog : LeanIsaProgram) (s : Sizes) (r : E) :
    publicPoint (verifierLayout prog s) r = (linePoint s.logMem_pos r).toList := by
  have hp := placement_committed prog s (memCol 0) (by decide)
  rw [refCol_memCol] at hp
  have hv : ((verifierLayout prog s).placement memory0).variableCount = s.logMem := by
    rw [show memory0 = ((0 : Fin 3) : ℕ) from rfl, hp]
    rfl
  rw [publicPoint, hv]
  simp [linePoint, Vector.toList_cast, Vector.toList_append]

/-- A memory limb's line value, from its cells `0, 1`. -/
theorem memLine_eq (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) (i : Fin 3)
    (r : E) :
    memLine prog s q i r =
      (1 + r) * ofK (((inst prog s).column q (memCol i)).values.get ⟨0, Nat.two_pow_pos _⟩) +
        r * ofK (((inst prog s).column q (memCol i)).values.get
          ⟨1, Nat.one_lt_two_pow s.logMem_pos.ne'⟩) := by
  have h := eval₂Mle_linePoint s.logMem_pos ((inst prog s).column q (memCol i)).values r
  rw [CharTwo.sub_eq_add] at h
  exact h

/-- The program's claim on memory limb `i` at the public point is a true claim, when its value
is the limb's line value. -/
theorem trueClaim_memLine (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) (i
    : Fin 3)
    (r v : E) (hv : v = memLine prog s q i r) :
    TrueClaim prog s q ⟨i, publicPoint (verifierLayout prog s) r, v⟩ :=
  ⟨memCol i, linePoint s.logMem_pos r, by rw [refCol_memCol, publicPoint_eq, hv]; rfl⟩

/-- **The honest public-input step.** On a stack satisfying `Holds`, the verifier's claims,
computed from the public input's digest, are the honest ones, and they are true. -/
theorem follows_publicInputPhase {prog : LeanIsaProgram} {s : Sizes} {input : PublicInput}
    {q : Column (leanIsaμ prog s)} (hq : (inst prog s).toOracle.Holds input q) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ TrueClaims prog s q b ∧ b.length = 2) (hPub prog s q)
      (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)) cs := by
  have hlines := hq.2.2.2.1
  have hl : ∀ l ∈ ((inst prog s).publicLines input).toList,
      ((inst prog s).column q l.col).values.get ⟨0, Nat.two_pow_pos _⟩ = l.cell0 ∧
        ((inst prog s).column q l.col).values.get ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩ = l.cell1 :=
    hlines
  have h0 := hl _ (by simp [inst, leanIsaInstance, publicLines] : (⟨memCol 0, input.lanes 0,
    input.lanes 2, false, s.logMem_pos⟩ : PublicLine (shape prog s)) ∈ _)
  have h1 := hl _ (by simp [inst, leanIsaInstance, publicLines] : (⟨memCol 1, input.lanes 1,
    input.lanes 3, false, s.logMem_pos⟩ : PublicLine (shape prog s)) ∈ _)
  simp only at h0 h1
  unfold Verifier.publicInputPhase hPub
  simp only [VerifierProgram.bind_eq]
  refine Follows.bind (fun cs₁ r r' hr ↦ ?_) _ _ _ (Follows.sampleE_sampleE cs)
  obtain ⟨rfl, rfl⟩ := hr
  have hlimbs : (([0, 1] : List (Fin 2)).map fun limb ↦
      multilinearEval [ofK ((digestHalves (publicInputDigest input)).1.limb limb),
        ofK ((digestHalves (publicInputDigest input)).2.limb limb)] [r]) =
      [memLine prog s q 0 r, memLine prog s q 1 r] := by
    simp only [List.map_cons, List.map_nil, digestScalars_publicDigest, PublicInput.word0,
      PublicInput.word1, limb_ofLimbs, memLine_eq, h0.1, h0.2, h1.1, h1.2]
    simp only [multilinearEval, List.foldl, foldPairs, List.headD]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
    all_goals simp
    all_goals ring
  simp only [VerifierProgram.pure_eq]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show publicClaims (verifierLayout prog s) r _ = List.zipWith _ _ _
    rw [hlimbs]
    rfl
  · intro cl hcl
    rw [hlimbs] at hcl
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hcl
    rcases hcl with rfl | rfl
    · exact trueClaim_memLine prog s q 0 r _ rfl
    · exact trueClaim_memLine prog s q 1 r _ rfl
  · rw [hlimbs]
    rfl

end
end LeanVM.Protocol.EndToEnd.Complete
