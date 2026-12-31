/-
  LeanVM.Protocol.Whir.Sound.Cut

  The ghost opening cut right after the final polynomial is read: it returns the same trace, on a
  prefix of every history the full one returns on.
-/

module

public import LeanVM.Protocol.Whir.Sound.Spec
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import CompPoly.Univariate.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import LeanVM.Protocol.EndToEnd.Sound.Frame

/-!
# The opening, cut at the final polynomial

The agreement-set extractor needs the trace of an accepting run (`WhirTrace`: the rounds'
challenges, the final polynomial), and reads its challenges off the adversary's permutation queries. An
honest prover need not query the permutations after the final polynomial (the final positions'
are its own business, the last tail challenge it never uses), so the extractor runs the opening
only up to the final polynomial.

* `whirLevelsGF logN fin`: the ghost levels with the final level's step after its rounds a
  parameter; `whirLevelsG` is it at `finFull` (`whirLevelsG_eq`), the cut at `finCut`, which reads
  the final polynomial and returns.
* `verifyWhirCut`, `verifyStackedOpeningCut`: the opening cut at the final polynomial
  (`EndToEnd/Sound/CutXrun.lean` relates its runs to the ghost opening's).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd.Sound VerifierProgram

@[expose] public section

/-- **The ghost levels with the final step a parameter**: `fin index level s alphas` runs after the
final level's rounds. -/
def whirLevelsGF (logN : ℕ)
    (fin : ℕ → Whir.Level → WhirState → List E → VerifierProgram WhirTrace) :
    ℕ → List Whir.Level → WhirState → VerifierProgram WhirTrace
  | _, [], _ => VerifierProgram.fail
  | index, [level], s => sumcheck s.claim 3 (List.replicate level.fold none) >>= fun r ↦
      fin index level (roundsSt s r) r.1
  | index, level :: next :: rest, s => sumcheck s.claim 3 (List.replicate level.fold none) >>=
      fun r ↦ midTailC logN index level next (fun s' ↦
        whirLevelsGF logN fin (index + 1) (next :: rest) s' >>= fun tr ↦
          VerifierProgram.ret (.mid r.1 tr)) (roundsSt s r) r.1

/-- The full final step: `finalTailG`, then the trace's leaf. -/
def finFull (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (alphas : List E) : VerifierProgram WhirTrace :=
  finalTailG logN laneFolds eb index level s alphas >>= fun folded ↦
    VerifierProgram.ret (.final alphas folded)

/-- **The cut final step**: read the final polynomial and return the trace's leaf. -/
def finCut (logN : ℕ) (_ : ℕ) (_ : Whir.Level) (s : WhirState) (alphas : List E) :
    VerifierProgram WhirTrace :=
  readScalars (2 ^ (logN - s.alphas.length)) >>= fun folded ↦
    VerifierProgram.ret (.final alphas folded)

theorem whirLevelsG_eq (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      whirLevelsG logN laneFolds eb index levels s =
        whirLevelsGF logN (finFull logN laneFolds eb) index levels s
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | index, level :: next :: rest, s => by
    rw [whirLevelsG, whirLevelsGF]
    refine congrArg (Bind.bind _) (funext fun r ↦ ?_)
    refine congrArg (fun k ↦ midTailC logN index level next k _ r.1) (funext fun s' ↦ ?_)
    rw [whirLevelsG_eq logN laneFolds eb (index + 1) (next :: rest) s']

/-- `midTailC` is its part before the continuation, then the continuation. -/
def midTailPre (logN index : ℕ) (level next : Whir.Level) (s : WhirState)
    (alphas : List E) : VerifierProgram WhirState :=
  midTailC logN index level next (fun s' ↦ VerifierProgram.ret s') s alphas

theorem midTailC_eq_pre {α : Type} (logN index : ℕ) (level next : Whir.Level)
    (k : WhirState → VerifierProgram α) (s : WhirState) (alphas : List E) :
    midTailC logN index level next k s alphas =
      (midTailPre logN index level next s alphas).bind k := by
  simp only [midTailPre, midTailC, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- The final level after its final polynomial: the query group and the tail, as in
`finalTailG`. -/
def finalTailRest (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (alphas : List E) (folded : List E) : VerifierProgram Unit :=
  grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
  (sampleQueries (logN - s.alphas.length + level.logInvRate) level.queries >>= fun qs ↦
    queryOpenings index qs >>= fun words ↦
    VerifierProgram.require ((List.zip qs words).all fun (qq, row) ↦
      foldRow (lanesOf index level.fold row) alphas =
        novelEval folded (subspaceAt (logN - s.alphas.length) (K.ofBits qq)))) >>= fun _ ↦
  sumcheck s.claim 3 (List.replicate (logN - s.alphas.length) none) >>= fun r ↦
  VerifierProgram.require (s.glued.foldl
      (fun weight glued ↦ weight + glued.scalar * glued.weightAt ((s.alphas ++ r.1).drop glued.foldStart))
      (eb ((s.alphas ++ r.1).drop laneFolds ++ (s.alphas ++ r.1).take laneFolds)) *
    multilinearEval folded r.1 = r.2)

/-- The rest of the final level, given the trace's leaf. -/
def finRest (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (alphas : List E) : WhirTrace → VerifierProgram Unit
  | .final _ folded => finalTailRest logN laneFolds eb index level s alphas folded
  | .mid _ _ => VerifierProgram.fail

/-- **The full final step is the cut one, then the rest returning the same trace.** -/
theorem finFull_eq (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (alphas : List E) :
    finFull logN laneFolds eb index level s alphas =
      (finCut logN index level s alphas).bind fun tr ↦
        (finRest logN laneFolds eb index level s alphas tr).bind fun _ ↦ VerifierProgram.ret tr := by
  simp only [finFull, finCut, finalTailG, finRest, finalTailRest, VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- `verifyWhirG` cut at the final polynomial (where its weight is not yet read). -/
def verifyWhirCut (logN logInvRate : ℕ) (target : E) : VerifierProgram WhirTrace :=
  liftOption (Whir.ladder logN logInvRate) >>= fun config ↦
    whirLevelsGF logN (finCut logN) 0 config ⟨target, [], []⟩

/-- `verifyStackedOpeningG` cut at the final polynomial. -/
def verifyStackedOpeningCut (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    VerifierProgram WhirTrace :=
  (VerifierProgram.require (StackedOk claims)).bind fun _ ↦ VerifierProgram.sampleChallenge.bind fun c ↦
    verifyWhirCut stackLog logInvRate (dot (powers c claims.length) (claims.map (·.2)))

end
end LeanVM.Protocol.Whir.Sound
