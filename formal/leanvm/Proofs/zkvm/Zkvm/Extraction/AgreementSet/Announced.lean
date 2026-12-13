module

public import Security.Snark
public import Security.LeanVm
public import Theory.Zkvm.CompletenessChoice
public import Zkvm.Extraction.AgreementSet.Lite
public import Zkvm.EndToEnd.Sound.SkelPairs
import all Zkvm.Extraction.AgreementSet.Lite
import all Zkvm.EndToEnd.Sound.SkelPairs
import all Zkvm.EndToEnd.Sound.SkelDecode
import all Zkvm.EndToEnd.Sound.AgreementExtractor
import all Zkvm.Extraction.Fast.AfterRoot
import all Security.Snark
import all Spec.Pcs.Parameters
import all Spec.Common.Verifier.Transcript
import all Spec.Iop.Verifier.Program
import all Spec.Iop.Multilinear
import all Spec.Zkvm.Verifier.Layout
import all Spec.Zkvm.Verifier.Bus
import all Spec.Pcs.Whir
import all Spec.Zkvm.Verifier.Keccak
import all Spec.Pcs.RingSwitch
import all Spec.Zkvm.Verifier.Lib
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The announced stack size

* **`announced_of_reads`**: the stack size the sizes decoded off the proof's first scalars give is
  the one the statement's budget reads (`announcedStackLog`).
-/

namespace LeanVM.Extraction.AgreementSet

open Common.Parameters
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
  Common.Transcript
open LeanVM.Protocol.Verifier LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet
open LeanVM.Protocol.EndToEnd.Sound Common

public section

/-! ## The announced sizes -/

/-- The first `n` scalars of the bytes, if they hold as many. -/
def takeScalars : ℕ → Bytes → Option (List E)
  | 0, _ => some []
  | n + 1, bytes => (takeScalar bytes).bind fun r ↦ (takeScalars n r.2).map (r.1 :: ·)

/-- `readPure` reads the bytes' first scalars. -/
theorem readPure_of_ground : ∀ (n : ℕ) (s : VerifierProgramState), s.sponge.ground = none →
    (readPure n s).map (·.1) = takeScalars n s.proof
  | 0, _, _ => rfl
  | n + 1, s, hg => by
    simp only [readPure, takeScalars, hg]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩
    · rfl
    · have ih := readPure_of_ground n { s with
        sponge := absorbPure s.sponge x dsObserve
        proof := rest
        read := { s.read with scalars := s.read.scalars ++ [x] } }
        (by simp only [absorbPure]; split_ifs <;> exact hg)
      simp only [Option.bind_some, ← ih, Option.map_map]
      rfl

/-- **The stack size sizes decoded off the proof's first scalars give is the one the budget
reads.** -/
theorem announced_of_reads (prog : LeanIsaProgram) (π : Proof) {h : List EvP} {lay : LayoutLite}
    {ρ : ℕ} (hm : takeScalars (2 + tables.length) π = h.mapM (fun p : EvP ↦ p.1))
    (hd : decSizesL (bytecodeWords prog) h = some (lay, ρ)) :
    CostMachine.announcedStackLog prog π = lay.stackLog := by
  unfold decSizesL at hd
  obtain ⟨ann, hann, hd⟩ := Option.bind_eq_some_iff.mp hd
  rw [sizesOfL_eq] at hd
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hd
  have hl : (layoutLite a.1).stackLog = lay.stackLog := congrArg (fun x ↦ x.1.stackLog) he
  rw [hann] at hm
  unfold CostMachine.announcedStackLog announcedLayoutAndRate
  rw [runPure_readSizes]
  unfold readSizesPure
  have hrp := readPure_of_ground (2 + tables.length) ⟨⟨default, [], none⟩, π, [], {}⟩ rfl
  rw [show (⟨⟨default, [], none⟩, π, [], {}⟩ : VerifierProgramState).proof = π from rfl, hm] at hrp
  rcases h : readPure (2 + tables.length) ⟨⟨default, [], none⟩, π, [], {}⟩ with _ | rp
  · rw [h] at hrp; simp at hrp
  · rw [h] at hrp
    simp only [Option.map_some, Option.some.injEq] at hrp
    simp only [Option.bind_some, hrp, ha, Option.map_some, Option.getD_some]
    exact hl

end

end LeanVM.Extraction.AgreementSet
