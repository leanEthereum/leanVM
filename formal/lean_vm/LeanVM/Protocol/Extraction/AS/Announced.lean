module

public import Statement.CostMachine
public import LeanVM.Protocol.Extraction.AS.Lite
public import LeanVM.Protocol.EndToEnd.Sound.SkelPairs
import all LeanVM.Protocol.Extraction.AS.Lite
import all LeanVM.Protocol.EndToEnd.Sound.SkelPairs
import all LeanVM.Protocol.EndToEnd.Sound.SkelDecode
import all LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor
import all LeanVM.Protocol.Extraction.Fast.AfterRoot
import all Statement.CostMachine
import all Statement.LeanVmVerifier
import all Statement.Verifier.Transcript
import all Statement.Verifier.Multilinear
import all Statement.Verifier.Layout
import all Statement.Verifier.Bus
import all Statement.Verifier.Whir
import all Statement.Verifier.Keccak
import all Statement.Verifier.RingSwitch
import all Statement.Verifier.Lib

/-!
# The announced stack size

* `replay_reads`, **`announced_of_decSizesL`**: the stack size the replay's announced sizes decode
  to is the one the statement's budget reads (`announcedStackLog`).
-/

namespace LeanVM.Extraction.AS

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS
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

/-- **A replay of reads reads the bytes' first scalars.** -/
theorem replay_reads (F : KeccakState → Option KeccakState) :
    ∀ (n : ℕ) (cs : List E) (s : VerifierProgramState) (r : List EvP × VerifierProgramState),
      skelReplayP F (List.replicate n .read) cs s = some r →
        takeScalars n s.proof = r.1.mapM (fun p : EvP ↦ p.1)
  | 0, cs, s, r, h => by
    simp only [List.replicate, skelReplayP, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, cs, s, r, h => by
    simp only [List.replicate, skelReplayP] at h
    split at h
    · rename_i x rest hst _
      obtain ⟨sp, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := replay_reads F n cs _ r' h'
      simp only at ih
      rw [takeScalars, hst, Option.bind_some, ih, List.mapM_cons]
      rcases List.mapM (fun p : EvP ↦ p.1) r'.1 with _ | xs <;> rfl
    · simp at h

/-- **The stack size the decoded announced sizes give is the one the budget reads.** -/
theorem announced_of_decSizesL (F : KeccakState → Option KeccakState) (prog : LeanIsaProgram)
    (π : Proof) (seed : KeccakState) {r₁ : List EvP × VerifierProgramState} {lay : LayoutLite} {ρ : ℕ}
    (hr : skelReplayP F skSizes [] (startState π seed) = some r₁)
    (hd : decSizesL (bytecodeWords prog) r₁.1 = some (lay, ρ)) :
    CostMachine.announcedStackLog prog π = lay.stackLog := by
  have hm := replay_reads F _ _ _ r₁ hr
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
  rw [show (⟨⟨default, [], none⟩, π, [], {}⟩ : VerifierProgramState).proof =
    (startState π seed).proof from rfl, hm] at hrp
  rcases h : readPure (2 + tables.length) ⟨⟨default, [], none⟩, π, [], {}⟩ with _ | rp
  · rw [h] at hrp; simp at hrp
  · rw [h] at hrp
    simp only [Option.map_some, Option.some.injEq] at hrp
    simp only [Option.bind_some, hrp, ha, Option.map_some, Option.getD_some]
    exact hl

end

end LeanVM.Extraction.AS
