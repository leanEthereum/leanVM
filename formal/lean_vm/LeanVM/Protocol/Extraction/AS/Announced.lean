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
public import Common.RandomPermutation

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

theorem readPure_of_ground : ∀ (n : ℕ) (s : VerifierProgramState), s.sponge.ground = none →
    n ≤ s.stream.length → (readPure n s).map (·.1) = some (s.stream.take n)
  | 0, _, _, _ => rfl
  | n + 1, ⟨sp, x :: xs, os, rs⟩, hg, hn => by
    simp only at hg
    simp only [readPure, hg]
    have ih := readPure_of_ground n ⟨absorbPure sp x dsObserve, xs, os, rs⟩ (by
      simp only [absorbPure]; split_ifs <;> exact hg) (by simp at hn ⊢; omega)
    rcases h : readPure n ⟨absorbPure sp x dsObserve, xs, os, rs⟩ with _ | r
    · rw [h] at ih; simp at ih
    · rw [h] at ih
      simp only [Option.map_some, Option.some.injEq] at ih ⊢
      rw [ih]
      rfl
  | n + 1, ⟨sp, [], os, rs⟩, _, hn => by simp at hn

/-- **A replay of reads reads the stream's head.** -/
theorem replay_reads (F : KeccakState → Option KeccakState) :
    ∀ (n : ℕ) (s : VerifierProgramState) (r : List EvP × VerifierProgramState),
      skelReplayP F (List.replicate n .read) s = some r →
        n ≤ s.stream.length ∧ r.1.mapM (fun p : EvP ↦ p.1) = some (s.stream.take n)
  | 0, s, r, h => by
    simp only [List.replicate, skelReplayP, Option.some.injEq] at h
    subst h
    simp
  | n + 1, s, r, h => by
    simp only [List.replicate, skelReplayP] at h
    split at h
    · rename_i x xs hst _
      obtain ⟨sp, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2⟩ := replay_reads F n _ r' h'
      simp only at ih1 ih2
      refine ⟨by rw [hst]; simp; omega, ?_⟩
      rw [hst, List.mapM_cons, ih2]
      rfl
    · simp at h

/-- **The stack size the decoded announced sizes give is the one the budget reads.** -/
theorem announced_of_decSizesL (F : KeccakState → Option KeccakState) (prog : LeanIsaProgram)
    (π : Proof) (seed : KeccakState) {r₁ : List EvP × VerifierProgramState} {lay : LayoutLite} {ρ : ℕ}
    (hr : skelReplayP F skSizes (startState π seed) = some r₁)
    (hd : decSizesL (bytecodeWords prog) r₁.1 = some (lay, ρ)) :
    CostMachine.announcedStackLog prog π = lay.stackLog := by
  obtain ⟨hn, hm⟩ := replay_reads F _ _ r₁ hr
  unfold decSizesL at hd
  rw [hm, Option.bind_some, sizesOfL_eq] at hd
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hd
  have hl : (layoutLite a.1).stackLog = lay.stackLog := congrArg (fun x ↦ x.1.stackLog) he
  unfold CostMachine.announcedStackLog announcedLayoutAndRate
  rw [runPure_readSizes]
  unfold readSizesPure
  have hrp := readPure_of_ground (2 + tables.length) ⟨⟨default, [], none⟩, π.stream, [], []⟩ rfl hn
  rcases h : readPure (2 + tables.length) ⟨⟨default, [], none⟩, π.stream, [], []⟩ with _ | rp
  · rw [h] at hrp; simp at hrp
  · rw [h] at hrp
    simp only [Option.map_some, Option.some.injEq] at hrp
    simp only [Option.bind_some]
    have hrp' : rp.1 = (startState π seed).stream.take (2 + tables.length) := hrp
    rw [hrp']
    simp only [startState] at ha ⊢
    rw [ha]
    simp only [Option.map_some, Option.getD_some]
    exact hl

end

end LeanVM.Extraction.AS
