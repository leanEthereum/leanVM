/-
  Iop.Interface.PaperSound

  A sound polynomial commitment scheme (`Compiler.PolyCommitment.Sound`) is a scheme in WHIR's
  sense (`Compiler.PolyCommitment.PaperSound`) with any list decoder of its words.
-/

module

public import Iop.RoundByRound.Flip
public import Iop.Statement.Interface.PaperSound

/-!
# A sound scheme in WHIR's sense

`PolyCommitment.paperSound_of_sound`: where the opening draws a challenge before it accepts (`sampleChallenge_after_ret` reads the challenge off a run) and grinds at most `64` bits, the opening's knowledge contract, for every candidate bad, is round-by-round soundness for the proximity claim (`rbrSound_of_spec`).
-/

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound (after_ret_eq)

@[expose] public section

theorem sampleChallenge_after_ret {c : E} {o : List Ev}
    (h : sampleChallenge.after o = some (.ret c)) : o = [Ev.sample c] := by
  rcases o with _ | ⟨e, es⟩
  · simp [sampleChallenge, VerifierProgram.after] at h
  · cases e with
    | sample x =>
      obtain ⟨rfl, rfl⟩ := after_ret_eq (by simpa [sampleChallenge, VerifierProgram.after] using h)
      rfl
    | _ => simp [sampleChallenge, VerifierProgram.after] at h

/-- **A sound scheme is a scheme in WHIR's sense**, with any list decoder of its words, where the
opening draws a challenge before it accepts and grinds at most `64` bits: the opening's knowledge
contract, for every candidate bad, is round-by-round soundness for the proximity claim. -/
theorem PolyCommitment.paperSound_of_sound {C : PolyCommitment} (hC : C.Sound) {dec : ListDecoder}
    (hd : C.ListDecodes dec)
    (hs : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) (l : List Ev),
      (C.opening μ R claims).after l = some (.ret ()) → ∃ c, Ev.sample c ∈ l)
    (hg : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) l b k,
      (C.opening μ R claims).after l = some (.grind b k) → b ≤ 64) :
    C.PaperSound dec where
  commit_eq := hC.commit_eq
  decodes := hd
  card_cands_le := hC.card_cands_le
  lead_mono := hC.lead_mono
  opening_samples := hs
  opening {μ R} hadm claims hcl hma h₀ hroot :=
    rbrSound_of_spec (Classical.choice (hC.opening hadm claims hcl hma (fun _ ↦ True) h₀))
      (fun hn ↦ ⟨hroot, fun W hW q hq _ ↦ by
        by_contra hne
        exact hn ⟨W, hW, q, hq, fun c hc ↦ by_contra fun h ↦ hne ⟨c, hc, h⟩⟩⟩)
      (fun _ _ ⟨_, _, _, _, _, _, _, hb⟩ ↦ hb trivial) (hg hadm claims)

end
end LeanVM.Protocol.Compiler
