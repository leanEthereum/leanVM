module

public import LeanVM.Pcs.Zk.Step.RunIdealDefs
public import LeanVM.Pcs.Zk.Shapes

/-!
# The number of opened positions of level `0`

The verifier's sampling of the query positions asks for a count of them and returns that many at
most, on any challenges. With `first.whir.queries + 3 ≤ 2^9` at an admitted layout, the ideal law
of the opened positions gives at most `2^9 - 3` of them.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

/-- **Sampling run on uniform challenges, then mapped**: a result of `p` followed by a pure
function is that function of a result of `p`. -/
theorem sampleRun_bind_ret {α β : Type} (f : α → β) :
    ∀ (p : VerifierProgram α) (r : Option β),
      r ∈ support (sampleRun (p.bind fun a ↦ VerifierProgram.ret (f a))) →
        ∃ r' ∈ support (sampleRun p), r = r'.map f
  | .ret a, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_pure, Set.mem_singleton_iff] at h
    exact ⟨some a, by simp [sampleRun], by simp [h]⟩
  | .fail, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_pure, Set.mem_singleton_iff] at h
    exact ⟨none, by simp [sampleRun], by simp [h]⟩
  | .read k, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_pure, Set.mem_singleton_iff] at h
    exact ⟨none, by simp [sampleRun], by simp [h]⟩
  | .sample k, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_bind, Set.mem_iUnion] at h
    obtain ⟨c, -, hc⟩ := h
    obtain ⟨r', hr', hr⟩ := sampleRun_bind_ret f (k c) r hc
    exact ⟨r', by simp only [sampleRun, support_bind, Set.mem_iUnion]; exact ⟨c, by simp, hr'⟩, hr⟩
  | .grind b k, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_pure, Set.mem_singleton_iff] at h
    exact ⟨none, by simp [sampleRun], by simp [h]⟩
  | .commit _ _ _ k, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_pure, Set.mem_singleton_iff] at h
    exact ⟨none, by simp [sampleRun], by simp [h]⟩
  | .query _ _ k, r, h => by
    simp only [VerifierProgram.bind, sampleRun, support_pure, Set.mem_singleton_iff] at h
    exact ⟨none, by simp [sampleRun], by simp [h]⟩

/-- **The loop of the query sampling returns at most the count asked**, on any challenges. -/
theorem sampleQueriesAux_length (depth : Nat) :
    ∀ (fuel remaining : Nat) (l : List Nat),
      some l ∈ support (sampleRun (sampleQueriesAux depth fuel remaining)) → l.length ≤ remaining
  | 0, remaining, l, h => by
    have : l = [] := by simpa [sampleQueriesAux, sampleRun] using h
    simp [this]
  | fuel + 1, remaining, l, h => by
    by_cases h0 : remaining = 0
    · have : l = [] := by simpa [sampleQueriesAux, h0, sampleRun] using h
      simp [this]
    · simp only [sampleQueriesAux, h0, ↓reduceIte] at h
      change some l ∈ support (sampleRun (VerifierProgram.sample fun c ↦ _)) at h
      simp only [sampleRun, support_bind, Set.mem_iUnion] at h
      obtain ⟨c, -, hc⟩ := h
      obtain ⟨r', hr', hr⟩ := sampleRun_bind_ret
        (fun rest ↦ ((List.range (min (192 / depth) remaining)).map fun j ↦
          ((eToNat c) >>> (j * depth)) % 2 ^ depth) ++ rest) _ (some l) hc
      obtain ⟨rest, rfl⟩ : ∃ rest, r' = some rest := by
        cases r' with
        | none => simp at hr
        | some rest => exact ⟨rest, rfl⟩
      have := sampleQueriesAux_length depth fuel _ rest hr'
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- **The ideal law of the opened positions gives at most `2^9 - 3` positions**, on an admitted
layout. -/
theorem zkQueries_length_proved {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) :
    ∀ positions ∈ support (zkQueries n logInvRate), positions.length + 3 ≤ 2 ^ 9 := by
  obtain ⟨first, rest, hl, -, -, hq, -⟩ := ladder_zkValid hvalid
  intro positions hp
  simp only [zkQueries, zkLevels, hl, Option.getD_some, List.head?_cons, support_map,
    Set.mem_image] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have : (r.getD []).length ≤ first.whir.queries := by
    cases r with
    | none => simp
    | some l => exact sampleQueriesAux_length _ _ _ l hr
  simp only [List.length_map]
  omega

end LeanPcs.Zk

end
