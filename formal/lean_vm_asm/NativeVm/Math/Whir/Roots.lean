module

public import NativeVm.Math.Roots
public import NativeVm.Equiv.Opening

/-!
# The roots read by fold rounds and queries
-/

@[expose] public section

namespace NativeVm.Math.Whir

open NativeVm.Model LeanVM.Parameters

theorem foldRound_roots (s : WhirStateW) : KeepsRoots (foldRound s) := by
  unfold foldRound
  refine KeepsRoots.readScalar.bind fun _ ↦ KeepsRoots.readScalar.bind fun _ ↦
    KeepsRoots.readScalar.bind fun _ ↦ KeepsRoots.readScalar.bind fun _ ↦
    (KeepsRoots.grind _).bind fun _ ↦ KeepsRoots.sampleChallenge.bind fun _ ↦
    KeepsRoots.sampleChallenge.bind fun _ ↦ KeepsRoots.pure _

theorem foldRounds_roots (n : Nat) (s : WhirStateW) : KeepsRoots (foldRounds n s) :=
  KeepsRoots.foldlM (fun _ _ ↦ (foldRound_roots _).bind fun x ↦ by
    obtain ⟨_, _⟩ := x; exact KeepsRoots.pure _) _ _

theorem sampleQueriesAux_keepsRoots (depth : Nat) :
    ∀ fuel rem, KeepsRoots (sampleQueriesAux depth fuel rem)
  | 0, _ => KeepsRoots.pure _
  | fuel + 1, rem => by
    unfold sampleQueriesAux
    split
    · exact KeepsRoots.pure _
    · exact KeepsRoots.bind KeepsRoots.sampleChallenge fun _ ↦
        KeepsRoots.bind (sampleQueriesAux_keepsRoots depth fuel _) fun _ ↦ KeepsRoots.pure _

theorem sampleQueries_keepsRoots (depth count : Nat) : KeepsRoots (sampleQueries depth count) :=
  sampleQueriesAux_keepsRoots depth count count

theorem get_keepsRoots : KeepsRoots (get : VM TState) := by
  refine ⟨fun t x t' h ↦ ?_⟩
  cases h
  rfl

theorem back_keepsRoots (n : Nat) : KeepsRoots (back n) := by
  refine ⟨fun t x t' h ↦ ?_⟩
  rw [Equiv.back_run] at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · cases h

theorem backDigest_keepsRoots : KeepsRoots backDigest :=
  (back_keepsRoots 32).bind fun _ ↦ KeepsRoots.pure _

theorem climbLevel_keepsRoots : ∀ nodes, KeepsRoots (climbLevel nodes)
  | [] => by rw [climbLevel]; exact KeepsRoots.pure _
  | [_] => by rw [climbLevel]; exact backDigest_keepsRoots.bind fun _ ↦ KeepsRoots.pure _
  | node :: other :: rest => by
    rw [climbLevel]
    split
    · exact (climbLevel_keepsRoots rest).bind fun _ ↦ KeepsRoots.pure _
    · exact backDigest_keepsRoots.bind fun _ ↦
        (climbLevel_keepsRoots (other :: rest)).bind fun _ ↦ KeepsRoots.pure _
termination_by nodes => nodes.length

theorem climbLevels_keepsRoots : ∀ height nodes, KeepsRoots (climbLevels height nodes)
  | 0, _ => by rw [climbLevels]; exact KeepsRoots.pure _
  | height + 1, nodes => by
    rw [climbLevels]
    exact (climbLevel_keepsRoots nodes).bind fun _ ↦ climbLevels_keepsRoots height _

theorem queryOpenings_keeps (i : Nat) (ps : Array UInt64) : KeepsRoots (queryOpenings i ps) := by
  unfold queryOpenings
  refine get_keepsRoots.bind fun s ↦ ?_
  split
  · exact KeepsRoots.reject
  · exact (KeepsRoots.require _).bind fun _ ↦ (back_keepsRoots _).bind fun _ ↦
      (climbLevels_keepsRoots _ _).bind fun _ ↦ (KeepsRoots.require _).bind fun _ ↦
      KeepsRoots.pure _

end NativeVm.Math.Whir
