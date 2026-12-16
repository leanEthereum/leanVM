module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The Merkle-lazy driver reads its fallback opening for its history alone

The Merkle-lazy environment `driveLazy` answers a query of a stopped run by a fallback opening of
the history. That answer changes the script's later moves, but a stopped driver takes none of
them: it only adds them to its history (`interp_stopped`). So the driver's last state, its
history forgotten (`LazyDriver.forget`), is the same computation whatever the fallback
(`interp_fallback`), in any monad.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover

/-- The state of the driver without its history. -/
def LazyDriver.forget {A : Type} (d : LazyDriver A) : LazyDriver A := { d with heard := [] }

/-- The proof of a state does not read its history. -/
theorem LazyDriver.proof_forget {A : Type} (d : LazyDriver A) : d.forget.proof = d.proof := rfl

section Fallback

variable {M : Type → Type} [Monad M] [LawfulMonad M] (ops : LazyOps M) (fuel : Nat) {A : Type}

/-- **A move of the driver, on another history and with another fallback.** Either the move's
computation is the same but for the history it leaves, or both runs are stopped after it. -/
theorem driveLazy_fallback (fallback fallback' : History → Nat × List Nat) (q : Move Word)
    (d : LazyDriver A) (heard' : History) :
    (∃ H : q.Answer × LazyDriver A → History,
        (driveLazy ops fuel fallback' q).run { d with heard := heard' } =
          (fun z ↦ (z.1, { z.2 with heard := H z })) <$> (driveLazy ops fuel fallback q).run d) ∨
      ∃ (r r' : q.Answer) (h₁ h₂ : History),
        (driveLazy ops fuel fallback q).run d = pure (r, { d.stop with heard := h₁ }) ∧
          (driveLazy ops fuel fallback' q).run { d with heard := heard' } =
            pure (r', { d.stop with heard := h₂ }) := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  cases stopped
  swap
  · cases q <;> exact .inr ⟨_, _, _, _, rfl, rfl⟩
  cases awaiting <;> cases program <;> cases q
  all_goals try exact .inr ⟨_, _, _, _, rfl, rfl⟩
  · rename_i k x
    refine .inl ⟨fun _ ↦ heard' ++ [⟨.send x, ()⟩], ?_⟩
    simp only [driveLazy, StateT.run, map_bind, map_pure, LazyDriver.hear]
  · rename_i k
    refine .inl ⟨fun z ↦ heard' ++ [⟨.sample, z.1⟩], ?_⟩
    simp only [driveLazy, StateT.run, map_bind, map_pure, LazyDriver.hear]
  · rename_i bits k
    refine .inl ⟨fun _ ↦ heard' ++ [⟨.grind, ()⟩], ?_⟩
    simp only [driveLazy, StateT.run, map_bind, LazyDriver.hear]
    refine bind_congr fun r ↦ ?_
    cases r <;> simp only [map_bind, map_pure]
  · rename_i height width row k word
    refine .inl ⟨fun _ ↦ heard' ++ [⟨.commit (), ()⟩], ?_⟩
    simp only [driveLazy, StateT.run, map_bind, map_pure, LazyDriver.hear]
  · rename_i i ps complete k
    cases ht : trees[i]? with
    | none =>
      refine .inr ⟨fallback heard, fallback' heard', heard ++ [⟨.query, fallback heard⟩],
        heard' ++ [⟨.query, fallback' heard'⟩], ?_, ?_⟩ <;>
        simp only [driveLazy, StateT.run, ht] <;> rfl
    | some treeRow =>
      refine .inl ⟨fun z ↦ heard' ++ [⟨.query, z.1⟩], ?_⟩
      simp only [driveLazy, StateT.run, ht, map_pure, LazyDriver.hear]
  · rename_i i ps complete k opened
    cases ht : trees[i]? with
    | none =>
      refine .inr ⟨(), (), heard ++ [⟨.rows opened, ()⟩], heard' ++ [⟨.rows opened, ()⟩],
        ?_, ?_⟩ <;>
        simp only [driveLazy, StateT.run, ht] <;> rfl
    | some treeRow =>
      refine .inl ⟨fun _ ↦ heard' ++ [⟨.rows opened, ()⟩], ?_⟩
      simp only [driveLazy, StateT.run, ht, map_bind, map_pure, LazyDriver.hear]

omit [LawfulMonad M] in
/-- A stopped driver on any operations takes no move: it stays as it is but for its history. -/
theorem driveLazy_ops_stopped (fallback : History → Nat × List Nat) (q : Move Word)
    (d : LazyDriver A) (h : d.stopped = true) :
    ∃ (r : q.Answer) (h' : History),
      (driveLazy ops fuel fallback q).run d = pure (r, { d with heard := h' }) := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  subst h
  cases q <;> exact ⟨_, _, rfl⟩

/-- **A stopped driver takes no moves**: after any moves it is as it was but for its history. -/
theorem interp_stopped {α : Type} (fallback : History → Nat × List Nat)
    (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A) (h : d.stopped = true) :
    ∃ (a : α) (h' : History),
      (c.interp (driveLazy ops fuel fallback)).run d = pure (a, { d with heard := h' }) := by
  induction c generalizing d with
  | pure a => exact ⟨a, d.heard, rfl⟩
  | query q k ih =>
    obtain ⟨r, h', hr⟩ := driveLazy_ops_stopped ops fuel fallback q d h
    obtain ⟨a, h'', ha⟩ := ih r { d with heard := h' } h
    exact ⟨a, h'', by rw [Rpm.Free.interp_query, StateT.run_bind, hr, pure_bind, ha]⟩

/-- **The driver's last state, its history forgotten, does not depend on the fallback opening**
nor on the history it starts from. -/
theorem interp_fallback {α : Type} (fallback fallback' : History → Nat × List Nat)
    (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A) (heard' : History) :
    (fun r ↦ r.2.forget) <$> (c.interp (driveLazy ops fuel fallback)).run d =
      (fun r ↦ r.2.forget) <$>
        (c.interp (driveLazy ops fuel fallback')).run { d with heard := heard' } := by
  induction c generalizing d heard' with
  | pure a => simp only [Rpm.Free.interp_pure, StateT.run_pure, map_pure, LazyDriver.forget]
  | query q k ih =>
    simp only [Rpm.Free.interp_query, StateT.run_bind]
    rcases driveLazy_fallback ops fuel fallback fallback' q d heard' with
      ⟨H, hH⟩ | ⟨r, r', h₁, h₂, e₁, e₂⟩
    · rw [hH, bind_map_left, map_bind, map_bind]
      exact bind_congr fun z ↦ ih z.1 z.2 (H z)
    · obtain ⟨a, g₁, ha⟩ :=
        interp_stopped ops fuel fallback (k r) { d.stop with heard := h₁ } rfl
      obtain ⟨a', g₂, ha'⟩ :=
        interp_stopped ops fuel fallback' (k r') { d.stop with heard := h₂ } rfl
      rw [e₁, e₂, pure_bind, pure_bind, ha, ha', map_pure, map_pure]
      rfl

end Fallback

end LeanPcs.Zk

end
