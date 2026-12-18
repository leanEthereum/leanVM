/-
  LeanVM.Protocol.Compile.Rom.RunBind

  The run with its extracted history, of a sequence and from a longer history.
-/

module

public import LeanVM.Protocol.Compile.Rom.History

/-!
# The extracted run of a sequence, and from a longer history

Two facts of the run with completed leaves and its extracted history (`xrunC`), at any hash kit:

* `xrunC_bind`: the run of a sequence is the run of its first part, then of the second from where
  the first stopped;
* `xrunC_append_hist`: a run from a history with a prefix added extends the same history, the
  completion read past the prefix.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

@[expose] public section

variable {dw : ℕ} (kit : HashKit dw) (H : Bytes → Option (Digest dw))
  (F : KeccakState → Option KeccakState)

/-- **The extracted run of a sequence** is the extracted run of its first part, then of the
second from where the first stopped. -/
theorem xrunC_bind (cmp : Completion) {α β : Type} (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev),
      xrunC kit cmp H F (p.bind f) s h =
        (xrunC kit cmp H F p s h).bind fun r ↦ xrunC kit cmp H F (f r.1) r.2.1 r.2.2
  | .ret a, s, h => rfl
  | .fail, s, h => rfl
  | .read k, s, h => by
    simp only [VerifierProgram.bind, xrunC]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp
      · rfl
      · exact xrunC_bind cmp f _ _ _
    · rfl
  | .sample k, s, h => by
    simp only [VerifierProgram.bind, xrunC]
    rcases squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · exact xrunC_bind cmp f _ _ _
  | .grind bits k, s, h => by
    simp only [VerifierProgram.bind, xrunC]
    split
    · rcases absorbNonce (m := Option) F s.sponge _ with _ | r
      · rfl
      · simp only [Option.bind_some]
        split
        · exact xrunC_bind cmp f _ _ _
        · rfl
    · rfl
  | .commit height width row k, s, h => by
    simp only [VerifierProgram.bind, xrunC]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp0
      · rfl
      · simp only [Option.bind_some]
        rcases absorb (m := Option) F sp0 _ _ with _ | sp1
        · rfl
        · exact xrunC_bind cmp f _ _ _
    · rfl
  | .query i ps k, s, h => by
    simp only [VerifierProgram.bind, xrunC]
    split
    · split
      · exact xrunC_bind cmp f _ _ _
      · rfl
    · rfl

/-- **A run with completed leaves from a longer history** extends the same history, the completion
read past the added prefix. -/
theorem xrunC_append_hist {cmp cmp' : Completion} {h₀ : List Ev}
    (hc : ∀ h, cmp' (h₀ ++ h) = cmp h) {α : Type} :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev),
      xrunC kit cmp' H F p s (h₀ ++ h) =
        (xrunC kit cmp H F p s h).map fun r ↦ (r.1, r.2.1, h₀ ++ r.2.2)
  | .ret a, s, h => rfl
  | .fail, s, h => rfl
  | .read k, s, h => by
    simp only [xrunC]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp
      · rfl
      · simp only [Option.bind_some, List.append_assoc]
        exact xrunC_append_hist hc _ _ _
    · rfl
  | .sample k, s, h => by
    simp only [xrunC]
    rcases squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · simp only [Option.bind_some, List.append_assoc]
      exact xrunC_append_hist hc _ _ _
  | .grind bits k, s, h => by
    simp only [xrunC]
    split
    · rcases absorbNonce (m := Option) F s.sponge _ with _ | r
      · rfl
      · simp only [Option.bind_some]
        split
        · rw [List.append_assoc]; exact xrunC_append_hist hc _ _ _
        · rfl
    · rfl
  | .commit height width row k, s, h => by
    simp only [xrunC]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp0
      · rfl
      · simp only [Option.bind_some]
        rcases absorb (m := Option) F sp0 _ _ with _ | sp1
        · rfl
        · simp only [Option.bind_some]
          rw [List.append_assoc]; exact xrunC_append_hist hc _ _ _
    · rfl
  | .query i ps k, s, h => by
    simp only [xrunC, hc]
    split
    · split
      · rw [List.append_assoc]; exact xrunC_append_hist hc _ _ _
      · rfl
    · rfl

/-- A run with the stock completion from a longer history extends the same history. -/
theorem xrunC_stock_append_hist (h₀ : List Ev) {α : Type} (p : VerifierProgram α)
    (s : RunState dw) (h : List Ev) :
    xrunC kit Completion.stock H F p s (h₀ ++ h) =
      (xrunC kit Completion.stock H F p s h).map fun r ↦ (r.1, r.2.1, h₀ ++ r.2.2) :=
  xrunC_append_hist kit H F (fun _ ↦ rfl) p s h

end
end LeanVM.Protocol.Compile.Rom
