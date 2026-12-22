/-
  LeanVM.Compiler.Check.Complete.Frame.Blocks

  Every accepted block has its words.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Dispatch
public import LeanVM.Compiler.Check.Complete.Frame.Closing
public import LeanVM.Compiler.Check.Complete.Frame.Chain

/-!
# The walk lemma

`blockOK`: every accepted block has its words, from the lemma of each statement.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {κ₀ : ℕ}

section

variable {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st : CSt} {Φ : PF}

theorem closeOK (hS : SiteOK Γ Ag cl ctx e I) (s : Stmt) (ss : List Stmt) : CloseOK Γ Ag cl ctx e I s ss := by
  intro st ps r Φ tl i₀ pos hc hi hp
  unfold closeS at hc
  split at hc
  · exact closing_spec _ _ _ hS st ps r Φ tl i₀ pos hc hi hp
  · cases hc


mutual

theorem stmtOK (hS : SiteOK Γ Ag cl ctx e I) : ∀ s : Stmt, StmtOK Γ Ag cl ctx e I s
  | .atom a => stmt_atom hS a
  | .ite _ z n => stmt_ite hS (blockOK hS z) (blockOK hS n)
  | .match_ _ arms => stmt_match hS (armsOK hS arms)
  | .call f args rets => stmt_call hS f args rets
  | .ret vs => stmt_ret hS vs
  | .callIf c f args => fun st ps r Φ tl i₀ pos hc => callIf_spec c f args hS st ps r Φ tl i₀ pos (by rwa [ckS] at hc)
  | .dispatch x fs args rets => fun st ps r Φ tl i₀ pos hc =>
    dispatch_spec x fs args rets hS st ps r Φ tl i₀ pos (by rwa [ckS] at hc)

/-- **An accepted block has its words.** -/
theorem blockOK (hS : SiteOK Γ Ag cl ctx e I) : ∀ ss : List Stmt, BlockOK Γ Ag cl ctx e I ss
  | [] => block_nil hS
  | s :: ss => block_cons hS (stmtOK hS s) (blockOK hS ss) (closeOK hS s ss)
      (head_ok hS (open_cons hS (subOK hS s) (blockOK hS ss) (openOK hS ss)))

/-- **An accepted block entered by an open chain has its words.** -/
theorem openOK (hS : SiteOK Γ Ag cl ctx e I) : ∀ ss : List Stmt, OpenOK Γ Ag cl ctx e I ss
  | [] => fun _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  | s :: ss => open_cons hS (subOK hS s) (blockOK hS ss) (openOK hS ss)

/-- The arms of a `match` have their words. -/
theorem subOK (hS : SiteOK Γ Ag cl ctx e I) : ∀ s : Stmt, ArmsOK Γ Ag cl ctx e I s
  | .match_ _ arms => armsOK hS arms
  | .atom _ | .ite _ _ _ | .call _ _ _ | .ret _ | .callIf _ _ _ | .dispatch _ _ _ _ => trivial

theorem armsOK (hS : SiteOK Γ Ag cl ctx e I) : ∀ arms : List (List Stmt), ∀ a ∈ arms, BlockOK Γ Ag cl ctx e I a
  | [], _, h => nomatch h
  | b :: bs, a, h => (List.mem_cons.mp h).elim (fun he => he ▸ blockOK hS b) (armsOK hS bs a)

end

end

end
end LeanVM.Compiler.CheckC
