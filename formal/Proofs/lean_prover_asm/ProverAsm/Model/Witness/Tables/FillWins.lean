module

public import ProverAsm.Model.Witness.Tables.Equiv

/-!
# A column of a table's fill depends on its own window only

`fill_getD_congr`: a column with a window is the same whatever the other windows, and of the height
(`fill_getD_size`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier

/-- **A column of `runs`** is the same for any windows that give it one: it depends on no other window. -/
theorem runs_getD_congr (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (row : Nat → Array K)
    (hf : WritesRows row nRows f) {out out' : Array (Array K)} (hs : out.size = N) (hs' : out'.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height)
    (hout' : ∀ c (hc : c < out'.size), out'[c].isEmpty ∨ out'[c].size = ctx.height) {c : Nat} (hc : c < N)
    (hn : (out.getD c #[]).isEmpty = false) (hn' : (out'.getD c #[]).isEmpty = false) :
    (ctx.runs N nRows f out).getD c #[] = (ctx.runs N nRows f out').getD c #[] := by
  rw [runs_eq ctx N nRows f row hf out hs hout, runs_eq ctx N nRows f row hf out' hs' hout']
  have h1 : c < out.size := hs ▸ hc
  have h2 : c < out'.size := hs' ▸ hc
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at hn hn'
  have e1 : out[c] ≠ #[] := fun e => by simp [e] at hn
  have e2 : out'[c] ≠ #[] := fun e => by simp [e] at hn'
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_mapFinIdx, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem h2, e1, e2]

/-- **A column of `runs`** that has a window is of the height. -/
theorem runs_getD_size (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (row : Nat → Array K)
    (hf : WritesRows row nRows f) {out : Array (Array K)} (hs : out.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height) {c : Nat} (hc : c < N)
    (hn : (out.getD c #[]).isEmpty = false) : ((ctx.runs N nRows f out).getD c #[]).size = ctx.height := by
  rw [runs_eq ctx N nRows f row hf out hs hout]
  have h1 : c < out.size := hs ▸ hc
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at hn
  have e1 : out[c] ≠ #[] := fun e => by simp [e] at hn
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_mapFinIdx, Array.getElem?_eq_getElem h1, e1]

/-- **A column of a table's fill** that has a window is of the height. -/
theorem fill_getD_size (t : TableKind) (ctx : FillCtx) {out : Array (Array K)}
    (hs : out.size = t.nCommittedColumns)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height) {c : Nat}
    (hc : c < t.nCommittedColumns) (hn : (out.getD c #[]).isEmpty = false) :
    ((t.fill ctx out).getD c #[]).size = ctx.height := by
  cases t with
  | arith isXor => exact runs_getD_size ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hout hc hn
  | set => exact runs_getD_size ctx 8 _ _ _ (colsBlock_writesRows _ _) hs hout hc hn
  | deref => exact runs_getD_size ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hout hc hn
  | jump => exact runs_getD_size ctx 14 _ _ _ (jumpBlock_writesRows ctx) hs hout hc hn
  | keccak => exact runs_getD_size ctx keccakN _ _ _ (keccakBlock_writesRows ctx) hs hout hc hn

/-- **A column of a table's fill** is the same for any windows that give it one. -/
theorem fill_getD_congr (t : TableKind) (ctx : FillCtx) {out out' : Array (Array K)}
    (hs : out.size = t.nCommittedColumns) (hs' : out'.size = t.nCommittedColumns)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height)
    (hout' : ∀ c (hc : c < out'.size), out'[c].isEmpty ∨ out'[c].size = ctx.height) {c : Nat}
    (hc : c < t.nCommittedColumns) (hn : (out.getD c #[]).isEmpty = false)
    (hn' : (out'.getD c #[]).isEmpty = false) :
    (t.fill ctx out).getD c #[] = (t.fill ctx out').getD c #[] := by
  cases t with
  | arith isXor =>
    exact runs_getD_congr ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hs' hout hout' hc hn hn'
  | set => exact runs_getD_congr ctx 8 _ _ _ (colsBlock_writesRows _ _) hs hs' hout hout' hc hn hn'
  | deref => exact runs_getD_congr ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hs' hout hout' hc hn hn'
  | jump => exact runs_getD_congr ctx 14 _ _ _ (jumpBlock_writesRows ctx) hs hs' hout hout' hc hn hn'
  | keccak => exact runs_getD_congr ctx keccakN _ _ _ (keccakBlock_writesRows ctx) hs hs' hout hout' hc hn hn'

end ProverAsm.Model.Witness.Tables

end
