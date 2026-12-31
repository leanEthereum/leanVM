/-
  LeanVM.Compiler.Sound.Means

  What placed statements mean, of the core statements they are placed from.
-/

module

public import LeanVM.Compiler.Sound.Spec
public import LeanVM.Compiler.Sound.Run

/-!
# What placed statements mean

`BlockSem`: placed statements mean a core construct; `StmtS`, the relation of a statement and the rest of its block;
`OB` and `HB`, the obligations and the relation of a block.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## Lists of words -/

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) :
    l₁.length = l₂.length ∧ ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), R l₁[k] l₂[k] := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons hr _ ih =>
      refine ⟨by simp [ih.1], fun k h1 h2 => ?_⟩
      cases k with
      | zero => exact hr
      | succ k => exact ih.2 k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

section

variable {κ : ℕ} {fp : K}

theorem getD_map_wd {L : MemoryImage κ} (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    (cs.map (wd L fp)).getD i 0 = wd L fp (cs.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

end

/-- Two lists of words of one length that agree at every index are equal. -/
theorem list_eq_of_getD {l l' : List E} (hl : l.length = l'.length)
    (hg : ∀ k < l.length, l.getD k 0 = l'.getD k 0) : l = l' := by
  refine List.ext_getElem hl fun k h1 h2 => ?_
  have := hg k h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem forall₂_len {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : l₁.length = l₂.length := (forall₂_getElem h).1

section

variable {κ : ℕ} {fp : K} {F : VMap Loc}

theorem valP_of_cell {L : MemoryImage κ} {v : V} {n : Cell} (h : F[v]? = some (.cell n)) :
    valP L fp F v = wd L fp n := by
  rw [valP, h]
  rfl

/-- The cells of a run hold its values, in order. -/
theorem forall₂_cells {L : MemoryImage κ} {vs : List V} {cs : List Cell}
    (h : List.Forall₂ (fun v n => wd L fp n = valP L fp F v) vs cs) :
    cs.map (wd L fp) = vs.map (valP L fp F) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

theorem map_valP_cells {L : MemoryImage κ} {vs : List V} {cells : List Cell}
    (h : List.Forall₂ (fun v n => F[v]? = some (.cell n)) vs cells) :
    vs.map (valP L fp F) = cells.map (wd L fp) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [valP_of_cell h, ih]

end

/-! ## Straight-line statements -/

/-- Every statement is one instruction. -/
def OpsOnly (ops : List PStmt) : Prop := ∀ s ∈ ops, ∃ h o, s = PStmt.op h o

section

variable {κ : ℕ} {Γ : Site κ} {fp : K}

theorem semList_append (a b : List PStmt) (pos : ℕ) (N : Prop) (kj : E → E → Prop) (kret : Prop)
    (khalt : E → E → Prop) :
    PStmt.SemList Γ fp (a ++ b) pos N kj kret khalt =
      PStmt.SemList Γ fp a pos (PStmt.SemList Γ fp b (pos + blockSize a) N kj kret khalt) kj kret
        khalt := by
  induction a generalizing pos with
  | nil => simp [PStmt.SemList, blockSize]
  | cons s ss ih =>
      simp only [List.cons_append, PStmt.SemList, ih, blockSize, Nat.add_assoc]

theorem opsOnly_nil : OpsOnly [] := fun _ h => nomatch h

end

/-! ## Statements and blocks -/

section

variable {κ : ℕ} (Γ : Site κ) (fp : K) (ctx : Ctx)

/-- The words a function returns: its frame's return cells. -/
noncomputable def retWords : List E := frameWords Γ.L fp (argBase + ctx.argCells) ctx.retCells

end

section

variable {slots : Array KVal}

theorem FillsIn.left {a b : List Fill} (h : FillsIn slots (a ++ b)) : FillsIn slots a :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem FillsIn.right {a b : List Fill} (h : FillsIn slots (a ++ b)) : FillsIn slots b :=
  fun x hx => h x (List.mem_append_right _ hx)

end

section

variable {κ : ℕ}

/-- **Placed statements mean a core construct**, of obligations `G` and relation `S`. -/
def BlockSem (Γ : Site κ) (fp : K) (ctx : Ctx) (slots : Array KVal) (B : ℕ) (blk : List PStmt)
    (G : Prop → Prop) (S : Prop → (List E → Prop) → Prop) : Prop :=
  ∀ (pos : ℕ) (N : Prop) (kj : E → E → Prop) (kretP : Prop) (khalt : E → E → Prop)
    (g next : Prop) (kret : List E → Prop), pos + blockSize blk ≤ B →
    FillsIn slots (blockFills ctx.id blk pos) → PStmt.SemList Γ fp blk pos N kj kretP khalt →
    G g → (N → g → next) → (ctx.isMain = true ∨ kretP → kret (retWords Γ fp ctx)) → S next kret

variable (Γ : Site κ) (fp : K) (G : VMap Loc) (C : CallRel) (U : FnId → List E → Prop)

/-- The obligations and the relation of a block. -/
abbrev OB (ss : List Stmt) : Prop → Prop := OblList C U Γ.L.read (valP Γ.L fp G) ss
abbrev HB (ss : List Stmt) : Prop → (List E → Prop) → Prop :=
  fun next kret => Stmt.HoldsList C Γ.L.read (valP Γ.L fp G) ss next kret

end

/-- A statement's relation, the frame's return standing for a rest that is a bare return. -/
def StmtS (C : CallRel) (rd : Reader) (σ : Val) (s : Stmt) (rest : List Stmt) :
    Prop → (List E → Prop) → Prop :=
  fun next kret => (rest = [Stmt.ret []] → kret [] → next) → Stmt.Holds C rd σ s next kret

end
end LeanVM.Compiler
