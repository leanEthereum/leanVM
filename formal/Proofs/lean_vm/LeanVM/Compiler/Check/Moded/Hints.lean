module

public import LeanVM.Compiler.Check.Moded.Pieces

/-!
# The hints by position, in one pass

`hintsN body` is `hintsSparse 0 (blockHints body)`, the position a literal at each step and no list appended to another.
-/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-- The hints found, the last first. -/
abbrev Acc := List (ℕ × List LHint)

variable {β : Type}

/-- The hints `hs` at `pos` onto `acc`, if any. -/
def putA (hs : List LHint) (pos : ℕ) (acc : Acc) (k : Acc → β) : β :=
  List.casesOn (motive := fun _ => β) hs (k acc) fun x xs => k ((pos, x :: xs) :: acc)

/-- The hints of a statement, a block, arms or stages at a position, by the recursor `r`: the kernel evaluates it with
no tuple of the parts' values. -/
local macro "col_rec% " r:term:max b:term:max : term =>
  `($r
    (motive_1 := fun _ => ℕ → Acc → (ℕ → Acc → $b) → $b)
    (motive_2 := fun _ => ℕ → Acc → (ℕ → Acc → $b) → $b)
    (motive_3 := fun _ => ℕ → Acc → (ℕ → Acc → $b) → $b)
    (motive_4 := fun _ => ℕ → Acc → (ℕ → Acc → $b) → $b)
    (op := fun hs _ pos acc k => putA hs pos acc fun acc => natSeqK (Nat.succ pos) fun pos => k pos acc)
    (ite := fun hs _ _ _ _ hasElse _ _ _ iz inz pos acc k => putA hs pos acc fun acc =>
      natSeqK (Nat.add pos 2) fun pos => iz pos acc fun pos acc =>
        ife hasElse (natSeqK (Nat.add pos 2) fun pos => inz pos acc k) (k pos acc))
    (chain := fun hs _ _ _ _ _ _ _ ist pos acc k => putA hs pos acc fun acc =>
      natSeqK (Nat.add pos 3) fun pos => ist pos acc k)
    (call := fun hs c pos acc k => putA hs pos acc fun acc =>
      putA [callRes c] (ife c.tail (Nat.succ pos) (Nat.add pos 2)) acc fun acc =>
      natSeqK (Nat.add pos (stmtSize (.call hs c))) fun pos => k pos acc)
    (loopNext := fun hs _ _ _ _ _ args _ pos acc k => putA hs pos acc fun acc =>
      natSeqK (Nat.add pos (1 + args.length + 4)) fun pos => k pos acc)
    (dispatch := fun hs gs nfp _ x _ _ _ _ args rets pos acc k => putA (hs ++ [.allocFrameSel nfp x gs]) pos acc
      fun acc => natSeqK (Nat.add pos (args.length + 6 + rets.length)) fun pos => k pos acc)
    (ret := fun hs _ pos acc k => putA hs pos acc fun acc => natSeqK (Nat.succ pos) fun pos => k pos acc)
    (halt := fun hs _ _ pos acc k => putA hs pos acc fun acc => natSeqK (Nat.add pos 2) fun pos => k pos acc)
    (fun pos acc k => k pos acc)
    (fun _ _ is iss pos acc k => is pos acc fun pos acc => iss pos acc k)
    (fun pos acc k => k pos acc)
    (fun _ _ is iss pos acc k => is pos acc fun pos acc => iss pos acc k)
    (fun pos acc k => k pos acc)
    (fun _ _ is iss pos acc k => is pos acc fun pos acc => iss pos acc k))

/-- A statement's hints from `pos`, onto `acc`. -/
noncomputable def colS (s : PStmt) : ℕ → Acc → (ℕ → Acc → β) → β := (col_rec% PStmt.rec β) s
/-- A block's. -/
noncomputable def colL (l : List PStmt) : ℕ → Acc → (ℕ → Acc → β) → β := (col_rec% PStmt.rec_1 β) l
/-- The stages' of a chain. -/
noncomputable def colSts (l : List (List (List PStmt))) : ℕ → Acc → (ℕ → Acc → β) → β := (col_rec% PStmt.rec_2 β) l
/-- The arms' of a branch. -/
noncomputable def colAs (l : List (List PStmt)) : ℕ → Acc → (ℕ → Acc → β) → β := (col_rec% PStmt.rec_3 β) l

/-- `l` reversed, onto the argument. -/
noncomputable def revA (l : Acc) : Acc → Acc :=
  List.rec (motive := fun _ => Acc → Acc) (fun r => r) (fun x _ ih r => ih (x :: r)) l

/-- **The hints of a body by position.** -/
noncomputable def hintsN (body : List PStmt) : List (ℕ × List LHint) := colL body 0 [] fun _ acc => revA acc []

theorem putA_eq (hs : List LHint) (pos : ℕ) (acc : Acc) (k : Acc → β) :
    putA hs pos acc k = k ((hintsSparse pos [hs]).reverse ++ acc) := by
  cases hs <;> simp [putA, hintsSparse]

theorem sparse_append_rev (pos : ℕ) (a b : List (List LHint)) (acc : Acc) :
    (hintsSparse (pos + a.length) b).reverse ++ ((hintsSparse pos a).reverse ++ acc) =
    (hintsSparse pos (a ++ b)).reverse ++ acc := by
  rw [hintsSparse_append, List.reverse_append, List.append_assoc]

/-- Instructions without hints after `hs` add nothing. -/
theorem sparse_bare (pos : ℕ) (hs : List LHint) {tl : List (List LHint)} (h : ∀ x ∈ tl, x = []) :
    hintsSparse pos (hs :: tl) = hintsSparse pos [hs] := by
  have : ∀ (tl : List (List LHint)) (p : ℕ), (∀ x ∈ tl, x = []) → hintsSparse p tl = [] := by
    intro tl
    induction tl with
    | nil => intro p _; rfl
    | cons x tl ih =>
        intro p h
        obtain ⟨rfl, h'⟩ := List.forall_mem_cons.mp h
        simpa [hintsSparse] using ih _ h'
  simp only [hintsSparse, this tl _ h]

mutual
theorem colS_eq : ∀ (s : PStmt) (pos : ℕ) (acc : Acc) (k : ℕ → Acc → β),
    colS s pos acc k = k (pos + stmtSize s) ((hintsSparse pos (stmtHints s)).reverse ++ acc)
  | .op hs _, pos, acc, k => by
      change putA hs pos acc (fun acc => natSeqK (Nat.succ pos) fun pos => k pos acc) = _
      rw [putA_eq, natSeqK_eq, stmtHints, stmtSize]
  | .ite hs c b sfp zero hasElse ed one nonzero, pos, acc, k => by
      change putA hs pos acc (fun acc => natSeqK (Nat.add pos 2) fun pos => colL zero pos acc fun pos acc =>
        ife hasElse (natSeqK (Nat.add pos 2) fun pos => colL nonzero pos acc k) (k pos acc)) = _
      rw [putA_eq, natSeqK_eq, colL_eq zero, ife_eq, ← sparse_bare pos hs (tl := [[]]) (by simp)]
      have h1 := sparse_append_rev pos [hs, []] (blockHints zero) acc
      have e1 : (pos + 2 : ℕ) = pos + [hs, []].length := rfl
      cases hasElse with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, stmtHints, stmtSize, List.append_nil, Nat.add_zero]
          rw [← h1]
          congr 1
          change pos + 2 + _ = _; omega
      | true =>
          simp only [↓reduceIte, stmtHints, stmtSize, natSeqK_eq]
          rw [colL_eq nonzero]
          have h2 := sparse_append_rev pos ([hs, []] ++ blockHints zero) ([[], []] ++ blockHints nonzero) acc
          rw [← h2, ← h1]
          congr 1
          · change pos + 2 + _ + 2 + _ = _; omega
          · congr 2
            rw [List.length_append, blockHints_length]
            change _ = hintsSparse _ ([] :: [] :: blockHints nonzero)
            rw [hintsSparse, hintsSparse]
            simp only [List.isEmpty_nil, ↓reduceIte]
            congr 1
            change pos + 2 + _ + 2 = _; simp; omega
  | .chain hs join x entry one sfp firsts stages, pos, acc, k => by
      change putA hs pos acc (fun acc => natSeqK (Nat.add pos 3) fun pos => colSts stages pos acc k) = _
      rw [putA_eq, natSeqK_eq, colSts_eq stages, ← sparse_bare pos hs (tl := [[], []]) (by simp)]
      have h1 := sparse_append_rev pos [hs, [], []] (stagesHints stages) acc
      rw [stmtHints, stmtSize, ← h1]
      congr 1
      change pos + 3 + _ = _; omega
  | .call hs c, pos, acc, k => by
      obtain ⟨tl, he, htl⟩ := stmtHints_call hs c
      change putA hs pos acc (fun acc => putA [callRes c] (ife c.tail (Nat.succ pos) (Nat.add pos 2)) acc fun acc =>
        natSeqK (Nat.add pos (stmtSize (.call hs c))) fun pos => k pos acc) = _
      rw [putA_eq, putA_eq, natSeqK_eq, he, ife_eq]
      cases c.tail with
      | false =>
          have h1 := sparse_append_rev pos [hs, []] ([callRes c] :: tl) acc
          rw [sparse_bare pos hs (tl := [[]]) (by simp), sparse_bare _ _ htl] at h1
          exact congrArg (k _) h1
      | true =>
          have h1 := sparse_append_rev pos [hs] ([callRes c] :: tl) acc
          rw [sparse_bare _ _ htl] at h1
          exact congrArg (k _) h1
  | .loopNext hs a b c d e f g, pos, acc, k => by
      obtain ⟨tl, he, htl⟩ := stmtHints_loopNext hs a b c d e f g
      change putA hs pos acc (fun acc => natSeqK (Nat.add pos (1 + f.length + 4)) fun pos => k pos acc) = _
      rw [putA_eq, natSeqK_eq, he, sparse_bare _ _ htl, stmtSize]; rfl
  | .dispatch hs a b c d e f sfp g h i, pos, acc, k => by
      obtain ⟨tl, he, htl⟩ := stmtHints_dispatch hs a b c d e f sfp g h i
      change putA (hs ++ [.allocFrameSel b d a]) pos acc
        (fun acc => natSeqK (Nat.add pos (h.length + 6 + i.length)) fun pos => k pos acc) = _
      rw [putA_eq, natSeqK_eq, he, sparse_bare _ _ htl, stmtSize]; rfl
  | .ret hs a, pos, acc, k => by
      change putA hs pos acc (fun acc => natSeqK (Nat.succ pos) fun pos => k pos acc) = _
      rw [putA_eq, natSeqK_eq, stmtHints, stmtSize]
  | .halt hs a b, pos, acc, k => by
      change putA hs pos acc (fun acc => natSeqK (Nat.add pos 2) fun pos => k pos acc) = _
      rw [putA_eq, natSeqK_eq, stmtHints, sparse_bare _ _ (by simp), stmtSize]; rfl

theorem colL_eq : ∀ (ps : List PStmt) (pos : ℕ) (acc : Acc) (k : ℕ → Acc → β),
    colL ps pos acc k = k (pos + blockSize ps) ((hintsSparse pos (blockHints ps)).reverse ++ acc)
  | [], _, _, _ => rfl
  | s :: ss, pos, acc, k => by
      change colS s pos acc (fun pos acc => colL ss pos acc k) = _
      rw [colS_eq s, colL_eq ss, blockHints, blockSize, ← sparse_append_rev, stmtHints_length, Nat.add_assoc]

theorem colAs_eq : ∀ (as : List (List PStmt)) (pos : ℕ) (acc : Acc) (k : ℕ → Acc → β),
    colAs as pos acc k = k (pos + armsSize as) ((hintsSparse pos (armsHints as)).reverse ++ acc)
  | [], _, _, _ => rfl
  | s :: ss, pos, acc, k => by
      change colL s pos acc (fun pos acc => colAs ss pos acc k) = _
      rw [colL_eq s, colAs_eq ss, armsHints, armsSize, ← sparse_append_rev, blockHints_length, Nat.add_assoc]

theorem colSts_eq : ∀ (as : List (List (List PStmt))) (pos : ℕ) (acc : Acc) (k : ℕ → Acc → β),
    colSts as pos acc k = k (pos + stagesSize as) ((hintsSparse pos (stagesHints as)).reverse ++ acc)
  | [], _, _, _ => rfl
  | s :: ss, pos, acc, k => by
      change colAs s pos acc (fun pos acc => colSts ss pos acc k) = _
      rw [colAs_eq s, colSts_eq ss, stagesHints, stagesSize, ← sparse_append_rev, armsHints_length,
        Nat.add_assoc]
end

theorem revA_eq : ∀ (l r : Acc), revA l r = l.reverse ++ r
  | [], _ => rfl
  | x :: l, r => by
      have e : revA (x :: l) r = revA l (x :: r) := rfl
      rw [e, revA_eq l]; simp

theorem hintsN_eq (body : List PStmt) : hintsN body = hintsSparse 0 (blockHints body) := by
  unfold hintsN
  rw [colL_eq, revA_eq]; simp

end
end LeanVM.Compiler.ModedWalk
