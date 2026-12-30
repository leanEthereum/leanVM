/-
  LeanVM.Compiler.Sound.Fills

  The jump table slots a placed statement fills, as a function of its position, and the proof
  that emission records exactly them.
-/

module

public import LeanVM.Compiler.Sound.Ops

/-!
# The jump table slots of a placed statement

`blockFills f b pos` lists the slots the block `b` of the function `f` fills when its first
instruction is `pos`: arm `j` of a stage whose table is at `first` fills slot `first + j` with
`KVal.at f q`, `q` the arm's first instruction. `emitFn_fills` says `emitFn` returns them.
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

mutual
/-- The slots a placed statement fills. -/
def stmtFills (f : FnId) : PStmt → Nat → List Fill
  | .ite _ _ _ _ zero hasElse _ _ nonzero, pos =>
      blockFills f zero (pos + 2) ++
        (if hasElse then blockFills f nonzero (elseAt pos zero hasElse) else [])
  | .chain _ _ _ _ _ _ firsts stages, pos => stagesFills f firsts stages (pos + 3)
  | _, _ => []

def blockFills (f : FnId) : List PStmt → Nat → List Fill
  | [], _ => []
  | s :: ss, pos => stmtFills f s pos ++ blockFills f ss (pos + stmtSize s)

def armsFills (f : FnId) (first : Nat) : List (List PStmt) → Nat → Nat → List Fill
  | [], _, _ => []
  | a :: as, j, pos =>
      (first + j, KVal.at f pos) :: (blockFills f a pos ++
        armsFills f first as (j + 1) (pos + blockSize a))

def stagesFills (f : FnId) : List Nat → List (List (List PStmt)) → Nat → List Fill
  | _, [], _ => []
  | firsts, s :: ss, pos =>
      armsFills f (firsts.headD 0) s 0 pos ++ stagesFills f firsts.tail ss (pos + armsSize s)
end

theorem blockFills_append (f : FnId) (a b : List PStmt) (pos : Nat) :
    blockFills f (a ++ b) pos = blockFills f a pos ++ blockFills f b (pos + blockSize a) := by
  induction a generalizing pos with
  | nil => simp [blockFills, blockSize]
  | cons s ss ih => simp [blockFills, blockSize, ih, Nat.add_assoc]

theorem blockSize_append (a b : List PStmt) : blockSize (a ++ b) = blockSize a + blockSize b := by
  induction a with
  | nil => simp [blockSize]
  | cons s ss ih => simp [blockSize, ih, Nat.add_assoc]

theorem size_emitStmt (f : FnId) (s : PStmt) (acc : Rev LInstr × Rev Fill) :
    (emitStmt f s acc).1.size = acc.1.size + stmtSize s := by
  have h := congrArg List.length (emitStmt_ops f s acc)
  simpa only [opsR_length, List.length_append, stmtOps_length] using h

theorem size_emitBlock (f : FnId) (b : List PStmt) (acc : Rev LInstr × Rev Fill) :
    (emitBlock f b acc).1.size = acc.1.size + blockSize b := emitBlockSize f b acc

theorem size_emitArms (f : FnId) (first : Nat) (as : List (List PStmt)) (j : Nat)
    (acc : Rev LInstr × Rev Fill) :
    (emitArms f first as j acc).1.size = acc.1.size + armsSize as := by
  have h := congrArg List.length (emitArms_ops f first as j acc)
  simpa only [opsR_length, List.length_append, armsOps_length] using h

mutual
theorem emitStmt_fills (f : FnId) : ∀ (s : PStmt) (acc : Rev LInstr × Rev Fill),
    (emitStmt f s acc).2.toList = acc.2.toList ++ stmtFills f s acc.1.size
  | .op _ _, (code, fills) => by simp [emitStmt, stmtFills]
  | .ite hints c bdest sfp zero hasElse edest one nonzero, (code, fills) => by
      have hz := emitBlock_fills f zero
        (((code.push ⟨.set bdest (.local (elseAt code.size zero hasElse)), hints⟩).push
          (bare (.jump c bdest sfp))), fills)
      have hsz := size_emitBlock f zero
        (((code.push ⟨.set bdest (.local (elseAt code.size zero hasElse)), hints⟩).push
          (bare (.jump c bdest sfp))), fills)
      cases hasElse with
      | false =>
          simp only [emitStmt, stmtFills, elseAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Nat.add_zero, Rev.size_push] at hz ⊢
          rw [hz]
          simp
      | true =>
          have hn := emitBlock_fills f nonzero
          simp only [emitStmt, stmtFills, elseAt, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
            Rev.size_push] at hz hsz ⊢
          rw [hn, hz]
          simp only [Rev.size_push, hsz, List.append_assoc]
  | .chain _ join x entry one sfp firsts stages, (code, fills) => by
      simp only [emitStmt, stmtFills]
      rw [emitStages_fills]
      simp [Rev.size_push]
  | .call _ c, (code, fills) => by simp [emitStmt, stmtFills]
  | .loopNext _ _ _ _ _ _ _ _, (code, fills) => by simp [emitStmt, stmtFills]
  | .dispatch _ _ _ _ _ _ _ _ _ _ _, (code, fills) => by simp [emitStmt, stmtFills]
  | .ret _ _, (code, fills) => by simp [emitStmt, stmtFills]
  | .halt _ _ _, (code, fills) => by simp [emitStmt, stmtFills]

theorem emitBlock_fills (f : FnId) : ∀ (b : List PStmt) (acc : Rev LInstr × Rev Fill),
    (emitBlock f b acc).2.toList = acc.2.toList ++ blockFills f b acc.1.size
  | [], _ => by simp [emitBlock, blockFills]
  | s :: ss, acc => by
      rw [emitBlock, emitBlock_fills f ss, emitStmt_fills f s, size_emitStmt, blockFills,
        List.append_assoc]

theorem emitArms_fills (f : FnId) (first : Nat) : ∀ (as : List (List PStmt)) (j : Nat)
    (acc : Rev LInstr × Rev Fill),
    (emitArms f first as j acc).2.toList = acc.2.toList ++ armsFills f first as j acc.1.size
  | [], _, _ => by simp [emitArms, armsFills]
  | a :: as, j, (code, fills) => by
      rw [emitArms, emitArms_fills f first as, emitBlock_fills f a, size_emitBlock, armsFills]
      simp

theorem emitStages_fills (f : FnId) : ∀ (firsts : List Nat) (ss : List (List (List PStmt)))
    (acc : Rev LInstr × Rev Fill),
    (emitStages f firsts ss acc).2.toList = acc.2.toList ++ stagesFills f firsts ss acc.1.size
  | _, [], _ => by simp [emitStages, stagesFills]
  | firsts, s :: ss, acc => by
      rw [emitStages, emitStages_fills f firsts.tail ss, emitArms_fills f (firsts.headD 0) s,
        size_emitArms, stagesFills, List.append_assoc]
end

/-- **Emission records a body's jump table slots.** -/
theorem emitFn_fills (p : PFn) : (emitFn p).2.toList = blockFills p.id p.body 0 := by
  have h := emitBlock_fills p.id p.body ({}, {})
  simpa [emitFn] using h

/-! ## Arms -/

theorem armsSize_take_succ : ∀ (as : List (List PStmt)) (j : ℕ) (hj : j < as.length),
    armsSize (as.take (j + 1)) = armsSize (as.take j) + blockSize as[j]
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: as, 0, _ => by simp [armsSize]
  | a :: as, j + 1, hj => by
      have := armsSize_take_succ as j (Nat.lt_of_succ_lt_succ hj)
      simp only [List.take_succ_cons, armsSize, List.getElem_cons_succ, this]
      omega

/-- Arm `j`'s slot and the slots its block fills are among the stage's. -/
theorem armsFills_mem (f : FnId) (first : ℕ) : ∀ (as : List (List PStmt)) (j₀ pos j : ℕ)
    (hj : j < as.length),
    (first + (j₀ + j), KVal.at f (pos + armsSize (as.take j))) ∈ armsFills f first as j₀ pos ∧
      ∀ x ∈ blockFills f as[j] (pos + armsSize (as.take j)), x ∈ armsFills f first as j₀ pos
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: as, j₀, pos, 0, _ => by
      simp only [armsFills, List.take_zero, armsSize, Nat.add_zero, List.getElem_cons_zero,
        List.mem_cons, List.mem_append]
      exact ⟨Or.inl trivial, fun x hx => Or.inr (Or.inl hx)⟩
  | a :: as, j₀, pos, j + 1, hj => by
      obtain ⟨h1, h2⟩ := armsFills_mem f first as (j₀ + 1) (pos + blockSize a) j
        (Nat.lt_of_succ_lt_succ hj)
      have e : pos + blockSize a + armsSize (as.take j) =
          pos + armsSize ((a :: as).take (j + 1)) := by
        simp only [List.take_succ_cons, armsSize]
        omega
      have e' : j₀ + 1 + j = j₀ + (j + 1) := by omega
      rw [e, e'] at h1
      rw [e] at h2
      simp only [armsFills, List.mem_cons, List.mem_append, List.getElem_cons_succ]
      exact ⟨Or.inr (Or.inr h1), fun x hx => Or.inr (Or.inr (h2 x hx))⟩

/-- An entry `List.lookup` finds is in the list. -/
theorem mem_of_lookup {l : List (ℕ × ℕ × ℕ × ℕ)} {k : ℕ} {b : ℕ × ℕ × ℕ} (h : l.lookup k = some b) :
    (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

end
end LeanVM.Compiler
