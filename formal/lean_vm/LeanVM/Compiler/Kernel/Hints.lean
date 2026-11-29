/-
  LeanVM.Compiler.Kernel.Hints

  The hints of a placed function's emitted code, from its placed statements alone, and the
  hints by position.
-/

module

public import LeanVM.Compiler.Sound.Ops
public import LeanVM.Compiler.Hoist
import all Init.Data.String.Search

/-!
# The hints of the emitted code

`emitFn` builds the code in arrays the kernel evaluates as lists. Only a statement's first
instruction carries its hints (and a call's or a fused `match`'s first store its frame's
reservation), so the hints of the emitted code are a function of the placed statements alone:

* `stmtHints`, `blockHints`, `armsHints`, `stagesHints`: the hints of each instruction of a
  statement, block, arms, stages; `emitFn_hints`: the emitted code's hints are `blockHints`;
* `hintsSparse k hs`: the nonempty hint lists of `hs`, each with its position from `k`;
* by parts: `blockHints_append`, `hintsSparse_append`, the lengths (`blockHints_length` and the
  like), so the hints by position of a long function are computed by runs of statements.
-/

namespace LeanVM.Compiler

open LeanVM.Guest LeanVM.Semantics

@[expose] public section

mutual
/-- The hints of each instruction of a placed statement. -/
def stmtHints : PStmt → List (List LHint)
  | .op hints _ => [hints]
  | .ite hints _ _ _ zero hasElse _ _ nonzero =>
      [hints, []] ++ blockHints zero ++ (if hasElse then [[], []] ++ blockHints nonzero else [])
  | .chain hints _ _ _ _ _ _ stages => [hints, [], []] ++ stagesHints stages
  | .call hints c => (emitCall hints c).map (·.hints)
  | .loopNext hints callee nfp entry oc one args consts =>
      (emitLoopNext hints callee nfp entry oc one args consts).map (·.hints)
  | .dispatch hints callees nfp joinCell x entry one first args rets =>
      (emitDispatch 0 hints callees nfp joinCell x entry one first args rets).map (·.hints)
  | .ret hints _ => [hints]
  | .halt hints _ _ => [hints, []]

/-- The hints of each instruction of a block. -/
def blockHints : List PStmt → List (List LHint)
  | [] => []
  | s :: ss => stmtHints s ++ blockHints ss

/-- The hints of each instruction of a `match`'s arms. -/
def armsHints : List (List PStmt) → List (List LHint)
  | [] => []
  | a :: as => blockHints a ++ armsHints as

/-- The hints of each instruction of a chain's stages. -/
def stagesHints : List (List (List PStmt)) → List (List LHint)
  | [] => []
  | s :: ss => armsHints s ++ stagesHints ss
end

/-- The hints of code being emitted. -/
def hintsR (code : Rev LInstr) : List (List LHint) := code.toList.map (·.hints)

theorem hintsR_push (code : Rev LInstr) (i : LInstr) : hintsR (code.push i) = hintsR code ++ [i.hints] := by
  simp [hintsR]

theorem hintsR_appendList (code : Rev LInstr) (is : List LInstr) :
    hintsR (code.appendList is) = hintsR code ++ is.map (·.hints) := by
  simp [hintsR]

theorem emitDispatch_hints (pos : Nat) (hints : List LHint) (callees : List String)
    (nfp joinCell x entry one : Cell) (first : Nat) (args rets : List Cell) :
    (emitDispatch pos hints callees nfp joinCell x entry one first args rets).map (·.hints) =
      (emitDispatch 0 hints callees nfp joinCell x entry one first args rets).map (·.hints) := by
  simp [emitDispatch, bare]

mutual
theorem emitStmt_hints (f : String) : ∀ (s : PStmt) (acc : Rev LInstr × Rev Fill),
    hintsR (emitStmt f s acc).1 = hintsR acc.1 ++ stmtHints s
  | .op _ _, (code, fills) => by simp [emitStmt, stmtHints, hintsR_push]
  | .ite hints c bdest sfp zero hasElse edest one nonzero, (code, fills) => by
      cases hasElse <;> simp [emitStmt, stmtHints, emitBlock_hints, hintsR_push, bare]
  | .chain _ join x entry one sfp firsts stages, (code, fills) => by
      simp only [emitStmt, stmtHints]
      rw [emitStages_hints]
      simp [hintsR_push, bare]
  | .call _ c, (code, fills) => by simp [emitStmt, stmtHints, hintsR_appendList]
  | .loopNext _ _ _ _ _ _ _ _, (code, fills) => by
      simp [emitStmt, stmtHints, hintsR_appendList]
  | .dispatch _ _ _ _ _ _ _ _ _ _, (code, fills) => by
      simp only [emitStmt, stmtHints]
      rw [hintsR_appendList, emitDispatch_hints]
  | .ret _ _, (code, fills) => by simp [emitStmt, stmtHints, hintsR_push]
  | .halt _ _ _, (code, fills) => by simp [emitStmt, stmtHints, hintsR_push, bare]

theorem emitBlock_hints (f : String) : ∀ (b : List PStmt) (acc : Rev LInstr × Rev Fill),
    hintsR (emitBlock f b acc).1 = hintsR acc.1 ++ blockHints b
  | [], _ => by simp [emitBlock, blockHints]
  | s :: ss, acc => by
      rw [emitBlock, emitBlock_hints f ss, emitStmt_hints f s, blockHints, List.append_assoc]

theorem emitArms_hints (f : String) (first : Nat) : ∀ (as : List (List PStmt)) (j : Nat)
    (acc : Rev LInstr × Rev Fill),
    hintsR (emitArms f first as j acc).1 = hintsR acc.1 ++ armsHints as
  | [], _, _ => by simp [emitArms, armsHints]
  | a :: as, j, (code, fills) => by
      rw [emitArms, emitArms_hints f first as, emitBlock_hints, armsHints, List.append_assoc]

theorem emitStages_hints (f : String) : ∀ (firsts : List Nat) (ss : List (List (List PStmt)))
    (acc : Rev LInstr × Rev Fill),
    hintsR (emitStages f firsts ss acc).1 = hintsR acc.1 ++ stagesHints ss
  | _, [], _ => by simp [emitStages, stagesHints]
  | firsts, s :: ss, acc => by
      rw [emitStages, emitStages_hints f firsts.tail ss, emitArms_hints, stagesHints,
        List.append_assoc]
end

/-- **The hints of a placed function's code** are its statements'. -/
theorem emitFn_hints (p : PFn) : (emitFn p).1.code.toList.map (·.hints) = blockHints p.body := by
  have h := emitBlock_hints p.name p.body ({}, {})
  simpa [emitFn, hintsR] using h

/-! ## Lengths -/

theorem blockHints_length (b : List PStmt) : (blockHints b).length = blockSize b := by
  have h := congrArg List.length (emitBlock_hints "" b ({}, {}))
  have hs := emitBlockSize "" b ({}, {})
  simp only [hintsR, List.length_append, List.length_map, Rev.toList_empty, List.length_nil,
    Nat.zero_add] at h
  simp only [Nat.zero_add] at hs
  rw [← h, ← hs, Rev.size_eq_length]

theorem stmtHints_length (s : PStmt) : (stmtHints s).length = stmtSize s := by
  have h := blockHints_length [s]
  simpa [blockHints, blockSize] using h

theorem armsHints_length : ∀ (as : List (List PStmt)), (armsHints as).length = armsSize as
  | [] => rfl
  | a :: as => by rw [armsHints, armsSize, List.length_append, blockHints_length, armsHints_length as]

theorem stagesHints_length : ∀ (ss : List (List (List PStmt))), (stagesHints ss).length = stagesSize ss
  | [] => rfl
  | s :: ss => by
      rw [stagesHints, stagesSize, List.length_append, armsHints_length, stagesHints_length ss]

theorem blockHints_append : ∀ (a b : List PStmt), blockHints (a ++ b) = blockHints a ++ blockHints b
  | [], _ => rfl
  | s :: a, b => by rw [List.cons_append, blockHints, blockHints, blockHints_append a b, List.append_assoc]

theorem armsHints_append : ∀ (a b : List (List PStmt)), armsHints (a ++ b) = armsHints a ++ armsHints b
  | [], _ => rfl
  | s :: a, b => by rw [List.cons_append, armsHints, armsHints, armsHints_append a b, List.append_assoc]

theorem stagesHints_append : ∀ (a b : List (List (List PStmt))),
    stagesHints (a ++ b) = stagesHints a ++ stagesHints b
  | [], _ => rfl
  | s :: a, b => by
      rw [List.cons_append, stagesHints, stagesHints, stagesHints_append a b, List.append_assoc]

/-! ## The hints by position -/

/-- **The nonempty hint lists of `hs`**, each with its position, the first's `k`. -/
def hintsSparse : Nat → List (List LHint) → List (Nat × List LHint)
  | _, [] => []
  | k, h :: hs => if h.isEmpty then hintsSparse (k + 1) hs else (k, h) :: hintsSparse (k + 1) hs

theorem hintsSparse_append : ∀ (k : Nat) (a b : List (List LHint)),
    hintsSparse k (a ++ b) = hintsSparse k a ++ hintsSparse (k + a.length) b
  | k, [], b => by simp [hintsSparse]
  | k, h :: a, b => by
      have e : k + 1 + a.length = k + (h :: a).length := by simp; omega
      rw [List.cons_append, hintsSparse, hintsSparse, hintsSparse_append (k + 1) a b, e]
      split <;> rfl

/-! ## Witness stream names -/

/-- **`streamNameOk` for the kernel**: `String.any` exposes no body to the kernel, the list of a
string's characters does. -/
def streamNameOkK (s : String) : Bool := !s.isEmpty && !s.toList.any Char.isWhitespace

theorem streamNameOkK_eq (s : String) : streamNameOkK s = streamNameOk s := by
  simp only [streamNameOkK, streamNameOk, String.any, String.contains_bool_eq]

end
end LeanVM.Compiler
