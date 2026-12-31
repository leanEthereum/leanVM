/-
  LeanVM.Compiler.Kernel.Hints

  The hints of a placed function's emitted code, from its placed statements alone, and the
  hints by position.
-/

module

public import LeanVM.Compiler.Sound.Ops
public import LeanVM.Compiler.Moded

/-!
# The hints of the emitted code

`emitFn` builds the code in arrays the kernel evaluates as lists. Only a statement's first
instruction carries its hints (and the first store of a call or of a fused `match` its frame's reservation), so the
hints of the emitted code are a function of the placed statements alone:

* `stmtHints`, `blockHints`, `armsHints`, `stagesHints`: the hints of each instruction of a
  statement, block, arms, stages; `emitBlock_hints`: a block's emitted code has the hints `blockHints`;
* `hintsSparse k hs`: the nonempty hint lists of `hs`, each with its position from `k`;
* `stmtHints_call`, `stmtHints_loopNext`, `stmtHints_dispatch`: the hints of a statement of many instructions are at
  its first, and the frame's reservation of a call or of a fused `match` at its first store, past its `SET`s;
* the lengths (`blockHints_length` and the like) and `hintsSparse_append`.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Semantics

@[expose] public section

mutual
/-- The hints of each instruction of a placed statement. -/
def stmtHints : PStmt → List (List LHint)
  | .op hints _ => [hints]
  | .ite hints _ _ zero hasElse _ _ nonzero =>
      [hints, []] ++ blockHints zero ++ (if hasElse then [[], []] ++ blockHints nonzero else [])
  | .chain hints _ _ _ _ _ stages => [hints, [], []] ++ stagesHints stages
  | .call hints c => (emitCall 0 hints c).map (·.hints)
  | .loopNext hints callee nfp entry oc one args consts =>
      (emitLoopNext hints callee nfp entry oc one args consts).map (·.hints)
  | .dispatch hints callees nfp back x entry one first args rets =>
      (emitDispatch 0 hints callees nfp back x entry one first args rets).map (·.hints)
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

theorem emitCall_hints (pos : Nat) (hints : List LHint) (c : CallSite) :
    (emitCall pos hints c).map (·.hints) = (emitCall 0 hints c).map (·.hints) := by
  simp [emitCall, bare]

theorem emitDispatch_hints (pos : Nat) (hints : List LHint) (callees : List FnId)
    (nfp back x entry one : Cell) (first : Nat) (args rets : List Cell) :
    (emitDispatch pos hints callees nfp back x entry one first args rets).map (·.hints) =
      (emitDispatch 0 hints callees nfp back x entry one first args rets).map (·.hints) := by
  simp [emitDispatch, bare]

mutual
theorem emitStmt_hints (f : FnId) : ∀ (s : PStmt) (acc : Rev LInstr × Rev Fill),
    hintsR (emitStmt f s acc).1 = hintsR acc.1 ++ stmtHints s
  | .op _ _, (code, fills) => by simp [emitStmt, stmtHints, hintsR_push]
  | .ite hints c bdest zero hasElse edest one nonzero, (code, fills) => by
      cases hasElse <;> simp [emitStmt, stmtHints, emitBlock_hints, hintsR_push, bare]
  | .chain _ join x entry one firsts stages, (code, fills) => by
      simp only [emitStmt, stmtHints]
      rw [emitStages_hints]
      simp [hintsR_push, bare]
  | .call _ c, (code, fills) => by
      simp only [emitStmt, stmtHints]
      rw [hintsR_appendList, emitCall_hints]
  | .loopNext _ _ _ _ _ _ _ _, (code, fills) => by
      simp [emitStmt, stmtHints, hintsR_appendList]
  | .dispatch _ _ _ _ _ _ _ _ _ _, (code, fills) => by
      simp only [emitStmt, stmtHints]
      rw [hintsR_appendList, emitDispatch_hints]
  | .ret _ _, (code, fills) => by simp [emitStmt, stmtHints, hintsR_push]
  | .halt _ _ _, (code, fills) => by simp [emitStmt, stmtHints, hintsR_push, bare]

theorem emitBlock_hints (f : FnId) : ∀ (b : List PStmt) (acc : Rev LInstr × Rev Fill),
    hintsR (emitBlock f b acc).1 = hintsR acc.1 ++ blockHints b
  | [], _ => by simp [emitBlock, blockHints]
  | s :: ss, acc => by
      rw [emitBlock, emitBlock_hints f ss, emitStmt_hints f s, blockHints, List.append_assoc]

theorem emitArms_hints (f : FnId) (first : Nat) : ∀ (as : List (List PStmt)) (j : Nat)
    (acc : Rev LInstr × Rev Fill),
    hintsR (emitArms f first as j acc).1 = hintsR acc.1 ++ armsHints as
  | [], _, _ => by simp [emitArms, armsHints]
  | a :: as, j, (code, fills) => by
      rw [emitArms, emitArms_hints f first as, emitBlock_hints, armsHints, List.append_assoc]

theorem emitStages_hints (f : FnId) : ∀ (firsts : List Nat) (ss : List (List (List PStmt)))
    (acc : Rev LInstr × Rev Fill),
    hintsR (emitStages f firsts ss acc).1 = hintsR acc.1 ++ stagesHints ss
  | _, [], _ => by simp [emitStages, stagesHints]
  | firsts, s :: ss, acc => by
      rw [emitStages, emitStages_hints f firsts.tail ss, emitArms_hints, stagesHints,
        List.append_assoc]
end

/-! ## Lengths -/

theorem blockHints_length (b : List PStmt) : (blockHints b).length = blockSize b := by
  have h := congrArg List.length (emitBlock_hints 0 b ({}, {}))
  have hs := emitBlockSize 0 b ({}, {})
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

/-! ## Where a statement's hints are -/

theorem callStores_ne_nil (nfp back : Cell) (args : List Cell) : callStores nfp back args ≠ [] := by
  simp [callStores]

/-- The hints of a callee's stores: the frame's reservation at the first, none at the others. -/
theorem hintFirst_callStores (hs : List LHint) (nfp back : Cell) (args : List Cell) :
    ∃ tl, (hintFirst hs (callStores nfp back args)).map (·.hints) = hs :: tl ∧ ∀ l ∈ tl, l = [] := by
  obtain ⟨o, os, e⟩ := List.exists_cons_of_ne_nil (callStores_ne_nil nfp back args)
  refine ⟨os.map fun _ => [], by simp [e, hintFirst, bare, Function.comp_def], fun l hl => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
  rfl

/-- A call's hints: its own at its first instruction, none at the `SET` of the return address, its frame's reservation
at its first store. -/
theorem stmtHints_call (h : List LHint) (c : CallSite) :
    ∃ tl, stmtHints (.call h c) = h :: [] :: [callRes c] :: tl ∧ ∀ l ∈ tl, l = [] := by
  obtain ⟨tl, e, htl⟩ := hintFirst_callStores [callRes c] c.nfp c.back c.args
  refine ⟨tl ++ ([[]] ++ (callRets c.nfp c.args.length c.rets).map fun _ => []), ?_, fun l hl => ?_⟩
  · simp [stmtHints, emitCall, e, bare, Function.comp_def]
  · simp only [List.mem_append, List.mem_singleton, List.mem_map] at hl
    rcases hl with hl | rfl | ⟨_, _, rfl⟩
    · exact htl l hl
    · rfl
    · rfl

theorem stmtHints_loopNext (h : List LHint) (callee : FnId) (nfp entry oc one : Cell) (args : List Cell)
    (consts : List (Nat × Nat × Nat × Nat)) :
    ∃ tl, stmtHints (.loopNext h callee nfp entry oc one args consts) = h :: tl ∧ ∀ l ∈ tl, l = [] := by
  refine ⟨_, by simp only [stmtHints, emitLoopNext, List.cons_append, List.nil_append, List.map_cons]; rfl, ?_⟩
  intro l hl
  simp only [List.map_append, List.mem_append, List.map_map, List.mem_map, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, bare, Function.comp_apply] at hl
  rcases hl with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl

/-- A fused `match`'s hints: its own at its first instruction, its frame's reservation at its first store. -/
theorem stmtHints_dispatch (h : List LHint) (callees : List FnId) (nfp back x entry one : Cell)
    (first : Nat) (args rets : List Cell) :
    ∃ tl, stmtHints (.dispatch h callees nfp back x entry one first args rets) =
      h :: [.allocFrameSel nfp x callees] :: tl ∧ ∀ l ∈ tl, l = [] := by
  obtain ⟨tl, e, htl⟩ := hintFirst_callStores [.allocFrameSel nfp x callees] nfp back args
  refine ⟨tl ++ ([[], []] ++ (callRets nfp args.length rets).map fun _ => []), ?_, fun l hl => ?_⟩
  · simp [stmtHints, emitDispatch, e, bare, Function.comp_def]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
    rcases hl with hl | (rfl | rfl) | ⟨_, _, rfl⟩
    · exact htl l hl
    all_goals rfl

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

end
end LeanVM.Compiler
