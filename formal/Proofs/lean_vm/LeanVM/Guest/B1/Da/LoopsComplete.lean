/-
  LeanVM.Guest.B1.Da.LoopsComplete

  The DA loops, completely: each block holds on the words an honest run leaves in memory, so each
  loop runs to its end.
-/

module

import LeanVM.Guest.B1.Da.VerifyChk
import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.B1.Digest.LoopComplete
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Da.Nodes
import LeanVM.Guest.ValRef
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.da_pad_loop0
import LeanVM.Guest.Data.ValNames.da_verify_blob_loop0
import LeanVM.Guest.Data.ValNames.da_verify_loop0

/-!
# The loops, completely

The blocks (`LoopBlock`) of `da_verify_loop0` (blob `x`'s check, its root at `roots·x³`) and
`da_pad_loop0` (a padding blob's root), each from the memory words it reads and writes;
`loopPre_of_body` reads a block off a body checked as a block and its closing tail call.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Core LeanVM.Guest.B1.Digest

@[expose] public section

/-- A loop's step: the next counter `x·g` and the test `x·g + N`, from cell `c` on. -/
def stepAtC (c : ℕ) : List Stmt :=
  [.atom (.const (.n c) (word 2 0)), .atom (.mul (.n (c + 1)) (.n 0) (.n c)),
    .atom (.add (.n (c + 2)) (.n (c + 1)) (.n 1)), .atom (.const (.n (c + 3)) (word 2 0)),
    .atom (.mul (.n (c + 4)) (.n 0) (.n (c + 3)))]

/-- A loop's closing tail call from its step at cell `c`. -/
def tailAt (f : FnId) (c n : ℕ) : List Stmt :=
  [.callIf (.n (c + 2)) f (.n (c + 4) :: (List.range n).map fun k => V.n (k + 1)), .ret []]

/-- `da_verify_loop0`'s block: blob `x`'s check on the weights, its root's three cells at
`roots·x³`. -/
def blobLPre : List Stmt :=
  [.call fn_idx% «da_verify_blob» [.n (val% «da_verify_loop0» "weights")]
      [.n (val% «da_verify_loop0» "b0"), .n (val% «da_verify_loop0» "b1"), .n (val% «da_verify_loop0» "b2")],
    .atom (.mul (.n (val% «da_verify_loop0» "slot~0")) (.n (val% «da_verify_loop0» "xi")) (.n (val% «da_verify_loop0» "xi"))),
    .atom (.mul (.n (val% «da_verify_loop0» "slot~1")) (.n (val% «da_verify_loop0» "slot~0")) (.n (val% «da_verify_loop0» "xi"))),
    .atom (.mul (.n (val% «da_verify_loop0» "slot")) (.n (val% «da_verify_loop0» "roots")) (.n (val% «da_verify_loop0» "slot~1"))),
    .atom (.load (.n (val% «da_verify_loop0» "b0")) (.n (val% «da_verify_loop0» "slot")) 0),
    .atom (.load (.n (val% «da_verify_loop0» "b1")) (.n (val% «da_verify_loop0» "slot")) 1),
    .atom (.load (.n (val% «da_verify_loop0» "b2")) (.n (val% «da_verify_loop0» "slot")) 2)] ⧺ stepAtC 10

/-- `da_pad_loop0`'s block: the padding blob's root's three cells at `roots·n_blob³·x³`. -/
def padLPre : List Stmt :=
  [.atom (.mul (.n (val% «da_pad_loop0» "pad~0")) (.n (val% «da_pad_loop0» "n_blob_g")) (.n (val% «da_pad_loop0» "n_blob_g"))),
    .atom (.mul (.n (val% «da_pad_loop0» "pad~1")) (.n (val% «da_pad_loop0» "pad~0")) (.n (val% «da_pad_loop0» "n_blob_g"))),
    .atom (.mul (.n (val% «da_pad_loop0» "pad~2")) (.n (val% «da_pad_loop0» "roots")) (.n (val% «da_pad_loop0» "pad~1"))),
    .atom (.mul (.n (val% «da_pad_loop0» "pad~3")) (.n (val% «da_pad_loop0» "xd")) (.n (val% «da_pad_loop0» "xd"))),
    .atom (.mul (.n (val% «da_pad_loop0» "pad~4")) (.n (val% «da_pad_loop0» "pad~3")) (.n (val% «da_pad_loop0» "xd"))),
    .atom (.mul (.n (val% «da_pad_loop0» "pad")) (.n (val% «da_pad_loop0» "pad~2")) (.n (val% «da_pad_loop0» "pad~4"))),
    .atom (.const (.n (val% «da_pad_loop0» "s1#0")) (Value.eOfNat192 (guest_const% DA_PAD_BLOB_0))),
    .atom (.load (.n (val% «da_pad_loop0» "s1#0")) (.n (val% «da_pad_loop0» "pad")) 0),
    .atom (.const (.n (val% «da_pad_loop0» "s2#0")) (Value.eOfNat192 (guest_const% DA_PAD_BLOB_1))),
    .atom (.load (.n (val% «da_pad_loop0» "s2#0")) (.n (val% «da_pad_loop0» "pad")) 1),
    .atom (.const (.n (val% «da_pad_loop0» "s3#0")) (Value.eOfNat192 (guest_const% DA_PAD_BLOB_2))),
    .atom (.load (.n (val% «da_pad_loop0» "s3#0")) (.n (val% «da_pad_loop0» "pad")) 2)] ⧺ stepAtC 13

/-- `da_verify_blob_loop0(xb, weights, base)`'s block: cell `xb`'s check on `weights[xb]`, the
running sum's step from word `DA_SUM` to `DA_SUM + 1` at `base·xb`, the digest at the leaf `base·xb³`, then
the step to `xb·g` and its test `xb·g + g^128`. -/
def cellLPre : List Stmt :=
  [.atom (.mul (.n (val% «da_verify_blob_loop0» "d0~3")) (.n (val% «da_verify_blob_loop0» "weights")) (.n (val% «da_verify_blob_loop0» "xb"))), .atom (.load (.n (val% «da_verify_blob_loop0» "d0~4")) (.n (val% «da_verify_blob_loop0» "d0~3")) 0),
    .call fn_idx% «da_verify_cell» [.n (val% «da_verify_blob_loop0» "d0~4")] [.n (val% «da_verify_blob_loop0» "d0"), .n (val% «da_verify_blob_loop0» "d1"), .n (val% «da_verify_blob_loop0» "d2"), .n (val% «da_verify_blob_loop0» "s")], .atom (.mul (.n (val% «da_verify_blob_loop0» "chain")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "xb"))),
    .atom (.load (.n (val% «da_verify_blob_loop0» "s2#0")) (.n (val% «da_verify_blob_loop0» "chain")) (guest_const% DA_SUM)), .atom (.add (.n (val% «da_verify_blob_loop0» "s2#1")) (.n (val% «da_verify_blob_loop0» "s2#0")) (.n (val% «da_verify_blob_loop0» "s"))),
    .atom (.load (.n (val% «da_verify_blob_loop0» "s2#1")) (.n (val% «da_verify_blob_loop0» "chain")) (guest_const% DA_SUM + 1)), .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf~0")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "xb"))),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf~1")) (.n (val% «da_verify_blob_loop0» "leaf~0")) (.n (val% «da_verify_blob_loop0» "xb"))),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "leaf~1"))), .atom (.load (.n (val% «da_verify_blob_loop0» "d0")) (.n (val% «da_verify_blob_loop0» "leaf")) 0),
    .atom (.load (.n (val% «da_verify_blob_loop0» "d1")) (.n (val% «da_verify_blob_loop0» "leaf")) 1),
    .atom (.load (.n (val% «da_verify_blob_loop0» "d2")) (.n (val% «da_verify_blob_loop0» "leaf")) 2), .atom (.const (.n (val% «da_verify_blob_loop0» "s7#0")) (word 2 0)),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "s7#1")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "s7#0"))), .atom (.const (.n (val% «da_verify_blob_loop0» "s7#2")) (word 325 0)),
    .atom (.add (.n (val% «da_verify_blob_loop0» "s7#3")) (.n (val% «da_verify_blob_loop0» "s7#1")) (.n (val% «da_verify_blob_loop0» "s7#2"))), .atom (.const (.n (val% «da_verify_blob_loop0» "s7#4")) (word 2 0)),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "s7#5")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "s7#4")))]

/-- `da_verify_blob_loop0`'s body: its block and the tail call. -/
def cellLBody : List Stmt :=
  cellLPre ⧺ [.callIf (.n (val% «da_verify_blob_loop0» "s7#3")) fn_idx% «da_verify_blob_loop0» [.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")], .ret []]

theorem dv_loops_body : Fn.body (fn% «da_verify_loop0») = blobLPre ++
    tailAt fn_idx% «da_verify_loop0» 10 3 ∧
    Fn.body (fn% «da_pad_loop0») = padLPre ++
      tailAt fn_idx% «da_pad_loop0» 13 3 ∧
    Fn.body (fn% «da_verify_blob_loop0») = cellLBody := by
  refine ⟨stmtsEqb_sound ?_, stmtsEqb_sound ?_, stmtsEqb_sound ?_⟩ <;> decide +kernel

theorem dv_loops_shape :
    (loopShapeF (fn% «da_verify_loop0») fn_idx% «da_verify_loop0» = true ∧
      (fn% «da_verify_loop0»).params.length = 4) ∧
    (loopShapeF (fn% «da_pad_loop0») fn_idx% «da_pad_loop0» = true ∧
      (fn% «da_pad_loop0»).params.length = 4) ∧
    (fn% «da_verify_blob_loop0»).params = [.n (val% «da_verify_blob_loop0» "xb"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")] := by
  decide +kernel

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main

@[expose] public section

variable {rd : Reader}

/-! ## Blocks off bodies -/

theorem splitLoopF_append {c : V} {f : FnId} {args : List V} :
    ∀ pre : List Stmt, pre.all Stmt.flat = true →
      splitLoopF (pre ⧺ [.callIf c f args, .ret []]) = some (pre, c, f, args)
  | [], _ => rfl
  | [s], h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    simp [splitLoopF, h]
  | s :: t :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := splitLoopF_append (c := c) (f := f) (args := args) (t :: rest)
      (by simp only [List.all_cons, Bool.and_eq_true]; exact h.2)
    obtain ⟨u, rest', hu⟩ : ∃ u rest', rest ++ [Stmt.callIf c f args, Stmt.ret []] = u :: rest' := by
      cases rest <;> exact ⟨_, _, rfl⟩
    simp only [List.cons_append, hu] at ih ⊢
    rw [show splitLoopF (s :: t :: u :: rest') = if Stmt.flat s then
        (splitLoopF (t :: u :: rest')).map (fun p => (s :: p.1, p.2)) else none from rfl,
      ite_pos' h.1, ih]
    rfl

theorem loopPre_of_body {fn : Fn} {pre : List Stmt} {c : V} {f : FnId} {args : List V}
    (h : fn.body = pre ⧺ [.callIf c f args, .ret []]) (hf : pre.all Stmt.flat = true) :
    loopPre fn = pre := by
  simp [loopPre, h, splitLoopF_append pre hf]

theorem find_blobL : coreProgram.find? fn_idx% «da_verify_loop0» = some (fn% «da_verify_loop0») :=
  dv_loops_idx.1

theorem find_padL : coreProgram.find? fn_idx% «da_pad_loop0» = some (fn% «da_pad_loop0») :=
  dv_loops_idx.2

/-! ## The blocks -/

/-- **A padding blob's root** (`da_pad_loop0`) at `roots·n_blob³·x³`. -/
theorem padL_block {x N roots nb : E}
    (h : ∀ j < 3, LoadHolds rd (roots * (nb * nb * nb) * (x * x * x)) j
      ((digestCells1 daPadRoot).getD j 0)) :
    LoopBlock rd (fn% «da_pad_loop0») x N [roots, nb] := by
  obtain ⟨-, ⟨hs, hl⟩, -⟩ := dv_loops_shape
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [daPadRoot_cells, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  refine ⟨Val.ofArgs [x, N, roots, nb, nb * nb, nb * nb * nb, roots * (nb * nb * nb), x * x,
    x * x * x, roots * (nb * nb * nb) * (x * x * x), eOfNat192 (guest_const% DA_PAD_BLOB_0),
    eOfNat192 (guest_const% DA_PAD_BLOB_1), eOfNat192 (guest_const% DA_PAD_BLOB_2),
    word 2 0, x * word 2 0, x * word 2 0 + N, word 2 0, x * word 2 0],
    by rw [Main.loopShapeF_params hs hl]; rfl, ?_⟩
  rw [loopPre_of_body dv_loops_body.2.1 (by decide)]
  intro st hst
  simp only [padLPre, stepAtC, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals simp (config := {failIfUnchanged := false}) only [Stmt.Holds, Atom.Holds, ofArgs_n,
    List.getD_cons_succ, List.getD_cons_zero, and_true]
  exacts [h0, h1, h2]

/-! ## A blob's cell loop -/

end
end LeanVM.Guest.B1.Da
