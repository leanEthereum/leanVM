/-
  LeanVM.Guest.B1.Da.LoopsComplete

  The DA loops, completely: each block holds on the words an honest run leaves in memory, so each
  loop runs to its end.
-/

module

public import LeanVM.Guest.B1.Da.VerifyChk
public import LeanVM.Guest.B1.Da.BlobChk
public import LeanVM.Guest.B1.Da.Help
public import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.B1.Digest.LoopComplete
public import LeanVM.Guest.Value.KeccakConst
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Da.VerifyDefs
public import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_pad_loop0»
import LeanVM.Guest.Data.ValNames.«da_verify_blob_loop0»
import LeanVM.Guest.Data.ValNames.«da_verify_loop0»

/-!
# The loops, completely

The blocks (`LoopBlock`) of `da_verify_loop0` (blob `x`'s check, its root at `roots·x²`) and
`da_pad_loop0` (a padding blob's root), each from the memory words it reads and writes;
`loopPre_of_body` reads a block off a body checked as a block and its closing tail call.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Guest.Core LeanVM.Guest.B1.Digest

@[expose] public section

/-- A loop's step: the next counter `x·g` and the test `x·g + N`, from cell `c` on. -/
def stepAtC (c : ℕ) : List Stmt :=
  [.atom (.const (.n c) (word 2 0)), .atom (.mul (.n (c + 1)) (.n 0) (.n c)),
    .atom (.add (.n (c + 2)) (.n (c + 1)) (.n 1)), .atom (.const (.n (c + 3)) (word 2 0)),
    .atom (.mul (.n (c + 4)) (.n 0) (.n (c + 3)))]

/-- A loop's closing tail call from its step at cell `c`. -/
def tailAt (f : FnId) (c n : ℕ) : List Stmt :=
  [.callIf (.n (c + 2)) f (.n (c + 4) :: (List.range n).map fun k => V.n (k + 1)), .ret []]

/-- `da_verify_loop0`'s block: blob `x`'s check on the weights, its root at `roots·x²`. -/
def blobLPre : List Stmt :=
  [.call fn_idx% «da_verify_blob» [.n (val% «da_verify_loop0» "weights")] [.n (val% «da_verify_loop0» "b0"), .n (val% «da_verify_loop0» "b1")], .atom (.mul (.n (val% «da_verify_loop0» "slot~0")) (.n (val% «da_verify_loop0» "xi")) (.n (val% «da_verify_loop0» "xi"))),
    .atom (.mul (.n (val% «da_verify_loop0» "slot")) (.n (val% «da_verify_loop0» "roots")) (.n (val% «da_verify_loop0» "slot~0"))), .atom (.load (.n (val% «da_verify_loop0» "b0")) (.n (val% «da_verify_loop0» "slot")) 0),
    .atom (.load (.n (val% «da_verify_loop0» "b1")) (.n (val% «da_verify_loop0» "slot")) 1)] ⧺ stepAtC 8

/-- `da_pad_loop0`'s block: the padding blob's root at `roots·n_blob²·x²`. -/
def padLPre : List Stmt :=
  [.atom (.mul (.n (val% «da_pad_loop0» "pad~0")) (.n (val% «da_pad_loop0» "n_blob_g")) (.n (val% «da_pad_loop0» "n_blob_g"))), .atom (.mul (.n (val% «da_pad_loop0» "pad~1")) (.n (val% «da_pad_loop0» "roots")) (.n (val% «da_pad_loop0» "pad~0"))),
    .atom (.mul (.n (val% «da_pad_loop0» "pad~2")) (.n (val% «da_pad_loop0» "xd")) (.n (val% «da_pad_loop0» "xd"))), .atom (.mul (.n (val% «da_pad_loop0» "pad")) (.n (val% «da_pad_loop0» "pad~1")) (.n (val% «da_pad_loop0» "pad~2"))),
    .atom (.const (.n (val% «da_pad_loop0» "s1#0")) (word 8002054802297438051 4108169256045952147)),
    .atom (.load (.n (val% «da_pad_loop0» "s1#0")) (.n (val% «da_pad_loop0» "pad")) 0),
    .atom (.const (.n (val% «da_pad_loop0» "s2#0")) (word 12830724869163462953 1721925254677230945)),
    .atom (.load (.n (val% «da_pad_loop0» "s2#0")) (.n (val% «da_pad_loop0» "pad")) 1)] ⧺ stepAtC 10

/-- `da_verify_blob_loop0(xb, weights, base)`'s block: cell `xb`'s check on `weights[xb]`, the
running sum's step from word `512` to `513` at `base·xb`, the digest at the leaf `base·xb²`, then
the step to `xb·g` and its test `xb·g + g^128`. -/
def cellLPre : List Stmt :=
  [.atom (.mul (.n (val% «da_verify_blob_loop0» "d0~3")) (.n (val% «da_verify_blob_loop0» "weights")) (.n (val% «da_verify_blob_loop0» "xb"))), .atom (.load (.n (val% «da_verify_blob_loop0» "d0~4")) (.n (val% «da_verify_blob_loop0» "d0~3")) 0),
    .call fn_idx% «da_verify_cell» [.n (val% «da_verify_blob_loop0» "d0~4")] [.n (val% «da_verify_blob_loop0» "d0"), .n (val% «da_verify_blob_loop0» "d1"), .n (val% «da_verify_blob_loop0» "s")], .atom (.mul (.n (val% «da_verify_blob_loop0» "chain")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "xb"))),
    .atom (.load (.n (val% «da_verify_blob_loop0» "s2#0")) (.n (val% «da_verify_blob_loop0» "chain")) 512), .atom (.add (.n (val% «da_verify_blob_loop0» "s2#1")) (.n (val% «da_verify_blob_loop0» "s2#0")) (.n (val% «da_verify_blob_loop0» "s"))),
    .atom (.load (.n (val% «da_verify_blob_loop0» "s2#1")) (.n (val% «da_verify_blob_loop0» "chain")) 513), .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf~0")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "xb"))),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "leaf~0"))), .atom (.load (.n (val% «da_verify_blob_loop0» "d0")) (.n (val% «da_verify_blob_loop0» "leaf")) 0),
    .atom (.load (.n (val% «da_verify_blob_loop0» "d1")) (.n (val% «da_verify_blob_loop0» "leaf")) 1), .atom (.const (.n (val% «da_verify_blob_loop0» "s7#0")) (word 2 0)),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "s7#1")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "s7#0"))), .atom (.const (.n (val% «da_verify_blob_loop0» "s7#2")) (word 325 0)),
    .atom (.add (.n (val% «da_verify_blob_loop0» "s7#3")) (.n (val% «da_verify_blob_loop0» "s7#1")) (.n (val% «da_verify_blob_loop0» "s7#2"))), .atom (.const (.n (val% «da_verify_blob_loop0» "s7#4")) (word 2 0)),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "s7#5")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "s7#4")))]

/-- `da_verify_blob_loop0`'s body: its block and the tail call. -/
def cellLBody : List Stmt :=
  cellLPre ⧺ [.callIf (.n (val% «da_verify_blob_loop0» "s7#3")) fn_idx% «da_verify_blob_loop0» [.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")], .ret []]

theorem dv_loops_body : Fn.body (coreProgram.getD idx% «da_verify_loop0» default) = blobLPre ++
    tailAt fn_idx% «da_verify_loop0» 8 3 ∧
    Fn.body (coreProgram.getD idx% «da_pad_loop0» default) = padLPre ++
      tailAt fn_idx% «da_pad_loop0» 10 3 ∧
    Fn.body (coreProgram.getD idx% «da_verify_blob_loop0» default) = cellLBody := by
  refine ⟨stmtsEqb_sound ?_, stmtsEqb_sound ?_, stmtsEqb_sound ?_⟩ <;> decide +kernel

theorem dv_loops_shape :
    (loopShapeF (coreProgram.getD idx% «da_verify_loop0» default) fn_idx% «da_verify_loop0» = true ∧
      (coreProgram.getD idx% «da_verify_loop0» default).params.length = 4) ∧
    (loopShapeF (coreProgram.getD idx% «da_pad_loop0» default) fn_idx% «da_pad_loop0» = true ∧
      (coreProgram.getD idx% «da_pad_loop0» default).params.length = 4) ∧
    (coreProgram.getD idx% «da_verify_blob_loop0» default).params = [.n (val% «da_verify_blob_loop0» "xb"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")] := by
  decide +kernel

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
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

theorem find_blobL : coreProgram.find? fn_idx% «da_verify_loop0» = some (coreProgram.getD
    idx% «da_verify_loop0» default) :=
  dv_loops_idx.1

theorem find_padL : coreProgram.find? fn_idx% «da_pad_loop0» = some (coreProgram.getD
    idx% «da_pad_loop0» default) :=
  dv_loops_idx.2

/-! ## The blocks -/

/-- **A padding blob's root** (`da_pad_loop0`) at `roots·n_blob²·x²`. -/
theorem padL_block {x N roots nb : E}
    (h0 : LoadHolds rd (roots * (nb * nb) * (x * x)) 0 (digestHalves daPadBlobDigest).1)
    (h1 : LoadHolds rd (roots * (nb * nb) * (x * x)) 1 (digestHalves daPadBlobDigest).2) :
    LoopBlock rd (coreProgram.getD idx% «da_pad_loop0» default) x N [roots, nb] := by
  obtain ⟨-, ⟨hs, hl⟩, -⟩ := dv_loops_shape
  have e := daPadBlob_cells
  simp only [Prod.ext_iff] at e
  rw [← e.1] at h0
  rw [← e.2] at h1
  refine ⟨Val.ofArgs [x, N, roots, nb, nb * nb, roots * (nb * nb), x * x,
    roots * (nb * nb) * (x * x), word 8002054802297438051 4108169256045952147,
    word 12830724869163462953 1721925254677230945, word 2 0, x * word 2 0,
    x * word 2 0 + N, word 2 0, x * word 2 0], by rw [params_of_shape hs hl]; rfl, ?_⟩
  rw [loopPre_of_body dv_loops_body.2.1 (by decide)]
  intro st hst
  simp only [padLPre, stepAtC, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {failIfUnchanged := false}) only [Stmt.Holds, Atom.Holds, ofArgs_n,
    List.getD_cons_succ, List.getD_cons_zero, and_true]
  exacts [h0, h1]

/-! ## A blob's cell loop -/

end
end LeanVM.Guest.B1.Da
