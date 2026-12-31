/-
  LeanVM.Guest.B1.Da.VerifyDefs

  The checks of `da_verify`'s body, of its loops and of `da_pad`'s.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_pad
import LeanVM.Guest.Data.ValNames.da_pad_loop0
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.Guest.Data.ValNames.da_verify_loop0
import LeanVM.Guest.Data.ValNames.da_weights
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Da.Interface
public import LeanVM.Guest.B1.Da.Nodes

/-!
# `da_verify`, checked

`da_verify(tabs)`: the blob count and the padding rows' (`da_padding`), the hinted challenge
`z`, the dual codeword's builders (`da_vector`), the columns' weights (`da_weights`, unrolled:
`weights[h]` is `da_expand__L6_L7` from the column's leaf of the tree above, its factors shifted by
the column's offsets), the blobs (`da_verify_loop0`: `da_verify_blob` on the weights, its root at
`roots·x³`), the padding blobs (`da_pad`, whose loop `da_pad_loop0` writes `DA_PAD_BLOB` at
`roots·n_blob³·x³`), the tree over the `DA_MAX_ROWS` blob roots (`dlTop`), and its root hashed with
the count's word, read at `tabs·n_blob` (`commitOk`; the hash's cells,
`digestOdd_count`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main

@[expose] public section

/-- The atom `a` is in the list. -/
def hasAtom (A : List Atom) (a : Atom) : Bool := A.any (atomEqb · a)

theorem hasAtom_sound {rd : Reader} {σ : Val} {A : List Atom} {a : Atom} (h : hasAtom A a = true)
    (hat : ∀ b ∈ A, b.Holds rd σ) : a.Holds rd σ := by
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp h
  rw [← atomEqb_sound he]
  exact hat b hb

/-- `da_levels`' specialization at the tree over the `DA_MAX_ROWS` blob roots. -/
def dlTop : FnId := daLevelsName (guest_const% DA_LOG_MAX_ROWS)

/-! ## The loops -/

/-- `da_verify_loop0`: blob `x`, `da_verify_blob` on the weights, its root at `roots·x³`. -/
def bOk (fn : Fn) : Bool :=
  let A := atomsIn (loopPre fn)
  loopShapeF fn fn_idx% «da_verify_loop0» && decide (fn.params.length = 4) &&
  hasCall (loopPre fn) fn_idx% «da_verify_blob» [.n (val% «da_verify_loop0» "weights")] [.n (val% «da_verify_loop0» "b0"), .n (val% «da_verify_loop0» "b1"), .n (val% «da_verify_loop0» "b2")] &&
  isMul A (.n (val% «da_verify_loop0» "slot~0")) (.n (val% «da_verify_loop0» "xi")) (.n (val% «da_verify_loop0» "xi")) && isMul A (.n (val% «da_verify_loop0» "slot~1")) (.n (val% «da_verify_loop0» "slot~0")) (.n (val% «da_verify_loop0» "xi")) &&
  isMul A (.n (val% «da_verify_loop0» "slot")) (.n (val% «da_verify_loop0» "roots")) (.n (val% «da_verify_loop0» "slot~1")) &&
  A.any (isLoadAt (.n (val% «da_verify_loop0» "b0")) (.n (val% «da_verify_loop0» "slot")) 0) && A.any (isLoadAt (.n (val% «da_verify_loop0» "b1")) (.n (val% «da_verify_loop0» "slot")) 1) && A.any (isLoadAt (.n (val% «da_verify_loop0» "b2")) (.n (val% «da_verify_loop0» "slot")) 2)

/-- `da_pad_loop0`: the padding blob root's cells at `roots·n_blob³·x³`. -/
def padLOk (fn : Fn) : Bool :=
  let A := atomsIn (loopPre fn)
  loopShapeF fn fn_idx% «da_pad_loop0» && decide (fn.params.length = 4) &&
  isMul A (.n (val% «da_pad_loop0» "pad~0")) (.n (val% «da_pad_loop0» "n_blob_g")) (.n (val% «da_pad_loop0» "n_blob_g")) && isMul A (.n (val% «da_pad_loop0» "pad~1")) (.n (val% «da_pad_loop0» "pad~0")) (.n (val% «da_pad_loop0» "n_blob_g")) &&
  isMul A (.n (val% «da_pad_loop0» "pad~2")) (.n (val% «da_pad_loop0» "roots")) (.n (val% «da_pad_loop0» "pad~1")) && isMul A (.n (val% «da_pad_loop0» "pad~3")) (.n (val% «da_pad_loop0» "xd")) (.n (val% «da_pad_loop0» "xd")) && isMul A (.n (val% «da_pad_loop0» "pad~4")) (.n (val% «da_pad_loop0» "pad~3")) (.n (val% «da_pad_loop0» "xd")) &&
  isMul A (.n (val% «da_pad_loop0» "pad")) (.n (val% «da_pad_loop0» "pad~2")) (.n (val% «da_pad_loop0» "pad~4")) &&
  hasAtom A (.const (.n (val% «da_pad_loop0» "s1#0")) (eOfNat192 (guest_const% DA_PAD_BLOB_0))) && A.any (isLoadAt (.n (val% «da_pad_loop0» "s1#0")) (.n (val% «da_pad_loop0» "pad")) 0) &&
  hasAtom A (.const (.n (val% «da_pad_loop0» "s2#0")) (eOfNat192 (guest_const% DA_PAD_BLOB_1))) && A.any (isLoadAt (.n (val% «da_pad_loop0» "s2#0")) (.n (val% «da_pad_loop0» "pad")) 1) &&
  hasAtom A (.const (.n (val% «da_pad_loop0» "s3#0")) (eOfNat192 (guest_const% DA_PAD_BLOB_2))) && A.any (isLoadAt (.n (val% «da_pad_loop0» "s3#0")) (.n (val% «da_pad_loop0» "pad")) 2)

/-- `da_pad(roots, n_blob, gap)`'s body: the padding loop from `1` while `gap ≠ 1`. -/
def dpadBody : List Stmt :=
  [.atom (.const (.n (val% «da_pad» "s0#0")) (word 1 0)), .atom (.add (.n (val% «da_pad» "s0#1")) (.n (val% «da_pad» "s0#0")) (.n (val% «da_pad» "gap_g"))), .atom (.const (.n (val% «da_pad» "s0#2")) (word 1 0)),
    .callIf (.n (val% «da_pad» "s0#1")) fn_idx% «da_pad_loop0» [.n (val% «da_pad» "s0#2"), .n (val% «da_pad» "gap_g"), .n (val% «da_pad» "roots"), .n (val% «da_pad» "n_blob_g")], .ret []]

/-- `da_pad`, checked. -/
def dpadOk (fn : Fn) : Bool := decide (fn.params = [.n (val% «da_pad» "roots"), .n (val% «da_pad» "n_blob_g"), .n (val% «da_pad» "gap_g")]) && stmtsEqb fn.body dpadBody

/-- The constants the commitment's block holds after the tree root and the count: the zero cell,
`0x1F`, two zero cells, the rate's last bit, then the zero capacity and slots. -/
def commitTail : List (ℕ × ℕ) :=
  [(0, 0), (31, 0), (0, 0), (0, 0), (0, 9223372036854775808), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

/-- A `KECCAK` in the odd layout, writing its state, that reads `r0, r1, r2, n` then `commitTail`
and writes `o0, o1, o2` first. -/
def commitOk (atoms : List Atom) (r0 r1 r2 n o0 o1 o2 : V) : Bool :=
  atoms.any fun
    | .keccak ins outs f =>
      decide (ins.take 4 = [r0, r1, r2, n]) && decide (ins.length = 17) && decide (outs.take 3 = [o0, o1, o2]) &&
      decide (f.val = false) && decide (f.place = none) && f.state && f.odd && f.outOdd &&
      ((ins.drop 4).zip commitTail).all fun p => atoms.any (isConstAt p.1 p.2.1 p.2.2)
    | _ => false

/-- **The root's hash with the count**, in the odd layout: the first three cells of `countBlock`
permuted. -/
theorem digestOdd_count (t : LeanPcs.Digest320) {r : ℕ} (hr : r ≤ LeanDa.maxRows) :
    digestOdd (LeanDa.shakeOver keccakF1600 (LeanPcs.digestBytes t ++ LeanDa.countBytes r)) =
      [cellsOfState (keccakF1600 (countBlock t r)) true 0, cellsOfState (keccakF1600 (countBlock t r)) true 1,
        cellsOfState (keccakF1600 (countBlock t r)) true 2] := by
  rw [shake_count t hr]
  generalize keccakF1600 (countBlock t r) = S
  exact LeanPcs.digestOdd_digest320Of_cells S

/-- **The commitment**: on a tree root's cells and the count's, the cells written are the root's
hash with the count. -/
theorem commit_sound {rd : Reader} {σ : Val} {atoms : List Atom} {r0 r1 r2 n o0 o1 o2 : V}
    (h : commitOk atoms r0 r1 r2 n o0 o1 o2 = true) (hat : ∀ x ∈ atoms, x.Holds rd σ)
    {t : LeanPcs.Digest320} (ht : [σ r0, σ r1, σ r2] = digestOdd t) {r : ℕ} (hr : r ≤ LeanDa.maxRows)
    (hn : σ n = word r 0) :
    [σ o0, σ o1, σ o2] =
      digestOdd (LeanDa.shakeOver keccakF1600 (LeanPcs.digestBytes t ++ LeanDa.countBytes r)) := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  have hH := hat a ha
  cases a with
  | keccak ins outs f =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h4, hlen⟩, ho⟩, hv⟩, hp⟩, hs⟩, hodd⟩, hout⟩, htail⟩ := h
    have htl : (ins.drop 4).map σ = commitTail.map fun c => word c.1 c.2 := by
      have hl : (ins.drop 4).length = 13 := by rw [List.length_drop, hlen]
      refine List.ext_getElem (by rw [List.length_map, List.length_map, hl]; rfl) fun i h1 h2 => ?_
      rw [List.length_map] at h1 h2
      have hm : ((ins.drop 4)[i], commitTail[i]) ∈ (ins.drop 4).zip commitTail :=
        List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, List.getElem_zip⟩
      obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp htail _ hm)
      rw [List.getElem_map, List.getElem_map]
      exact const_sound (List.any_eq_true.mpr ⟨b, hb, hc⟩) hat
    have hins : ins.map σ = countCells t r := by
      conv_lhs => rw [← List.take_append_drop 4 ins]
      rw [List.map_append, htl, h4]
      simp only [List.map_cons, List.map_nil, hn]
      rw [countCells, ← ht]
      simp [commitTail, word_zero, LeanPcs.word_padLo, ← LeanPcs.word_closeHi]
    obtain ⟨-, -, hK⟩ := hH
    have hw := hK.out_plain hv
    rw [hins, hodd, stateOfCells_countCells] at hw
    have hc : ∀ j : Fin 13, (([o0, o1, o2] ++ outs.drop 3).map σ).getD j 0 =
        cellsOfState (keccakF1600 (countBlock t r)) true j := fun j => by
      rw [← ho, List.take_append_drop, hw.cell_all hp hs j, hout]
    rw [digestOdd_count t hr, ← hc 0, ← hc 1, ← hc 2]
    rfl
  | _ => simp at h

/-! ## The weights -/

/-- The offsets' pointer `da_weights` passes to column `h`'s expansion: `offsets·g^(7h)`. -/
def wsOff (h : ℕ) : V := if h = 0 then .n (val% «da_weights» "offsets") else .n (4 * h + 5)

/-- Column `h`'s leaf of the tree above, as `da_weights` loads it. -/
def wsLeaf (h : ℕ) : V := if h = 0 then .n (val% «da_weights» "s1.u0.s0#1") else .n (4 * h + 3)

/-- `da_weights`' block (its body but the final `ret`). -/
noncomputable def wsP : List Stmt := (Fn.body fn% «da_weights»).dropLast

/-- Where column `h`'s statements start in `wsP`: after the buffer's hint, column `0`'s three, then
five a column. -/
def wsAt (h : ℕ) : ℕ := if h = 0 then 1 else 5 * h - 1

/-- Column `h`'s statements: the five from `wsAt h`, so that a column's check reads them, not the
whole block. -/
noncomputable def wsCol (h : ℕ) : List Stmt := (wsP.drop (wsAt h)).take 5

theorem mem_wsP_of_wsCol {h : ℕ} {s : Stmt} (hs : s ∈ wsCol h) : s ∈ wsP :=
  List.mem_of_mem_drop (List.mem_of_mem_take hs)

/-- **`da_weights(top_leaves, cell_factors, zs, offsets)`, checked**: its buffer `weights` (`.n 4`),
then per column `h < 128`, in its statements (`wsCol h`), the leaf `top_leaves[h]` (`wsLeaf h`), the
offsets' pointer `wsOff h = wsOff (h-1)·g^7`, `da_expand__L6_L7` on them, its result at
`weights[h]`. -/
noncomputable def wsOk : Bool :=
  let P := wsP
  let A := atomsIn P
  decide ((fn% «da_weights»).params = [.n (val% «da_weights» "top_leaves"), .n (val% «da_weights» "cell_factors"), .n (val% «da_weights» "zs"), .n (val% «da_weights» "offsets")]) &&
  stmtsEqb (Fn.body fn% «da_weights») (P ⧺ [.ret [.n (val% «da_weights» "s2#0")]]) && P.all Stmt.flat &&
  A.any (isCopyAt (.n (val% «da_weights» "s2#0")) (.n (val% «da_weights» "weights"))) &&
  (List.range 128).all fun h =>
    let C := wsCol h
    let B := atomsIn C
    hasCall C fn_idx% «da_expand__L6_L7» [wsLeaf h, .n (val% «da_weights» "cell_factors"), .n (val% «da_weights» "zs"), wsOff h] [.n (4 * h + 6)] &&
    B.any (isLoadAt (wsLeaf h) (.n (val% «da_weights» "top_leaves")) h) && B.any (isLoadAt (.n (4 * h + 6)) (.n (val% «da_weights» "weights")) h) &&
    (h == 0 || (B.any (isConstAt (.n (4 * h + 4)) 128 0) && isMul B (wsOff h) (wsOff (h - 1)) (.n (4 * h + 4))))

/-! ## The body -/

/-- `da_verify`'s block (its body but the final `ret`). -/
noncomputable def dvP : List Stmt := (Fn.body fn% «da_verify»).dropLast

/-- **`da_verify`'s block, checked.** -/
noncomputable def dvOk : Bool :=
  let P := dvP
  let A := atomsIn P
  decide ((fn% «da_verify»).params = [.n (val% «da_verify» "tabs")]) &&
  stmtsEqb (Fn.body fn% «da_verify») (P ⧺ [.ret [.n (val% «da_verify» "s11#0"), .n (val% «da_verify» "s11#0[1]"), .n (val% «da_verify» "s11#0[2]"), .n (val% «da_verify» "s11#0[3]")]]) &&
  P.all Stmt.flat &&
  hasCall P fn_idx% «da_padding» [.n (val% «da_verify» "n_blob_g")] [.n (val% «da_verify» "gap_g")] &&
  hasCall P fn_idx% «da_vector» [.n (val% «da_verify» "z")] [.n (val% «da_verify» "zs"), .n (val% «da_verify» "top_leaves"), .n (val% «da_verify» "cell_factors"), .n (val% «da_verify» "offsets")] &&
  hasCall P fn_idx% «da_weights» [.n (val% «da_verify» "top_leaves"), .n (val% «da_verify» "cell_factors"), .n (val% «da_verify» "zs"), .n (val% «da_verify» "offsets")] [.n (val% «da_verify» "weights")] &&
  guardOk P (.n (val% «da_verify» "s6#1")) fn_idx% «da_verify_loop0» (.n (val% «da_verify» "s6#2")) (.n (val% «da_verify» "n_blob_g")) [.n (val% «da_verify» "weights"), .n (val% «da_verify» "roots")] &&
  hasCall P fn_idx% «da_pad» [.n (val% «da_verify» "roots"), .n (val% «da_verify» "n_blob_g"), .n (val% «da_verify» "gap_g")] [] &&
  hasCall P dlTop [.n (val% «da_verify» "roots")] [.n (val% «da_verify» "r0"), .n (val% «da_verify» "r1"), .n (val% «da_verify» "r2")] &&
  isMul A (.n (val% «da_verify» "s10#0")) (.n (val% «da_verify» "tabs")) (.n (val% «da_verify» "n_blob_g")) && A.any (isLoadAt (.n (val% «da_verify» "s10#1")) (.n (val% «da_verify» "s10#0")) 0) &&
  commitOk A (.n (val% «da_verify» "r0")) (.n (val% «da_verify» "r1")) (.n (val% «da_verify» "r2")) (.n (val% «da_verify» "s10#1")) (.n (val% «da_verify» "commitment[0]")) (.n (val% «da_verify» "commitment[1]")) (.n (val% «da_verify» "commitment[2]")) &&
  A.any (isCopyAt (.n (val% «da_verify» "s11#0")) (.n (val% «da_verify» "commitment[0]"))) && A.any (isCopyAt (.n (val% «da_verify» "s11#0[1]")) (.n (val% «da_verify» "commitment[1]"))) &&
  A.any (isCopyAt (.n (val% «da_verify» "s11#0[2]")) (.n (val% «da_verify» "commitment[2]"))) && A.any (isCopyAt (.n (val% «da_verify» "s11#0[3]")) (.n (val% «da_verify» "z")))

end
end LeanVM.Guest.B1.Da
