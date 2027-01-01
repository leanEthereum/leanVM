/-
  LeanVM.Guest.B1.Main.Body

  `main`'s body: its shape and its facts checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.KernelLit
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Digest.ClaimSpecs
import LeanVM.Guest.B1.Digest.Range
public import LeanVM.Guest.B1.LeanPcs.NodeCells
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Tower
import LeanVM.Protocol.KeccakPad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set

/-!
# `main`'s body

`fn% «main»`'s body is a flat block (`mPre`: the counts, the claim tables' slots and their
checks (`assert_gpow`, a load through each; range checks for the raw leanPCS statement, the children and the direct DA
check), the exponent tables, the three lists' digests, the tables' sizes, the regions' last slots and first marks, the
window table's address, the raw signatures' loops, the raw leanPCS statement's loop, the loop that pins the leanPCS
table's padding cells, `da_digests`), the
direct DA check behind `n_direct_da == g` (`mDa`: `da_verify`, `top_limb(z)` (`mTop`), then the claim's digest,
one `KECCAK` (`mDaIns`) of `[root_0, root_1, root_2, z_low, z_top]` read from lane `1`, stored at `own_da`) or the zero digest stored there (`mDaZ`), a flat block (`mMid`: the children's
statements' loop, the final count, the children's proofs' loop, `da_pick` and its two checks), the leaf's deferred claim or the batching behind
`n_children == 1` (`mLeaf`, `mAgg`), and a flat block (`mPost`: the statement's digest against
the public input) (`main_shape`). `preOk`, `daOk`, `daZOk`, `midOk`, `leafOk`, `postOk` check
every fact the proof reads, by evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-! ## The shape -/

noncomputable def mPre : List Stmt := (Fn.body fn% «main»).take (pos% «main» "root_0~3")
noncomputable def mDa : List Stmt := match (Fn.body fn% «main»).getD (pos% «main» "root_0~3") default with
  | .ite _ z _ => z
  | _ => []
noncomputable def mDaZ : List Stmt := match (Fn.body fn% «main»).getD (pos% «main» "root_0~3") default with
  | .ite _ _ n => n
  | _ => []
noncomputable def mMid : List Stmt := ((Fn.body fn% «main»).drop (pos% «main» "child_pi")).take (span% «main» "child_pi" "leaf_value")
noncomputable def mLeaf : List Stmt := match (Fn.body fn% «main»).getD (pos% «main» "leaf_value") default with
  | .ite _ z _ => z
  | _ => []
noncomputable def mAgg : List Stmt := match (Fn.body fn% «main»).getD (pos% «main» "leaf_value") default with
  | .ite _ _ n => n
  | _ => []
noncomputable def mPost : List Stmt := ((Fn.body fn% «main»).drop (pos% «main» "own_0~2")).dropLast

kernel_rfl main_shape : Fn.body fn% «main» =
    mPre ⧺ [.ite (.n (val% «main» "s63#1")) mDa mDaZ] ⧺ mMid ⧺ [.ite (.n (val% «main» "s77#1")) mLeaf mAgg] ⧺ mPost ⧺ [.ret []]

/-- `top_limb(z)`'s hint in the direct DA check: one limb of `z · Y_TOWER`, `z`'s top limb. -/
def mTop : Atom := .hint (.limbs (.n (val% «main» "s63.t.s1.i0:top_limb.s1#1")) [.n (val% «main» "top[0]")])

/-! ## The facts, by evaluation -/

/-- `a == b` is asserted. -/
def isAssertEqAt (a b : V) : Atom → Bool
  | .assertEq x y => decide (x = a) && decide (y = b)
  | _ => false

theorem assertEq_sound {rd : Reader} {σ : Val} {atoms : List Atom} {a b : V}
    (h : atoms.any (isAssertEqAt a b) = true) (hat : ∀ x ∈ atoms, x.Holds rd σ) : σ a = σ b := by
  obtain ⟨x, hp, hx⟩ := any_holds h hat
  cases x <;> simp only [isAssertEqAt, Bool.false_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact e_add_eq_zero_iff.mp hx

/-- `x` is range-checked against `b` itself (`assert log x < log (b · g)`, the bound built
directly). -/
theorem rcDir_sound {rd : Reader} (hm : MemOk rd) {σ : Val} {atoms : List Atom} {x b : V}
    (h : decide (rcOf atoms x = some b) = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ e, σ x = gen ^ e ∧ BelowLog (σ b * gen) e := by
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := rcOf_sound (of_decide_eq_true h) hat
  obtain ⟨e, e', he, he', hx, hk⟩ := rc_sound hm ⟨h1, h2, h3⟩
  exact ⟨e, hx, he, e', he', by rw [hk, ← pow_succ]⟩

noncomputable def preOk : Bool :=
  let P := mPre
  let A := atomsIn mPre
  P.all Stmt.flat &&
  ((List.range 8).all fun v => isTouch A (.n ((val% «main» "s13#0") + v)) (.n v)) &&
  rcConstOk A (.n (val% «main» "meta[8]")) 2 &&
  rcConstOk A (.n (val% «main» "meta[9]")) 4294967296 &&
  rcConstOk A (.n (val% «main» "meta[10]")) 2 &&
  isTouch A (.n (val% «main» "s28#0")) (.n (val% «main» "n_total_g")) &&
  isMul A (.n (val% «main» "lx_slots_g")) (.n (val% «main» "meta[0]")) (.n (val% «main» "meta[1]")) &&
  isMul A (.n (val% «main» "lean_sphincs_slots_g")) (.n (val% «main» "meta[3]")) (.n (val% «main» "meta[4]")) &&
  isMul A (.n (val% «main» "pc_slots_g")) (.n (val% «main» "meta[6]")) (.n (val% «main» "meta[7]")) &&
  isMul A (.n (val% «main» "n_total_g~0")) (.n (val% «main» "lx_slots_g")) (.n (val% «main» "lean_sphincs_slots_g")) &&
  isMul A (.n (val% «main» "n_total_g")) (.n (val% «main» "n_total_g~0")) (.n (val% «main» "pc_slots_g")) &&
  hasCall P fn_idx% «exponent_tables» [] [.n (val% «main» "g_squares")] &&
  hasCall P fn_idx% «claim_list_digest» [.n (val% «main» "lx_table"), .n (val% «main» "meta[0]")] [.n (val% «main» "xd_0"), .n (val% «main» "xd_1")] &&
  hasCall P fn_idx% «claim_list_digest» [.n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")] [.n (val% «main» "sd_0"), .n (val% «main» "sd_1")] &&
  hasCall P fn_idx% «claim_list_digest» [.n (val% «main» "pc_table"), .n (val% «main» "meta[6]")] [.n (val% «main» "pd_0"), .n (val% «main» "pd_1")] &&
  (monoOf A 40 (.n (val% «main» "lx_table_size"))).isPerm
    (List.replicate slotCells (.n (val% «main» "meta[0]")) ++ List.replicate slotCells (.n (val% «main» "meta[1]"))) &&
  (monoOf A 40 (.n (val% «main» "lean_sphincs_table_size"))).isPerm
    (List.replicate slotCells (.n (val% «main» "meta[3]")) ++ List.replicate slotCells (.n (val% «main» "meta[4]"))) &&
  (monoOf A 40 (.n (val% «main» "pc_table_size"))).isPerm
    (List.replicate slotCells (.n (val% «main» "meta[6]")) ++ List.replicate slotCells (.n (val% «main» "meta[7]"))) &&
  A.any (isConstAt (.n (val% «main» "lx_last_g~0")) 64 0) && decide (Atom.mul (.n (val% «main» "lx_table_size")) (.n (val% «main» "lx_last_g")) (.n (val% «main» "lx_last_g~0")) ∈ A) &&
  A.any (isConstAt (.n (val% «main» "lean_sphincs_last_g~0")) 64 0) && decide (Atom.mul (.n (val% «main» "lean_sphincs_table_size")) (.n (val% «main» "lean_sphincs_last_g")) (.n (val% «main» "lean_sphincs_last_g~0")) ∈ A) &&
  A.any (isConstAt (.n (val% «main» "pc_last_g~0")) 64 0) && decide (Atom.mul (.n (val% «main» "pc_table_size")) (.n (val% «main» "pc_last_g")) (.n (val% «main» "pc_last_g~0")) ∈ A) &&
  decide (Atom.const (.n (val% «main» "sp_marks~0")) markE ∈ A) && isMul A (.n (val% «main» "sp_marks")) (.n (val% «main» "sp_marks~0")) (.n (val% «main» "meta[2]")) &&
  isMul A (.n (val% «main» "pc_marks")) (.n (val% «main» "sp_marks")) (.n (val% «main» "meta[5]")) &&
  guardOk P (.n (val% «main» "s56#1")) fn_idx% «main_loop3» (.n (val% «main» "s56#2")) (.n (val% «main» "meta[2]"))
    [.n (val% «main» "lx_last_g"), .n (val% «main» "lx_table")] &&
  A.any (isConstAt (.n (val% «main» "s57#3")) 535295036959490048 0) &&
  isMul A (.n (val% «main» "s57#4")) (.n (val% «main» "g_squares")) (.n (val% «main» "s57#3")) &&
  guardOk P (.n (val% «main» "s57#1")) fn_idx% «main_loop4» (.n (val% «main» "s57#2")) (.n (val% «main» "meta[5]"))
    [.n (val% «main» "lean_sphincs_last_g"), .n (val% «main» "sp_marks"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "s57#4")] &&
  A.any (isConstAt (.n (val% «main» "s59#3")) 535295036959490048 0) &&
  isMul A (.n (val% «main» "s59#4")) (.n (val% «main» "g_squares")) (.n (val% «main» "s59#3")) &&
  guardOk P (.n (val% «main» "s59#1")) fn_idx% «main_loop5» (.n (val% «main» "s59#2")) (.n (val% «main» "meta[8]"))
    [.n (val% «main» "pc_last_g"), .n (val% «main» "pc_marks"), .n (val% «main» "pc_table"), .n (val% «main» "s59#4")] &&
  guardOk P (.n (val% «main» "pin#1")) fn_idx% «main_loop6» (.n (val% «main» "pin#2")) (.n (val% «main» "pc_slots_g"))
    [.n (val% «main» "pc_table")] &&
  isMul A (.n (val% «main» "own_da~0")) (.n (val% «main» "meta[9]")) (.n (val% «main» "meta[9]")) &&
  isMul A (.n (val% «main» "own_da")) (.n (val% «main» "da_digests")) (.n (val% «main» "own_da~0")) &&
  A.any (isAddAt (.n (val% «main» "s63#1")) (.n (val% «main» "meta[10]")) (.n (val% «main» "s63#0"))) &&
  A.any (isConstAt (.n (val% «main» "s63#0")) 2 0)

/-- The thirteen words the direct DA check's `KECCAK` reads: the root's three, `z`'s low limbs, its top limb, the
padding's first byte, two zeros, the padding's last byte, then the zero capacity. -/
def mDaIns : List V :=
  [.n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "root_2"), .n (val% «main» "z_low"),
    .n (val% «main» "top[0]"), .n (val% «main» "da_one"), .n (val% «main» "da_cap0"), .n (val% «main» "da_cap0"),
    .n (val% «main» "da_close"), .n (val% «main» "da_cap0"), .n (val% «main» "da_cap1"),
    .n (val% «main» "da_cap2"), .n (val% «main» "da_cap3")]

/-- That `KECCAK`'s flags: it reads layout `1`, the root's lane `0` alone in the first word, and writes its two
digest cells. -/
def daFlags : KeccakFlags := .mk 1 8

noncomputable def daOk : Bool :=
  let D := mDa
  let A := atomsIn mDa
  D.all Stmt.flat &&
  A.any (isConstAt (.n (val% «main» "root_0~3")) 535295036959490048 0) &&
  isMul A (.n (val% «main» "root_0~4")) (.n (val% «main» "g_squares")) (.n (val% «main» "root_0~3")) &&
  hasCall D fn_idx% «da_verify» [.n (val% «main» "root_0~4")]
    [.n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "root_2"), .n (val% «main» "z")] &&
  decide (Atom.const (.n (val% «main» "s63.t.s1.i0:top_limb.s1#0")) (word 0 1) ∈ A) &&
  decide (Atom.mul (.n (val% «main» "s63.t.s1.i0:top_limb.s1#1")) (.n (val% «main» "z")) (.n (val% «main» "s63.t.s1.i0:top_limb.s1#0")) ∈ A) &&
  decide (mTop ∈ A) &&
  decide (Atom.assertInK (.n (val% «main» "top[0]")) (.n (val% «main» "top[0]")) ∈ A) &&
  decide (Atom.const (.n (val% «main» "z_low~0")) (word 0 0 1) ∈ A) &&
  decide (Atom.mul (.n (val% «main» "z_low~1")) (.n (val% «main» "z_low~0")) (.n (val% «main» "top[0]")) ∈ A) &&
  decide (Atom.add (.n (val% «main» "z_low")) (.n (val% «main» "z")) (.n (val% «main» "z_low~1")) ∈ A) &&
  A.any (isConstAt (.n (val% «main» "da_one")) 1 0) &&
  A.any (isConstAt (.n (val% «main» "da_close")) 0 9223372036854775808) &&
  A.any (isConstAt (.n (val% «main» "da_cap0")) 0 0) &&
  A.any (isConstAt (.n (val% «main» "da_cap1")) 0 0) &&
  A.any (isConstAt (.n (val% «main» "da_cap2")) 0 0) &&
  A.any (isConstAt (.n (val% «main» "da_cap3")) 0 0) &&
  decide (Atom.keccak mDaIns [.n (val% «main» "s63.t.s3#0"), .n (val% «main» "s63.t.s3#0[1]")] daFlags ∈ A) &&
  isLoad A (.n (val% «main» "s63.t.s3#0")) (.n (val% «main» "own_da")) 0 &&
  isLoad A (.n (val% «main» "s63.t.s3#0[1]")) (.n (val% «main» "own_da")) 1

noncomputable def daZOk : Bool :=
  let A := atomsIn mDaZ
  mDaZ.all Stmt.flat &&
  A.any (isConstAt (.n (val% «main» "s63.e.s0#0")) 0 0) &&
  isLoad A (.n (val% «main» "s63.e.s0#0")) (.n (val% «main» "own_da")) 0 &&
  A.any (isConstAt (.n (val% «main» "s63.e.s1#0")) 0 0) &&
  isLoad A (.n (val% «main» "s63.e.s1#0")) (.n (val% «main» "own_da")) 1

noncomputable def midOk : Bool :=
  let M := mMid
  let A := atomsIn mMid
  M.all Stmt.flat &&
  isMul A (.n (val% «main» "s68#0")) (.n (val% «main» "pc_marks")) (.n (val% «main» "meta[8]")) &&
  isLoad A (.n (val% «main» "s68#0")) (.n (val% «main» "written")) 0 &&
  guardOk (mPre ⧺ M) (.n (val% «main» "s69#1")) fn_idx% «main_loop7» (.n (val% «main» "s69#2")) (.n (val% «main» "meta[9]"))
    [.n (val% «main» "written"), .n (val% «main» "lx_table"), .n (val% «main» "lx_slots_g"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "lean_sphincs_slots_g"), .n (val% «main» "pc_table"), .n (val% «main» "pc_slots_g"), .n (val% «main» "child_carried"), .n (val% «main» "da_digests"), .n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "child_pi")] &&
  isMul A (.n (val% «main» "s70#0")) (.n (val% «main» "written")) (.n (val% «main» "meta[9]")) &&
  isLoad A (.n (val% «main» "s70#1")) (.n (val% «main» "s70#0")) 0 &&
  decide (Atom.const (.n (val% «main» "s70#2")) markE ∈ A) &&
  isMul A (.n (val% «main» "s70#3")) (.n (val% «main» "s70#2")) (.n (val% «main» "n_total_g")) &&
  A.any (isAssertEqAt (.n (val% «main» "s70#1")) (.n (val% «main» "s70#3"))) &&
  guardOk (mPre ⧺ M) (.n (val% «main» "s69#1")) fn_idx% «main_loop8» (.n (val% «main» "s71#2")) (.n (val% «main» "meta[9]"))
    [.n (val% «main» "child_pi"), .n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "g_squares"), .n (val% «main» "child_fresh")] &&
  decide (rcOf A (.n (val% «main» "da_pick")) = some (.n (val% «main» "meta[9]"))) &&
  A.any (isAddAt (.n (val% «main» "s74#0")) (.n (val% «main» "da_pick")) (.n (val% «main» "meta[9]"))) &&
  A.any (isAddAt (.n (val% «main» "s74#2")) (.n (val% «main» "meta[10]")) (.n (val% «main» "s74#1"))) &&
  A.any (isConstAt (.n (val% «main» "s74#1")) 1 0) &&
  isMul A (.n (val% «main» "s74#3")) (.n (val% «main» "s74#0")) (.n (val% «main» "s74#2")) &&
  A.any (isConstAt (.n (val% «main» "s74#4")) 0 0) &&
  A.any (isAssertEqAt (.n (val% «main» "s74#3")) (.n (val% «main» "s74#4"))) &&
  isMul A (.n (val% «main» "da~0")) (.n (val% «main» "da_pick")) (.n (val% «main» "da_pick")) &&
  isMul A (.n (val% «main» "da")) (.n (val% «main» "da_digests")) (.n (val% «main» "da~0")) &&
  A.any (isAddAt (.n (val% «main» "s77#1")) (.n (val% «main» "meta[9]")) (.n (val% «main» "s77#0"))) &&
  A.any (isConstAt (.n (val% «main» "s77#0")) 1 0)

noncomputable def leafOk : Bool :=
  mLeaf.all Stmt.flat &&
  ((List.range 23).all fun k => (atomsIn mLeaf).any (isConstAt (.n ((val% «main» "s77.t.s1.u0.s0#0") + k)) 0 0) &&
    isLoad (atomsIn mLeaf) (.n ((val% «main» "s77.t.s1.u0.s0#0") + k)) (.n (val% «main» "defer_stmt")) k) &&
  isLoad (atomsIn mLeaf) (.n (val% «main» "leaf_value")) (.n (val% «main» "defer_stmt")) 23 &&
  mAgg.all Stmt.flat &&
  hasCall mAgg fn_idx% «aggregate_claims» [.n (val% «main» "meta[9]"), .n (val% «main» "child_pi"), .n (val% «main» "child_fresh"), .n (val% «main» "child_carried"), .n (val% «main» "defer_stmt")] []

noncomputable def postOk : Bool :=
  let A := atomsIn mPost
  mPost.all Stmt.flat &&
  isLoad A (.n (val% «main» "own_0~2")) (.n (val% «main» "da")) 0 &&
  isLoad A (.n (val% «main» "own_0~3")) (.n (val% «main» "da")) 1 &&
  hasCall mPost fn_idx% «statement_digest» [.n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "xd_0"), .n (val% «main» "xd_1"), .n (val% «main» "sd_0"), .n (val% «main» "sd_1"), .n (val% «main» "pd_0"), .n (val% «main» "pd_1"), .n (val% «main» "own_0~2"), .n (val% «main» "own_0~3"), .n (val% «main» "defer_stmt")]
    [.n (val% «main» "own_0"), .n (val% «main» "own_1")] &&
  A.any (isConstAt (.n (val% «main» "s80#0")) 1 0) &&
  isLoad A (.n (val% «main» "s80#1")) (.n (val% «main» "s80#0")) 0 &&
  A.any (isAssertEqAt (.n (val% «main» "s80#1")) (.n (val% «main» "own_0"))) &&
  A.any (isConstAt (.n (val% «main» "s81#0")) 2 0) &&
  isLoad A (.n (val% «main» "s81#1")) (.n (val% «main» "s81#0")) 0 &&
  A.any (isAssertEqAt (.n (val% «main» "s81#1")) (.n (val% «main» "own_1")))

theorem pre_ok : preOk = true := by decide +kernel

theorem da_ok : daOk = true := by decide +kernel

theorem daZ_ok : daZOk = true := by decide +kernel

theorem mid_ok : midOk = true := by decide +kernel

theorem leaf_ok : leafOk = true := by decide +kernel

theorem post_ok : postOk = true := by decide +kernel

/-- A message of `72` bytes is padded by its `0x01`, zeros and the last byte's `0x80`. -/
private theorem padBlock_72 (msg : List UInt8) (h : msg.length = 72) :
    padBlock msg = msg ++ cellsBytes [word 1 0, word 0 0, word 0 0, word 0 9223372036854775808] := by
  rw [show padBlock msg = padBlockWith padFirst msg from rfl,
    padBlockWith_of_lt _ _ (by rw [h]; decide), h]
  exact congrArg (msg ++ ·) (by decide +kernel)

/-- **The message of a DA claim's digest**, of `da_verify`'s returns: the `8` bytes of the root's first word, those of
its two others, then `z`'s low limbs and its top limb, a cell each. -/
def daMsg (r0 r1 r2 z : E) : List UInt8 :=
  firstBytes 8 r0 ++ cellsBytes [r1, r2, E.ofLimbs (z.limb 0) (z.limb 1) 0, ofK (z.limb 2)]

private theorem firstBytes_eight (a : E) : firstBytes 8 a = K.toBytes (a.limb 0) := by
  rw [firstBytes, E.toBytes, List.append_assoc, List.take_left' (kBytes_length _)]

/-- **A claim's digest is of `daMsg`** at its root's words and its challenge. -/
theorem daMsg_digestCells1 (root : LeanPcs.Digest320) (z : E) :
    daMsg ((LeanPcs.digestCells1 root).getD 0 0) ((LeanPcs.digestCells1 root).getD 1 0)
        ((LeanPcs.digestCells1 root).getD 2 0) z =
      LeanPcs.digestBytes root ++ E.toBytes z ++ List.replicate 8 0 := by
  obtain ⟨⟨l⟩, hl⟩ := root
  match l, hl with
  | [_, _, _, _, _], _ =>
    simp [daMsg, firstBytes_eight, LeanPcs.digestCells1, cellsBytes, cellBytes, E.toBytes, LeanPcs.digestBytes,
      List.append_assoc]
    rfl

/-- **The direct DA check's `KECCAK`**: reading a word of `8` bytes, four cells, then the padding, it leaves the
Keccak-256 digest of their bytes; `d`'s top limb is zero. -/
theorem daKeccak_sound {a b c d e o0 o1 : E}
    (h : KeccakHolds daFlags [a, b, c, d, e, word 1 0, word 0 0, word 0 0, word 0 9223372036854775808,
      word 0 0, word 0 0, word 0 0, word 0 0] [o0, o1]) :
    d.limb 2 = 0 ∧ [o0, o1] = digestCells (keccak256 (firstBytes 8 a ++ cellsBytes [b, c, d, e])) := by
  obtain ⟨⟨a2, -, -, d2, -, -, -, -, -, -, -, -, -, a1⟩, hw⟩ := (keccakHolds_1 rfl).mp h
  refine ⟨d2, ?_⟩
  have ha : a = E.ofLimbs (a.limb 0) 0 0 := by
    conv_lhs => rw [eq_ofLimbs a, a1, a2]
  have hbytes : firstBytes 8 a ++ cellsBytes [b, c, d, e] =
      (cellsBytes [E.ofLimbs 0 (a.limb 0) 0, b, c, d, e]).drop 8 := by
    rw [firstBytes_eight]
    simp [cellsBytes, cellBytes, List.drop_left' (kBytes_length _)]
  rw [hbytes]
  set msg := (cellsBytes [E.ofLimbs 0 (a.limb 0) 0, b, c, d, e]).drop 8 with hmsg
  have hlen : msg.length = 72 := by simp [hmsg]
  rw [keccak_block (S := zeroState) (blk := [E.ofLimbs 0 (a.limb 0) 0, b, c, d, e, word 1 0, word 0 0, word 0 0,
    word 0 9223372036854775808]) fun i ↦ by
      rw [cellsOfState_zero, zero_add]
      fin_cases i
      · exact ha
      all_goals simp [blockWord, cellsOf, word_zero],
    show blockBytes true [E.ofLimbs 0 (a.limb 0) 0, b, c, d, e, word 1 0, word 0 0, word 0 0,
      word 0 9223372036854775808] = padBlock msg by
        rw [padBlock_72 _ hlen, blockBytes, ite_eq_left rfl, show [E.ofLimbs 0 (a.limb 0) 0, b, c, d, e, word 1 0,
          word 0 0, word 0 0, word 0 9223372036854775808] = [E.ofLimbs 0 (a.limb 0) 0, b, c, d, e] ++
          [word 1 0, word 0 0, word 0 0, word 0 9223372036854775808] from rfl, cellsBytes_append,
          List.drop_append_of_le_length (by simp)]] at hw
  have hk : keccak256 msg = digestOf (absorbBlock zeroState (padBlock msg)) := by
    rw [keccak256_eq_absorbChunks, padBytes, show msg.length / rate = 0 by rw [hlen]; rfl]
    simp [absorbChunks, absorbBlock_take]
  obtain ⟨h0, h1⟩ := (keccakWrites_8 rfl).mp hw
  rw [hk, digestCells, digestHalves_digestOf, h0, h1]

/-- **The direct DA check's digest**, on its atoms: `top_limb(z)` hints `z`'s top limb (the low limb of `z · Y_TOWER`),
and the digest at `own_da` is of `daMsg` at `da_verify`'s returns. -/
theorem mDa_digest {rd : Reader} {σ : Val} (hat : ∀ a ∈ atomsIn mDa, a.Holds rd σ) :
    σ (.n (val% «main» "top[0]")) = ofK ((σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#1"))).limb 0) ∧
      σ (.n (val% «main» "top[0]")) = ofK ((σ (.n (val% «main» "z"))).limb 2) ∧
      LoadHolds rd (σ (.n (val% «main» "own_da"))) 0 (digestHalves (keccak256 (daMsg (σ (.n (val% «main» "root_0")))
        (σ (.n (val% «main» "root_1"))) (σ (.n (val% «main» "root_2"))) (σ (.n (val% «main» "z")))))).1 ∧
      LoadHolds rd (σ (.n (val% «main» "own_da"))) 1 (digestHalves (keccak256 (daMsg (σ (.n (val% «main» "root_0")))
        (σ (.n (val% «main» "root_1"))) (σ (.n (val% «main» "root_2"))) (σ (.n (val% «main» "z")))))).2 := by
  have hD := da_ok
  simp only [daOk, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hD
  obtain ⟨-, -, -, -, hc1, hm1, -, hk, hc2, hm2, ha, k1, kc, p0, p1, p2, p3, hkec, hl0, hl1⟩ := hD
  have c1 : σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#0")) = word 0 1 := hat _ hc1
  have m1 : σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#1")) =
      σ (.n (val% «main» "z")) * σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#0")) := hat _ hm1
  have k : IsInK (σ (.n (val% «main» "top[0]"))) ∧ IsInK (σ (.n (val% «main» "top[0]"))) := hat _ hk
  have c2 : σ (.n (val% «main» "z_low~0")) = word 0 0 1 := hat _ hc2
  have m2 : σ (.n (val% «main» "z_low~1")) = σ (.n (val% «main» "z_low~0")) * σ (.n (val% «main» "top[0]")) :=
    hat _ hm2
  have a : σ (.n (val% «main» "z_low")) = σ (.n (val% «main» "z")) + σ (.n (val% «main» "z_low~1")) := hat _ ha
  have hK := hat _ hkec
  simp only [Atom.Holds, mDaIns, List.map_cons, List.map_nil, const_sound k1 hat, const_sound kc hat,
    const_sound p0 hat, const_sound p1 hat, const_sound p2 hat, const_sound p3 hat] at hK
  obtain ⟨hz, hd⟩ := daKeccak_sound hK.2.2
  rw [m2, c2, word_y_sq] at a
  rw [a] at hz
  have htop := (top_pin_iff _ _).mp ⟨k.1, hz⟩
  have hlow : σ (.n (val% «main» "z_low")) =
      E.ofLimbs ((σ (.n (val% «main» "z"))).limb 0) ((σ (.n (val% «main» "z"))).limb 1) 0 := by
    rw [a, htop, top_pin_eq]
  rw [hlow, htop] at hd
  simp only [digestCells, List.cons.injEq, and_true] at hd
  have l0 := load_sound hl0 hat
  have l1 := load_sound hl1 hat
  rw [hd.1] at l0
  rw [hd.2] at l1
  refine ⟨?_, htop, l0, l1⟩
  rw [m1, c1, htop, word_y, eq_ofLimbs (σ (.n (val% «main» "z"))), ofLimbs_mul_y]
  rfl

end
end LeanVM.Guest.B1.Main
