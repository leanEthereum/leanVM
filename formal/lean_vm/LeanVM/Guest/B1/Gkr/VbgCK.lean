/-
  LeanVM.Guest.B1.Gkr.VbgCK

  `verify_bus_gkr`'s body by regions (`vbgPre_eq'`), the root-most arms renamed and their atoms'
  equations (`vbArms_ok`, `good_sh`): what `VbgC` reads of the body alone, beside the layers.
-/

module

public import LeanVM.Guest.B1.Gkr.Holds
public import LeanVM.Guest.B1.Gkr.Root
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Word
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_bus_gkr
import LeanVM.Guest.KernelLit
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Gkr.GlCLayers
public import LeanVM.Guest.B1.Fwd.Eval
public import Mathlib.Tactic.Continuity
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-! ## The regions of the body -/

/-- `gkr_sizes`: a depth's round records' words, then its point rows' (rows `0` to `depth / 2 + 1`),
as powers of `g`. -/
def vbgSizesW : List E :=
  (List.range 33).map (fun d ↦ gen ^ (7 * gkRecCount d)) ++
    (List.range 33).map (fun d ↦ gen ^ ((d / 2 + 2) * 40))

/-- `gkr_sizes` at depth `d`: its round records' words, then its point rows'. -/
def vbSz (d : ℕ) : List Stmt :=
  [.atom (.const (.n (18 + 2 * d)) (word (gpowK (7 * gkRecCount d)).toBitVec.toNat 0)),
    .atom (.load (.n (18 + 2 * d)) (.n (val% «verify_bus_gkr» "gkr_sizes")) d),
    .atom (.const (.n (19 + 2 * d)) (word (gpowK ((d / 2 + 2) * 40)).toBitVec.toNat 0)),
    .atom (.load (.n (19 + 2 * d)) (.n (val% «verify_bus_gkr» "gkr_sizes")) (33 + d))]

/-- The depth's powers, `layers` and `gkr_sizes` allocated. -/
def vbR1a : List Stmt :=
  [.atom (.const (.n (val% «verify_bus_gkr» "layers~0")) (word 4 0)), .atom (.mul (.n (val% «verify_bus_gkr» "layers~1")) (.n (val% «verify_bus_gkr» "g_bus_mu")) (.n (val% «verify_bus_gkr» "layers~0"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "layers~2")) (.n (val% «verify_bus_gkr» "layers~1")) (.n (val% «verify_bus_gkr» "layers~1"))), .atom (.mul (.n (val% «verify_bus_gkr» "layers~3")) (.n (val% «verify_bus_gkr» "layers~2")) (.n (val% «verify_bus_gkr» "layers~2"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "layers~4")) (.n (val% «verify_bus_gkr» "layers~3")) (.n (val% «verify_bus_gkr» "layers~1"))), .atom (.mul (.n (val% «verify_bus_gkr» "layers~5")) (.n (val% «verify_bus_gkr» "layers~4")) (.n (val% «verify_bus_gkr» "layers~4"))),
    .atom (.hint (.allocDyn (.n (val% «verify_bus_gkr» "layers")) (.n (val% «verify_bus_gkr» "layers~5")))),
    .atom (.hint (.alloc (.n (val% «verify_bus_gkr» "gkr_sizes")) 66))]

/-- The range check, the round records and the point rows allocated at the depth's sizes, the
capacity's copies. -/
def vbR1b : List Stmt :=
  [.atom (.const (.n (val% «verify_bus_gkr» "s3#0")) (word 4294967296 0)),
    .atom (.rangeCheck (.n (val% «verify_bus_gkr» "g_bus_mu")) (.n (val% «verify_bus_gkr» "s3#1")) (.n (val% «verify_bus_gkr» "s3#2")) (.n (val% «verify_bus_gkr» "s3#3")) (.n (val% «verify_bus_gkr» "s3#0"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "rounds~0")) (.n (val% «verify_bus_gkr» "gkr_sizes")) (.n (val% «verify_bus_gkr» "g_bus_mu"))), .atom (.load (.n (val% «verify_bus_gkr» "rounds~1")) (.n (val% «verify_bus_gkr» "rounds~0")) 0),
    .atom (.hint (.allocDyn (.n (val% «verify_bus_gkr» "rounds")) (.n (val% «verify_bus_gkr» "rounds~1")))),
    .atom (.mul (.n (val% «verify_bus_gkr» "gkr_pts~0")) (.n (val% «verify_bus_gkr» "gkr_sizes")) (.n (val% «verify_bus_gkr» "g_bus_mu"))), .atom (.load (.n (val% «verify_bus_gkr» "gkr_pts~1")) (.n (val% «verify_bus_gkr» "gkr_pts~0")) 33),
    .atom (.hint (.allocDyn (.n (val% «verify_bus_gkr» "gkr_pts")) (.n (val% «verify_bus_gkr» "gkr_pts~1"))))] ⧺
  (List.range 5).map (fun k ↦ .atom (.copy (.n ((val% «verify_bus_gkr» "sp[0]") + k)) (.n k)))

/-- The depth's powers, the allocations, the sizes, the range check, the capacity's copies. -/
def vbR1 : List Stmt := vbR1a ⧺ ((List.range 33).map vbSz).flatten ⧺ vbR1b

/-- The two roots. -/
def vbR2 : List Stmt :=
  fsNextT (.n (val% «verify_bus_gkr» "cursor@1")) 0 (val% «verify_bus_gkr» "x@1") ⧺ [.atom (.copy (.n (val% «verify_bus_gkr» "vals[0]")) (.n (val% «verify_bus_gkr» "x@1"))), .atom (.copy (.n (val% «verify_bus_gkr» "vals[1]")) (.n (val% «verify_bus_gkr» "x@1")))] ⧺
  fsNextT (.n (val% «verify_bus_gkr» "cursor@1")) 1 (val% «verify_bus_gkr» "x@2") ⧺ [.atom (.copy (.n (val% «verify_bus_gkr» "vals[2]")) (.n (val% «verify_bus_gkr» "x@2")))]

/-- The count asserted nonzero, the combiner, the claim, . -/
def vbR3 : List Stmt :=
  [.atom (.const (.n (val% «verify_bus_gkr» "s14#0")) (word 0 0)), .atom (.add (.n (val% «verify_bus_gkr» "s14#1")) (.n (val% «verify_bus_gkr» "x@2")) (.n (val% «verify_bus_gkr» "s14#0"))),
    .atom (.hint (.inverse (.n (val% «verify_bus_gkr» "s14#1")) (.n (val% «verify_bus_gkr» "s14#2")))), .atom (.assertNe (.n (val% «verify_bus_gkr» "s14#1")) (.n (val% «verify_bus_gkr» "s14#2")) (.n (val% «verify_bus_gkr» "s14#3"))),
    .atom (.const (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0")) (word 1 0)), .atom (.const (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")) (word 0 0)),
    .atom (.const (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]")) (word 0 0)), .atom (.const (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]")) (word 0 0)),
    .atom (.const (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")) (word 0 0)),
    keccakA ([.n (val% «verify_bus_gkr» "rate[0]@1"), .n (val% «verify_bus_gkr» "rate[1]@1"), .n (val% «verify_bus_gkr» "rate[2]@1"), .n (val% «verify_bus_gkr» "rate[3]@1"), .n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] ++
      (List.range 5).map fun k ↦ .n ((val% «verify_bus_gkr» "sp[0]") + k)) (lyOuts (val% «verify_bus_gkr» "nxt[0]@1"))] ⧺
  [.atom (.mul (.n (val% «verify_bus_gkr» "claim@1~0")) (.n (val% «verify_bus_gkr» "nxt[0]@1")) (.n (val% «verify_bus_gkr» "vals[2]"))), .atom (.add (.n (val% «verify_bus_gkr» "claim@1")) (.n (val% «verify_bus_gkr» "vals[1]")) (.n (val% «verify_bus_gkr» "claim@1~0"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "claim@2~0")) (.n (val% «verify_bus_gkr» "nxt[0]@1")) (.n (val% «verify_bus_gkr» "claim@1"))), .atom (.add (.n (val% «verify_bus_gkr» "claim@2")) (.n (val% «verify_bus_gkr» "vals[0]")) (.n (val% «verify_bus_gkr» "claim@2~0")))]

/-- The tables' first entries. -/
def vbT0 : List Stmt :=
  [.atom (.hint (.alloc (.n (val% «verify_bus_gkr» "depth_odd")) 33)), .atom (.const (.n (val% «verify_bus_gkr» "s18#0")) (word 1 0)),
    .atom (.load (.n (val% «verify_bus_gkr» "s18#0")) (.n (val% «verify_bus_gkr» "depth_odd")) 0), .atom (.hint (.alloc (.n (val% «verify_bus_gkr» "four_bounds")) 33)),
    .atom (.hint (.alloc (.n (val% «verify_bus_gkr» "four_rem")) 33)), .atom (.const (.n (val% «verify_bus_gkr» "s21#0")) (word 1 0)),
    .atom (.load (.n (val% «verify_bus_gkr» "s21#0")) (.n (val% «verify_bus_gkr» "four_bounds")) 0), .atom (.const (.n (val% «verify_bus_gkr» "s22#0")) (word 1 0)),
    .atom (.load (.n (val% «verify_bus_gkr» "s22#0")) (.n (val% «verify_bus_gkr» "four_rem")) 0)]

/-- The tables at `depth = d + 1`: `depth_odd = g^(depth % 2)`, `four_bounds = g^((depth - 1)/8)`,
`four_rem = g^(((depth - 1)/2) % 4)`. -/
def vbTab (d : ℕ) : List Stmt :=
  [.atom (.const (.n (140 + 3 * d)) (word (2 ^ ((d + 1) % 2)) 0)),
    .atom (.load (.n (140 + 3 * d)) (.n (val% «verify_bus_gkr» "depth_odd")) (d + 1)),
    .atom (.const (.n (141 + 3 * d)) (word (2 ^ (d / 8)) 0)),
    .atom (.load (.n (141 + 3 * d)) (.n (val% «verify_bus_gkr» "four_bounds")) (d + 1)),
    .atom (.const (.n (142 + 3 * d)) (word (2 ^ ((d / 2) % 4)) 0)),
    .atom (.load (.n (142 + 3 * d)) (.n (val% «verify_bus_gkr» "four_rem")) (d + 1))]

/-- The tables. -/
def vbR5 : List Stmt := vbT0 ⧺ ((List.range 32).map vbTab).flatten

/-- The depth's parity, `start_g` and the root-most slot. -/
def vbR6 : List Stmt :=
  [.atom (.mul (.n (val% «verify_bus_gkr» "odd_g~0")) (.n (val% «verify_bus_gkr» "depth_odd")) (.n (val% «verify_bus_gkr» "g_bus_mu"))), .atom (.load (.n (val% «verify_bus_gkr» "odd_g")) (.n (val% «verify_bus_gkr» "odd_g~0")) 0),
    .atom (.const (.n (val% «verify_bus_gkr» "start_g~0")) (word 4 0)), .atom (.mul (.n (val% «verify_bus_gkr» "start_g~0")) (.n (val% «verify_bus_gkr» "start_g")) (.n (val% «verify_bus_gkr» "odd_g"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "nxt~0")) (.n (val% «verify_bus_gkr» "start_g")) (.n (val% «verify_bus_gkr» "start_g"))), .atom (.mul (.n (val% «verify_bus_gkr» "nxt~1")) (.n (val% «verify_bus_gkr» "nxt~0")) (.n (val% «verify_bus_gkr» "nxt~0"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "nxt~2")) (.n (val% «verify_bus_gkr» "nxt~1")) (.n (val% «verify_bus_gkr» "start_g"))), .atom (.mul (.n (val% «verify_bus_gkr» "nxt~3")) (.n (val% «verify_bus_gkr» "nxt~2")) (.n (val% «verify_bus_gkr» "nxt~2"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "nxt")) (.n (val% «verify_bus_gkr» "layers")) (.n (val% «verify_bus_gkr» "nxt~3"))),
    .atom (.const (.n (val% «verify_bus_gkr» "s28#0")) (word 1 0)), .atom (.add (.n (val% «verify_bus_gkr» "s28#1")) (.n (val% «verify_bus_gkr» "odd_g")) (.n (val% «verify_bus_gkr» "s28#0")))]

/-- The root-most layer. -/
noncomputable def vbR7 : List Stmt :=
  [.ite (.n (val% «verify_bus_gkr» "s28#1")) (Stmt.renameList rtSh rtFour) (Stmt.renameList rtSh rtTwo)]

/-- The radix-four layers: `n_four`, `rem_g`, `n_pairs`, the dispatch to `gkr_layers__L{o}`. -/
def vbR8 : List Stmt :=
  [.atom (.mul (.n (val% «verify_bus_gkr» "n_four~0")) (.n (val% «verify_bus_gkr» "four_bounds")) (.n (val% «verify_bus_gkr» "g_bus_mu"))), .atom (.load (.n (val% «verify_bus_gkr» "n_four")) (.n (val% «verify_bus_gkr» "n_four~0")) 0),
    .atom (.mul (.n (val% «verify_bus_gkr» "rem_g~0")) (.n (val% «verify_bus_gkr» "four_rem")) (.n (val% «verify_bus_gkr» "g_bus_mu"))), .atom (.load (.n (val% «verify_bus_gkr» "rem_g")) (.n (val% «verify_bus_gkr» "rem_g~0")) 0),
    .atom (.mul (.n (val% «verify_bus_gkr» "n_pairs~0")) (.n (val% «verify_bus_gkr» "n_four")) (.n (val% «verify_bus_gkr» "n_four"))), .atom (.mul (.n (val% «verify_bus_gkr» "n_pairs~1")) (.n (val% «verify_bus_gkr» "n_pairs~0")) (.n (val% «verify_bus_gkr» "n_pairs~0"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "n_pairs")) (.n (val% «verify_bus_gkr» "n_pairs~1")) (.n (val% «verify_bus_gkr» "rem_g"))),
    .dispatch (.n (val% «verify_bus_gkr» "odd_g")) [glcLsN 0, glcLsN 1] [.n (val% «verify_bus_gkr» "layers"), .n (val% «verify_bus_gkr» "rounds"), .n (val% «verify_bus_gkr» "gkr_pts"), .n (val% «verify_bus_gkr» "n_four"), .n (val% «verify_bus_gkr» "rem_g"), .n (val% «verify_bus_gkr» "start_g"), .n (val% «verify_bus_gkr» "g_bus_mu"),
      .n (val% «verify_bus_gkr» "tabs"), .n (val% «verify_bus_gkr» "stream")] [.n (val% «verify_bus_gkr» "done")]]

/-- The last slot, the last row, the point's copy, the values' buffer, the returns. -/
def vbR9 : List Stmt :=
  [.atom (.mul (.n (val% «verify_bus_gkr» "last~0")) (.n (val% «verify_bus_gkr» "n_pairs")) (.n (val% «verify_bus_gkr» "n_pairs"))), .atom (.mul (.n (val% «verify_bus_gkr» "last~1")) (.n (val% «verify_bus_gkr» "last~0")) (.n (val% «verify_bus_gkr» "start_g"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "last~2")) (.n (val% «verify_bus_gkr» "last~1")) (.n (val% «verify_bus_gkr» "last~1"))), .atom (.mul (.n (val% «verify_bus_gkr» "last~3")) (.n (val% «verify_bus_gkr» "last~2")) (.n (val% «verify_bus_gkr» "last~2"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "last~4")) (.n (val% «verify_bus_gkr» "last~3")) (.n (val% «verify_bus_gkr» "last~1"))), .atom (.mul (.n (val% «verify_bus_gkr» "last~5")) (.n (val% «verify_bus_gkr» "last~4")) (.n (val% «verify_bus_gkr» "last~4"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "last")) (.n (val% «verify_bus_gkr» "layers")) (.n (val% «verify_bus_gkr» "last~5"))), .atom (.load (.n (val% «verify_bus_gkr» "cursor@2")) (.n (val% «verify_bus_gkr» "last")) 5),
    .atom (.const (.n (val% «verify_bus_gkr» "final_point_row~0")) (word 2 0)), .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~1")) (.n (val% «verify_bus_gkr» "n_pairs")) (.n (val% «verify_bus_gkr» "final_point_row~0"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~2")) (.n (val% «verify_bus_gkr» "final_point_row~1")) (.n (val% «verify_bus_gkr» "final_point_row~1"))), .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~3")) (.n (val% «verify_bus_gkr» "final_point_row~2")) (.n (val% «verify_bus_gkr» "final_point_row~2"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~4")) (.n (val% «verify_bus_gkr» "final_point_row~3")) (.n (val% «verify_bus_gkr» "final_point_row~1"))), .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~5")) (.n (val% «verify_bus_gkr» "final_point_row~4")) (.n (val% «verify_bus_gkr» "final_point_row~4"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~6")) (.n (val% «verify_bus_gkr» "final_point_row~5")) (.n (val% «verify_bus_gkr» "final_point_row~5"))), .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row~7")) (.n (val% «verify_bus_gkr» "final_point_row~6")) (.n (val% «verify_bus_gkr» "final_point_row~6"))),
    .atom (.mul (.n (val% «verify_bus_gkr» "final_point_row")) (.n (val% «verify_bus_gkr» "gkr_pts")) (.n (val% «verify_bus_gkr» "final_point_row~7"))),
    .atom (.const (.n (val% «verify_bus_gkr» "s36#0")) (word 1 0)), .atom (.add (.n (val% «verify_bus_gkr» "s36#1")) (.n (val% «verify_bus_gkr» "s36#0")) (.n (val% «verify_bus_gkr» "g_bus_mu"))),
    .atom (.const (.n (val% «verify_bus_gkr» "s36#2")) (word 1 0)),
    .callIf (.n (val% «verify_bus_gkr» "s36#1")) fn_idx% «verify_bus_gkr_loop0» [.n (val% «verify_bus_gkr» "s36#2"), .n (val% «verify_bus_gkr» "g_bus_mu"), .n (val% «verify_bus_gkr» "zeta"), .n (val% «verify_bus_gkr» "final_point_row")],
    .atom (.hint (.alloc (.n (val% «verify_bus_gkr» "leaves")) 3)),
    .atom (.load (.n (val% «verify_bus_gkr» "s38.u0.s0#0")) (.n (val% «verify_bus_gkr» "last")) 6), .atom (.load (.n (val% «verify_bus_gkr» "s38.u0.s0#0")) (.n (val% «verify_bus_gkr» "leaves")) 0),
    .atom (.load (.n (val% «verify_bus_gkr» "s38.u1.s0#0")) (.n (val% «verify_bus_gkr» "last")) 7), .atom (.load (.n (val% «verify_bus_gkr» "s38.u1.s0#0")) (.n (val% «verify_bus_gkr» "leaves")) 1),
    .atom (.load (.n (val% «verify_bus_gkr» "s38.u2.s0#0")) (.n (val% «verify_bus_gkr» "last")) 8), .atom (.load (.n (val% «verify_bus_gkr» "s38.u2.s0#0")) (.n (val% «verify_bus_gkr» "leaves")) 2)] ⧺
  (List.range 5).map (fun k ↦ .atom (.load (.n ((val% «verify_bus_gkr» "s39#0") + k)) (.n (val% «verify_bus_gkr» "last")) k)) ⧺
  [.atom (.copy (.n (val% «verify_bus_gkr» "s39#0[5]")) (.n (val% «verify_bus_gkr» "cursor@2"))), .atom (.copy (.n (val% «verify_bus_gkr» "s39#0[6]")) (.n (val% «verify_bus_gkr» "leaves")))]

kernel_rfl vbgPre_eq' : vbgPre = vbR1 ++ vbR2 ++ vbR3 ++ vbR5 ++ vbR6 ++ vbR7 ++ vbR8 ++ vbR9

theorem tb_word_four : word 4 0 = gen ^ 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, word_two_pow (by norm_num)]

theorem tb_list5_eq {l : List E} (h : l.length = 5) :
    ∃ a0 a1 a2 a3 a4, l = [a0, a1, a2, a3, a4] := by
  match l, h with
  | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩

theorem tb_list3_eq {l : List E} (h : l.length = 3) : ∃ a0 a1 a2, l = [a0, a1, a2] := by
  match l, h with
  | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩

theorem tb_word_gpowK {k : ℕ} (hk : k < 2 ^ 64) : word (gpowK k).toBitVec.toNat 0 = gen ^ k := by
  rw [word_eOfNat, eOfNat, show K.ofBits (gpowK k).toBitVec.toNat = gpowK k from K.ofBits_toNat _,
    gpowK_eq (by unfold u128Bound; omega), gen_pow_eq_ofK]

theorem vbgSizesW_lo {d : ℕ} (hd : d < 33) : vbgSizesW.getD d 0 = gen ^ (7 * gkRecCount d) := by
  simp [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_left, hd]

theorem vbgSizesW_hi {d : ℕ} (hd : d < 33) :
    vbgSizesW.getD (33 + d) 0 = gen ^ ((d / 2 + 2) * 40) := by
  simp [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_right, hd]

/-- The allocations' pointers: the layers, `gkr_sizes`, the rounds' records, the rows,
`depth_odd`, `four_bounds`, `four_rem`, the values' buffer; the dispatch's return `0`. -/
def vbgW (layers sizes rounds rows odd bnd rem vals : E) : ℕ → E := fun i ↦
  if i = 16 then layers else if i = 17 then sizes else if i = 90 then rounds else
    if i = 93 then rows else if i = 134 then odd else if i = 136 then bnd else
    if i = 137 then rem else if i = 473 then 0 else vals

/-! ## The root-most arms, renamed -/

theorem rtSh_idx (v : V) : (rtSh v).idx =
    if 66 ≤ v.idx then v.idx + 105 else if 19 ≤ v.idx then v.idx + 71 else v.idx := by
  unfold rtSh; split_ifs <;> rfl

theorem rtSh_lt {x y : V} : (rtSh x).idx < (rtSh y).idx ↔ x.idx < y.idx := by
  rw [rtSh_idx, rtSh_idx]; split_ifs <;> omega

theorem rtUn_rtSh {v : V} (h : v = .n v.idx) : rtUn (rtSh v) = v := by
  obtain ⟨k, rfl⟩ : ∃ k, v = .n k := ⟨v.idx, h⟩
  by_cases h1 : k < 19
  · rw [rtSh_lo h1]
    have : ¬ 171 ≤ k ∧ ¬ (90 ≤ k ∧ k < 137) := by omega
    simp [rtUn, this.1, this.2]
  by_cases h2 : k < 66
  · rw [rtSh_mid (by omega) h2]
    have : ¬ 171 ≤ k + 71 ∧ (90 ≤ k + 71 ∧ k + 71 < 137) := by omega
    simp [rtUn, this.1, this.2]
  · rw [rtSh_hi (by omega)]
    have : 171 ≤ k + 105 := by omega
    simp [rtUn, this]

/-- An atom of the arms: an equation over values `.n k`. -/
def armOkA (a : Atom) : Bool :=
  a.vals.all (fun v ↦ decide (v = .n v.idx)) &&
    match a with
    | .const .. | .add .. | .mul .. | .copy .. | .load .. | .keccak .. | .assertEq .. => true
    | _ => false

def armOkS : Stmt → Bool
  | .atom a => armOkA a
  | _ => false

theorem vbArms_ok : (rtFour ++ rtTwo).all armOkS = true := by decide +kernel

/-- **An arm's atom on its renamed equation** is on its own at `σ ∘ rtSh`. -/
theorem good_sh {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {a : Atom}
    (hok : armOkA a = true) (hg : Good rd S w σ (a.rename rtSh)) :
    Good rd (S.map (Atom.rename rtUn)) w (σ ∘ rtSh) a := by
  cases a with
  | const d e => exact hg
  | add d x y => exact hg
  | copy d s => exact hg
  | assertEq x y => trivial
  | keccak ins outs i o' =>
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨by simpa using h1, by simpa using h2, fun c hc ↦ ?_⟩
    have := h3 c (by simpa using hc)
    simpa [List.map_map] using this
  | mul d x y =>
    simp only [Atom.rename, Good, rtSh_lt] at hg ⊢
    exact hg
  | load d p off =>
    obtain ⟨hd, hp⟩ : d = .n d.idx ∧ p = .n p.idx := by simpa [armOkA, Atom.vals] using hok
    rcases hg with h | h
    · left
      exact List.mem_map.mpr ⟨_, h, by simp [Atom.rename, rtUn_rtSh hd, rtUn_rtSh hp]⟩
    · exact .inr h
  | _ => simp [armOkA] at hok

end
end LeanVM.Guest.B1.Tables
