/-
  LeanVM.Guest.B1.Main.MainCChk

  `main`'s body as one evaluated block (by kernel evaluation), for its completeness.
-/

module

public import LeanVM.Guest.B1.Main.Body
public import LeanVM.Guest.B1.Fwd.Canon
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.NameStrings

/-!
# `main`'s body, evaluated

`mFlat` is `main`'s body with both branches of the direct DA check and the leaf's branch inlined
(`mPre`, `mDa`, `mDaZ`, `mMid`, `mLeaf`, `mPost`), every value defined at its first occurrence
(`chk`). The atoms needing a side condition are the range
checks, the loads through `main`'s buffers and the header, the touches through the counts
(`assert_gpow`), the four equality checks, `top_limb`'s `assert_in_k` and the `KECCAK` of the direct DA
check, without `val` or a placed write, on its listed words (`mDaIns`, `mSideOk`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Core LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest

@[expose] public section

/-- `main`'s body, both branches of each conditional block inlined. -/
noncomputable def mFlat : List Stmt := mPre ⧺ mDa ⧺ mDaZ ⧺ mMid ⧺ mLeaf ⧺ mAgg ⧺ mPost

/-- The evaluated block: `mFlat` itself (`main` hints no inverse). -/
noncomputable def mFlatE : List Stmt := mFlat

/-- `main`'s stores: the own DA digest (both branches), the first running count, the leaf's deferred
claim. -/
def mStoresL : List Atom :=
    [Atom.load (.n (val% «main» "s47.t.s3#0")) (.n (val% «main» "own_da")) 0, .load (.n (val% «main» "s47.t.s3#0[1]")) (.n (val% «main» "own_da")) 1, .load (.n (val% «main» "s47.e.s0#0")) (.n (val% «main» "own_da")) 0,
      .load (.n (val% «main» "s47.e.s1#0")) (.n (val% «main» "own_da")) 1, .load (.n (val% «main» "s52#0")) (.n (val% «main» "written")) 0] ++
    (List.range 23).map (fun k => Atom.load (.n ((val% «main» "s61.t.s1.u0.s0#0") + k)) (.n (val% «main» "defer_stmt")) k) ++ [Atom.load (.n (val% «main» "leaf_value")) (.n (val% «main» "defer_stmt")) 23]

/-- `main`'s loads, by their words' numbers: the five reads, then the stores. -/
def mLoadOk (d p o : ℕ) : Bool :=
  decide ((d, p, o) ∈ [(val% «main» "s54#1", val% «main» "s54#0", 0), (val% «main» "own_0~2", val% «main» "da", 0),
    (val% «main» "own_0~3", val% «main» "da", 1), (val% «main» "s64#1", val% «main» "s64#0", 0),
    (val% «main» "s65#1", val% «main» "s65#0", 0)]) ||
  decide ((d, p, o) ∈ [(val% «main» "s47.t.s3#0", val% «main» "own_da", 0), (val% «main» "s47.t.s3#0[1]", val% «main» "own_da", 1),
    (val% «main» "s47.e.s0#0", val% «main» "own_da", 0), (val% «main» "s47.e.s1#0", val% «main» "own_da", 1),
    (val% «main» "s52#0", val% «main» "written", 0)]) ||
  (decide (p = val% «main» "defer_stmt") && (decide (o < 23 ∧ d = (val% «main» "s61.t.s1.u0.s0#0") + o) ||
    decide (o = 23 ∧ d = val% «main» "leaf_value")))

/-- The range checks: the checked value and the bound's constant. -/
def rcPairs : List (ℕ × ℕ) :=
  [(6, 20), (7, 24), ((val% «main» "da_pick"), 6)]

/-- The words the direct DA check's `KECCAK` reads: the root's two cells, `z`'s low limbs and its top
limb, the padding's constants, then zero constants in its slots. -/
def mDaIns : List V :=
  [.n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "z_low"), .n (val% «main» "top[0]"),
    .n (val% «main» "s47.t.s3#1"), .n (val% «main» "s47.t.s3#1[1]"), .n (val% «main» "s47.t.s3#1[2]"),
    .n (val% «main» "s47.t.s3#1[3]"), .n (val% «main» "s47.t.s3#2"), .n (val% «main» "s47.t.s3#1[1]"),
    .n (val% «main» "s47.t.s3#1[2]"), .n (val% «main» "s47.t.s3#1[3]"), .n (val% «main» "s47.t.s3#1[4]"),
    .n (val% «main» "s47.t.s3#1[1]"), .n (val% «main» "s47.t.s3#1[2]"), .n (val% «main» "s47.t.s3#1[1]"),
    .n (val% «main» "s47.t.s3#1[2]")]

/-- The atoms of `main` whose side conditions its completeness discharges. -/
def mSideOk : Atom → Bool
  | .rangeCheck x y _ _ k => decide ((x.idx, k.idx) ∈ rcPairs) && decide (x = .n x.idx) &&
      decide (k = .n k.idx) && decide (k.idx < y.idx)
  | .load d p o => decide (d = .n d.idx) && decide (p = .n p.idx) && mLoadOk d.idx p.idx o
  | .mul d x y => decide ((d, x, y) ∈ [(V.n (val% «main» "lx_table_size"), V.n (val% «main» "lx_last_g"), V.n (val% «main» "s41#0")),
      (.n (val% «main» "lean_sphincs_table_size"), .n (val% «main» "lean_sphincs_last_g"), .n (val% «main» "s42#0"))])
  | .touch t p => decide (t = .n t.idx) && decide (p = .n p.idx) &&
      decide ((t.idx, p.idx) ∈ [(14, 0), (15, 1), (16, 2), (17, 3), (18, 4), (19, 5), (31, 30)])
  | .assertEq x y => decide ((x, y) ∈ [(V.n (val% «main» "s54#1"), V.n (val% «main» "s54#3")), (.n (val% «main» "s58#3"), .n (val% «main» "s58#4")), (.n (val% «main» "s64#1"), .n (val% «main» "own_0")),
      (.n (val% «main» "s65#1"), .n (val% «main» "own_1"))])
  | .assertInK x y => decide (x = .n (val% «main» "top[0]")) && decide (y = .n (val% «main» "top[0]"))
  | .keccak ins outs f => decide (ins = mDaIns) && !f.val && f.place.isNone &&
      decide (outs.length = keccakOutCount f)
  | _ => false

/-- The stores of `main`'s body. -/
noncomputable def mStores : List Atom := storesOf 0 mFlatE

/-- A block's atoms but the stores. -/
noncomputable def noStores (P : List Stmt) : List Atom :=
  (atomsIn P).filter fun a => decide (a ∉ mStores)

/-- **`main`'s body, evaluated.** -/
noncomputable def mainCOk : Bool :=
  (chk 0 mFlatE).isSome &&
  (atomsIn mFlat).all (fun a => !needsSide a || mSideOk a)

theorem mainc_ok : mainCOk = true := by decide +kernel

/-- **`main`'s divisions**: each region's last slot's offset. -/
theorem mLast_mem : Atom.mul (.n (val% «main» "lx_table_size")) (.n (val% «main» "lx_last_g")) (.n (val% «main» "s41#0")) ∈ atomsIn mFlat ∧
    Atom.mul (.n (val% «main» "lean_sphincs_table_size")) (.n (val% «main» "lean_sphincs_last_g")) (.n (val% «main» "s42#0")) ∈ atomsIn mFlat := by
  decide +kernel

/-- The listed statements of `mOrcStmts`. -/
def mOrcStmtsL : List Stmt :=
  [.atom (.hint (.witness "meta" (.stack [.n (val% «main» "meta[0]"), .n (val% «main» "meta[1]"), .n (val% «main» "meta[2]"), .n (val% «main» "meta[3]"), .n (val% «main» "meta[4]"), .n (val% «main» "meta[5]"), .n (val% «main» "meta[6]"), .n (val% «main» "meta[7]")]))),
    .atom (.hint (.witness "fiat_shamir_iv" (.stack [.n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]")]))),
    .call fn_idx% «exponent_tables» [] [.n (val% «main» "g_squares")], .atom (.hint (.allocDyn (.n (val% «main» "lx_table")) (.n (val% «main» "lx_table_size")))),
    .atom (.hint (.allocDyn (.n (val% «main» "lean_sphincs_table")) (.n (val% «main» "lean_sphincs_table_size")))),
    .call fn_idx% «claim_list_digest» [.n (val% «main» "lx_table"), .n (val% «main» "meta[0]")] [.n (val% «main» "xd_0"), .n (val% «main» "xd_1")],
    .call fn_idx% «claim_list_digest» [.n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")] [.n (val% «main» "sd_0"), .n (val% «main» "sd_1")],
    .atom (.hint (.allocDyn (.n (val% «main» "da_digests")) (.n (val% «main» "da_digests_size")))),
    .call fn_idx% «da_verify» [.n (val% «main» "s47.t.s0#4")] [.n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "z")],
    .atom (.hint (.allocDyn (.n (val% «main» "child_pi")) (.n (val% «main» "child_pi_size")))), .atom (.hint (.allocDyn (.n (val% «main» "child_fresh")) (.n (val% «main» "child_fresh_size")))),
    .atom (.hint (.allocDyn (.n (val% «main» "child_carried")) (.n (val% «main» "child_carried_size")))), .atom (.hint (.allocDyn (.n (val% «main» "written")) (.n (val% «main» "written~1")))),
    .atom (.hint (.witness "da_pick" (.stack [.n (val% «main» "da_pick")]))),
    .atom (.hint (.alloc (.n (val% «main» "defer_stmt")) 24)), .atom (.hint (.witness "leaf_defer" (.stack [.n (val% «main» "leaf_value")]))),
    .call fn_idx% «statement_digest» [.n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "xd_0"), .n (val% «main» "xd_1"), .n (val% «main» "sd_0"), .n (val% «main» "sd_1"), .n (val% «main» "own_0~2"), .n (val% «main» "own_0~3"), .n (val% «main» "defer_stmt")]
      [.n (val% «main» "own_0"), .n (val% «main» "own_1")]]

/-- The statements defining `main`'s oracle values: hints, `HeapBuf`s, calls' returns. -/
def mOrcStmts : List Stmt := mOrcStmtsL

/-- The atoms defining `main`'s words the proof reads. -/
def mDefAtoms : List Atom :=
  [Atom.mul (.n (val% «main» "lx_slots_g")) (.n (val% «main» "meta[0]")) (.n (val% «main» "meta[1]")), .mul (.n (val% «main» "lean_sphincs_slots_g")) (.n (val% «main» "meta[3]")) (.n (val% «main» "meta[4]")), .mul (.n (val% «main» "n_total_g")) (.n (val% «main» "lx_slots_g")) (.n (val% «main» "lean_sphincs_slots_g")),
    .mul (.n (val% «main» "lx_table_size~0")) (.n (val% «main» "lx_slots_g")) (.n (val% «main» "lx_slots_g")), .mul (.n (val% «main» "lx_table_size~1")) (.n (val% «main» "lx_table_size~0")) (.n (val% «main» "lx_slots_g")),
    .mul (.n (val% «main» "lx_table_size")) (.n (val% «main» "lx_table_size~1")) (.n (val% «main» "lx_table_size~1")),
    .mul (.n (val% «main» "lean_sphincs_table_size~0")) (.n (val% «main» "lean_sphincs_slots_g")) (.n (val% «main» "lean_sphincs_slots_g")), .mul (.n (val% «main» "lean_sphincs_table_size~1")) (.n (val% «main» "lean_sphincs_table_size~0")) (.n (val% «main» "lean_sphincs_slots_g")),
    .mul (.n (val% «main» "lean_sphincs_table_size")) (.n (val% «main» "lean_sphincs_table_size~1")) (.n (val% «main» "lean_sphincs_table_size~1")),
    .const (.n (val% «main» "s41#0")) (word 64 0), .const (.n (val% «main» "s42#0")) (word 64 0),
    .const (.n (val% «main» "sp_marks~0")) (word 1 0 1), .mul (.n (val% «main» "sp_marks")) (.n (val% «main» "sp_marks~0")) (.n (val% «main» "meta[2]")),
    .const (.n (val% «main» "s38#0")) (word 1 0), .add (.n (val% «main» "s38#1")) (.n (val% «main» "s38#0")) (.n (val% «main» "meta[1]")), .const (.n (val% «main» "s38#2")) (word 1 0),
    .const (.n (val% «main» "s39#0")) (word 1 0), .add (.n (val% «main» "s39#1")) (.n (val% «main» "s39#0")) (.n (val% «main» "meta[4]")), .const (.n (val% «main» "s39#2")) (word 1 0),
    .const (.n (val% «main» "s43#0")) (word 1 0), .add (.n (val% «main» "s43#1")) (.n (val% «main» "s43#0")) (.n (val% «main» "meta[2]")), .const (.n (val% «main» "s43#2")) (word 1 0),
    .const (.n (val% «main» "s44#0")) (word 1 0), .add (.n (val% «main» "s44#1")) (.n (val% «main» "s44#0")) (.n (val% «main» "meta[5]")), .const (.n (val% «main» "s44#2")) (word 1 0),
    .const (.n (val% «main» "s44#3")) (word 133823759239872512 0), .mul (.n (val% «main» "s44#4")) (.n (val% «main» "g_squares")) (.n (val% «main» "s44#3")),
    .const (.n (val% «main» "s47.t.s0#3")) (word 133823759239872512 0), .mul (.n (val% «main» "s47.t.s0#4")) (.n (val% «main» "g_squares")) (.n (val% «main» "s47.t.s0#3")),
    .const (.n (val% «main» "da_digests_size~0")) (word 2 0), .mul (.n (val% «main» "da_digests_size~1")) (.n (val% «main» "meta[6]")) (.n (val% «main» "da_digests_size~0")), .mul (.n (val% «main» "da_digests_size")) (.n (val% «main» "da_digests_size~1")) (.n (val% «main» "da_digests_size~1")),
    .mul (.n (val% «main» "own_da~0")) (.n (val% «main» "meta[6]")) (.n (val% «main» "meta[6]")), .mul (.n (val% «main» "own_da")) (.n (val% «main» "da_digests")) (.n (val% «main» "own_da~0")),
    .const (.n (val% «main» "s47#0")) (word 2 0), .add (.n (val% «main» "s47#1")) (.n (val% «main» "meta[7]")) (.n (val% «main» "s47#0")),
    .const (.n (val% «main» "s47.t.s3#1")) (word 1 0), .const (.n (val% «main» "s47.t.s3#1[1]")) (word 0 0),
    .const (.n (val% «main» "s47.t.s3#1[2]")) (word 0 0), .const (.n (val% «main» "s47.t.s3#1[3]")) (word 0 0),
    .const (.n (val% «main» "s47.t.s3#1[4]")) (word 0 0), .const (.n (val% «main» "s47.t.s3#2")) (word 9223372036854775808 0),
    .mul (.n (val% «main» "child_pi_size")) (.n (val% «main» "meta[6]")) (.n (val% «main» "meta[6]")), .mul (.n (val% «main» "child_fresh_size~0")) (.n (val% «main» "meta[6]")) (.n (val% «main» "meta[6]")), .mul (.n (val% «main» "child_fresh_size~1")) (.n (val% «main» "child_fresh_size~0")) (.n (val% «main» "meta[6]")),
    .mul (.n (val% «main» "child_fresh_size~2")) (.n (val% «main» "child_fresh_size~1")) (.n (val% «main» "child_fresh_size~1")), .mul (.n (val% «main» "child_fresh_size~3")) (.n (val% «main» "child_fresh_size~2")) (.n (val% «main» "child_fresh_size~2")),
    .mul (.n (val% «main» "child_fresh_size")) (.n (val% «main» "child_fresh_size~3")) (.n (val% «main» "child_fresh_size~3")), .mul (.n (val% «main» "child_carried_size~0")) (.n (val% «main» "meta[6]")) (.n (val% «main» "meta[6]")), .mul (.n (val% «main» "child_carried_size~1")) (.n (val% «main» "child_carried_size~0")) (.n (val% «main» "meta[6]")),
    .mul (.n (val% «main» "child_carried_size~2")) (.n (val% «main» "child_carried_size~1")) (.n (val% «main» "child_carried_size~1")), .mul (.n (val% «main» "child_carried_size~3")) (.n (val% «main» "child_carried_size~2")) (.n (val% «main» "child_carried_size~2")),
    .mul (.n (val% «main» "child_carried_size")) (.n (val% «main» "child_carried_size~3")) (.n (val% «main» "child_carried_size~3")), .const (.n (val% «main» "written~0")) (word 2 0), .mul (.n (val% «main» "written~1")) (.n (val% «main» "meta[6]")) (.n (val% «main» "written~0")),
    .mul (.n (val% «main» "s52#0")) (.n (val% «main» "sp_marks")) (.n (val% «main» "meta[5]")), .const (.n (val% «main» "s53#0")) (word 1 0), .add (.n (val% «main» "s53#1")) (.n (val% «main» "s53#0")) (.n (val% «main» "meta[6]")),
    .const (.n (val% «main» "s53#2")) (word 1 0), .mul (.n (val% «main» "s54#0")) (.n (val% «main» "written")) (.n (val% «main» "meta[6]")),
    .const (.n (val% «main» "s54#2")) (word 1 0 1), .mul (.n (val% «main» "s54#3")) (.n (val% «main» "s54#2")) (.n (val% «main» "n_total_g")),
    .const (.n (val% «main» "s55#2")) (word 1 0),
    .add (.n (val% «main» "s58#0")) (.n (val% «main» "da_pick")) (.n (val% «main» "meta[6]")), .const (.n (val% «main» "s58#1")) (word 1 0), .add (.n (val% «main» "s58#2")) (.n (val% «main» "meta[7]")) (.n (val% «main» "s58#1")),
    .mul (.n (val% «main» "s58#3")) (.n (val% «main» "s58#0")) (.n (val% «main» "s58#2")), .const (.n (val% «main» "s58#4")) (word 0 0),
    .mul (.n (val% «main» "da~0")) (.n (val% «main» "da_pick")) (.n (val% «main» "da_pick")), .mul (.n (val% «main» "da")) (.n (val% «main» "da_digests")) (.n (val% «main» "da~0")),
    .const (.n (val% «main» "s61#0")) (word 1 0), .add (.n (val% «main» "s61#1")) (.n (val% «main» "meta[6]")) (.n (val% «main» "s61#0")),
    .const (.n (val% «main» "s64#0")) (word 1 0), .const (.n (val% «main» "s65#0")) (word 2 0),
    .const (.n (val% «main» "s16#0")) (word 4294967296 0), .const (.n (val% «main» "s17#0")) (word 2 0),
    .load (.n (val% «main» "s54#1")) (.n (val% «main» "s54#0")) 0, .load (.n (val% «main» "own_0~2")) (.n (val% «main» "da")) 0, .load (.n (val% «main» "own_0~3")) (.n (val% «main» "da")) 1,
    .load (.n (val% «main» "s64#1")) (.n (val% «main» "s64#0")) 0, .load (.n (val% «main» "s65#1")) (.n (val% «main» "s65#0")) 0]

end
end LeanVM.Guest.B1.Main
