/-
  LeanVM.Guest.B1.Main.MainWalkChk

  `main`'s path, read off its blocks by kernel evaluation: its `HeapBuf`s, frames, loads.
-/

module

public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.B1.Main.Body
import LeanVM.Guest.B1.Main.Interface
import LeanVM.Core.StmtsAppend

/-!
# `main`'s path, checked

Every block of `main`'s body is straight (atoms, calls, conditional calls, the empty branches of the jump tables' groups); the conditional calls
are the guarded loops; the blocks' `HeapBuf` hints, frames and loads are the listed ones. Its path is `mEvs σ`
(`walk_main`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.B1.Digest

@[expose] public section

/-- A statement of `main`'s blocks: an atom, a call, or a guarded loop or an empty branch on one of `cs`. -/
def mKind (cs : List ℕ) : Stmt → Bool
  | .atom _ => true
  | .call .. => true
  | .callIf c _ _ => decide (c = .n c.idx) && decide (c.idx ∈ cs)
  | .ite c [] [] => decide (c = .n c.idx) && decide (c.idx ∈ cs)
  | _ => false

theorem mBlocks_straight : mPre.all Main.Stmt.straight = true ∧ mDa.all Main.Stmt.straight = true ∧
    mDaZ.all Main.Stmt.straight = true ∧ mMid.all Main.Stmt.straight = true ∧
    mLeaf.all Main.Stmt.straight = true ∧ mAgg.all Main.Stmt.straight = true ∧
    mPost.all Main.Stmt.straight = true := by decide +kernel

theorem mBlocks_kind : mPre.all (mKind [(val% «main» "s49#1"), (val% «main» "s50#1"), (val% «main» "s51#1"), (val% «main» "s56#1"), (val% «main» "s57#1"), (val% «main» "s59#1"), (val% «main» "pin#1"), (val% «main» "s69#1"), (val% «main» "merge_guard")]) = true ∧ mDa.all (mKind []) = true ∧
    mDaZ.all (mKind []) = true ∧ mMid.all (mKind [(val% «main» "s69#1"), (val% «main» "merge_guard")]) = true ∧ mLeaf.all (mKind []) = true ∧
    mAgg.all (mKind []) = true ∧ mPost.all (mKind []) = true := by decide +kernel

theorem mBlocks_allocs : mPre.filterMap Main.Stmt.allocSz = [(.n (val% «main» "lx_table"), .inr (.n (val% «main» "lx_table_size"))),
      (.n (val% «main» "lean_sphincs_table"), .inr (.n (val% «main» "lean_sphincs_table_size"))),
      (.n (val% «main» "pc_table"), .inr (.n (val% «main» "pc_table_size"))),
      (.n (val% «main» "da_digests"), .inr (.n (val% «main» "da_digests_size")))] ∧ mDa.filterMap Main.Stmt.allocSz = [] ∧
    mDaZ.filterMap Main.Stmt.allocSz = [] ∧
    mMid.filterMap Main.Stmt.allocSz = [(.n (val% «main» "child_pi"), .inr (.n (val% «main» "child_pi_size"))), (.n (val% «main» "child_fresh"), .inr (.n (val% «main» "child_fresh_size"))),
      (.n (val% «main» "child_carried"), .inr (.n (val% «main» "child_carried_size"))), (.n (val% «main» "written"), .inr (.n (val% «main» "written~1"))), (.n (val% «main» "defer_stmt"), .inl 24)] ∧
    mLeaf.filterMap Main.Stmt.allocSz = [] ∧ mAgg.filterMap Main.Stmt.allocSz = [] ∧
    mPost.filterMap Main.Stmt.allocSz = [] := by decide +kernel

theorem mBlocks_addrs : mPre.filterMap Main.Stmt.addrS = [] ∧ mDa.filterMap Main.Stmt.addrS = [] ∧
    mDaZ.filterMap Main.Stmt.addrS = [] ∧ mMid.filterMap Main.Stmt.addrS = [] ∧
    mLeaf.filterMap Main.Stmt.addrS = [] ∧ mAgg.filterMap Main.Stmt.addrS = [] ∧
    mPost.filterMap Main.Stmt.addrS = [] := by decide +kernel

theorem mPre_calls : mPre.filterMap Main.Stmt.callS =
    [(none, fn_idx% «exponent_tables», [], [.n (val% «main» "g_squares")]),
      (none, fn_idx% «claim_list_digest», [.n (val% «main» "lx_table"), .n (val% «main» "meta[0]")], [.n (val% «main» "xd_0"), .n (val% «main» "xd_1")]),
      (none, fn_idx% «claim_list_digest», [.n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")], [.n (val% «main» "sd_0"), .n (val% «main» "sd_1")]),
      (none, fn_idx% «claim_list_digest», [.n (val% «main» "pc_table"), .n (val% «main» "meta[6]")], [.n (val% «main» "pd_0"), .n (val% «main» "pd_1")]),
      (some (.n (val% «main» "s49#1")), fn_idx% «main_loop0», [.n (val% «main» "s49#2"), .n (val% «main» "meta[1]"), .n (val% «main» "lx_table"), .n (val% «main» "meta[0]")], []),
      (some (.n (val% «main» "s50#1")), fn_idx% «main_loop1», [.n (val% «main» "s50#2"), .n (val% «main» "meta[4]"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")], []),
      (some (.n (val% «main» "s51#1")), fn_idx% «main_loop2», [.n (val% «main» "s51#2"), .n (val% «main» "meta[7]"), .n (val% «main» "pc_table"), .n (val% «main» "meta[6]")], []),
      (some (.n (val% «main» "s56#1")), fn_idx% «main_loop3», [.n (val% «main» "s56#2"), .n (val% «main» "meta[2]"), .n (val% «main» "lx_last_g"), .n (val% «main» "lx_table")], []),
      (some (.n (val% «main» "s57#1")), fn_idx% «main_loop4», [.n (val% «main» "s57#2"), .n (val% «main» "meta[5]"), .n (val% «main» "lean_sphincs_last_g"), .n (val% «main» "sp_marks"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "s57#4")],
          []),
      (some (.n (val% «main» "s59#1")), fn_idx% «main_loop5», [.n (val% «main» "s59#2"), .n (val% «main» "meta[8]"), .n (val% «main» "pc_last_g"), .n (val% «main» "pc_marks"), .n (val% «main» "pc_table"), .n (val% «main» "s59#4")],
          []),
      (some (.n (val% «main» "pin#1")), fn_idx% «main_loop6», [.n (val% «main» "pin#2"), .n (val% «main» "pc_slots_g"), .n (val% «main» "pc_table")], [])] := by
  decide +kernel

theorem mDa_calls : mDa.filterMap Main.Stmt.callS =
    [(none, fn_idx% «da_verify», [.n (val% «main» "root_0~4")], [.n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "z")])] := by
  decide +kernel

theorem mDaZ_calls : mDaZ.filterMap Main.Stmt.callS = [] := by decide +kernel

theorem mMid_calls : mMid.filterMap Main.Stmt.callS =
    [(some (.n (val% «main» "s69#1")), fn_idx% «main_loop7», [.n (val% «main» "s69#2"), .n (val% «main» "n_children"), .n (val% «main» "written"), .n (val% «main» "lx_table"), .n (val% «main» "lx_slots_g"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "lean_sphincs_slots_g"), .n (val% «main» "pc_table"), .n (val% «main» "pc_slots_g"), .n (val% «main» "child_carried"), .n (val% «main» "da_digests"), .n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "child_pi")], []),
      (some (.n (val% «main» "s69#1")), fn_idx% «main_loop8», [.n (val% «main» "s71#2"), .n (val% «main» "n_children"), .n (val% «main» "child_pi"), .n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "g_squares"), .n (val% «main» "child_fresh")], []),
      (some (.n (val% «main» "merge_guard")), fn_idx% «main_loop9», [.n (val% «main» "merge_one"), .n (val% «main» "n_merge"), .n (val% «main» "pc_last_g"), .n (val% «main» "merge_marks"), .n (val% «main» "child_marks_g"), .n (val% «main» "pc_table"), .n (val% «main» "merge_tabs")], [])] := by decide +kernel

theorem mLeaf_calls : mLeaf.filterMap Main.Stmt.callS = [] := by decide +kernel

theorem mAgg_calls : mAgg.filterMap Main.Stmt.callS =
    [(none, fn_idx% «aggregate_claims», [.n (val% «main» "n_children"), .n (val% «main» "child_pi"), .n (val% «main» "child_fresh"), .n (val% «main» "child_carried"), .n (val% «main» "defer_stmt")], [])] := by decide +kernel

theorem mPost_calls : mPost.filterMap Main.Stmt.callS =
    [(none, fn_idx% «statement_digest», [.n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "xd_0"), .n (val% «main» "xd_1"), .n (val% «main» "sd_0"), .n (val% «main» "sd_1"), .n (val% «main» "pd_0"), .n (val% «main» "pd_1"), .n (val% «main» "own_0~2"), .n (val% «main» "own_0~3"), .n (val% «main» "defer_stmt")],
      [.n (val% «main» "own_0"), .n (val% «main» "own_1")])] := by
  decide +kernel

theorem mBlocks_loads : mPre.filterMap B1.Stmt.loadS = [] ∧
    mDa.filterMap B1.Stmt.loadS = [(.n (val% «main» "own_da"), 0), (.n (val% «main» "own_da"), 1)] ∧
    mDaZ.filterMap B1.Stmt.loadS = [(.n (val% «main» "own_da"), 0), (.n (val% «main» "own_da"), 1)] ∧
    mMid.filterMap B1.Stmt.loadS = [(.n (val% «main» "written"), 0), (.n (val% «main» "s70#0"), 0)] ∧
    mLeaf.filterMap B1.Stmt.loadS = (List.range 24).map (fun k => (.n (val% «main» "defer_stmt"), k)) ∧
    mAgg.filterMap B1.Stmt.loadS = [] ∧
    mPost.filterMap B1.Stmt.loadS = [(.n (val% «main» "da"), 0), (.n (val% «main» "da"), 1), (.n (val% «main» "s80#0"), 0), (.n (val% «main» "s81#0"), 0)] := by
  decide +kernel

theorem main_loop : coreProgram.loop fn_idx% «main» = false := by
  rw [Program.loop_of_find? find_main]; decide +kernel

/-! ## Walks with a branch -/

theorem walk_ite_straight (σ : Val) (c : V) (z n rest : List Stmt) (hz : z.all Main.Stmt.straight = true)
    (hn : n.all Main.Stmt.straight = true) :
    walk σ (.ite c z n :: rest) =
      (walk σ rest).pre (.inK c :: (if σ c = 0 then z else n).flatMap (Main.slEvs σ)) := by
  rw [walk, walk1]
  split_ifs
  · rw [walk_straight_fall σ z hz]; rfl
  · rw [walk_straight_fall σ n hn]; rfl

/-- `main`'s events under `σ`. -/
noncomputable def mEvs (σ : Val) : List Ev :=
  mPre.flatMap (Main.slEvs σ) ++ (.inK (.n (val% «main» "s63#1")) :: (if σ (.n (val% «main» "s63#1")) = 0 then mDa else mDaZ).flatMap
    (Main.slEvs σ) ++ (mMid.flatMap (Main.slEvs σ) ++ (.inK (.n (val% «main» "s77#1")) :: (if σ (.n (val% «main» "s77#1")) = 0 then mLeaf
      else mAgg).flatMap (Main.slEvs σ) ++ mPost.flatMap (Main.slEvs σ))))

theorem walk_main (σ : Val) : walk σ (Fn.body fn% «main») = .ret (mEvs σ) [] := by
  obtain ⟨s1, s2, s2', s3, s4, s5, s6⟩ := mBlocks_straight
  rw [main_shape, show mPre ⧺ [.ite (.n (val% «main» "s63#1")) mDa mDaZ] ⧺ mMid ⧺ [.ite (.n (val% «main» "s77#1")) mLeaf mAgg] ⧺
      mPost ⧺ [.ret []] = mPre ++ (.ite (.n (val% «main» "s63#1")) mDa mDaZ :: (mMid ++ (.ite (.n (val% «main» "s77#1")) mLeaf mAgg ::
        (mPost ⧺ [.ret []])))) by simp,
    B1.walk_pre_straight σ _ mPre s1, walk_ite_straight σ _ _ _ _ s2 s2',
    B1.walk_pre_straight σ _ mMid s3, walk_ite_straight σ _ _ _ _ s4 s5,
    Main.walk_straight σ [] mPost s6]
  simp only [Out.pre, mEvs, List.cons_append]

end
end LeanVM.Guest.B1.Main
