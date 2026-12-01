/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.Model

  The model facts `block_members`' second half (labels 577 to 801 of `Bytecode::new`) needs, no machine code: the
  trace `run` one operation further (`run_app`, `run_alloc1`, `run_free1`), `blockMembersT` by region from the
  grouping's end (`bm_split`), a stop of the region's trace stopping the block's (`bm_none`), the trace of a block with
  no nonzero word (`zero_groups`, `zero_env`), the order's counting sort (`ordKey`, `ordKey_lt`) and the members'
  fold as a map over the order (`acc_fst`).

  ## Main definitions

  * `P0`, `ordKey`

  ## Main results

  * `run_app`, `run_alloc1`, `run_free1`, `galloc_list`, `bm_split`, `bm_none`, `zero_groups`, `zero_env`,
    `ordKey_lt`, `acc_fst`, `bm_map`
-/

import Rv64mc.Heap.BlockMembers.NewT
import Rv64mc.Proof.Bytecode.BlockMembersW.Model

namespace Rv64mc.ProofF.BytecodeNew.Members

open Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers
open Rv64mc.Proof.Bytecode.BlockMembersW (acc takeStep orderOf grp_le orderOf_perm bm_eq acc_succ)

/-- The block's trace up to the drop of the pairs (`GrpOut`'s). -/
def P0 (cs : List Nat) : List Op := opsC cs.sum ++ opsS cs.sum ++ groupOps 0 0 cs ++ opsF

/-- **A trace continued**: `a`, then `b` from where `a` ended. -/
theorem run_app {a b : List Op} {l0 l l' : HoleList} {e0 e e' : Nat → Option Hole} {pk pk' : Nat}
    (h : run a l0 e0 = some (l, e, pk)) (h1 : run b l e = some (l', e', pk')) :
    ∃ pk'', run (a ++ b) l0 e0 = some (l', e', pk'') := by
  have := run_append a b l0 e0
  rw [h, Option.bind_some, h1] at this
  obtain ⟨⟨l2, e2, pk2⟩, h2, h3⟩ := Option.map_eq_some_iff.1 this
  simp only [projR, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  exact ⟨pk2, h2⟩

/-- **A trace failing after `a`.** -/
theorem run_app_none {a b : List Op} {l0 l : HoleList} {e0 e : Nat → Option Hole} {pk : Nat}
    (h : run a l0 e0 = some (l, e, pk)) (h1 : run b l e = none) : run (a ++ b) l0 e0 = none := by
  have := run_append a b l0 e0
  rw [h, Option.bind_some, h1] at this
  simpa using this

/-- One allocation. -/
theorem run_alloc1 {l l₁ : HoleList} {e : Nat → Option Hole} {k s al p t : Nat}
    (h : l.allocate s al = some (p, t, l₁)) :
    run [.alloc k s al] l e = some (l₁, Function.update e k (some ⟨p, t⟩), max l₁.hi l₁.hi) := by
  simp [run, h]

/-- One free of a key's block. -/
theorem run_free1 {l l₁ : HoleList} {e : Nat → Option Hole} {k : Nat} (h : freeK l e k = some l₁) :
    run [.free k] l e = some (l₁, Function.update e k none, l₁.hi) := by
  simp [run, h]

/-- A free of a key with no block. -/
theorem freeK_none {l : HoleList} {e : Nat → Option Hole} {k : Nat} (h : e k = none) : freeK l e k = some l := by
  simp [freeK, h]

/-- A free of a key's block is the list's `deallocate`. -/
theorem freeK_some {l : HoleList} {e : Nat → Option Hole} {k : Nat} {b : Hole} (h : e k = some b) :
    freeK l e k = l.deallocate b.addr b.size := by
  simp [freeK, h]

/-- **The ghost allocation is the list's.** -/
theorem galloc_list {g g' : LHeap} {s al p : Nat} (h : galloc g s al = some (p, g')) :
    g.list.allocate s al = some (p, alignSize s, g'.list) ∧ g'.used = g.used + alignSize s := by
  unfold galloc LHeap.alloc at h
  obtain ⟨⟨p', t, l'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have ht : t = alignSize s := by
    unfold HoleList.allocate at h1
    obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.1 h1
    simp only [Prod.mk.injEq] at hr
    exact hr.2.1.symm
  subst ht
  exact ⟨h1, rfl⟩

/-- A failed ghost allocation is the list's. -/
theorem galloc_none {g : LHeap} {s al : Nat} (h : galloc g s al = none) : g.list.allocate s al = none := by
  unfold galloc LHeap.alloc at h
  simpa using h

/-- **`block_members`' trace by region** from the grouping's end. -/
theorem bm_split (b : List (BitVec 64)) (l : HoleList) :
    blockMembersT b l = run (P0 (counts b) ++ opsO (Model.groupByWordRust b).length ++
      opsK b.length (Model.groupByWordRust b).length ++ opsR (Model.groupByWordRust b).length ++ opsD) l
      (fun _ => none) := by
  rw [blockMembersT, membersOps_split, counts_length, P0]

/-- **A stop of the region's trace stops the block's**: where a prefix `a` of the trace after `P0` fails. -/
theorem bm_none {b : List (BitVec 64)} {l : HoleList} {a c : List Op}
    (hc : a ++ c = opsO (Model.groupByWordRust b).length ++ opsK b.length (Model.groupByWordRust b).length ++
      opsR (Model.groupByWordRust b).length ++ opsD)
    (h : run (P0 (counts b) ++ a) l (fun _ => none) = none) : blockMembersT b l = none := by
  rw [bm_split, show P0 (counts b) ++ opsO (Model.groupByWordRust b).length ++
      opsK b.length (Model.groupByWordRust b).length ++ opsR (Model.groupByWordRust b).length ++ opsD =
      (P0 (counts b) ++ a) ++ c by simp only [List.append_assoc] at hc ⊢; rw [hc]]
  exact run_append_none c h

/-- **A block with no nonzero word has no group.** -/
theorem zero_groups {b : List (BitVec 64)} (h : b.countP (· != 0) = 0) : Model.groupByWordRust b = [] := by
  have hs := counts_sum b
  rw [h] at hs
  have hp := counts_pos b
  have hc : counts b = [] := by
    rcases hcb : counts b with _ | ⟨c, cs⟩
    · rfl
    · rw [hcb] at hs hp
      have := hp c (by simp)
      simp at hs; omega
  unfold counts at hc
  exact List.map_eq_nil_iff.1 hc

/-- **The keys after `ZeroOut`'s trace**: none. -/
theorem zero_env {l l' : HoleList} {e : Nat → Option Hole} {pk : Nat}
    (h : run (opsC 0 ++ opsS 0 ++ opsF) l (fun _ => none) = some (l', e, pk)) : e = fun _ => none := by
  simp only [opsC, pushOps, opsS, opsF, List.nil_append, List.cons_append, run,
    Nat.mul_zero] at h
  revert h
  rcases idleLoop 2056 8 8 l with _ | ⟨l1, pk1⟩
  · simp
  · simp only [Option.bind_eq_bind, Option.bind_some, freeK, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, and_imp]
    intro _ he _
    rw [← he]
    funext k
    by_cases hk : k = kPairs <;> simp [hk, Function.update]

/-- `P0` of no group is `ZeroOut`'s trace. -/
theorem P0_nil : P0 [] = opsC 0 ++ opsS 0 ++ opsF := by
  simp [P0, groupOps]

/-- **No more groups than words.** -/
theorem groups_le (b : List (BitVec 64)) : (Model.groupByWordRust b).length ≤ b.length := by
  rw [← counts_length]
  exact (length_le_sum (counts_pos b)).trans (by rw [counts_sum]; exact List.countP_le_length)

theorem memCap_ge : ∀ n, n ≤ memCap n
  | 0 => le_rfl
  | n + 1 => by
    have := memCap_ge n
    show n + 1 ≤ if n = memCap n then newCap (memCap n) else memCap n
    split_ifs with h <;> unfold newCap at * <;> omega

theorem memCap_le : ∀ n, memCap n ≤ 2 * n + 2
  | 0 => by simp [memCap]
  | n + 1 => by
    have := memCap_le n
    have := memCap_ge n
    show (if n = memCap n then newCap (memCap n) else memCap n) ≤ 2 * (n + 1) + 2
    split_ifs with h <;> unfold newCap at * <;> omega

/-- The order's key: index `x`'s position count. -/
def ordKey (ms : List (BitVec 64 × List (BitVec 16))) (x : Nat) : Nat := (ms.getD x (0, [])).2.length

/-- **The order's keys are below `L + 1`.** -/
theorem ordKey_lt {b : List (BitVec 64)} {x : Nat} (hx : x < (Model.groupByWordRust b).length) :
    ordKey (Model.groupByWordRust b) x < b.length + 1 := by
  unfold ordKey
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
  exact Nat.lt_succ_of_le (grp_le (List.getElem_mem hx))

/-- The order is the Model's. -/
theorem orderOf_eq' (b : List (BitVec 64)) :
    orderOf b = Model.countingSortRust (List.range (Model.groupByWordRust b).length) (b.length + 1)
      (ordKey (Model.groupByWordRust b)) := rfl

theorem orderOf_nodup (b : List (BitVec 64)) : (orderOf b).Nodup :=
  (orderOf_perm b).nodup_iff.mpr List.nodup_range

/-- **The members' fold as a map**: over a duplicate-free order, the first `j` steps take each member whole. -/
theorem acc_fst (gs : List (BitVec 64 × List (BitVec 16))) {order : List Nat} (hnd : order.Nodup) :
    ∀ j, j ≤ order.length → (acc gs order j).1 = (order.take j).map (fun x => gs.getD x (0, [])) ∧
      ∀ x, x ∉ order.take j → (acc gs order j).2.getD x (0, []) = gs.getD x (0, [])
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := acc_fst gs hnd j (by omega)
    have hnot : order[j] ∉ order.take j := by
      intro hm
      obtain ⟨t, ht, he⟩ := List.getElem_of_mem hm
      rw [List.length_take] at ht
      rw [List.getElem_take] at he
      exact absurd ((List.Nodup.getElem_inj_iff hnd).1 he) (by omega)
    rw [acc_succ (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [takeStep, h1, List.map_append, List.map_cons, List.map_nil, h2 _ hnot]
    · simp only [List.mem_append, List.mem_singleton, not_or] at hx
      simp only [takeStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx.2), ← List.getD_eq_getElem?_getD]
      exact h2 x hx.1

/-- **The block's members are the groups in the order.** -/
theorem bm_map (b : List (BitVec 64)) :
    Model.blockMembersRust b = (orderOf b).map fun x => (Model.groupByWordRust b).getD x (0, []) := by
  rw [bm_eq, (acc_fst _ (orderOf_nodup b) _ le_rfl).1, List.take_length]

end Rv64mc.ProofF.BytecodeNew.Members
