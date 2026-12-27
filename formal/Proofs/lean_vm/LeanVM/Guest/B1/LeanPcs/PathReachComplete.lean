/-
  LeanVM.Guest.B1.LeanPcs.PathReachComplete

  `lean_pcs_reach` and `lean_pcs_same`, conversely: their honest values, their loads, and their statements
  at them.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathHonest
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `lean_pcs_reach` and `lean_pcs_same` at their honest values

For each of the two shapes: what a valuation holds at the honest values, in the template's own
value names (`PpReachAt`, `PpSameAt`); the loads the statements make (`ppReachLoads`,
`ppSameLoads`); the statements at such a valuation, each load an entry of the list (`ppReach_in`,
`ppSame_in`); and a frame that holds the honest values (`ppReachVal`, `ppSameVal`), a function of
the honest data, of the words the windows' calls return (`run`) and, through the range checks'
words, of the memory.

A path that reaches the cap, at the position `q` of cap leaf `x`: the walk's windows, then the
leaf's flag and its node `top`, which is read above the last window. Under the cap tie the path
before has the cap leaf `px < x`, read through its windows pointer `pwins`.

A path at the position of the path before: its `w + 1` windows `win`, its fold and its leaf's node
`d` are read twice, through its own record and through the record before.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## `lean_pcs_reach` -/

/-- **The valuation holds `lean_pcs_reach`'s honest values**, at the tie `c`, `w` windows, the position
`q` of cap leaf `x`: the arguments, the windows pointer, `g^x`, the tie's values (the first tie's
`1`; the cap tie's previous windows pointer `pwins`, `g^(x - 1)`, the previous cap leaf `g^px` and
the range check's words), the walk's, the flag's and the cap leaf's pointers, the node `top` above
the windows, the rest `g^0` and the returned `0`. -/
structure PpReachAt (rd : Reader) (σ : Val) (c w q x : ℕ)
    (leaf rec prev xi cap flags wins pwins : E) (px : ℕ) (run : ℕ → E) (top : Digest320) :
    Prop where
  leaf_eq : σ ppLeaf = leaf
  rec_eq : σ ppRec = rec
  prev_eq : σ ppPrev = prev
  xi_eq : σ ppXi = xi
  cap_eq : σ ppCap = cap
  flags_eq : σ ppFlags = flags
  wins_eq : σ ppWins = wins
  idx : σ (.n ppF) = gen ^ x
  first : c = 0 → σ (.n (ppF + 1)) = word 1 0
  capTie : c ≠ 0 → σ (.n (ppF + 1)) = pwins ∧ σ (.n (ppF + 2)) = oqGInv ∧
    σ (.n (ppF + 3)) = gen ^ x * oqGInv ∧ σ (.n (ppF + 4)) = gen ^ px ∧
    σ (.n (ppF + 5)) = (rcLow rd px x).1 ∧ σ (.n (ppF + 6)) = (rcLow rd px x).2.1 ∧
    σ (.n (ppF + 7)) = (rcLow rd px x).2.2
  walk : PwHonest rd σ (ppReachK c) w q run
  flag : σ (.n (ppReachE c w)) = flags * gen ^ x
  one : σ (.n (ppReachE c w + 1)) = word 1 0
  sq : σ (.n (ppReachE c w + 2)) = gen ^ x * gen ^ x
  cube : σ (.n (ppReachE c w + 3)) = gen ^ x * gen ^ x * gen ^ x
  capPtr : σ (.n (ppReachE c w + 4)) = cap * gen ^ (3 * x)
  node : ∀ j < 3, σ (.n (ppReachE c w + 5 + j)) = (digestOdd top).getD j 0
  rest : σ (.n (ppReachE c w + 8)) = word 1 0
  ret : σ (.n (ppReachE c w + 9)) = word 0 0

/-- **`lean_pcs_reach`'s loads**: the windows pointer and the cap leaf's index; under the cap tie the
previous windows pointer and the previous cap leaf's index; the walk's; the leaf's flag; the node
above the windows, read through the last window's run and through the cap leaf's pointer; the
record's rest. -/
def ppReachLoads (c w q x : ℕ) (leaf rec prev cap flags wins pwins : E) (px : ℕ) (run : ℕ → E)
    (top : Digest320) : Loads :=
  [(rec, recWins, wins), (wins, w, gen ^ x)] ++
  (if c = 0 then [] else [(prev, recWins, pwins), (pwins, w, gen ^ px)]) ++
  pwLoads wins rec q w run ++
  [(flags * gen ^ x, 0, 1)] ++
  ((List.range 3).flatMap fun j ↦
    [((if w = 0 then leaf else run (w - 1)), pwTopOff w + j, (digestOdd top).getD j 0),
      (cap * gen ^ (3 * x), j, (digestOdd top).getD j 0)]) ++
  [(rec, recRest, 1)]

section Reach

variable {c w q x : ℕ} {leaf rec prev xi cap flags wins pwins : E} {px : ℕ} {run : ℕ → E}
  {top : Digest320}

/-- An entry of `lean_pcs_reach`'s loads is one of its six parts'. -/
theorem mem_ppReachLoads {y : E × ℕ × E} :
    y ∈ ppReachLoads c w q x leaf rec prev cap flags wins pwins px run top ↔
      y ∈ [(rec, recWins, wins), (wins, w, gen ^ x)] ∨
      y ∈ (if c = 0 then [] else [(prev, recWins, pwins), (pwins, w, gen ^ px)]) ∨
      y ∈ pwLoads wins rec q w run ∨ y ∈ [(flags * gen ^ x, 0, (1 : E))] ∨
      y ∈ ((List.range 3).flatMap fun j ↦
        [((if w = 0 then leaf else run (w - 1)), pwTopOff w + j, (digestOdd top).getD j 0),
          (cap * gen ^ (3 * x), j, (digestOdd top).getD j 0)]) ∨
      y ∈ [(rec, recRest, (1 : E))] := by
  simp only [ppReachLoads, List.mem_append, or_assoc]

/-- **`lean_pcs_reach`'s statements hold at its honest values**, each load an entry of its loads' list:
on a memory defined below `2^κ`, the cap leaf's index at most `2^κ`; under the first tie `xi = 1`,
under the cap tie the previous cap leaf below this one; each window's call given. -/
theorem ppReach_in {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd)
    (hσ : PpReachAt rd σ c w q x leaf rec prev xi cap flags wins pwins px run top)
    (hx : x ≤ 2 ^ κ) (hfirst : c = 0 → xi = 1) (hpx : c ≠ 0 → px < x)
    (hcall : ∀ v < w, C (shakeWindowNames.getD (pathWindow q v) 0)
      [if v = 0 then leaf else run (v - 1) * gen ^ leanPcsTop] [run v]) :
    BlockIn C rd σ (ppReachLoads c w q x leaf rec prev cap flags wins pwins px run top)
      (ppReachT c w) := by
  unfold ppReachT
  simp only [blockIn_append]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the windows pointer and the cap leaf's index
    refine blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨?_, blockIn_nil⟩⟩
    · rw [stmtIn_load, hσ.rec_eq, hσ.wins_eq]
      exact mem_ppReachLoads.mpr (Or.inl (List.Mem.head _))
    · rw [stmtIn_load, hσ.wins_eq, hσ.idx]
      exact mem_ppReachLoads.mpr (Or.inl (List.Mem.tail _ (List.Mem.head _)))
  · -- the tie
    by_cases h0 : c = 0
    · rw [ite_eq_left h0]
      exact blockIn_cons.mpr ⟨stmtIn_atom rfl (hσ.first h0), blockIn_cons.mpr
        ⟨stmtIn_atom rfl (assertEq_holds (by rw [hσ.xi_eq, hfirst h0, hσ.first h0, word_one])),
          blockIn_nil⟩⟩
    · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hσ.capTie h0
      have hlt := hpx h0
      rw [ite_eq_right h0]
      refine blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨stmtIn_atom rfl t2, blockIn_cons.mpr
        ⟨stmtIn_atom rfl ?_, blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨stmtIn_atom rfl ?_,
          blockIn_nil⟩⟩⟩⟩⟩
      · rw [stmtIn_load, hσ.prev_eq, t1]
        refine mem_ppReachLoads.mpr (Or.inr (Or.inl ?_))
        rw [ite_eq_right h0]
        exact List.Mem.head _
      · show σ (.n (ppF + 3)) = σ (.n ppF) * σ (.n (ppF + 2))
        rw [t3, hσ.idx, t2]
      · rw [stmtIn_load, t1, t4]
        refine mem_ppReachLoads.mpr (Or.inr (Or.inl ?_))
        rw [ite_eq_right h0]
        exact List.Mem.tail _ (List.Mem.head _)
      · exact rangeCheck_holds hlow hx hlt t4
          (by rw [t3]; exact gen_pow_mul_oqGInv (by omega)) t5 t6 t7
  · -- the walk
    exact leanPcsWalk_in hκ hlow hσ.walk
      (fun v hv ↦ by
        rw [hσ.wins_eq]
        exact mem_ppReachLoads.mpr (Or.inr (Or.inr (Or.inl (mem_pwLoads_win hv)))))
      (fun v hv ↦ by
        rw [hσ.rec_eq]
        exact mem_ppReachLoads.mpr (Or.inr (Or.inr (Or.inl (mem_pwLoads_run hv)))))
      (fun v hv ↦ by
        rw [hσ.leaf_eq]
        exact hcall v hv)
  · -- the leaf's flag and the cap leaf's pointer
    refine blockIn_cons.mpr ⟨stmtIn_atom rfl ?_, blockIn_cons.mpr ⟨stmtIn_atom rfl hσ.one,
      blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨stmtIn_atom rfl ?_, blockIn_cons.mpr
        ⟨stmtIn_atom rfl ?_, blockIn_cons.mpr ⟨stmtIn_atom rfl ?_, blockIn_nil⟩⟩⟩⟩⟩⟩
    · show σ (.n (ppReachE c w)) = σ ppFlags * σ (.n ppF)
      rw [hσ.flag, hσ.flags_eq, hσ.idx]
    · rw [stmtIn_load, hσ.flag, hσ.one, word_one]
      exact mem_ppReachLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inl (List.Mem.head _)))))
    · show σ (.n (ppReachE c w + 2)) = σ (.n ppF) * σ (.n ppF)
      rw [hσ.sq, hσ.idx]
    · show σ (.n (ppReachE c w + 3)) = σ (.n (ppReachE c w + 2)) * σ (.n ppF)
      rw [hσ.cube, hσ.sq, hσ.idx]
    · show σ (.n (ppReachE c w + 4)) = σ ppCap * σ (.n (ppReachE c w + 3))
      rw [hσ.capPtr, hσ.cap_eq, hσ.cube]
      ring
  · -- the node above the windows, into the cap leaf
    refine blockIn_blocks fun j hj ↦ blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨?_, blockIn_nil⟩⟩
    · refine pwTop_in hσ.walk (hσ.node j hj) ?_
      rw [hσ.leaf_eq]
      exact mem_ppReachLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.Mem.head _⟩))))))
    · rw [stmtIn_load, hσ.capPtr, hσ.node j hj]
      exact mem_ppReachLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.Mem.tail _ (List.Mem.head _)⟩))))))
  · -- the record's rest
    refine blockIn_cons.mpr ⟨stmtIn_atom rfl hσ.rest, blockIn_cons.mpr ⟨?_, blockIn_nil⟩⟩
    rw [stmtIn_load, hσ.rec_eq, hσ.rest, word_one]
    exact mem_ppReachLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.Mem.head _))))))

end Reach

/-! ### The frame -/

theorem ppReachK_gt (c : ℕ) : ppF + 1 < ppReachK c := by
  unfold ppReachK
  split_ifs <;> omega

theorem ppReachE_eq (c w : ℕ) : ppReachE c w = ppReachK c + pwLen w := by
  rw [ppReachE, pwEnd_eq]

/-- **`lean_pcs_reach`'s honest values, by their number**, from the windows pointer on. -/
noncomputable def ppReachF (rd : Reader) (c w q x : ℕ) (cap flags wins pwins : E) (px : ℕ)
    (run : ℕ → E) (top : Digest320) (i : ℕ) : E :=
  if i < ppF then wins
  else if i = ppF then gen ^ x
  else if i < ppReachK c then
    (if c = 0 then [word 1 0]
      else [pwins, oqGInv, gen ^ x * oqGInv, gen ^ px, (rcLow rd px x).1, (rcLow rd px x).2.1,
        (rcLow rd px x).2.2]).getD (i - (ppF + 1)) 0
  else if i < ppReachE c w then pwV rd q run (i - ppReachK c)
  else [flags * gen ^ x, word 1 0, gen ^ x * gen ^ x, gen ^ x * gen ^ x * gen ^ x,
    cap * gen ^ (3 * x), (digestOdd top).getD 0 0, (digestOdd top).getD 1 0,
    (digestOdd top).getD 2 0, word 1 0, word 0 0].getD (i - ppReachE c w) 0

/-- **`lean_pcs_reach`'s honest frame**: a function of the arguments, of the honest data, of the words
`run` the windows' calls return and, through the range checks' words, of the memory. -/
noncomputable def ppReachVal (rd : Reader) (c w q x : ℕ)
    (leaf rec prev links xi tabs cap flags wins pwins : E) (px : ℕ) (run : ℕ → E)
    (top : Digest320) : Val :=
  ppFrame [leaf, rec, prev, links, xi, tabs, cap, flags]
    (ppReachF rd c w q x cap flags wins pwins px run top)

section ReachVal

variable (rd : Reader) (c w q x : ℕ) (leaf rec prev links xi tabs cap flags wins pwins : E)
  (px : ℕ) (run : ℕ → E) (top : Digest320)

/-- The frame takes the parameters to the arguments. -/
theorem ppReachVal_params :
    ppParams.map (ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run
      top) = [leaf, rec, prev, links, xi, tabs, cap, flags] :=
  ppFrame_params _ _ _ _ _ _ _ _ _

/-- **The honest frame holds `lean_pcs_reach`'s honest values.** -/
theorem ppReachVal_at :
    PpReachAt rd (ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run
      top) c w q x leaf rec prev xi cap flags wins pwins px run top := by
  have hK := ppReachK_gt c
  have hE := ppReachE_eq c w
  have val : ∀ i, ppF ≤ i + 1 →
      ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top (.n i) =
        ppReachF rd c w q x cap flags wins pwins px run top i := fun i hi ↦ ppFrame_val hi
  have hwins : ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
      ppWins = wins := by
    have h := val (ppF - 1) (by decide)
    rw [ppReachF, ite_eq_left (by decide)] at h
    exact h
  have hidx : ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
      (.n ppF) = gen ^ x := by
    have h := val ppF (by omega)
    rw [ppReachF, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at h
    exact h
  have tie : ∀ k, ppF + 1 + k < ppReachK c →
      ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
        (.n (ppF + 1 + k)) =
      (if c = 0 then [word 1 0]
        else [pwins, oqGInv, gen ^ x * oqGInv, gen ^ px, (rcLow rd px x).1, (rcLow rd px x).2.1,
          (rcLow rd px x).2.2]).getD k 0 := fun k hk ↦ by
    rw [val _ (by omega), ppReachF, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left hk,
      Nat.add_sub_cancel_left]
  have tl : ∀ k,
      ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
        (.n (ppReachE c w + k)) =
      [flags * gen ^ x, word 1 0, gen ^ x * gen ^ x, gen ^ x * gen ^ x * gen ^ x,
        cap * gen ^ (3 * x), (digestOdd top).getD 0 0, (digestOdd top).getD 1 0,
        (digestOdd top).getD 2 0, word 1 0, word 0 0].getD k 0 := fun k ↦ by
    rw [val _ (by omega), ppReachF, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega),
      ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact
    { leaf_eq := ppFrame_arg (by decide)
      rec_eq := ppFrame_arg (by decide)
      prev_eq := ppFrame_arg (by decide)
      xi_eq := ppFrame_arg (by decide)
      cap_eq := ppFrame_arg (by decide)
      flags_eq := ppFrame_arg (by decide)
      wins_eq := hwins
      idx := hidx
      first := fun h0 ↦ by
        have h := tie 0 (by omega)
        rw [ite_eq_left h0] at h
        exact h
      capTie := fun h0 ↦ by
        have hK8 : ppReachK c = ppF + 8 := ite_eq_right h0
        have t : ∀ k < 7,
            ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
              (.n (ppF + 1 + k)) =
            [pwins, oqGInv, gen ^ x * oqGInv, gen ^ px, (rcLow rd px x).1, (rcLow rd px x).2.1,
              (rcLow rd px x).2.2].getD k 0 := fun k hk ↦ by
          have h := tie k (by omega)
          rw [ite_eq_right h0] at h
          exact h
        exact ⟨t 0 (by omega), t 1 (by omega), t 2 (by omega), t 3 (by omega), t 4 (by omega),
          t 5 (by omega), t 6 (by omega)⟩
      walk := pwHonest_of fun o ho ↦ by
        rw [val _ (by omega), ppReachF, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega),
          ite_eq_left (by omega), Nat.add_sub_cancel_left]
      flag := tl 0
      one := tl 1
      sq := tl 2
      cube := tl 3
      capPtr := tl 4
      node := fun j hj ↦ by
        have h := tl (5 + j)
        rw [← Nat.add_assoc] at h
        rw [h]
        interval_cases j <;> rfl
      rest := tl 8
      ret := tl 9 }

end ReachVal

section ReachBody

variable {c w q x : ℕ} {leaf rec prev links xi tabs cap flags wins pwins : E} {px : ℕ}
  {run : ℕ → E} {top : Digest320}

/-- **`lean_pcs_path`'s body holds at `lean_pcs_reach`'s honest frame, returning `0`**, `c < 2`: on a memory
that holds its loads, each window's call given. -/
theorem ppReach_holds {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) (hc : c < 2) (hx : x ≤ 2 ^ κ)
    (hfirst : c = 0 → xi = 1) (hpx : c ≠ 0 → px < x)
    (hcall : ∀ v < w, C (shakeWindowNames.getD (pathWindow q v) 0)
      [if v = 0 then leaf else run (v - 1) * gen ^ leanPcsTop] [run v])
    (hL : LoadsHeld rd (ppReachLoads c w q x leaf rec prev cap flags wins pwins px run top)) :
    Stmt.HoldsList C rd
      (ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top)
      (leanPcsPathT c w) False (fun rs ↦ rs = [0]) := by
  have hat := ppReachVal_at rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
  refine leanPcsPathT_complete ?_ ?_
  · unfold leanPcsPathA
    rw [ite_eq_left hc]
    exact (ppReach_in hκ hlow hat hx hfirst hpx hcall).blockOkC hL
  · unfold ppRet
    rw [ite_eq_left hc]
    exact hat.ret

/-- **The loads of the body before its return, at `lean_pcs_reach`'s honest frame, are entries of its
loads' list**, by pointer and offset. -/
theorem ppReach_loadS {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) (hc : c < 2) (hx : x ≤ 2 ^ κ)
    (hfirst : c = 0 → xi = 1) (hpx : c ≠ 0 → px < x) :
    ∀ y ∈ (leanPcsPathA c w ⧺ [.atom (.const (.n (ppRet c w)) (word 0 0))]).filterMap Stmt.loadS,
      ∃ v, (ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
        y.1, y.2, v) ∈ ppReachLoads c w q x leaf rec prev cap flags wins pwins px run top := by
  have hat := ppReachVal_at rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
  refine (leanPcsPathPre_in (C := fun _ _ _ ↦ True) (rd := rd) ?_ ?_).loadS
  · unfold leanPcsPathA
    rw [ite_eq_left hc]
    exact ppReach_in hκ hlow hat hx hfirst hpx fun _ _ ↦ trivial
  · unfold ppRet
    rw [ite_eq_left hc]
    exact hat.ret

end ReachBody

/-! ## `lean_pcs_same` -/

/-- **The valuation holds `lean_pcs_same`'s honest values**, of `w` windows: the arguments, the two
windows pointers, the `w + 1` windows `win` read twice, the fold twice, the previous leaf pointer,
the leaf's node `d` twice, the rest `g^(QW · w)` and the returned `0`. -/
structure PpSameAt (σ : Val) (w : ℕ) (leaf rec prev wins pwins fold pleaf : E) (win : ℕ → E)
    (d : Digest320) : Prop where
  leaf_eq : σ ppLeaf = leaf
  rec_eq : σ ppRec = rec
  prev_eq : σ ppPrev = prev
  wins_eq : σ ppWins = wins
  pwins_eq : σ (.n ppF) = pwins
  win : ∀ j ≤ w, σ (.n (ppF + 1 + 2 * j)) = win j ∧ σ (.n (ppF + 2 + 2 * j)) = win j
  fold : σ (.n (ppSameA w)) = fold ∧ σ (.n (ppSameA w + 1)) = fold
  pleaf : σ (.n (ppSameA w + 2)) = pleaf
  node : ∀ j < 3, σ (.n (ppSameA w + 3 + 2 * j)) = (digestOdd d).getD j 0 ∧
    σ (.n (ppSameA w + 4 + 2 * j)) = (digestOdd d).getD j 0
  rest : σ (.n (ppSameA w + 9)) = word (2 ^ (qw * w)) 0
  ret : σ (.n (ppSameA w + 10)) = word 0 0

/-- **`lean_pcs_same`'s loads**: the two windows pointers; each window through both; the fold in both
records and the previous leaf pointer; the leaf's node through both leaf pointers; the record's
rest. -/
def ppSameLoads (w : ℕ) (leaf rec prev wins pwins fold pleaf : E) (win : ℕ → E) (d : Digest320) :
    Loads :=
  [(rec, recWins, wins), (prev, recWins, pwins)] ++
  ((List.range (w + 1)).flatMap fun j ↦ [(wins, j, win j), (pwins, j, win j)]) ++
  [(rec, recFold, fold), (prev, recFold, fold), (prev, recLeaf, pleaf)] ++
  ((List.range 3).flatMap fun j ↦
    [(leaf, j, (digestOdd d).getD j 0), (pleaf, j, (digestOdd d).getD j 0)]) ++
  [(rec, recRest, gen ^ (qw * w))]

section Same

variable {w : ℕ} {leaf rec prev wins pwins fold pleaf : E} {win : ℕ → E} {d : Digest320}

/-- An entry of `lean_pcs_same`'s loads is one of its five parts'. -/
theorem mem_ppSameLoads {y : E × ℕ × E} :
    y ∈ ppSameLoads w leaf rec prev wins pwins fold pleaf win d ↔
      y ∈ [(rec, recWins, wins), (prev, recWins, pwins)] ∨
      y ∈ ((List.range (w + 1)).flatMap fun j ↦ [(wins, j, win j), (pwins, j, win j)]) ∨
      y ∈ [(rec, recFold, fold), (prev, recFold, fold), (prev, recLeaf, pleaf)] ∨
      y ∈ ((List.range 3).flatMap fun j ↦
        [(leaf, j, (digestOdd d).getD j 0), (pleaf, j, (digestOdd d).getD j 0)]) ∨
      y ∈ [(rec, recRest, gen ^ (qw * w))] := by
  simp only [ppSameLoads, List.mem_append, or_assoc]

/-- **`lean_pcs_same`'s statements hold at its honest values**, each load an entry of its loads'
list. -/
theorem ppSame_in (hw : qw * w < 64)
    (hσ : PpSameAt σ w leaf rec prev wins pwins fold pleaf win d) :
    BlockIn C rd σ (ppSameLoads w leaf rec prev wins pwins fold pleaf win d) (ppSameT w) := by
  unfold ppSameT
  simp only [blockIn_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the two windows pointers
    refine blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨?_, blockIn_nil⟩⟩
    · rw [stmtIn_load, hσ.rec_eq, hσ.wins_eq]
      exact mem_ppSameLoads.mpr (Or.inl (List.Mem.head _))
    · rw [stmtIn_load, hσ.prev_eq, hσ.pwins_eq]
      exact mem_ppSameLoads.mpr (Or.inl (List.Mem.tail _ (List.Mem.head _)))
  · -- the windows, through both
    refine blockIn_blocks fun j hj ↦ ?_
    obtain ⟨a, b⟩ := hσ.win j (Nat.le_of_lt_succ hj)
    refine blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨?_, blockIn_cons.mpr
      ⟨stmtIn_atom rfl (assertEq_holds (a.trans b.symm)), blockIn_nil⟩⟩⟩
    · rw [stmtIn_load, hσ.wins_eq, a]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inl
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.Mem.head _⟩)))
    · rw [stmtIn_load, hσ.pwins_eq, b]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inl
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.Mem.tail _ (List.Mem.head _)⟩)))
  · -- the fold and the previous leaf pointer
    obtain ⟨a, b⟩ := hσ.fold
    refine blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨?_, blockIn_cons.mpr
      ⟨stmtIn_atom rfl (assertEq_holds (a.trans b.symm)), blockIn_cons.mpr ⟨?_, blockIn_nil⟩⟩⟩⟩
    · rw [stmtIn_load, hσ.rec_eq, a]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inr (Or.inl (List.Mem.head _))))
    · rw [stmtIn_load, hσ.prev_eq, b]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inr (Or.inl (List.Mem.tail _ (List.Mem.head _)))))
    · rw [stmtIn_load, hσ.prev_eq, hσ.pleaf]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inr (Or.inl
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  · -- the leaf's node, through both leaf pointers
    refine blockIn_blocks fun j hj ↦ ?_
    obtain ⟨a, b⟩ := hσ.node j hj
    refine blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨?_, blockIn_cons.mpr
      ⟨stmtIn_atom rfl (assertEq_holds (a.trans b.symm)), blockIn_nil⟩⟩⟩
    · rw [stmtIn_load, hσ.leaf_eq, a]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inl
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.Mem.head _⟩)))))
    · rw [stmtIn_load, hσ.pleaf, b]
      exact mem_ppSameLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inl
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.Mem.tail _ (List.Mem.head _)⟩)))))
  · -- the record's rest
    refine blockIn_cons.mpr ⟨stmtIn_atom rfl hσ.rest, blockIn_cons.mpr ⟨?_, blockIn_nil⟩⟩
    rw [stmtIn_load, hσ.rec_eq, hσ.rest, word_two_pow hw]
    exact mem_ppSameLoads.mpr (Or.inr (Or.inr (Or.inr (Or.inr (List.Mem.head _)))))

end Same

/-! ### The frame -/

theorem ppSameA_gt (w : ℕ) : ppF + 1 < ppSameA w := by
  unfold ppSameA
  omega

/-- **`lean_pcs_same`'s honest values, by their number**, from the windows pointer on. -/
noncomputable def ppSameF (w : ℕ) (wins pwins fold pleaf : E) (win : ℕ → E) (d : Digest320)
    (i : ℕ) : E :=
  if i < ppF then wins
  else if i = ppF then pwins
  else if i < ppSameA w then win ((i - (ppF + 1)) / 2)
  else [fold, fold, pleaf, (digestOdd d).getD 0 0, (digestOdd d).getD 0 0,
    (digestOdd d).getD 1 0, (digestOdd d).getD 1 0, (digestOdd d).getD 2 0,
    (digestOdd d).getD 2 0, word (2 ^ (qw * w)) 0, word 0 0].getD (i - ppSameA w) 0

/-- **`lean_pcs_same`'s honest frame**: a function of the arguments and of the honest data. -/
noncomputable def ppSameVal (w : ℕ) (leaf rec prev links xi tabs cap flags wins pwins fold
    pleaf : E) (win : ℕ → E) (d : Digest320) : Val :=
  ppFrame [leaf, rec, prev, links, xi, tabs, cap, flags] (ppSameF w wins pwins fold pleaf win d)

section SameVal

variable (w : ℕ) (leaf rec prev links xi tabs cap flags wins pwins fold pleaf : E) (win : ℕ → E)
  (d : Digest320)

/-- The frame takes the parameters to the arguments. -/
theorem ppSameVal_params :
    ppParams.map (ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d) =
      [leaf, rec, prev, links, xi, tabs, cap, flags] :=
  ppFrame_params _ _ _ _ _ _ _ _ _

/-- **The honest frame holds `lean_pcs_same`'s honest values.** -/
theorem ppSameVal_at :
    PpSameAt (ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d) w
      leaf rec prev wins pwins fold pleaf win d := by
  have hA := ppSameA_gt w
  have hAeq : ppSameA w = ppF + 1 + 2 * (w + 1) := rfl
  have val : ∀ i, ppF ≤ i + 1 →
      ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d (.n i) =
        ppSameF w wins pwins fold pleaf win d i := fun i hi ↦ ppFrame_val hi
  have hwins : ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
      ppWins = wins := by
    have h := val (ppF - 1) (by decide)
    rw [ppSameF, ite_eq_left (by decide)] at h
    exact h
  have hpw : ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
      (.n ppF) = pwins := by
    have h := val ppF (by omega)
    rw [ppSameF, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at h
    exact h
  have tl : ∀ k,
      ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
        (.n (ppSameA w + k)) =
      [fold, fold, pleaf, (digestOdd d).getD 0 0, (digestOdd d).getD 0 0,
        (digestOdd d).getD 1 0, (digestOdd d).getD 1 0, (digestOdd d).getD 2 0,
        (digestOdd d).getD 2 0, word (2 ^ (qw * w)) 0, word 0 0].getD k 0 := fun k ↦ by
    rw [val _ (by omega), ppSameF, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  exact
    { leaf_eq := ppFrame_arg (by decide)
      rec_eq := ppFrame_arg (by decide)
      prev_eq := ppFrame_arg (by decide)
      wins_eq := hwins
      pwins_eq := hpw
      win := fun j hj ↦ by
        have e1 : (ppF + 1 + 2 * j - (ppF + 1)) / 2 = j := by omega
        have e2 : (ppF + 2 + 2 * j - (ppF + 1)) / 2 = j := by omega
        constructor
        · rw [val _ (by omega), ppSameF, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), e1]
        · rw [val _ (by omega), ppSameF, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), e2]
      fold := ⟨tl 0, tl 1⟩
      pleaf := tl 2
      node := fun j hj ↦ by
        have h1 := tl (3 + 2 * j)
        have h2 := tl (4 + 2 * j)
        rw [← Nat.add_assoc] at h1 h2
        rw [h1, h2]
        interval_cases j <;> exact ⟨rfl, rfl⟩
      rest := tl 9
      ret := tl 10 }

end SameVal

section SameBody

variable {w : ℕ} {leaf rec prev links xi tabs cap flags wins pwins fold pleaf : E}
  {win : ℕ → E} {d : Digest320}

/-- **`lean_pcs_path`'s body holds at `lean_pcs_same`'s honest frame, returning `0`**, on a memory that
holds its loads. -/
theorem ppSame_holds (hw : qw * w < 64)
    (hL : LoadsHeld rd (ppSameLoads w leaf rec prev wins pwins fold pleaf win d)) :
    Stmt.HoldsList C rd
      (ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d)
      (leanPcsPathT 2 w) False (fun rs ↦ rs = [0]) := by
  have hat := ppSameVal_at w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
  refine leanPcsPathT_complete ?_ ?_
  · unfold leanPcsPathA
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact (ppSame_in hw hat).blockOkC hL
  · unfold ppRet
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact hat.ret

/-- **The loads of the body before its return, at `lean_pcs_same`'s honest frame, are entries of its
loads' list**, by pointer and offset. -/
theorem ppSame_loadS (hw : qw * w < 64) :
    ∀ y ∈ (leanPcsPathA 2 w ⧺ [.atom (.const (.n (ppRet 2 w)) (word 0 0))]).filterMap Stmt.loadS,
      ∃ v, (ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
        y.1, y.2, v) ∈ ppSameLoads w leaf rec prev wins pwins fold pleaf win d := by
  have hat := ppSameVal_at w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
  refine (leanPcsPathPre_in (C := fun _ _ _ ↦ True) (rd := fun _ ↦ none) ?_ ?_).loadS
  · unfold leanPcsPathA
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact ppSame_in hw hat
  · unfold ppRet
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact hat.ret

end SameBody

end

end LeanVM.Guest.B1.LeanPcs
