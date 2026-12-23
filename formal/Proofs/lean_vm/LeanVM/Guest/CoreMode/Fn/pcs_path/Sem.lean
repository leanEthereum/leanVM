/-
  LeanVM.Guest.CoreMode.Fn.pcs_path.Sem

  `pcs_path`'s semantic contract's obligations (`CoreMode.SemF`): its record's cells at return, and
  at entry its reads behind the records' pointers and a merged path's reads of its owner's record.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fn.pcs_path.Data
public import LeanVM.Guest.B1.Pcs.PathTies
public import LeanVM.Guest.B1.Common.Family
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Pcs.PathSound
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.B1.Pcs.PathCommon
import LeanVM.Guest.B1.Pcs.Walk
import LeanVM.Guest.B1.Opening.WalkPath
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_path`: the record's cells

`pcs_path` (`B1.Pcs.pcsPathT c w`) is a flat block of atoms, dispatches on `shake_window`'s and
`shake_part`'s functions and, in a merge, a call of `pcs_same_digest`, then the returned `0`. Its
contract (`pcsPathSem w`) needs at entry the cells of the records before its own (`ChainCells`) and
the cells behind its record's pointers and theirs (`RecPtr`, `ChainPtr`), and guarantees at return
its own record's (`RecCells`).

* At return the record's rest is the word the block stores, `g^0` (reach), `g^(QW·w)` (same) or
  `g^(d + 1)` (merge), so a level the rest names is one the path hashed. Its window's run pointer is
  stored in the record by an atom, and its sibling's cells are in the return set of the window's
  callee (`shakeSem`): the walk's `shake_window`, or the merge's `shake_part`, whose levels are the
  parting bit (`harm`, from the selector's range).
* At entry a merged path reads cell `i` of its hinted owner's record and three sibling cells of the
  run that cell holds, runs exempt from the static checks (`pcsXpre`). The owner is an earlier path
  by its range check against `xi·g⁻¹`, and its rest is at most `d` by the range check on it, so
  those cells are of the chain (`ChainCells`).
* At entry every path reads cells behind pointers it loads from the records, runs exempt from the
  static checks too (`ptrXpre`): behind its own windows pointer (`RecPtr` of its record), behind the
  windows or the leaf pointer of the record before, and in a merge behind its owner's windows
  pointer (`ChainPtr`). A load through the windows pointer of the record before holds only if there
  is a path before (`PathPre.before`), and the owner is an earlier path.

`pcsPath_semF`: the obligations of core data whose body is the template at the tie `c` of `w`
windows.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_path

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.B1.Pcs
open LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (Walked)

public section

variable {σ : Val} {C : CallRel}

/-! ## A dispatch's callee -/

/-- The callee a dispatch picks is at an index whose power of `g` is the selector's word. -/
private theorem pick_idx {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ) {es : List Ev},
    pick σ x args rets j fs = .fall es →
      ∃ a, ∃ h : a < fs.length, σ x = ofK (addressOfIndex (j + a)) ∧ es = [.call fs[a] args rets]
  | [], _, _, h => by simp [pick] at h
  | f :: fs, j, es, h => by
    unfold pick at h
    split_ifs at h with hx
    · simp only [Out.fall.injEq] at h
      exact ⟨0, Nat.zero_lt_succ _, hx, h.symm⟩
    · obtain ⟨a, ha, hxa, rfl⟩ := pick_idx fs (j + 1) h
      exact ⟨a + 1, Nat.succ_lt_succ ha, by rw [hxa, show j + 1 + a = j + (a + 1) by omega], rfl⟩

/-- **A dispatch of a block that falls through** has the call event of its callee at the selector's
index. -/
theorem dispatch_idx_walk {x : V} {fs : List FnId} {args rets : List V} :
    ∀ {ss : List Stmt} {es : List Ev},
    walk σ ss = .fall es → Stmt.dispatch x fs args rets ∈ ss →
      ∃ a, ∃ h : a < fs.length, σ x = ofK (addressOfIndex a) ∧ Ev.call fs[a] args rets ∈ es
  | [], _, _, hd => by simp at hd
  | s :: ss, es, h, hd => by
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨a, ha, hx, rfl⟩ := pick_idx fs 0 h1
      exact ⟨a, ha, by rw [hx, Nat.zero_add], List.mem_append_left _ (List.mem_singleton_self _)⟩
    · obtain ⟨a, ha, hx, he⟩ := dispatch_idx_walk h2 hd
      exact ⟨a, ha, hx, List.mem_append_right _ he⟩

/-! ## The block's statements -/

/-- A statement of `pcs_path`'s block: an atom, `pcs_same_digest`'s call, or a dispatch on
`shake_window`'s or `shake_part`'s functions, of one argument and one returned value. -/
def ppCb : Stmt → Bool
  | .atom _ => true
  | .call f _ _ => f == fn_idx% «pcs_same_digest»
  | .dispatch _ fs args rets =>
      (fs == shakeWindowNames || fs == shakePartNames) && (args.length == 1 && rets.length == 1)
  | _ => false

theorem pcsWalkT_pp (leaf wins rec : V) (w c : ℕ) :
    (pcsWalkT leaf wins rec w c).all ppCb = true := by
  unfold pcsWalkT
  rw [List.all_flatten, List.all_map, List.all_eq_true]
  intro v _
  simp only [Function.comp_apply, pwWinT]
  split <;> simp [ppCb]

theorem ppPartedT_pp (owins : V) (i above b n : ℕ) :
    (ppPartedT owins i above b n).all ppCb = true := by
  simp [ppPartedT, ppCb]

theorem ppReachT_pp (c w : ℕ) : (ppReachT c w).all ppCb = true := by
  unfold ppReachT
  split <;> simp [ppCb, pcsWalkT_pp]

theorem ppSameT_pp (w : ℕ) : (ppSameT w).all ppCb = true := by
  simp [ppSameT, ppCb]

theorem ppOwnerT_pp (d w : ℕ) : (ppOwnerT d w).all ppCb = true := by
  simp [ppOwnerT, ppCb, ppPartedT_pp]

theorem ppPartT_pp (d w : ℕ) : (ppPartT d w).all ppCb = true := by
  unfold ppPartT
  split_ifs <;> simp [ppCb]

theorem ppMergeT_pp (d w : ℕ) : (ppMergeT d w).all ppCb = true := by
  simp [ppMergeT, ppCb, ppPartedT_pp, ppOwnerT_pp, pcsWalkT_pp, ppPartT_pp]

/-- Every statement of `pcs_path`'s block is one of `ppCb`'s. -/
theorem pcsPathA_pp (c w : ℕ) : (pcsPathA c w).all ppCb = true := by
  unfold pcsPathA
  split_ifs
  · exact ppReachT_pp c w
  · exact ppSameT_pp w
  · exact ppMergeT_pp (c - 3) w

/-- **A call event of such a block**: `pcs_same_digest`'s, or of one argument and one returned value
on a function of `shake_window` or `shake_part`. -/
theorem call_kind {A : List Stmt} (hF : FlatC A) (hpp : A.all ppCb = true) {es : List Ev}
    (hA : walk σ A = .fall es) {g : FnId} {args rets : List V} (he : Ev.call g args rets ∈ es) :
    g = fn_idx% «pcs_same_digest» ∨
      (args.length = 1 ∧ rets.length = 1 ∧ (g ∈ shakeWindowNames ∨ g ∈ shakePartNames)) := by
  rcases call_mem_walk hF hA he with h | ⟨x, fs, h, hg⟩
  · have hb := List.all_eq_true.mp hpp _ h
    simp only [ppCb, beq_iff_eq] at hb
    exact .inl hb
  · have hb := List.all_eq_true.mp hpp _ h
    simp only [ppCb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
    obtain ⟨hfs | hfs, ha, hr⟩ := hb
    · subst hfs
      exact .inr ⟨ha, hr, .inl hg⟩
    · subst hfs
      exact .inr ⟨ha, hr, .inr hg⟩

/-! ## Where the statements the obligations cite lie -/

theorem mem_walk_dispatch {leaf wins rec : V} {w c v : ℕ} (hv : v < w) :
    Stmt.dispatch (.n (pwAt c v)) shakeWindowNames [pwUp leaf c v] [.n (pwRun c v)] ∈
      pcsWalkT leaf wins rec w c :=
  mem_pcsWalkT hv (by simp [pwWinT])

theorem mem_walk_store {leaf wins rec : V} {w c v : ℕ} (hv : v < w) :
    Stmt.atom (.load (.n (pwRun c v)) rec v) ∈ pcsWalkT leaf wins rec w c :=
  mem_pcsWalkT hv (by simp [pwWinT])

theorem mem_reach_walk {c w : ℕ} {s : Stmt} (h : s ∈ pcsWalkT ppLeaf ppWins ppRec w (ppReachK c)) :
    s ∈ ppReachT c w := by
  unfold ppReachT
  exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem mem_reach_restC (c w : ℕ) :
    Stmt.atom (.const (.n (ppReachE c w + 8)) (word 1 0)) ∈ ppReachT c w := by
  unfold ppReachT
  exact List.mem_append_right _ (by simp)

theorem mem_reach_restL (c w : ℕ) :
    Stmt.atom (.load (.n (ppReachE c w + 8)) ppRec recRest) ∈ ppReachT c w := by
  unfold ppReachT
  exact List.mem_append_right _ (by simp)

theorem mem_same_restC (w : ℕ) :
    Stmt.atom (.const (.n (ppSameA w + 9)) (word (2 ^ (qw * w)) 0)) ∈ ppSameT w := by
  unfold ppSameT
  exact List.mem_append_right _ (by simp)

theorem mem_same_restL (w : ℕ) :
    Stmt.atom (.load (.n (ppSameA w + 9)) ppRec recRest) ∈ ppSameT w := by
  unfold ppSameT
  exact List.mem_append_right _ (by simp)

theorem mem_merge_walk {d w : ℕ} {s : Stmt}
    (h : s ∈ pcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d)) :
    s ∈ ppMergeT d w := by
  unfold ppMergeT
  exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h))))

theorem mem_merge_part {d w : ℕ} {s : Stmt} (h : s ∈ ppPartT d w) : s ∈ ppMergeT d w := by
  unfold ppMergeT
  exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

/-- The load of the owner's run of the parting window. -/
theorem mem_merge_orun (d w : ℕ) :
    Stmt.atom (.load (.n (ppMergeY d w)) (.n (ppOrec d)) (ppI w d)) ∈ ppMergeT d w := by
  unfold ppMergeT
  exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem mem_merge_restC (d w : ℕ) :
    Stmt.atom (.const (.n (ppMergeY d w + 7)) (word (2 ^ (d + 1)) 0)) ∈ ppMergeT d w := by
  unfold ppMergeT
  exact List.mem_append_right _ (by simp)

theorem mem_merge_restL (d w : ℕ) :
    Stmt.atom (.load (.n (ppMergeY d w + 7)) ppRec recRest) ∈ ppMergeT d w := by
  unfold ppMergeT
  exact List.mem_append_right _ (by simp)

/-- The part's dispatch on `shake_part`'s functions, at a parting bit not `0`. -/
theorem mem_part_dispatch {d w : ℕ} (hb : ppB d ≠ 0) :
    Stmt.dispatch (.n (ppPartV (ppB d) (ppMergeX d w))) shakePartNames
      [if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)]
      [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))] ∈ ppPartT d w := by
  unfold ppPartT
  rw [ite_eq_right hb]
  exact List.mem_append_right _ List.mem_cons_self

/-- The store of the part's run in the record. -/
theorem mem_part_store {d w : ℕ} (hb : ppB d ≠ 0) :
    Stmt.atom (.load (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))) ppRec (ppI w d)) ∈
        ppPartT d w := by
  unfold ppPartT
  rw [ite_eq_right hb]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-! ## The path -/

/-- **`pcs_path`'s path**: its block, then the constant it returns. -/
theorem path_split {A : List Stmt} (hF : FlatC A) {r : ℕ} {es : List Ev} {vs : List V}
    (h : walk σ (A ++ [Stmt.atom (.const (.n r) (word 0 0)), .ret [.n r]]) = .ret es vs) :
    ∃ esA, walk σ A = .fall esA ∧ es = esA ++ [Ev.atom (.const (.n r) (word 0 0))] ∧
        vs = [.n r] := by
  obtain ⟨esA, esB, h1, h2, rfl⟩ := walk_flatC_ret hF h
  simp only [walk, walk1, Out.seq, Out.pre, Out.ret.injEq, List.append_nil] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨esA, h1, rfl, rfl⟩

theorem writtenS_mono {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {ws : List E}
    {es es' : List Ev} {y : K} (hs : ∀ e ∈ es, e ∈ es') (h : WrittenS sigOf H rd σ ws es y) :
    WrittenS sigOf H rd σ ws es' y :=
  h.imp id fun ⟨e, he, hw⟩ ↦ ⟨e, hs e he, hw⟩

theorem semW_mono {Cf : CFun} {rd : Reader} {es es' : List Ev} {y : K} (hs : ∀ e ∈ es, e ∈ es')
    (h : SemW Cf rd σ es y) : SemW Cf rd σ es' y :=
  h.imp id fun ⟨g, a, r, S, he, hS, hy⟩ ↦ ⟨g, a, r, S, hs _ he, hS, hy⟩

/-! ## The record's cells at return -/

/-- **The cells a window's run gives**: where a dispatch on `fs` returns the run that a store keeps
at `rec[l / QW]`, and the function at the selector's index has the contract `shakeSem levels`, the
record's cell is written by the store, and the sibling of level `l`, bit `l % QW < levels`, behind
the word that cell holds is in the callee's return set. -/
theorem run_cells {Cf : CFun} {rd : Reader} {A : List Stmt} {es : List Ev}
    (hA : walk σ A = .fall es)
    (hok : BlockOkC C rd σ A) {x up rec : V} {fs : List FnId} {runV levels l v : ℕ}
    (hd : Stmt.dispatch x fs [up] [.n runV] ∈ A) (hs : Stmt.atom (.load (.n runV) rec v) ∈ A)
    (hsm : ∀ a (h : a < fs.length), σ x = ofK (addressOfIndex a) → Cf.sm fs[a] =
        some (shakeSem levels))
    (hv : l / qw = v) (hlev : l % qw < levels) {y : K}
    (hy : y = (σ rec).limb 0 * addressOfIndex (l / qw) ∨ ∃ (run : E) (j : ℕ),
      LoadHolds rd (σ rec) (l / qw) run ∧ j < 3 ∧ y = run.limb 0 * addressOfIndex (sibAt l + j)) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y := by
  subst hv
  rcases hy with rfl | ⟨run, j, hrun, hj, rfl⟩
  · exact .inl (.inr ⟨.atom (.load (.n runV) rec (l / qw)), atom_mem_walk hA hs, rfl⟩)
  · obtain ⟨a, ha, hx, he⟩ := dispatch_idx_walk hA hd
    have hst : LoadHolds rd (σ rec) (l / qw) (σ (.n runV)) := hok.atom hs
    obtain rfl := loadHolds_unique hrun hst
    refine .inr (.inr ⟨fs[a], [up], [.n runV], shakeSem levels, he, hsm a ha hx, ?_⟩)
    exact ⟨l % qw, hlev, j, hj, rfl⟩

/-- **A record's rest**, where the path stored `g^R` at `REC_REST`: `R`. -/
theorem rest_eq {rd : Reader} {rec v : E} {rest R w l : ℕ} (hw4 : w ≤ 4)
    (h1 : LoadHolds rd rec recRest (gen ^ rest)) (h2 : LoadHolds rd rec recRest v)
    (hv : v = gen ^ R) (hR : R ≤ qw * w) (hl : l + rest < qw * w) : rest = R := by
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  exact gen_pow_inj (by omega) (by omega) ((loadHolds_unique h1 h2).trans hv)

/-- **A whole path's record**: every level is hashed by a window of the walk. -/
theorem reach_ret {Cf : CFun} {rd : Reader} {c w : ℕ} (hw4 : w ≤ 4)
    (hsw : ∀ g ∈ shakeWindowNames, Cf.sm g = some (shakeSem qw)) {es : List Ev}
    (hA : walk σ (ppReachT c w) = .fall es) (hB : BlockOkC C rd σ (ppReachT c w)) {y : K}
    (hy : RecCells w rd (σ ppRec) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y := by
  obtain ⟨rest, l, hrest, hl, hy⟩ := hy
  have r0 : σ (.n (ppReachE c w + 8)) = word 1 0 :=
    hB.atom (a := .const (.n (ppReachE c w + 8)) (word 1 0)) (mem_reach_restC c w)
  have r1 : LoadHolds rd (σ ppRec) recRest (σ (.n (ppReachE c w + 8))) :=
    hB.atom (a := .load (.n (ppReachE c w + 8)) ppRec recRest) (mem_reach_restL c w)
  obtain rfl : rest = 0 := rest_eq hw4 hrest r1 (by rw [r0, word_one, pow_zero]) (Nat.zero_le _) hl
  have hv : l / qw < w := by
    rw [qw_eq] at hl ⊢
    omega
  exact run_cells hA hB (mem_reach_walk (mem_walk_dispatch hv)) (mem_reach_walk (mem_walk_store hv))
    (fun a ha _ ↦ hsw _ (List.getElem_mem ha)) rfl (Nat.mod_lt _ (by decide)) hy

/-- **The record of a path at the position before**: its rest is every level, so it names no cell.
-/
theorem same_ret {rd : Reader} {w : ℕ} (hw4 : w ≤ 4) (hB : BlockOkC C rd σ (ppSameT w)) {y : K} :
    ¬ RecCells w rd (σ ppRec) y := by
  rintro ⟨rest, l, hrest, hl, -⟩
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  have r0 : σ (.n (ppSameA w + 9)) = word (2 ^ (qw * w)) 0 :=
    hB.atom (a := .const (.n (ppSameA w + 9)) (word (2 ^ (qw * w)) 0)) (mem_same_restC w)
  have r1 : LoadHolds rd (σ ppRec) recRest (σ (.n (ppSameA w + 9))) :=
    hB.atom (a := .load (.n (ppSameA w + 9)) ppRec recRest) (mem_same_restL w)
  have h := rest_eq hw4 hrest r1 (by rw [r0, word_two_pow (by omega)]) le_rfl hl
  omega

/-- **A merged path's record**: a level below the parting one is hashed by a window of the walk, or
by the part of the parting window, a `shake_part` of as many levels as the parting bit (`harm`). -/
theorem merge_ret {Cf : CFun} {rd : Reader} {d w : ℕ} (hw4 : w ≤ 4) (hd : d < qw * w)
    (hsw : ∀ g ∈ shakeWindowNames, Cf.sm g = some (shakeSem qw))
    (hsp : ∀ a < 62, Cf.sm (shakePartNames.getD a 0) = some (shakeSem (partLevels a)))
    (harm : ppB d ≠ 0 → ∀ a < 62, σ (.n (ppPartV (ppB d) (ppMergeX d w))) = ofK (addressOfIndex a) →
      partLevels a = ppB d)
    {es : List Ev} (hA : walk σ (ppMergeT d w) = .fall es)
    (hB : BlockOkC C rd σ (ppMergeT d w)) {y : K}
    (hy : RecCells w rd (σ ppRec) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y := by
  obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  obtain ⟨rest, l, hrest, hl, hy⟩ := hy
  have r7 : σ (.n (ppMergeY d w + 7)) = word (2 ^ (d + 1)) 0 :=
    hB.atom (a := .const (.n (ppMergeY d w + 7)) (word (2 ^ (d + 1)) 0)) (mem_merge_restC d w)
  have r8 : LoadHolds rd (σ ppRec) recRest (σ (.n (ppMergeY d w + 7))) :=
    hB.atom (a := .load (.n (ppMergeY d w + 7)) ppRec recRest) (mem_merge_restL d w)
  obtain rfl : rest = d + 1 :=
      rest_eq hw4 hrest r8 (by rw [r7, word_two_pow (by omega)]) (by omega) hl
  have key : l / qw < ppI w d ∨ (l / qw = ppI w d ∧ l % qw < ppB d) := by
    rw [qw_eq] at hlev hbq hl ⊢
    omega
  rcases key with hv | ⟨hv, hb⟩
  · exact run_cells hA hB (mem_merge_walk (mem_walk_dispatch hv))
      (mem_merge_walk (mem_walk_store hv))
      (fun a ha _ ↦ hsw _ (List.getElem_mem ha)) rfl (Nat.mod_lt _ (by decide)) hy
  · have hb0 : ppB d ≠ 0 := by omega
    refine run_cells hA hB (mem_merge_part (mem_part_dispatch hb0))
      (mem_merge_part (mem_part_store hb0)) (fun a ha hx ↦ ?_) hv hb hy
    have h62 : a < 62 := ha
    rw [← harm hb0 a h62 hx, ← hsp a h62, List.getD_eq_getElem _ 0 ha]

/-! ## A merged path's reads of its owner's record -/

/-- **A range check's words**, on a memory of at most `2^32` words: its value is `g^i` and its bound
`g^(i + j)`, `i, j < 2^32`. -/
theorem range_pows {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hκ : κ ≤ 32) (hrd : rd = L.read)
    {x y t1 t2 k : E} (h : LoadHolds rd x 0 t1 ∧ k = x * y ∧ LoadHolds rd y 0 t2) :
    ∃ i j, i < 2 ^ 32 ∧ j < 2 ^ 32 ∧ x = gen ^ i ∧ k = gen ^ (i + j) := by
  rw [hrd] at h
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hκ
  obtain ⟨⟨hx, h1⟩, hxy, ⟨hy, h2⟩⟩ := h
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : x = gen ^ (i : ℕ) := by rw [eq_ofK_limb hx, hi, gen_pow_eq_ofK]
  have ey : y = gen ^ (j : ℕ) := by rw [eq_ofK_limb hy, hj, gen_pow_eq_ofK]
  exact ⟨i, j, lt_of_lt_of_le i.isLt h32, lt_of_lt_of_le j.isLt h32,
      ex, by rw [hxy, ex, ey, pow_add]⟩

/-- **The owner of a merged path**, from its checks: the path's counter is `g^n`, `n < 2^34`, the
hinted owner `g^o` an earlier path, `o < n`, its record the one read, whose rest is at most `d`. -/
theorem owner_chain {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hκ : κ ≤ 32) (hrd : rd = L.read)
    {d w : ℕ} (hw4 : w ≤ 4) (hd : d < qw * w) (hO : BlockOkC C rd σ (ppOwnerT d w)) :
    ∃ n o rest, n < 2 ^ 34 ∧ σ ppXi = gen ^ n ∧ o < n ∧ σ (.n (ppOwner d)) = gen ^ o ∧
      σ (.n (ppOrec d)) = pathRecPtr (σ ppLinks) o ∧
      LoadHolds rd (σ (.n (ppOrec d))) recRest (gen ^ rest) ∧ rest ≤ d := by
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  unfold ppOwnerT at hO
  rw [blockOkC_append] at hO
  obtain ⟨hOa, -⟩ := hO
  -- the owner, an earlier path
  have o1 : σ (.n (ppOwner d + 1)) = oqGInv :=
    hOa.atom (a := .const (.n (ppOwner d + 1)) oqGInv) (by simp)
  have o2 : σ (.n (ppOwner d + 2)) = σ ppXi * σ (.n (ppOwner d + 1)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 2)) ppXi (.n (ppOwner d + 1))) (by simp)
  have orc := hOa.atom (a := .rangeCheck (.n (ppOwner d)) (.n (ppOwner d + 3))
    (.n (ppOwner d + 4)) (.n (ppOwner d + 5)) (.n (ppOwner d + 2))) (by simp)
  obtain ⟨o, j, ho, hj, hown, hk⟩ := range_pows hκ hrd orc
  have hxi : σ ppXi = gen ^ (o + j + 1) := by
    rw [pow_succ, ← hk, o2, o1, mul_oqGInv_mul_gen]
  -- its record
  have o6 : σ (.n (ppOwner d + 6)) = word 2 0 :=
    hOa.atom (a := .const (.n (ppOwner d + 6)) (word 2 0)) (by simp)
  have o7 : σ (.n (ppOwner d + 7)) = σ (.n (ppOwner d)) * σ (.n (ppOwner d + 6)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 7)) (.n (ppOwner d)) (.n (ppOwner d + 6))) (by simp)
  have o8 : σ (.n (ppOwner d + 8)) = σ (.n (ppOwner d + 7)) * σ (.n (ppOwner d + 7)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 8)) (.n (ppOwner d + 7)) (.n (ppOwner d + 7))) (by simp)
  have o9 : σ (.n (ppOwner d + 9)) = σ (.n (ppOwner d + 8)) * σ (.n (ppOwner d + 8)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 9)) (.n (ppOwner d + 8)) (.n (ppOwner d + 8))) (by simp)
  have o10 : σ (.n (ppOwner d + 10)) = σ (.n (ppOwner d + 9)) * σ (.n (ppOwner d + 9)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 10)) (.n (ppOwner d + 9)) (.n (ppOwner d + 9)))
      (by simp)
  have o11 : σ (.n (ppOrec d)) = σ ppLinks * σ (.n (ppOwner d + 10)) :=
    hOa.atom (a := .mul (.n (ppOrec d)) ppLinks (.n (ppOwner d + 10))) (by simp)
  have horec : σ (.n (ppOrec d)) = pathRecPtr (σ ppLinks) o := by
    rw [o11, o10, o9, o8, o7, o6, word_gen, hown, pathRecPtr, show pcsRec = 8 from rfl]
    ring
  -- its rest is at most `d`
  have o12 : σ (.n (ppOwner d + 12)) = word (2 ^ d) 0 :=
    hOa.atom (a := .const (.n (ppOwner d + 12)) (word (2 ^ d) 0)) (by simp)
  have o13 : σ (.n (ppOwner d + 13)) = word 2 0 :=
    hOa.atom (a := .const (.n (ppOwner d + 13)) (word 2 0)) (by simp)
  have o14 : σ (.n (ppOwner d + 14)) = σ (.n (ppOwner d + 12)) * σ (.n (ppOwner d + 13)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 14)) (.n (ppOwner d + 12)) (.n (ppOwner d + 13)))
      (by simp)
  have o15 : σ (.n (ppOwner d + 15)) = oqGInv :=
    hOa.atom (a := .const (.n (ppOwner d + 15)) oqGInv) (by simp)
  have o16 : σ (.n (ppOwner d + 16)) = σ (.n (ppOwner d + 14)) * σ (.n (ppOwner d + 15)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 16)) (.n (ppOwner d + 14)) (.n (ppOwner d + 15)))
      (by simp)
  have o17 : LoadHolds rd (σ (.n (ppOrec d))) recRest (σ (.n (ppOwner d + 17))) :=
    hOa.atom (a := .load (.n (ppOwner d + 17)) (.n (ppOrec d)) recRest) (by simp)
  have orc2 := hOa.atom (a := .rangeCheck (.n (ppOwner d + 17)) (.n (ppOwner d + 18))
    (.n (ppOwner d + 19)) (.n (ppOwner d + 20)) (.n (ppOwner d + 16))) (by simp)
  obtain ⟨e, he, hre⟩ := rangeCheck_lt hκ hrd (c := d + 1) (by omega) orc2
    (by rw [o16, o15, o14, o13, o12, word_gen, word_two_pow (by omega), mul_oqGInv_mul_gen,
      pow_succ])
  rw [hre] at o17
  exact ⟨o + j + 1, o, e, by omega, hxi, by omega, hown, horec, o17, by omega⟩

/-- **A merged path's exempt runs are cells of the chain**: over the words `ws` of its slots,
`links` the slot `3`, the hinted owner the slot `8` and the owner's run of the parting window the
slot `9`, a run `pcsXpre` accepts is cell `i` of the owner's record or a cell of the sibling of the
parting level behind the run that cell holds, a level the owner hashed. -/
theorem merge_xpre {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd = L.read) (hκ : κ ≤ 32)
    {d w : ℕ} (hw4 : w ≤ 4) (hd : d < qw * w) (hB : BlockOkC C rd σ (ppMergeT d w)) (ws : ℕ → E)
    (h3 : ws 3 = σ ppLinks) (h8 : ws 8 = σ (.n (ppOwner d))) (h9 : ws 9 = σ (.n (ppMergeY d w)))
    {q : CRun} (hq : pcsXpre (ppI w d) (ppB d) q = true) {y : K} (hy : q.Set ws y) :
    ChainCells w rd (σ ppLinks) (σ ppXi) y := by
  obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
  obtain ⟨n, o, rest, hn, hxi, hon, hown, horec, hrest, hrd'⟩ :=
    owner_chain hκ hrd hw4 hd (ppMerge_parts hB).2.2.1
  have hrun : LoadHolds rd (σ (.n (ppOrec d))) (ppI w d) (σ (.n (ppMergeY d w))) :=
    hB.atom (a := .load (.n (ppMergeY d w)) (.n (ppOrec d)) (ppI w d)) (mem_merge_orun d w)
  -- the parting level, one the owner hashed
  have hl : qw * ppI w d + ppB d + rest < qw * w := by omega
  have hdiv : (qw * ppI w d + ppB d) / qw = ppI w d := by
    rw [qw_eq] at hbq ⊢
    omega
  have hmod : (qw * ppI w d + ppB d) % qw = ppB d := by
    rw [qw_eq] at hbq ⊢
    omega
  -- the run: one cell
  obtain ⟨⟨bs, off⟩, st, lo, hi⟩ := q
  simp only [pcsXpre, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, CIdx.eqK_iff, basesEqK_iff,
    Nat.ble_eq] at hq
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hq⟩ := hq
  obtain ⟨ylo, yhi, j, -, hhi, -, hj, rfl⟩ := hy
  obtain ⟨hcap, hv⟩ := rep_spec hhi
  have hv' : (1 : E) * ofK (addressOfIndex 1) = ofK (addressOfIndex yhi) := hv
  rw [one_mul, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at hv'
  have hy1 : 1 = yhi := gen_pow_inj (by omega) (by unfold capE at hcap; omega) hv'
  obtain rfl : j = 0 := by omega
  refine ⟨n, o, by omega, hxi, hon, ?_⟩
  rw [← horec]
  refine ⟨rest, qw * ppI w d + ppB d, hrest, hl, ?_⟩
  rcases hq with ⟨rfl, rfl⟩ | ⟨⟨rfl, h1⟩, h2⟩
  · -- cell `i` of the owner's record
    left
    rw [hdiv, ← B1.limb0_mul_ofK]
    refine congrArg (fun z : E ↦ z.limb 0) ?_
    simp only [CCell.valW, prodW, pow_one, mul_one, Nat.mul_zero]
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, h3, h8, hown,
        horec, pathRecPtr,
      ← gen_pow_eq_ofK, ← gen_pow_eq_ofK]
    ring
  · -- the sibling of the parting level, behind the run that cell holds
    right
    refine ⟨σ (.n (ppMergeY d w)), off -
        (pcsBlk * ppB d + pcsSib), by rw [hdiv]; exact hrun, by omega, ?_⟩
    simp only [CCell.valW, prodW, pow_one, mul_one, Nat.mul_zero]
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, h9,
        B1.limb0_mul_ofK, sibAt, hmod,
      show pcsBlk * ppB d + pcsSib + (off - (pcsBlk * ppB d + pcsSib)) = off by omega]

/-! ## The cells behind the records' pointers -/

/-- **A one-cell run at a ghost word**: a run `ptrXpre s lo hi` accepts is the cell at an offset
from `lo` to `hi` past the word of slot `s`. -/
theorem ptr_xpre {s lo hi : ℕ} {sw : ℕ → E} {r : CRun} (hr : ptrXpre s lo hi r = true) {y : K}
    (hy : r.Set sw y) :
    ∃ off, lo ≤ off ∧ off ≤ hi ∧ y = (sw s).limb 0 * addressOfIndex off := by
  obtain ⟨⟨bs, off⟩, st, rlo, rhi⟩ := r
  simp only [ptrXpre, Bool.and_eq_true, Nat.beq_eq, CIdx.eqK_iff, basesEqK_iff, Nat.ble_eq] at hr
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hlo⟩, hhi⟩ := hr
  obtain ⟨ylo, yhi, j, -, hyhi, -, hj, rfl⟩ := hy
  obtain ⟨hcap, hv⟩ := rep_spec hyhi
  have hv' : (1 : E) * ofK (addressOfIndex 1) = ofK (addressOfIndex yhi) := hv
  rw [one_mul, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at hv'
  have hy1 : 1 = yhi := gen_pow_inj (by omega) (by unfold capE at hcap; omega) hv'
  obtain rfl : j = 0 := by omega
  refine ⟨off, hlo, hhi, ?_⟩
  simp only [CCell.valW, prodW, pow_one, mul_one, Nat.mul_zero]
  rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, B1.limb0_mul_ofK]

/-- The path's windows pointer is the word at `rec[REC_WINS]`. -/
theorem own_wins {rd : Reader} {c w : ℕ} (hB : BlockOkC C rd σ (pcsPathA c w)) :
    LoadHolds rd (σ ppRec) recWins (σ ppWins) := by
  unfold pcsPathA at hB
  split_ifs at hB
  · unfold ppReachT at hB
    simp only [blockOkC_append] at hB
    obtain ⟨⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩, -⟩ := hB
    exact h0.atom (a := .load ppWins ppRec recWins) (by simp)
  · unfold ppSameT at hB
    simp only [blockOkC_append] at hB
    obtain ⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩ := hB
    exact h0.atom (a := .load ppWins ppRec recWins) (by simp)
  · exact (ppMerge_parts hB).1.atom (a := .load ppWins ppRec recWins) (by simp)

/-- **The cells behind the pointers of the record before are the chain's**, where the path loads a
word through that record's windows pointer: there is a path before, whose record it is. -/
theorem prev_chain {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd = L.read) {w cd : ℕ}
    {leaf rec prev links xi tabs wins fold : E} {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K} (hpre : PathPre w cd rd leaf rec prev links xi tabs j ws folds q row wins fold)
    {pwins v : E} {off : ℕ} (h1 : LoadHolds rd prev recWins pwins) (h2 : LoadHolds rd pwins off v)
    {y : K} (hy : RecPtr w rd prev y) :
    ChainPtr w rd links xi y := by
  obtain ⟨k, -, hj, -, -⟩ := hpre.before hrd h1 h2 default
  have e : pathRecPtr links k = prev := by rw [hpre.hprev, hj, pathRecPtr]
  have hs := hpre.small
  exact ⟨j, k, by omega, hpre.hxi, by omega, by rw [e]; exact hy⟩

/-- **A path's exempt runs are cells its contract needs at entry**: over the words `sw` of its
slots, `links` the slot `3` and its ghost words from the slot `8` (`pathGhosts`), a run `pathXpre`
accepts is a cell behind its own windows pointer (`RecPtr`), behind a pointer of the record before
or of its owner's record (`ChainPtr`), or a cell of its owner's record or run (`ChainCells`). -/
theorem path_xpre {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd = L.read)
    (hκ : κ ≤ 32) {c w cd : ℕ}
    (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) (hB : BlockOkC C rd σ (pcsPathA c w)) {j : ℕ}
    {ws : List Walked}
    {folds : List E} {q : ℕ} {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    (sw : ℕ → E) (h3 : sw 3 = σ ppLinks)
    (hg : ∀ k v, (pathGhosts c w)[k]? = some v → sw (8 + k) = σ (.n v)) {r : CRun}
    (hr : pathXpre c w r = true) {y : K} (hy : r.Set sw y) :
    ChainCells w rd (σ ppLinks) (σ ppXi) y ∨ RecPtr w rd (σ ppRec) y ∨
      ChainPtr w rd (σ ppLinks) (σ ppXi) y := by
  have l0 := own_wins hB
  -- a cell behind the path's own windows pointer
  have own : ∀ s, sw s = σ ppWins → ptrXpre s 0 w r = true → RecPtr w rd (σ ppRec) y :=
      fun s hs hp ↦ by
    obtain ⟨off, -, ho, rfl⟩ := ptr_xpre hp hy
    rw [hs]
    exact .inl ⟨_, l0, off, ho, rfl⟩
  unfold pathXpre at hr
  unfold pcsPathA at hB
  by_cases h3c : c < 3
  · rw [ite_eq_left h3c] at hr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hr
    have g8 : sw 8 = σ ppWins := hg 0 _ (by interval_cases c <;> rfl)
    rcases hr with (hr | ⟨rfl, hr⟩) | ⟨rfl, hr | hr⟩
    · exact .inr (.inl (own 8 g8 hr))
    · -- the tie `1`: the cap leaf's index of the path before
      rw [ite_eq_left (show (1 : ℕ) < 2 by decide)] at hB
      unfold ppReachT at hB
      simp only [blockOkC_append] at hB
      obtain ⟨⟨⟨⟨⟨-, htie⟩, -⟩, -⟩, -⟩, -⟩ := hB
      rw [ite_eq_right (show ¬ (1 : ℕ) = 0 by decide)] at htie
      have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n (ppF + 1))) :=
        htie.atom (a := .load (.n (ppF + 1)) ppPrev recWins) (by simp)
      have l4 : LoadHolds rd (σ (.n (ppF + 1))) w (σ (.n (ppF + 4))) :=
        htie.atom (a := .load (.n (ppF + 4)) (.n (ppF + 1)) w) (by simp)
      have g9 : sw 9 = σ (.n (ppF + 1)) := hg 1 _ rfl
      obtain ⟨off, -, ho, rfl⟩ := ptr_xpre hr hy
      rw [g9]
      exact .inr (.inr (prev_chain L hrd hpre l1 l4 (.inl ⟨_, l1, off, ho, rfl⟩)))
    · -- the tie `2`: the windows of the path before
      rw [ite_eq_right (show ¬ (2 : ℕ) < 2 by decide),
          ite_eq_left (show (2 : ℕ) = 2 from rfl)] at hB
      unfold ppSameT at hB
      simp only [blockOkC_append] at hB
      obtain ⟨⟨⟨⟨h0, hwin⟩, -⟩, -⟩, -⟩ := hB
      have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n ppF)) :=
        h0.atom (a := .load (.n ppF) ppPrev recWins) (by simp)
      have l2 : ∀ i ≤ w, LoadHolds rd (σ (.n ppF)) i (σ (.n (ppF + 2 + 2 * i))) := fun i hi ↦
        hwin.atom (a := .load (.n (ppF + 2 + 2 * i)) (.n ppF) i)
          (mem_range_blocks (Nat.lt_succ_of_le hi) (by simp))
      have g9 : sw 9 = σ (.n ppF) := hg 1 _ rfl
      obtain ⟨off, -, ho, rfl⟩ := ptr_xpre hr hy
      rw [g9]
      exact .inr
          (.inr (prev_chain L hrd hpre l1 (l2 0 (Nat.zero_le w)) (.inl ⟨_, l1, off, ho, rfl⟩)))
    · -- the tie `2`: the leaf's node of the path before
      rw [ite_eq_right (show ¬ (2 : ℕ) < 2 by decide),
          ite_eq_left (show (2 : ℕ) = 2 from rfl)] at hB
      unfold ppSameT at hB
      simp only [blockOkC_append] at hB
      obtain ⟨⟨⟨⟨h0, hwin⟩, hmid⟩, -⟩, -⟩ := hB
      have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n ppF)) :=
        h0.atom (a := .load (.n ppF) ppPrev recWins) (by simp)
      have l2 : ∀ i ≤ w, LoadHolds rd (σ (.n ppF)) i (σ (.n (ppF + 2 + 2 * i))) := fun i hi ↦
        hwin.atom (a := .load (.n (ppF + 2 + 2 * i)) (.n ppF) i)
          (mem_range_blocks (Nat.lt_succ_of_le hi) (by simp))
      have p0 : LoadHolds rd (σ ppPrev) recLeaf (σ (.n (ppSameA w + 2))) :=
        hmid.atom (a := .load (.n (ppSameA w + 2)) ppPrev recLeaf) (by simp)
      have g10 : sw 10 = σ (.n (ppSameA w + 2)) := hg 2 _ rfl
      obtain ⟨off, -, ho, rfl⟩ := ptr_xpre hr hy
      rw [g10]
      exact .inr (.inr (prev_chain L hrd hpre l1 (l2 0 (Nat.zero_le w))
        (.inr ⟨_, p0, off, by omega, rfl⟩)))
  · -- a merged path
    rw [ite_eq_right h3c] at hr
    rw [ite_eq_right (show ¬ c < 2 by omega), ite_eq_right (show ¬ c = 2 by omega)] at hB
    have hgl : pathGhosts c w =
        [ppOwner (c - 3), ppMergeY (c - 3) w, ppWins.idx, ppF, ppOwner (c - 3) + 21] := by
      unfold pathGhosts
      rw [ite_eq_right (show ¬ c = 0 by omega), ite_eq_right (show ¬ c = 1 by omega),
        ite_eq_right (show ¬ c = 2 by omega)]
    rw [hgl] at hg
    have g8 : sw 8 = σ (.n (ppOwner (c - 3))) := hg 0 _ rfl
    have g9 : sw 9 = σ (.n (ppMergeY (c - 3) w)) := hg 1 _ rfl
    have g10 : sw 10 = σ ppWins := hg 2 _ rfl
    have g11 : sw 11 = σ (.n ppF) := hg 3 _ rfl
    have g12 : sw 12 = σ (.n (ppOwner (c - 3) + 21)) := hg 4 _ rfl
    have hd : c - 3 < qw * w := by
      rw [qw_eq]
      omega
    obtain ⟨h0, hP, hO, -, -⟩ := ppMerge_parts hB
    simp only [Bool.or_eq_true] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · exact .inl (merge_xpre L hrd hκ hw4 hd hB sw h3 g8 g9 hr hy)
    · exact .inr (.inl (own 10 g10 hr))
    · -- behind the windows pointer of the record before
      have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n ppF)) :=
        h0.atom (a := .load (.n ppF) ppPrev recWins) (by simp)
      have l2 :
          LoadHolds rd (σ (.n ppF)) (ppI w (c - 3)) (σ (.n (ppF + 1 + 2 * ppAbove (c - 3)))) :=
        hP.atom (a := .load (.n (ppF + 1 + 2 * ppAbove (c - 3))) (.n ppF) (ppI w (c - 3)))
          (by simp [ppPartedT])
      obtain ⟨off, -, ho, rfl⟩ := ptr_xpre hr hy
      rw [g11]
      exact .inr (.inr (prev_chain L hrd hpre l1 l2 (.inl ⟨_, l1, off, ho, rfl⟩)))
    · -- behind the owner's windows pointer
      obtain ⟨n, o, _, hn, hxi, hon, -, horec, -, -⟩ := owner_chain hκ hrd hw4 hd hO
      unfold ppOwnerT at hO
      rw [blockOkC_append] at hO
      obtain ⟨hOa, -⟩ := hO
      have o21 : LoadHolds rd (σ (.n (ppOrec (c - 3)))) recWins (σ (.n (ppOwner (c - 3) + 21))) :=
        hOa.atom (a := .load (.n (ppOwner (c - 3) + 21)) (.n (ppOrec (c - 3))) recWins) (by simp)
      obtain ⟨off, -, ho, rfl⟩ := ptr_xpre hr hy
      rw [g12]
      refine .inr (.inr ⟨n, o, by omega, hxi, hon, ?_⟩)
      rw [← horec]
      exact .inl ⟨_, o21, off, ho, rfl⟩

/-! ## The obligations -/

/-- `pcs_path`'s slots past its parameters: `slotW` at `8 + j` is ghost `j`. -/
theorem slotW_ghost {Cf : CFun} (hpar : Cf.fn.params = ppParams) {j : ℕ}
    (hj : j < Cf.H.sig.ghosts) :
    slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) (8 + j) = σ (.n (GB + j)) := by
  have hl : (ppParams.map σ).length = 8 := rfl
  rw [hpar, ownG, slotW, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- **The obligations of a path's function**, its block `A` of `ppCb`'s statements before the
returned `0`: from the record's cells at return by the block's events (`hret`) and the exempt runs
in the contract's entry set (`hxp`), where the block's statements hold. -/
theorem block_semF {rd : Reader} {Cf : CFun} {A : List Stmt} {r w : ℕ} (hF : FlatC A)
    (hpp : A.all ppCb = true)
    (hbody : Cf.fn.body = A ++ [Stmt.atom (.const (.n r) (word 0 0)), .ret [.n r]])
    (hpar : Cf.fn.params = ppParams) (hsm : Cf.sm Cf.fn.id = some (pcsPathSem w))
    (hsw : ∀ g ∈ shakeWindowNames, Cf.sm g = some (shakeSem qw))
    (hsp : ∀ a < 62, Cf.sm (shakePartNames.getD a 0) = some (shakeSem (partLevels a)))
    (hsd : Cf.sm fn_idx% «pcs_same_digest» = none) (hxpost : Cf.xpost = [])
    (hpath : ∃ es vs, walk σ Cf.fn.body = .ret es vs)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    (hret : ∀ es, walk σ A = .fall es → BlockOkC (fun _ _ _ ↦ True) rd σ A → ∀ y,
      RecCells w rd (σ ppRec) y → WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨
          SemW Cf rd σ es y)
    (hxp : BlockOkC (fun _ _ _ ↦ True) rd σ A → ∀ q ∈ Cf.xpre, ∀ y,
      q.Set (slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ)) y →
          ChainCells w rd (σ ppLinks) (σ ppXi) y ∨
        RecPtr w rd (σ ppRec) y ∨ ChainPtr w rd (σ ppLinks) (σ ppXi) y) :
    SemF Cf rd σ := by
  -- a returning path: the block's events hold, then the constant
  have hsplit : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → ∃ esA, walk σ A = .fall esA ∧
      es = esA ++ [Ev.atom (.const (.n r) (word 0 0))] ∧ vs = [.n r] ∧
      BlockOkC (fun _ _ _ ↦ True) rd σ A := fun {es vs} h ↦ by
    have h' := h
    rw [hbody] at h'
    obtain ⟨esA, hA, he, hv⟩ := path_split hF h'
    exact ⟨esA, hA, he, hv, blockOkC_of_walk hF hA
      (fun e hm ↦ hholds _ _ h e (by rw [he]; exact List.mem_append_left _ hm)) fun _ _ _ ↦ trivial⟩
  -- a call event is the block's
  have hcallA :
      ∀ {pre es vs g args rets}, walk σ Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs →
      ∃ esA, walk σ A = .fall esA ∧ Ev.call g args rets ∈ esA := fun {pre es vs g args rets} h ↦ by
    obtain ⟨esA, hA, he, -, -⟩ := hsplit h
    have hm : Ev.call g args rets ∈ esA ++ [Ev.atom (.const (.n r) (word 0 0))] := by
      rw [← he]
      exact List.mem_append_right _ List.mem_cons_self
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨esA, hA, hm⟩
    · rw [List.mem_singleton] at hm
      cases hm
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk hS ↦ ?_
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    obtain ⟨-, -, -, rfl, -⟩ := hsplit hwk
    rfl
  · -- a callee's contract has no entry set
    obtain ⟨esA, hA, he⟩ := hcallA hwk
    rcases call_kind hF hpp hA he with rfl | ⟨ha, hr, hg | hg⟩
    · rw [hsd] at hS
      cases hS
    · rw [hsw g hg, Option.some.injEq] at hS
      subst hS
      exact ⟨ha.symm, hr.symm, fun y hy ↦ hy.elim⟩
    · obtain ⟨a, hal, rfl⟩ := List.getElem_of_mem hg
      rw [← List.getD_eq_getElem _ 0 hal, hsp a hal, Option.some.injEq] at hS
      subst hS
      exact ⟨ha.symm, hr.symm, fun y hy ↦ hy.elim⟩
  · -- no call of itself
    obtain ⟨esA, hA, he⟩ := hcallA hwk
    rcases call_kind hF hpp hA he with hid | ⟨-, hr, -⟩
    · rw [hid, hsd] at hsm
      cases hsm
    · exact absurd hr (by decide)
  · -- the return set: the record's cells
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA, rfl, rfl, hB⟩ := hsplit hwk
    rw [hpar] at hy
    have hm : ∀ e ∈ esA, e ∈ esA ++ [Ev.atom (.const (.n r) (word 0 0))] :=
      fun e he ↦ List.mem_append_left _ he
    exact (hret esA hA hB y hy).elim (fun h ↦ .inl (writtenS_mono hm h))
      fun h ↦ .inr (.inl (semW_mono hm h))
  · -- the exempt runs: cells of the entry set
    obtain ⟨es0, vs0, hw0⟩ := hpath
    obtain ⟨-, -, -, -, hB⟩ := hsplit hw0
    refine .inl ⟨_, hsm, ?_⟩
    have h := hxp hB q hq y hy
    rw [hpar]
    exact h

/-- **`pcs_path`'s obligations**, at the tie `c` of `w` windows: for core data whose body is the
template, whose contract is `pcsPathSem w`, whose callees `shake_window` and `shake_part` have the
contracts `shakeSem`, `pcs_same_digest` none, whose runs exempt at entry are those of its tie
(`pathXpre`, over its ghost words, the values `pathGhosts` of its body), none at return; on a memory
of at most `2^32` words, at what a path starts from (`PathPre`), on a path whose events hold, given
that the part's selector names a `shake_part` of as many levels as the parting bit (`harm`). -/
theorem pcsPath_semF {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd = L.read) (hκ : κ ≤ 32)
    {c w cd : ℕ} (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) {Cf : CFun}
    (hbody : Cf.fn.body = pcsPathT c w) (hpar : Cf.fn.params = ppParams)
    (hsm : Cf.sm Cf.fn.id = some (pcsPathSem w))
    (hsw : ∀ g ∈ shakeWindowNames, Cf.sm g = some (shakeSem qw))
    (hsp : ∀ a < 62, Cf.sm (shakePartNames.getD a 0) = some (shakeSem (partLevels a)))
    (hsd : Cf.sm fn_idx% «pcs_same_digest» = none)
    (hxpre : ∀ q ∈ Cf.xpre, pathXpre c w q = true)
    (hxpost : Cf.xpost = [])
    (hgh : Cf.H.sig.ghosts = (pathGhosts c w).length ∧
      ∀ k v, (pathGhosts c w)[k]? = some v → σ (.n (GB + k)) = σ (.n v))
    {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ} {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    (hpath : ∃ es vs, walk σ Cf.fn.body = .ret es vs)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    (harm : 3 ≤ c → ppB (c - 3) ≠ 0 → ∀ a < 62,
      σ (.n (ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w))) = ofK (addressOfIndex a) →
        partLevels a = ppB (c - 3)) :
    SemF Cf rd σ := by
  have hbody' : Cf.fn.body =
      pcsPathA c w ++
          [Stmt.atom (.const (.n (ppRet c w)) (word 0 0)), .ret [.n (ppRet c w)]] := hbody
  refine block_semF (pcsPathA_flat c w) (pcsPathA_pp c w)
      hbody' hpar hsm hsw hsp hsd hxpost hpath hholds
    (fun es hA hB y hy ↦ ?_) (fun hB r hr y hy ↦ ?_)
  · -- the record's cells, by the path's shape
    unfold pcsPathA at hA hB
    by_cases h2 : c < 2
    · rw [ite_eq_left h2] at hA hB
      exact reach_ret hw4 hsw hA hB hy
    · rw [ite_eq_right h2] at hA hB
      by_cases h3 : c = 2
      · rw [ite_eq_left h3] at hB
        exact absurd hy (same_ret hw4 hB)
      · rw [ite_eq_right h3] at hA hB
        have hd : c - 3 < qw * w := by
          rw [qw_eq]
          omega
        exact merge_ret hw4 hd hsw hsp (harm (by omega)) hA hB hy
  · -- the cells behind the records' pointers, and a merged path's reads of its owner's record
    refine path_xpre L hrd hκ hw4 hc hB hpre (slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ))
        (by rw [hpar]; rfl)
      (fun k v hk ↦ ?_) (hxpre r hr) hy
    obtain ⟨hkl, -⟩ := List.getElem?_eq_some_iff.mp hk
    rw [← hgh.1] at hkl
    exact (slotW_ghost hpar hkl).trans (hgh.2 k v hk)

end

end LeanVM.Guest.CoreMode.Own.pcs_path
