module

public import NativeVm.Equiv.Opening
public import NativeRustcVm.Transcript.Merkle

/-!
# `queryOpenings` as `query_openings` runs it

What the proof of `TState::query_openings` reads of the model: a level's climb gives no more
parents than nodes (`climbLevel_length`); `height` levels are one level after `height - 1`
(`climbLevels_succ`), a rejection stays one (`climbLevels_none`); the first level's nodes
(`leaves`), node by node (`nodesAt_take_succ`); and the opening once its rows are read
(`run_eq`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeVm NativeVm.Model NativeRustcVm.Transcript

public section

/-- **A level gives no more parents than nodes.** -/
theorem climbLevel_length : ∀ (ns : List NodeW) (s : TState) {ps : List NodeW} {s' : TState},
    (climbLevel ns).run s = some (ps, s') → ps.length ≤ ns.length := by
  intro ns
  induction ns using climbLevel.induct with
  | case1 =>
    intro s ps s' h
    rw [climbLevel] at h
    cases h
    exact le_rfl
  | case2 node =>
    intro s ps s' h
    rw [climbLevel, StateT.run_bind] at h
    rcases hb : backDigest.run s with _ | ⟨sib, s1⟩
    · rw [hb] at h; cases h
    · rw [hb] at h
      cases h
      exact le_rfl
  | case3 node other rest hc ih =>
    intro s ps s' h
    rw [climbLevel, ite_eq_left_of_eq_true _ _ (eq_true hc), Equiv.run_cons_parent] at h
    rcases hr : (climbLevel rest).run s with _ | ⟨up, s1⟩
    · rw [hr] at h; cases h
    · rw [hr] at h
      cases h
      have := ih s hr
      simp only [List.length_cons]
      omega
  | case4 node other rest hc ih =>
    intro s ps s' h
    rw [climbLevel, ite_eq_right_of_eq_false _ _ (eq_false hc), StateT.run_bind] at h
    rcases hb : backDigest.run s with _ | ⟨sib, s1⟩
    · rw [hb] at h; cases h
    · rw [hb] at h
      change ((do let up ← climbLevel (other :: rest); pure (node.parent sib :: up) :
        VM (List NodeW)).run s1) = _ at h
      rw [Equiv.run_cons_parent] at h
      rcases hr : (climbLevel (other :: rest)).run s1 with _ | ⟨up, s2⟩
      · rw [hr] at h; cases h
      · rw [hr] at h
        cases h
        have := ih s1 hr
        simp only [List.length_cons] at this ⊢
        omega

/-- `a + b` levels: `a`, then `b`. -/
theorem climbLevels_add (b : Nat) : ∀ (a : Nat) (ns : List NodeW) (s : TState),
    (climbLevels (a + b) ns).run s =
      ((climbLevels a ns).run s).bind fun x ↦ (climbLevels b x.1).run x.2 := by
  intro a
  induction a with
  | zero => intro ns s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro ns s
    rw [show a + 1 + b = (a + b) + 1 by omega, climbLevels, climbLevels, StateT.run_bind,
      StateT.run_bind]
    rcases (climbLevel ns).run s with _ | ⟨x, s1⟩
    · rfl
    · exact ih x s1

/-- **One more level** after `j`. -/
theorem climbLevels_succ (j : Nat) (ns : List NodeW) (s : TState) :
    (climbLevels (j + 1) ns).run s =
      ((climbLevels j ns).run s).bind fun x ↦ (climbLevel x.1).run x.2 := by
  rw [climbLevels_add 1 j ns s]
  congr 1
  funext x
  show (climbLevel x.1 >>= fun y ↦ climbLevels 0 y).run x.2 = _
  rw [StateT.run_bind]
  rcases (climbLevel x.1).run x.2 with _ | ⟨y, s1⟩ <;> rfl

/-- **A rejection at level `j`** is one after `h ≥ j` levels. -/
theorem climbLevels_none {j h : Nat} (hj : j ≤ h) {ns : List NodeW} {s : TState}
    (hn : (climbLevels j ns).run s = none) : (climbLevels h ns).run s = none := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [climbLevels_add, hn]
  rfl

/-- **The levels give no more nodes than the first.** -/
theorem climbLevels_length : ∀ (j : Nat) (ns : List NodeW) (s : TState) {ps : List NodeW}
    {s' : TState}, (climbLevels j ns).run s = some (ps, s') → ps.length ≤ ns.length := by
  intro j
  induction j with
  | zero => intro ns s ps s' h; cases h; exact le_rfl
  | succ j ih =>
    intro ns s ps s' h
    rw [climbLevels, StateT.run_bind] at h
    rcases h1 : (climbLevel ns).run s with _ | ⟨x, s1⟩
    · rw [h1] at h; cases h
    · rw [h1] at h
      exact (ih x s1 h).trans (climbLevel_length ns s h1)

/-- The first level's nodes: each distinct position with its leaf's hash. -/
def leaves (rows : RowsW) (ps : List UInt64) : List NodeW :=
  ps.zipIdx.map fun p ↦ (⟨p.1, hashWords (rows.leafAt p.2)⟩ : NodeW)

theorem length_leaves (rows : RowsW) (ps : List UInt64) : (leaves rows ps).length = ps.length := by
  simp [leaves]

theorem getElem_leaves (rows : RowsW) (ps : List UInt64) {k : Nat} (hk : k < (leaves rows ps).length) :
    (leaves rows ps)[k] =
      ⟨ps[k]'(by simpa [length_leaves] using hk), hashWords (rows.leafAt k)⟩ := by
  simp [leaves]

/-- **The nodes `ns` up to `k + 1`**: those up to `k`, and node `k` after them. -/
theorem nodesAt_take_succ {d : Mem 64} {b : BitVec 64} {ns : List NodeW} {k : Nat}
    (hk : k < ns.length) (h : NodesAt d b (ns.take k))
    (hn : NodeAt d (off b (nodeBytes * k)) ns[k]) : NodesAt d b (ns.take (k + 1)) := by
  intro i hi
  rw [List.length_take] at hi
  by_cases hik : i < k
  · have := h i (by rw [List.length_take]; omega)
    simpa [List.getElem_take] using this
  · have hik' : i = k := by omega
    subst hik'
    simpa [List.getElem_take] using hn

/-- **The opening after its rows**: the rows' bytes the last `8 · row · |P|` of the proof, the
first level's nodes climbed `height` levels from the state with the rest, every top node the
root. -/
theorem run_eq (i : Nat) (Q : Array UInt64) (s : TState) (root : RootW)
    (hroot : s.roots[i]? = some root) (hrow : root.row ≤ root.width)
    (hlen : 8 * root.row * (Transcript.sortD Q.toList).length ≤ s.proof.length) :
    (queryOpenings i Q).run s =
      let n := 8 * root.row * (Transcript.sortD Q.toList).length
      let rows : RowsW := ⟨s.proof.drop (s.proof.length - n),
        (Transcript.sortD Q.toList).toArray, root.row, root.width - root.row⟩
      ((climbLevels root.height (leaves rows (Transcript.sortD Q.toList))).run
        { s with proof := s.proof.take (s.proof.length - n) }).bind fun x ↦
        if x.1.all (·.digest == root.digest) then some (rows, x.2) else none := by
  rw [Equiv.queryOpenings_run, hroot]
  simp only [hrow, ↓reduceIte, hlen]
  rfl

theorem run_no_root {i : Nat} {Q : Array UInt64} {s : TState} (h : s.roots.size ≤ i) :
    (queryOpenings i Q).run s = none := by
  rw [Equiv.queryOpenings_run, Array.getElem?_eq_none h]

theorem run_row {i : Nat} {Q : Array UInt64} {s : TState} {root : RootW}
    (hroot : s.roots[i]? = some root) (h : root.width < root.row) :
    (queryOpenings i Q).run s = none := by
  rw [Equiv.queryOpenings_run, hroot]
  simp only [show ¬ root.row ≤ root.width by omega, ↓reduceIte]

theorem run_short {i : Nat} {Q : Array UInt64} {s : TState} {root : RootW}
    (hroot : s.roots[i]? = some root)
    (h : s.proof.length < 8 * root.row * (Transcript.sortD Q.toList).length) :
    (queryOpenings i Q).run s = none := by
  rw [Equiv.queryOpenings_run, hroot]
  simp only [show ¬ 8 * root.row * (Transcript.sortD Q.toList).length ≤ s.proof.length by omega,
    ↓reduceIte]
  split <;> rfl

end

end NativeRustcVmX64.Sumcheck.QueryOpenings
