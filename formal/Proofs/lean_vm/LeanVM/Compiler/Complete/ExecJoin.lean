/-
  LeanVM.Compiler.Complete.ExecJoin

  The walk's invariant across a change of the check's state alone (`WInv.cong`), across a join
  (`WInv.join`), and an instruction without hints.
-/

module

public import LeanVM.Compiler.Complete.ExecOps

/-!
# The invariant across state changes

`WInv.cong` carries the walk's invariant across a change of the check's state alone, `WInv.join` across a join.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW}

theorem doneEv_cur {en : List Ev} {st st' : MSt} (h : st'.cur = st.cur) : doneEv en st' = doneEv en st := by
  unfold doneEv; rw [h]

theorem dsteps_cur {en : List Ev} {st st' : MSt} {nb : ℕ} (h : st'.cur = st.cur) :
    X.dsteps en st' nb = X.dsteps en st nb := by
  unfold dsteps; rw [doneEv_cur h]

/-- **The invariant across a change of the check's state alone**, the track grown. -/
theorem WInv.cong {en : List Ev} {nb nxt : ℕ} {st st' : MSt} {a a' : Track}
    (hI : X.WInv en nb nxt st a) (hcur : st'.cur = st.cur)
    (hbq : st'.bq.length + st.cq.length = st.bq.length + st'.cq.length)
    (hhq : st'.hq = []) (hg : LeanVM.Compiler.Grows a a') (hn : a'.next = a.next) (hc : a'.cur = a.cur)
    (hm : MInv X.M X.fp st' a') : X.WInv en nb nxt st' a' where
  minv := hm
  names v c hv hvc := by
    unfold Named at hv; rw [doneEv_cur hcur] at hv
    exact hg _ (hI.names v c hv hvc)
  written x b hx hxb hb := by
    rw [dsteps_cur hcur] at hx
    exact hg _ (hI.written x b hx hxb hb)
  next := by rw [hn]; exact hI.next
  cur s := by rw [hc]; exact hI.cur s
  bufs := by have := hI.bufs; omega
  hq := hhq
  tables s hs ht := hg _ (hI.tables s hs ht)
  pfx := hI.pfx
  last c h := hI.last c (hcur ▸ h)

theorem pairQ_len {locs : VMap Loc} {pk : V → ℕ → Bool} : ∀ (x : List RHint) (y : List Core.Hint) {b : List RHint}
    {c : List Core.Hint}, pairQ locs pk x y = some (b, c) → x.length + c.length = y.length + b.length
  | [], y, b, c, h => by
      have e : pairQ locs pk [] y = some ([], y) := by cases y <;> simp [pairQ]
      rw [e] at h; cases h; simp
  | rh :: bq, [], b, c, h => by
      have e : pairQ locs pk (rh :: bq) [] = some (rh :: bq, []) := by simp [pairQ]
      rw [e] at h; cases h; simp
  | rh :: bq, ch :: cq, b, c, h => by
      simp only [pairQ] at h
      split at h
      · have := pairQ_len bq cq h; simp; omega
      · cases h

theorem sameBufs_len {cx : MCx} {base w : MSt} (h : sameBufs cx base w = true) :
    w.bq.length + base.cq.length = base.bq.length + w.cq.length := by
  unfold sameBufs at h
  split at h
  · next b w' hb hw' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold pairBufs at hb hw'
    simp only [Option.map_eq_some_iff] at hb hw'
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨q', hq', rfl⟩ := hw'
    have e1 := pairQ_len _ _ hq
    have e2 := pairQ_len _ _ hq'
    simp only at h
    rw [h.1, h.2] at e2
    omega
  · cases h

/-- **The invariant at a join**: that of the way taken, the base's check state holding. -/
theorem WInv.join {en : List Ev} {nb nxt : ℕ} {base w : MSt} {ws : List MSt} {a : Track}
    (hI : X.WInv en nb nxt w a) (hb : MInv X.M X.fp base a) (hw : w ∈ ws)
    (hs : sameBufs X.cx base w = true) (hcur : w.cur = base.cur) (hhq : base.hq = []) :
    X.WInv en nb nxt (joinAll base ws) a := by
  obtain ⟨j1, j2, -, -⟩ := joinAll_q base ws
  have jc : (joinAll base ws).cur = base.cur := by cases ws <;> rfl
  have jh : (joinAll base ws).hq = base.hq := by cases ws <;> rfl
  refine hI.cong (by rw [jc, hcur]) ?_ (by rw [jh, hhq]) (fun _ h => h) rfl rfl
    (joinAll_sound hb hw hI.minv)
  rw [j1, j2]; have := sameBufs_len hs; omega

theorem At.join {en : List Ev} {nb nc : ℕ} {base w : MSt} {ws : List MSt} {a : Track}
    (hA : X.At en nb nc w a) (hb : MInv X.M X.fp base a) (hw : w ∈ ws)
    (hs : sameBufs X.cx base w = true) (hcur : w.cur = base.cur) (hhq : base.hq = []) :
    X.At en nb nc (joinAll base ws) a :=
  ⟨hA.inv.join hb hw hs hcur hhq, hA.calls, fun h => (joinAll_q base ws).2.2.2 w hw (hA.res h), hA.lastU⟩

/-- No hint at an instruction of the function. -/
theorem Ok.noHint (hX : X.Ok) {p : ℕ} (hp : p < X.l.code.size) (h : (hintsAt X.cx p).isEmpty = true)
    (a : Track) : LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + p]?).getD []) a := by
  rw [hX.hints p hp]
  have : X.l.code[p].hints = [] := by
    simp only [hintsAt, cx, Lowered.hintsAt, Array.getElem?_eq_getElem hp,
      Option.map_some, Option.getD_some, List.isEmpty_iff] at h
    exact h
  simp [this, LeanVM.Prover.Exec.HintsAt]

theorem noHints_at {cx : MCx} {pos n i : ℕ} (h : noHints cx pos n = true) (hi : i < n) :
    (hintsAt cx (pos + i)).isEmpty = true := by
  unfold noHints at h
  simp only [List.all_eq_true, List.mem_range] at h
  exact h i hi

end IW

end
end LeanVM.Compiler.Complete
