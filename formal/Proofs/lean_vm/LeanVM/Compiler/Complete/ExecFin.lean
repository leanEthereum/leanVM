/-
  LeanVM.Compiler.Complete.ExecFin

  One instance's run done (`IW.Fin`): what its walk leaves on the track at its return, as
  `InstPost` asks, and that the walk's state at the end of its path gives it (`fin_of_at`).
-/

module

public import LeanVM.Compiler.Complete.ExecBlock

/-!
# The instance's run done

`IW.Fin a`: the track `a` at the instance's return has the bump pointer past its subtree's words
but its block, the cursors past its pops, every address its steps (and the steps before it) write
written, and its returned values' cells written. `fin_of_at`: the walk's state `At` at the end of
the path (every event entered, every `HeapBuf` fired, no atom pending), the returned values' cells
written in the check's state, gives it, the bump pointer and the return cells being where the
instance's frame puts them. `nxtOf_post`: a function no loop helper, past all its callees, has its
bump pointer there.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable (X : IW)

/-- **The instance's run done**: the bump pointer past its subtree's words but its block, the
cursors past its pops, the addresses written by its steps and those before it written, its
returned values' cells written. -/
def Fin (a : Track) : Prop :=
  a.next = X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop) ∧
  (∀ s, a.cur s = ((X.pops ++ X.popsOf X.es).filter (·.1 == s)).length) ∧
  (∀ x b, Written (X.pre ++ X.stepsOf X.es) x → x = addressOfIndex b → b < X.U → a.W b) ∧
  ∀ k < X.vs.length, a.W (X.fp + (argBase + X.tf.core.params.length + k))

variable {X}

/-- Every `HeapBuf` fired, the walk keeps every step of the path. -/
theorem Ok.keep_all (hX : X.Ok) : (X.stepsOf X.es).filter (X.keep X.bufs.length) = X.stepsOf X.es := by
  rw [List.filter_eq_self]
  intro s hs
  unfold keep
  rcases weave_mem _ _ _ _ _ _ s hs with ⟨l, hl, hs'⟩ | ⟨hid, -, -, rest, hr⟩
  · simp [hX.kidIds l hl s hs']
  · split
    · next h hev =>
        cases hb : isHeapBufB h
        · simp
        · have happ : ∀ l1 l2 : List Ev, bufHints (l1 ++ l2) = bufHints l1 ++ bufHints l2 :=
            fun l1 l2 => by simp [bufHints, List.filterMap_append]
          have h1 : bufHints [Ev.atom (.hint h)] = [h] := by simp [bufHints, hb]
          have hlen := hX.nbufs
          simp only [List.nil_append] at hr
          rw [← hr, happ, happ, hev, h1] at hlen
          simp only [List.length_append, List.length_singleton] at hlen
          have hlt : (bufHints s.pre).length < X.bufs.length := by omega
          simp [hlt]
    · simp

/-- **The walk's state at the end of the path gives the run done.** -/
theorem fin_of_at (hX : X.Ok) {nc : ℕ} {st : MSt} {a : Track} (hA : X.At X.es X.bufs.length nc st a)
    (hc : cellsIn X.cx st X.vs = true) (hcur : st.cur = none)
    (hnx : X.nxtOf X.bufs.length nc =
      X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop))
    (hrc : ∀ k (hk : k < X.vs.length), cellP X.pf.locs X.vs[k] = some (argBase + X.tf.core.params.length + k)) :
    X.Fin a := by
  refine ⟨hA.inv.next.trans hnx, hA.inv.cur, fun x b hx hxb hb => hA.inv.written x b ?_ hxb hb,
    fun k hk => ?_⟩
  · unfold dsteps doneEv
    rw [hcur]
    simp only
    rw [hX.keep_all]
    exact hx
  · have h1 := List.all_eq_true.mp hc X.vs[k] (List.getElem_mem hk)
    have hv : vcell X.cx.locs X.vs[k] = some (argBase + X.tf.core.params.length + k) := hrc k hk
    rw [hv] at h1
    exact hA.inv.minv.S _ h1

/-- **A function no loop helper, past all its callees**: the bump pointer past its `HeapBuf`s and
callees is past its subtree's words but its frame. -/
theorem nxtOf_post (hX : X.Ok) (hlp : X.W.core.loop X.f = false) {nc : ℕ} (hn : X.kids.length = nc) :
    X.nxtOf X.bufs.length nc = X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop) := by
  subst hn
  rw [hX.node, total_node, block_node, totalKids_eq_sum]
  simp only [nxtOf, kidsB, nodeBlock, hlp, Bool.false_eq_true, ↓reduceIte, add_zero, List.take_length]
  omega

/-- **A loop helper past all its callees, its last one reserving what its subtree takes** (a
phantom): the bump pointer past its `HeapBuf`s and callees but the last is past its subtree's words
but its block. -/
theorem nxtOf_post_loop (hX : X.Ok) (hlp : X.W.core.loop X.f = true) {nc : ℕ} (hn : X.kids.length = nc)
    (hlast : ∀ k ∈ X.kids.getLast?, k.block X.W.fsB X.W.core.loop = k.total X.W.fsB) :
    X.nxtOf X.bufs.length nc = X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop) := by
  subst hn
  rw [hX.node, total_node, block_node, totalKids_eq_sum]
  simp only [nxtOf, kidsB, nodeBlock, hlp, ↓reduceIte, List.take_length]
  rcases List.eq_nil_or_concat X.kids with h | ⟨l, k, h⟩
  · rw [h]; simp [lastBlock]
  · have hk := hlast k (by rw [h]; simp)
    rw [h, List.concat_eq_append, List.dropLast_concat,
      List.take_of_length_le (show l.length ≤ (l ++ [k]).length by simp)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, lastBlock, List.getLast?_concat, Option.map_some, Option.getD_some, Tree.sz]
    rw [hk]
    omega

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.fin_of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.fin_of_at
