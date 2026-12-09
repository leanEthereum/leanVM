/-
  LeanVM.Guest.B1.Opening.LqNodeK

  `opening_queries`' nodes and its callees' are each decorated on their own (`NodeK`) at their honest data.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPlacedP
public import LeanVM.Guest.B1.Whir.WhKinds
public import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.B1.Common.KNodeStraight
public import LeanVM.Guest.CoreMode.Fam.RefKinds
public import LeanVM.Guest.B2C.Table
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Opening.WalkComplete
import LeanVM.Guest.B1.Opening.WalkPath
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.B1.Bits.QueryWindowsHonest

/-!
# `opening_queries`' nodes, decorated on their own

`nodeKStaticB f`: no parameter of `f`, no copy's or load's destination in its body is a token value, and `f` returns
no token (its signature's return kinds). Then a `KNode` of `f` is `NodeK` (`nodeK_of_static`). A function without
token values is `NodeK` once `KNode` without states (`nodeK_plain` without `KECCAK`s, `nodeK_noTok` exact on every
table).

`WV.At.walkSpec`: a walk's honest values meet `OqWalkSpec`, the walk's `KECCAK`s' data. `oqQ_nodeK`: every deployed
`opening_queries` has `NodeK` at its nodes from their honest data (`OqQ`): its rows' and its deeper iterations' leaf
chains from their cells and digests, its walks from their values.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.EndExec LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Decorated nodes -/

/-- **No token crosses `f`'s node**: no parameter, copy's destination or load's destination of `f` is a token value,
and `f` returns no token. -/
noncomputable def nodeKStaticB (f : FnId) : Bool :=
  match coreProgram.find? f with
  | some fn => fn.params.all (fun p => !guestTk f p) &&
      (B2C.blockAtoms fn.body).all (fun a => match a with
        | .copy x _ => !guestTk f x
        | .load x _ _ => !guestTk f x
        | _ => true) &&
      trS EndExec.sigOf f == 0
  | none => false

private theorem pathTyped_rets' {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {f : FnId} :
    ∀ {D : List V} {es : List Ev} {vs : List V}, PathTyped P tk tr f D es vs →
      vs.map (tk f) = (List.range vs.length).map (tr f)
  | _, [], _, h => h.1
  | _, _ :: _, _, h => pathTyped_rets' h.2

/-- **A `KNode` of a function no token crosses is decorated on its own.** -/
theorem nodeK_of_static {f : FnId} {σ : Val} {sp : V → KeccakState} (hs : nodeKStaticB f = true)
    (hk : KNode coreProgram guestTk f σ sp []) : NodeK coreProgram guestTk f σ := by
  unfold nodeKStaticB at hs
  split at hs
  · rename_i fn hf
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
    obtain ⟨⟨hp, ha⟩, hr⟩ := hs
    refine ⟨sp, hk, fun fn' es vs hf' hw => ?_⟩
    rw [hf] at hf'
    cases hf'
    have hid : fn.id = f := by simpa using List.find?_some hf
    refine ⟨hp, fun p hpv => ?_, fun x y hxy hx => ?_, fun x p off hx => ?_⟩
    · have ht := pathTyped_rets' (coreProgram_tokTyped.path fn (List.mem_of_find?_eq_some hf) σ es vs hw)
      rw [hid] at ht
      have hm : guestTk f p ∈ vs.map (guestTk f) := List.mem_map_of_mem hpv
      rw [ht] at hm
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
      rw [← hi]
      simp [trOf, hr]
    · have h := ha _ (B2C.walk_blockAtoms fn.body (by rw [hw]; exact hxy))
      simp only [Bool.not_eq_true'] at h
      rw [h] at hx
      cases hx
    · have h := ha _ (B2C.walk_blockAtoms fn.body (by rw [hw]; exact hx))
      simpa using h
  · cases hs

/-- **A function without `KECCAK`s or token values is decorated on its own.** -/
theorem nodeK_plain {f : FnId} {σ : Val} (hk : f ∉ keccakFns) (ht : tokBits f = 0) :
    NodeK coreProgram guestTk f σ :=
  NodeK.of_none (guestTk_none ht) (KNode.of_free hk)

/-- **A function without token values, exact on every table, is decorated on its own.** -/
theorem nodeK_noTok {f : FnId} {σ : Val} (hf : f ∉ freeFns) (ht : tokBits f = 0)
    (h : ∀ rd, KeccakExactAt coreProgram rd f σ) : NodeK coreProgram guestTk f σ :=
  NodeK.of_none (guestTk_none ht) (B1.KNode.of_noTok hf (guestTk_none ht) h)

/-! ## A walk's honest values -/

/-- **A walk's honest values are its `KECCAK`s' data**: its windows the position's bits, its nodes the leaf's
digest climbed by its siblings. -/
theorem WV.At.walkSpec {W : WV} {s : Oq} {σ : Val} {pad : Bool} {A At d0 pr : ℕ} {prevV : V}
    (hat : W.At σ pad A At d0 pr prevV) (hs : W.s = s) (hl : W.w.2.2.length = s.pd) (x : ℕ) :
    OqWalkSpec σ s (A, d0, x) := by
  subst hs
  have hsib : oqSibsOf W.s.pd A σ = W.w.2.2 := by
    refine List.ext_getElem (by rw [oqSibsOf_length, hl]) fun l h1 h2 => ?_
    have hl' : l < W.s.pd := by rwa [oqSibsOf_length] at h1
    obtain ⟨c0, c1⟩ := hat.sib hl'
    have hA : NodeAt σ (oqSib A l) (W.w.2.2.getD l default) := by
      unfold NodeAt
      rw [c0, c1]
      rfl
    have e := NodeAt.unique (nodeAt_oqSibsOf hl' σ) hA
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
  refine ⟨W.w.1, merkleLeafDigest W.w.2.1, fun i hi => ?_, fun l hl' => ?_⟩
  · have hi' : i < qwNp (W.s.pd + W.cd) W.cd := by rw [qwNp_add]; exact hi
    refine ⟨W.win i, ?_, hat.win hi.le, fun r hr => ?_⟩
    · show qwVal _ _ _ i < 64
      rw [qwVal_path hi']
      exact Nat.mod_lt _ (by norm_num)
    · show (qwVal _ _ _ i).testBit r = _
      rw [qwVal_path hi']
      exact testBit_window _ i r hr
  · obtain ⟨c0, c1⟩ := hat.node hl'
    show (σ (.n (oqNode A d0 l)), σ (.n (oqNode A d0 l + 1))) = _
    rw [c0, c1, hsib]
    rfl

/-! ## `opening_queries`' nodes -/

theorem l0_static : (List.range 32).all (fun z ↦
    nodeKStaticB (level0RowFns.getD z 1) && nodeKStaticB (level0RowsFns.getD z 1)) = true := by
  decide +kernel

theorem oq_static : openingQueriesLoops.all (fun p ↦ p.2.2.2.base == 1 || nodeKStaticB p.2.1) = true := by
  decide +kernel

theorem oq_main_plain : openingQueriesLoops.all (fun p ↦ !keccakFns.contains p.1 && tokBits p.1 == 0) = true := by
  decide +kernel

/-- **Every deployed `opening_queries` is decorated on its own at each node of its honest data.** -/
theorem oqQ_nodeK : ∀ p ∈ openingQueriesLoops,
    OqQ (NodeK coreProgram guestTk) p.2.2.2.oq p.1 p.2.1 p.2.2.1 := by
  intro p hp
  have hst : ∀ z < 32, nodeKStaticB (level0RowFns.getD z 1) = true ∧
      nodeKStaticB (level0RowsFns.getD z 1) = true := fun z hz ↦ by
    have := List.all_eq_true.mp l0_static z (List.mem_range.mpr hz)
    simpa only [Bool.and_eq_true] using this
  refine ⟨fun σ ↦ ?_, fun hb rd σ fl es vs WA WB hfl hw hes hsA hlA hatA hsB hlB hatB ↦ ?_,
    fun hb σ W hs hl hlen hat hcells ↦ ?_, fun hb rd σ ff es vs W hff hw hes hs hl hat ↦ ?_,
    fun z hz τ R hR hd ↦ ?_, fun z hz τ R0 R1 hR0 hd0 hR1 hd1 ↦ ?_⟩
  · have h := List.all_eq_true.mp oq_main_plain p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact nodeK_plain (by simpa using h.1) h.2
  · refine nodeK_noTok (oq_not_free p hp).1 (oq_noTok p hp hb).1 fun _ ↦
      opening_queries_loop1_keccakExact hp hb hfl hw hes fun w hw' ↦ ?_
    simp only [oq1Walks, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact hatA.walkSpec hsA hlA _
    · exact hatB.walkSpec hsB hlB _
  · have hb' : p.2.2.2.oq.base ≠ 1 := by omega
    have hb2 : p.2.2.2.base ≠ 1 := hb'
    have hs1 : nodeKStaticB p.2.1 = true := by
      simpa [hb2] using List.all_eq_true.mp oq_static p hp
    have hnc : p.2.2.2.oq.ncells = p.2.2.2.oq.I := by rw [Oq.ncells, ite_neg' hb']
    refine nodeK_of_static hs1 (oq_loop0_knode hp hb' (oq_kinds hp hb').1 (oq_kinds hp hb').2
      (R := oq0Cells p.2.2.2.oq σ) ⟨rfl, ?_, ?_⟩)
    · have e : oq0Cells p.2.2.2.oq σ = (List.range p.2.2.2.oq.I).map fun j ↦
          E.ofLimbs (W.w.2.1.getD (2 * j) 0) (W.w.2.1.getD (2 * j + 1) 0) := by
        rw [oq0Cells, hnc]
        exact List.map_congr_left fun j hj ↦ hcells j (List.mem_range.mp hj)
      rw [e, cellsBytes_packed _ _ hlen]
      show _ = digestHalves (merkleLeafDigest W.w.2.1)
      have h0 := hat.leaf0
      have h1 := hat.leaf1
      rw [halfOf_zero, qwNode, climbNode_zero] at h0
      rw [halfOf_one, qwNode, climbNode_zero] at h1
      rw [h0, h1]
    · exact hat.walkSpec hs hl _
  · exact nodeK_noTok (oq_not_free p hp).2 (oq_noTok p hp hb).2 fun _ ↦
      opening_first_keccakExact hp hb hff hw hes (hat.walkSpec hs hl _)
  · have hz' : z < 32 := hz
    obtain ⟨k1, k2, -, -, -, -⟩ := l0_kinds hz'
    exact nodeK_of_static (hst z hz').1 (level0_row_knode hz' k1 k2 ⟨hR, hd⟩)
  · have hz' : z < 32 := hz
    obtain ⟨-, -, k3, k4, k5, k6⟩ := l0_kinds hz'
    exact nodeK_of_static (hst z hz').2 (level0_rows_knode hz' k3 k4 k5 k6 ⟨hR0, hd0⟩ ⟨hR1, hd1⟩)

end
end LeanVM.Guest.B1
