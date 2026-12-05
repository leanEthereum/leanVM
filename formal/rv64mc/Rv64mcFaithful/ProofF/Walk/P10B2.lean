/-
  Rv64mcFaithful.ProofF.Walk.P10B2

  **`extend_desugared`'s call from part P10** (labels 965 to 968): from `S965`, the stack claims' header at
  `sp + 0x358` (`a0`, owning the box and the ring weight's blocks) and the iterator at `sp + 0x418` (`a1`), the call,
  to label 969 (`S969`): the claims on the stack pushed after the ring claim, at `capTo 1 (nStack v)`. The heap past a
  call that frees what it owns and returns new blocks (`heapAt_ret10`), the claims' array from their `Vec`
  (`claimArr10`), the placements' fit (`fit10`), bytes in a block in use the call does not own as kept (`kept10`).

  ## Main definitions

  * `S969`

  ## Main results

  * `heapAt_ret10`, `claimArr10`, `fit10`, `kept10`, `s969_of10`, `seg10B2`, `seg10B`
-/

import Rv64mcFaithful.ProofF.Walk.P10B
import Rv64mc.Model.Complete.Invariant

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move ring_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 969**: `extend_desugared` returned: the stack claims at `sp + 0x358` the ring claim then the claims on
the stack (owning `bufs`), at `capTo 1 (nStack v)`; `S965`'s frame, model, point, claims, slices and transcript; the
heap holding `bufs` past budget entry 10. -/
structure S969 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunR V.bc V.pi V.pf v
  extF : ¬ ExtendClaimsFail v.claims v.l
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  regs : r .x2 = V.sp ∧ r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE
  stk : ∃ bufs, StackClaimsAtH M (V.sp + 856#64)
      ((.placedRing v.q v.rs.2, v.rs.1) :: v.claims.filterMap (Model.onStackRust v.l)) bufs ∧
    memNat M (V.sp + 856#64).toNat = capTo 1 (Cut.nStack v) ∧
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
        alignSize GenF.Layouts.StackClaim.byteSize)
  tr : Cut.Tr V.env V.pbs V.R0 M v.t8

/-- **The heap at a cut after a call that frees the blocks it owns** (`own`, the cut's last blocks `o` up to order)
and returns the blocks `bufs`, fresh or owned, its drift `D` within the budget's step from `j` to `j'`. -/
theorem heapAt_ret10 {M M' : MachineState} {lv lv' rest o own bufs : List Hole} {j j' oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (rest ++ o) j oc) (ho : own.Perm o)
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv own τ D lv') (hperm : lv'.Perm (bufs ++ lv.diff own))
    (hnew : ∀ x ∈ bufs, x ∉ lv ∨ x ∈ own)
    (hsp : Cut.spentTo V.bc V.pi V.pf j + D ≤ Cut.spentTo V.bc V.pi V.pf j') :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (rest ++ bufs) j' oc := by
  obtain ⟨g, hA, -, hgτ⟩ := hτ
  have hhi := post_hi hA.1 hgτ hA'.1 hr V.env.alloc_ok.2.1
  have hd : (lv.diff own).Perm (rest ++ V.live) := by
    rw [List.Perm.diff_left lv ho]
    refine (h.perm.diff_right o).trans ?_
    refine (List.Perm.diff_right o (l₁ := rest ++ o ++ V.live) (l₂ := o ++ (rest ++ V.live)) ?_).trans ?_
    · rw [← List.append_assoc o rest]; exact List.perm_append_comm.append_right _
    · rw [diff_app9r]
  have hp : lv'.Perm ((rest ++ bufs) ++ V.live) := hperm.trans ((hd.append_left bufs).trans (by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  refine ⟨hp, fun x hx => ?_, (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA'.1.2.2.1))).1,
    ⟨g'.list.hi, ⟨g', hA', by simp, le_refl _⟩, by omega⟩, h.charged⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact h.fresh x (List.mem_append_left _ hx)
  · refine ⟨fun hl => ?_, ?_⟩
    · rcases hnew x hx with hn | hn
      · exact hn (h.perm.symm.subset (List.mem_append_right _ hl))
      · exact (h.fresh x (List.mem_append_right _ (ho.subset hn))).1 hl
    · have := hA'.1.2.2.1.block x (hperm.symm.subset (List.mem_append_left _ hx))
      rw [hA'.1.1, hA'.1.2.1] at this
      unfold InHeapB; simp only [Hole.stop] at this; omega

/-- **The claims' array from their `Vec`**: its pointer word's buffer holds the claims, each owning its blocks. -/
theorem claimArr10 {M : MachineState} {a : Word} {cs : List ColumnClaim} {bs : List Hole}
    (h : ColumnClaimsAtH M a cs bs) :
    ∃ c buf cbs, cs.length ≤ c ∧ BufH (M.getMem (a + 8#64)) (GenF.Layouts.ColumnClaim.byteSize * c) buf ∧
      bs = buf ++ cbs.flatten ∧ ClaimArrH M (M.getMem (a + 8#64)) cs cbs := by
  obtain ⟨c, -, -, -, buf, cbs, hle, -, hpl, hbuf, hel, hE, hbs⟩ := Cut.ClaimBuf.of_vec8 h
  exact ⟨c, buf, cbs, hle, hbuf, hbs, by
    simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl ⊢; omega, hel.symm ▸ rfl, fun j hj hj' => hE j hj hj'⟩

/-- **Every placement a claim names fits the stack** (`build_layout`'s placements, `placements_le_stackLog`). -/
theorem fit10 {v : Cut.V} (h : Cut.RunR V.bc V.pi V.pf v) :
    ∀ c ∈ v.claims, ∀ p, v.l.placements.getD c.column none = some p → p.variableCount ≤ v.l.stackLog := by
  intro c _ p hp
  rw [List.getD_eq_getElem?_getD] at hp
  cases hc : v.l.placements[c.column]? with
  | none => rw [hc] at hp; cases hp
  | some op =>
    rw [hc] at hp
    simp only [Option.getD_some] at hp
    subst hp
    exact Rv64mc.Model.placements_le_stackLog h.k.p.c.g.b.a.built _ (List.mem_of_getElem? hc) _ rfl

/-- **Bytes inside a block in use the call does not own are kept** by an allocating callee entered at `sp`. -/
theorem kept10 (hO : Ok V L need) {lv own : List Hole} {bb : Hole} (hb : bb ∈ lv) (hno : bb ∉ own)
    (hi : InHeapB V.env bb) {p : Word} {n : Nat} (h1 : bb.addr ≤ p.toNat) (h2 : p.toNat + n ≤ bb.stop) :
    KeptH V.env lv own V.sp p n := by
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hfrn := hO.frn
  unfold InHeapB at hi
  simp only [Hole.stop] at h2
  intro x hx1 hx2
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · exact h
  · omega
  · exact h ⟨bb, hb, hno, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **`S969` from `extend_desugared`'s post**: the call's frame within `HeapW` over the stack claims' header, owning
the box and the ring weight's blocks; the heap past budget entry 10 (`RunR.walkCosts_get10`). -/
theorem s969_of10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bW : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S965 V v k bW b lv r M) {τ : Nat}
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 10 +
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
        alignSize GenF.Layouts.StackClaim.byteSize))
    {cbs : List (List Hole)} {regs r' : Reg → Word} {M' : MachineState} {g' : LHeap} {lv' : List Hole}
    (e2 : regs .x2 = V.sp) (e10 : regs .x10 = V.sp + 856#64)
    (hf : FrameW (HeapW V.env lv ([b] ++ bW) (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize) regs M) M M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) (hA' : AllocAt V.env.alloc M' g' lv')
    (hPR : PostRel lv ([b] ++ bW) τ (extendP v.l v.claims (memNat M (V.sp + 856#64).toNat) 1) lv')
    (hpost : ExtendClaimsPost [(.placedRing v.q v.rs.2, v.rs.1)] v.claims v.l cbs (V.R0 .x11) k.bL lv
      ([b] ++ bW) τ regs M r' M' lv')
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (h19 : r1 .x19 = r .x19) (h22 : r1 .x22 = r .x22)
    (h23 : r1 .x23 = r .x23) (h24 : r1 .x24 = r .x24) : S969 V v k lv' r1 M' := by
  have hfrn := hO.frn
  have hH := hS.heap
  have hm1 : memNat M (V.sp + 856#64).toNat = 1 := by
    simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, hS.stk.2]; rfl
  have hn' : (k.toM ++ k.bC ++ k.bP ++ k.bK ++ (bW ++ [b])).Nodup := by
    rw [← List.append_assoc]; exact hH.nodup
  have hsub : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live, x ∈ lv ∧ x ∉ [b] ++ bW := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨heapAt_mem8 hH (List.mem_append_left _ (List.mem_append_left _ hx)), fun hxo =>
        (List.nodup_append.1 hn').2.2 x hx x (List.perm_append_comm.subset hxo) rfl⟩
    · refine ⟨heapAt_sub hH x hx, fun hxo => (hH.fresh x ?_).1 hx⟩
      simp only [List.mem_append, List.mem_singleton] at hxo ⊢
      tauto
  have hf' := ws_of9r e2 hsub hf
  obtain ⟨hfix, hpt, hcl, htr, -, -⟩ := keep10b hO hS.fix hS.point hS.claims hS.tr hH
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) (fun x hx => hx) hf'
    (fun a ha => by
      simp only [e10, hO.sl_toNat (o := 856) (by decide), GenF.Layouts.Vec.byteSize] at ha
      unfold O10; omega) h2 hst hcd
  unfold ExtendClaimsPost at hpost
  obtain ⟨hnF, ⟨bufs, hSC, hperm, hnew, hcap⟩, -, -⟩ := hpost
  rw [e10] at hSC hcap
  rw [hm1] at hPR hcap
  have hsp : Cut.spentTo V.bc V.pi V.pf 10 + extendP v.l v.claims 1 1 ≤ Cut.spentTo V.bc V.pi V.pf 11 := by
    rw [Cut.spentTo_succ hS.model.walkCosts_get10]
  have hH' := heapAt_ret10 (rest := k.toM ++ k.bC ++ k.bP ++ k.bK) (o := bW ++ [b])
    (by rw [← List.append_assoc]; exact hH) List.perm_append_comm hτ hbud hA' hPR hperm hnew hsp
  obtain ⟨c, e19, hlen, hc60, hKb⟩ := hS.slices
  exact ⟨hfix, hS.model, hnF, hpt, hcl, ⟨c, h19.trans e19, hlen, hc60, h22 ▸ hKb⟩,
    ⟨h2, h23.trans hS.regs.2.1, h24.trans hS.regs.2.2⟩, ⟨bufs, hSC, by rw [hcap]; rfl, hH'⟩, htr⟩

set_option rv_sym.heap true in
/-- **Labels 965 to 968**: from `S965`, `extend_desugared` on the stack claims and the claims' iterator, to `S969`
at label 969. -/
theorem seg10B2 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bW : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S965 V v k bW b lv r M)
    (hK : ∀ lv r M, S969 V v k lv r M → At V 1938 r M) : At V 1930 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  obtain ⟨nE, hext, hnE⟩ := hO.callees.extend
  have h2 : r .x2 = V.sp := hS.regs.1
  obtain ⟨τ, hτ, hbud⟩ := hS.heap.budget
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hH := hS.heap
  -- the blocks the cut holds besides the box and the ring weight's
  have hn' : (k.toM ++ k.bC ++ k.bP ++ k.bK ++ (bW ++ [b])).Nodup := by
    rw [← List.append_assoc]; exact hH.nodup
  have hX : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK, x ∈ lv ∧ x ∉ [b] ++ bW ∧ InHeapB V.env x := fun x hx =>
    ⟨heapAt_mem8 hH (List.mem_append_left _ (List.mem_append_left _ hx)), fun hxo =>
      (List.nodup_append.1 hn').2.2 x hx x (List.perm_append_comm.subset hxo) rfl,
      (hH.fresh x (List.mem_append_left _ (List.mem_append_left _ hx))).2⟩
  have hnd : ([b] ++ bW).Nodup := List.perm_append_comm.nodup_iff.1 (List.nodup_append.1 hn').2.1
  -- the claims' array
  obtain ⟨c, buf, cbs, hle, hbuf, hbC, hArr⟩ := claimArr10 hS.claims
  have e8 : Cut.sl V.R0 0x328 + 8#64 = V.sp + 816#64 := by rw [hO.sl_eq, BitVec.add_assoc]; rfl
  rw [e8, ← hS.iter.1] at hbuf hArr
  have hblk : ∀ x ∈ cbs.flatten ++ k.bL, x ∈ lv ∧ x ∉ [b] ++ bW ∧
      ((V.sp + 856#64).toNat + GenF.Layouts.Vec.byteSize ≤ x.addr ∨ x.stop ≤ (V.sp + 856#64).toNat) := by
    intro x hx
    have hxX : x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK := by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (by rw [hbC]; exact List.mem_append_right _ hx)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (by simp [Cut.Bk.toM, Cut.Bk.toB, hx])))
    obtain ⟨h1, h3, hi⟩ := hX x hxX
    unfold InHeapB at hi
    exact ⟨h1, h3, .inr (by simp only [Hole.stop]; rw [esl 856 (by decide)]; omega)⟩
  have hne : v.claims = [] ∨ (M.getMem (V.sp + 1048#64)).toNat % 8 = 0 ∧
      ReadOk V.env V.sp (M.getMem (V.sp + 1048#64)) (GenF.Layouts.ColumnClaim.byteSize * v.claims.length) ∧
      KeptH V.env lv ([b] ++ bW) V.sp (M.getMem (V.sp + 1048#64))
        (GenF.Layouts.ColumnClaim.byteSize * v.claims.length) ∧
      ((V.sp + 856#64).toNat + GenF.Layouts.Vec.byteSize ≤ (M.getMem (V.sp + 1048#64)).toNat ∨
        (M.getMem (V.sp + 1048#64)).toNat + GenF.Layouts.ColumnClaim.byteSize * v.claims.length ≤
          (V.sp + 856#64).toNat) := by
    by_cases hn : v.claims = []
    · exact .inl hn
    refine .inr ?_
    have hpos : 0 < v.claims.length := List.length_pos_iff.2 hn
    simp only [GenF.Layouts.ColumnClaim.byteSize] at hbuf ⊢
    rcases hbuf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbs⟩
    · omega
    have hal := le_alignSize (48 * c)
    obtain ⟨h1, h3, hi⟩ := hX bb (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (by rw [hbC]; simp))))
    have hi' := hi
    unfold InHeapB at hi'
    have hw : inWindow (M.getMem (V.sp + 1048#64)) (48 * v.claims.length) = true := hWs.heap (by omega) (by omega)
    exact ⟨by omega, readOk9r (by omega) (by omega) hw (.inl (by omega)),
      kept10 hO h1 h3 hi (by omega) (by simp only [Hole.stop]; omega), .inr (by rw [esl 856 (by decide)]; omega)⟩
  have hkl : KeptH V.env lv ([b] ++ bW) V.sp (V.sp + 1264#64) GenF.Layouts.Layout.byteSize := by
    intro x h1 h3
    rw [esl 1264 (by decide)] at h1
    rintro (h | h | h | ⟨h1', h2', -⟩)
    · omega
    · exact h
    · omega
    · omega
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hS.fix.md.layout; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  have hm1 : memNat M (V.sp + 856#64).toNat = 1 := by
    simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, hS.stk.2]; rfl
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [1938] with [hL, hnE] using [hext [(.placedRing v.q v.rs.2, v.rs.1)] v.claims v.l cbs
    (V.R0 .x11) k.bL lv ([b] ++ bW) τ]
  · exact hfr.static
  · exact .inl ⟨by rw [esl 856 (by decide)]; omega,
      by rw [esl 856 (by decide)]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  · obtain ⟨cap, ptr, buf, ebs, h0, h8, h16, rest⟩ := hS.stk.1
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
      BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at h0 h8 h16
    exact ⟨cap, ptr, buf, ebs, h0, h8, h16, rest⟩
  · exact hnd
  · exact hO.readOk (o := 1048) (n := 24) (by decide) (by decide)
  · rw [hS.iter.2.1, hS.iter.1]
  · exact hArr
  · exact hne
  · rw [hS.iter.2.2]; exact hO.readOk (o := 1264) (n := 192) (by decide) (by decide)
  · rw [hS.iter.2.2]; exact hkl
  · rw [hS.iter.2.2]; exact hLA
  · exact hblk
  · exact fit10 hS.model
  · obtain ⟨g, hA, -, hg⟩ := hτ
    refine ⟨g, hA, fun x hx => heapAt_mem8 hH ?_, hg⟩
    rcases List.mem_append.1 hx with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  · intro fr st r' m' ⟨h10, hs⟩ hacc
    rcases hs with hR' | hF
    · refine hO.hstop fr st r' m' ⟨h10, .inl fun hR => hR' ?_⟩ hacc
      -- Budget note: `extend_desugared`'s `HeapStop` (no `Room` for `extendP l claims 1 1` above `τ`) is `¬ Room`
      -- for `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 10` (`RunR.walkCosts_get10`).
      have hg := hS.model.walkCosts_get10
      have hb := Cut.budget_call hbud hS.heap.charged (Cut.walkCosts_lt_length hg)
      rw [Cut.walkCosts_getElem hg] at hb
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, hm1, List.length_singleton]
      unfold Room at hR ⊢
      omega
    · -- Budget note: `extend_desugared`'s panic is `walkFail`'s past step 7 (`RunR.walkFail_ext10`).
      exact hO.hstop fr st r' m' ⟨h10, .inr (hS.model.walkFail_ext10 hF)⟩ hacc
  · obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    exact hK _ _ _ (s969_of10 hO hS hτ hbud rfl rfl hret1_14 hret1_15 hret1_17 hA' hPR hpost
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..))

/-- **Labels 935 to 968**: `seg10B1`, then `seg10B2`, to `S969` at label 969. -/
theorem seg10B (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bW : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S935 V v k bW b lv r M)
    (hK : ∀ lv r M, S969 V v k lv r M → At V 1938 r M) : At V 1870 r M :=
  seg10B1 hO hS fun _ _ h => seg10B2 hO h hK

/-- info: 'Rv64mc.ProofF.Walk.heapAt_ret10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_ret10

/-- info: 'Rv64mc.ProofF.Walk.claimArr10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.claimArr10

/-- info: 'Rv64mc.ProofF.Walk.fit10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.fit10

/-- info: 'Rv64mc.ProofF.Walk.kept10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.kept10

/-- info: 'Rv64mc.ProofF.Walk.s969_of10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.s969_of10

/-- info: 'Rv64mc.ProofF.Walk.seg10B2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10B2

/-- info: 'Rv64mc.ProofF.Walk.seg10B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10B

end Rv64mc.ProofF.Walk
