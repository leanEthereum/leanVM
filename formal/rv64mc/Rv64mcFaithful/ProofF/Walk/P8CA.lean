/-
  Rv64mcFaithful.ProofF.Walk.P8CA

  **The public claims' loop, claim `n`'s point and value** (labels 756 to 783): from `C8` at claim `n`, the public
  point cloned (`Vec<E>::clone`, 763) into `sp + 0x390`, `multilinear_eval::<K>` (770) on the half's two words and
  the challenge into `sp + 0x3a8` (its `Err` arm, 774 to 1010, never taken: the evaluation of two values at one point
  always succeeds), the clone's header copied to `sp + 0x378`, then the claims' count against their capacity: with
  room to label 784 (`S784c`), full to the grow at 807 (`S807c`).

  ## Main definitions

  * `m8c`

  ## Main results

  * `t8c_of`, `seg8cA`
-/

import Rv64mcFaithful.ProofF.Walk.P8CCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The memory at label 783**: the clone's header (at `sp + 0x390` after the clone, `m1`) copied to `sp + 0x378`
over the memory after the evaluation (`m2`), labels 780 to 782. -/
def m8c (m1 m2 : MachineState) (sp : Word) : MachineState :=
  ((m2.setMem (sp + 888#64) (m1.getMem (sp + 912#64))).setMem (sp + 896#64) (m1.getMem (sp + 920#64))).setMem
    (sp + 904#64) (m1.getMem (sp + 928#64))

/-- **`T8c` at label 783** from `C8` at claim `n`, the clone's frame and post (`m1`), the evaluation's frame and
result (`m2`), the clone's header copied (`m8c`); with the claims' count and capacity words as the branch reads
them. -/
theorem t8c_of (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C8 lv r M v k n bQ) {τ : Nat} (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤
      V.τ + Cut.spentTo V.bc V.pi V.pf 8 + Cut.ocPub v.bus v.evs v.m0p.variableCount n n)
    {m1 m2 : MachineState}
    (hf1 : FrameW (WS V lv (fun a => (V.sp + 912#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 912#64).toNat + vecB)) M m1)
    (hpost1 : ∃ h' live', AllocAt V.env.alloc m1 h' live' ∧
      PostRel lv [] τ (alignSize (eB * (BitVec.ofNat 64 v.m0p.variableCount).toNat)) live' ∧
      ∃ b : Hole, live'.Perm (b :: lv) ∧ b ∉ lv ∧
        b.size = alignSize (eB * (Cut.pubPoint v.m0p.variableCount v.pc).length) ∧
        m1.getMem (V.sp + 912#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = BitVec.ofNat 64 b.addr ∧
        m1.getMem (V.sp + 912#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
          BitVec.ofNat 64 (Cut.pubPoint v.m0p.variableCount v.pc).length ∧
        EVecAtH m1 (V.sp + 912#64) ((Cut.pubPoint v.m0p.variableCount v.pc).map Model.limbs)
          (if Cut.pubPoint v.m0p.variableCount v.pc = [] then [] else [b]))
    (_hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hf2 : FrameW (StackW V.env V.sp (fun a => (V.sp + 936#64).toNat ≤ a.toNat ∧
      a.toNat < (V.sp + 936#64).toNat + GenF.Layouts.ResultE.byteSize)) m1 m2)
    (hpost2 : ResultEAtH m2 (V.sp + 936#64) (some (Cut.pubV8 V.pi v.pc n)))
    (hst2 : V.env.Static m2) (hcd2 : m2.code = m1.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h8 : r' .x8 = m1.getMem (V.sp + 824#64))
    (h9 : r' .x9 = M.getMem (V.sp + 864#64)) (h18 : r' .x18 = m2.getMem (V.sp + 952#64))
    (h19 : r' .x19 = m2.getMem (V.sp + 944#64)) (h20 : r' .x20 = M.getMem (Cut.sl V.R0 840))
    (h21 : r' .x21 = r .x21) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h26 : r' .x26 = BitVec.ofNat 64 v.m0p.variableCount) (h27 : r' .x27 = r .x27) :
    ∃ b lv', T8c V v k n bQ b lv' r' (m8c m1 m2 V.sp) ∧
      m1.getMem (V.sp + 824#64) = BitVec.ofNat 64 (len8c v n) ∧
      m1.getMem (V.sp + 808#64) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v n)) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have ea : ∀ o j, V.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 j = V.sp + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hm := hC.model
  have hn2 := hC.idx
  have hvc := hm.c.g.b.a.vc_le8 hm.m0
  have hv0 := hm.vars
  have hlp : (Cut.pubPoint v.m0p.variableCount v.pc).length = v.m0p.variableCount := by simp [Cut.pubPoint]
  have hne : Cut.pubPoint v.m0p.variableCount v.pc ≠ [] := fun h => by
    have := congrArg List.length h; rw [hlp] at this; simp at this; omega
  obtain ⟨g', lv', hA', hPR, b, hperm, hbn, -, -, -, hev⟩ := hpost1
  simp only [hne, ↓reduceIte] at hev
  -- the heap after the clone
  have hown : ∀ c ∈ k.toM, c ∈ k.toM ++ bQ ++ k.bP := fun c hc => List.mem_append_left _ (List.mem_append_left _ hc)
  have eD : (BitVec.ofNat 64 v.m0p.variableCount).toNat = v.m0p.variableCount := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eoc : Cut.ocPub v.bus v.evs v.m0p.variableCount n n +
      alignSize (eB * (BitVec.ofNat 64 v.m0p.variableCount).toNat) =
      Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n := by
    rw [Cut.ocPub_clone, eD]
    simp only [allocP, eB, GenF.Layouts.E.byteSize]
    split_ifs with h
    · omega
    · rfl
  have hw : Cut.ocPub v.bus v.evs v.m0p.variableCount n n +
      alignSize (eB * (BitVec.ofNat 64 v.m0p.variableCount).toNat) ≤ walkOwnP V.bc V.pi V.pf := by
    rw [eoc]; exact hm.c.ocPub_le8 hm.m0 (by omega) (by omega)
  have hH1 := heapAt_own8 hC.heap hτ hbud hA' hPR (bufs := [b]) hperm (by simpa using hbn) hw
  rw [eoc] at hH1
  have hbI : InHeapB V.env b := (hH1.fresh b (by simp)).2
  unfold InHeapB at hbI
  -- the frames
  have hf3 : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) m1 (m8c m1 m2 V.sp) := by
    unfold m8c
    refine FrameW.setMem (FrameW.setMem (FrameW.setMem (hf2.mono fun a ha => ?_) ?_) ?_) ?_
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact ⟨h1, by omega⟩
      · rw [esl 936 (by decide)] at h1 h3; simp only [GenF.Layouts.ResultE.byteSize] at h3; exact ⟨by omega, by omega⟩
    · exact ⟨by rw [esl 888 (by decide)]; omega, by rw [esl 888 (by decide)]; omega⟩
    · exact ⟨by rw [esl 896 (by decide)]; omega, by rw [esl 896 (by decide)]; omega⟩
    · exact ⟨by rw [esl 904 (by decide)]; omega, by rw [esl 904 (by decide)]; omega⟩
  have hH3 := heapAt_stk hH1 hf3 (fun a ha => ha.1)
  have hW : FrameW (WS V lv (Z8c V.sp)) M (m8c m1 m2 V.sp) := by
    have h1 : FrameW (WS V lv (Z8c V.sp)) M m1 := hf1.mono fun a ha => by
      rcases ha with h | h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold Z8c; simp only [vecB, GenF.Layouts.Vec.byteSize] at h; rw [esl 912 (by decide)] at h; omega
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have h2' := ws8_stk h1 hf2 (le_refl _) (fun a ha => by
      unfold Z8c; simp only [GenF.Layouts.ResultE.byteSize] at ha; rw [esl 936 (by decide)] at ha; omega)
    unfold m8c
    exact ws8_set (ws8_set (ws8_set h2' (by unfold Z8c; rw [esl 888 (by decide)]; omega) _)
      (by unfold Z8c; rw [esl 896 (by decide)]; omega) _) (by unfold Z8c; rw [esl 904 (by decide)]; omega) _
  have hlvp : ∀ c ∈ k.toM ++ V.live, c ∈ lv := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact heapAt_mem8 hC.heap (hown c hc)
    · exact heapAt_sub hC.heap c hc
  have hst3 : V.env.Static (m8c m1 m2 V.sp) := by
    unfold m8c
    exact V.env.static_setMem_stack (V.env.static_setMem_stack (V.env.static_setMem_stack hst2
      (by rw [esl 888 (by decide)]; omega)) (by rw [esl 896 (by decide)]; omega)) (by rw [esl 904 (by decide)]; omega)
  have hcd3 : (m8c m1 m2 V.sp).code = M.code := by
    unfold m8c; simp only [MachineState.code_setMem]; rw [hcd2, hcd1]
  have hF := hO.fix8_keep ⟨hC.md, hC.root, hC.ood⟩ hC.heap hown hW
    (fun a ha => by unfold Z8c at ha; unfold O8; omega) hlvp h2 hst3 hcd3
  have nw : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 0x378 ∨ 0x3c0 ≤ o) →
      ¬ WS V lv (Z8c V.sp) (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hO.mw_frame (by rw [esl o (by omega)]; omega) (by unfold Z8c; rw [esl o (by omega)]; omega)
  have kw : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 0x378 ∨ 0x3c0 ≤ o) →
      (m8c m1 m2 V.sp).getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o h1 h3 => hW _ (nw o h1 h3)
  have km1 : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 912 ∨ 936 ≤ o) →
      m1.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hf1 _ (hO.mw_frame (by rw [esl o (by omega)]; omega) (by
      simp only [vecB, GenF.Layouts.Vec.byteSize]; rw [esl o (by omega), esl 912 (by decide)]; omega))
  have hB : BK M (m8c m1 m2 V.sp) (k.toM ++ bQ ++ k.bP) := fun y hy =>
    hW y (hO.mw_blk hC.heap (fun a ha => by unfold Z8c at ha; omega) hy)
  obtain ⟨⟨hpt, hpc, hpc0⟩, h20', h26', h2427, h21'⟩ := hC.point
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := hC.zip
  obtain ⟨-, hi1, -, -⟩ := hC.item
  rw [hO.sl_eq] at hpt hpc hpc0 h21' z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 hi1
  rw [hO.sl_eq] at hpc0
  have hcl := hC.claims
  rw [hO.sl_eq] at hcl
  have hlw := VecAtH.len_eq hcl.1
  rw [ea, hm.cs8c_length (by omega)] at hlw
  have e824 : m1.getMem (V.sp + 824#64) = BitVec.ofNat 64 (len8c v n) :=
    (km1 824 (by decide) (by decide)).trans hlw
  have e808 : m1.getMem (V.sp + 808#64) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v n)) :=
    (km1 808 (by decide) (by decide)).trans hcl.2
  obtain ⟨-, p1, p2⟩ := hpost2
  rw [show V.sp + 936#64 + BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.f0 = V.sp + 944#64 by
    rw [BitVec.add_assoc]; rfl] at p1
  rw [show V.sp + 936#64 + BitVec.ofNat 64 (GenF.Layouts.ResultE.Ok.f0 + 8) = V.sp + 952#64 by
    rw [BitVec.add_assoc]; rfl] at p2
  refine ⟨b, lv', ⟨⟨hF, hm, hn2, h23.trans hC.slotReg, ⟨⟨?_, ?_, ?_⟩, ?_, h26, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, hH3⟩, e824, e808⟩
  -- the point
  · rw [hO.sl_eq]
    refine EVecAtH.keep hpt hW ⟨?_, ?_, ?_⟩ fun c hc x h1 h3 =>
      hO.mw_blk hC.heap (fun a ha => by unfold Z8c at ha; omega) ⟨c, List.mem_append_right _ hc, h1, h3⟩
    · rw [ea]; exact nw _ (by decide) (by decide)
    · rw [ea]; exact nw _ (by decide) (by decide)
    · rw [ea]; exact nw _ (by decide) (by decide)
  · rw [hO.sl_eq, kw 832 (by decide) (by decide)]; exact hpc
  · rw [hO.sl_eq, hO.sl_eq, kw 192 (by decide) (by decide), kw 840 (by decide) (by decide)]; exact hpc0
  · rw [h20, hO.sl_eq, kw 840 (by decide) (by decide)]
  · rw [h24, h27]; exact h2427
  · rw [h21, h21', hO.sl_eq, kw 88 (by decide) (by decide)]
  -- the zip
  · rw [hO.sl_eq, kw 1048 (by decide) (by decide)]; exact z0
  · rw [hO.sl_eq, kw 1056 (by decide) (by decide)]; exact z1
  · rw [hO.sl_eq, kw 1064 (by decide) (by decide)]; exact z2
  · rw [hO.sl_eq, kw 1072 (by decide) (by decide)]; exact z3
  · rw [hO.sl_eq, kw 1080 (by decide) (by decide)]; exact z4
  · rw [hO.sl_eq, kw 1088 (by decide) (by decide)]; exact z5
  · rw [hO.sl_eq, kw 1096 (by decide) (by decide)]; exact z6
  · rw [hO.sl_eq, kw 1104 (by decide) (by decide)]; exact z7
  · rw [hO.sl_eq, kw 1112 (by decide) (by decide)]; exact z8
  · rw [hO.sl_eq, kw 1120 (by decide) (by decide)]; exact z9
  -- the clone, moved to `sp + 0x378`
  · rw [hO.sl_eq]
    refine evec_move hev (fun o ho h8o => ?_) fun y ⟨c, hc, hm'⟩ => hf3 y fun h => ?_
    · have e0 : (m8c m1 m2 V.sp).getMem (V.sp + 888#64) = m1.getMem (V.sp + 912#64) := by
        unfold m8c
        rw [MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
      have e1 : (m8c m1 m2 V.sp).getMem (V.sp + 896#64) = m1.getMem (V.sp + 920#64) := by
        unfold m8c
        rw [MachineState.getMem_setMem_ne (hO.sl_ne (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
      have e2 : (m8c m1 m2 V.sp).getMem (V.sp + 904#64) = m1.getMem (V.sp + 928#64) := by
        unfold m8c; rw [MachineState.getMem_setMem_eq]
      rw [ea, ea]
      obtain rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 := by omega
      · exact e0
      · exact e1
      · exact e2
    · rw [List.mem_singleton] at hc
      subst hc
      simp only [Hole.Mem, Hole.stop] at hm'
      omega
  -- the registers
  · rw [h9]; exact hi1
  · rw [h19, h18, p1, p2]
  · rw [h8]; exact e824
  -- the transcript
  · exact hO.tr_ws (fun a ha => by unfold Z8c at ha; omega)
      (fun a ha => by unfold Z8c at ha; simp only [GenF.Layouts.Transcript.byteSize]; omega) hC.transcript hW
      (heapAt_sub hC.heap)
  -- the claims
  · refine claims_keep8 hC.claims.1 ?_ ?_ ?_ hB.left.right
    · rw [hO.sl_eq]; exact kw 808 (by decide) (by decide)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact kw 816 (by decide) (by decide)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact kw 824 (by decide) (by decide)
  · rw [hO.sl_eq, kw 808 (by decide) (by decide)]; exact hcl.2

-- The symbolic run with the clone's and the evaluation's calls, and the clone's preconditions.
set_option maxHeartbeats 580000 in
set_option rv_sym.heap true in
/-- **Labels 756 to 783**: from `C8` at claim `n`, the clone and the evaluation, to `S784c` or `S807c`. -/
theorem seg8cA (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C8 lv r M v k n bQ)
    (k784 : ∀ b lv' r' M', S784c V v k n bQ b lv' r' M' → At V 1568 r' M')
    (k807 : ∀ b lv' r' M', S807c V v k n bQ b lv' r' M' → At V 1614 r' M') : At V 1512 r M := by
  have hfr := hC.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hly := V.env.layout
  have hsl := V.env.stat_le_stack
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  obtain ⟨nC, hcc, hnC⟩ := hO.callees.clone
  obtain ⟨nE, hec, hnE⟩ := hO.callees.mleK
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  obtain ⟨τ, hτ, hbud⟩ := hC.heap.budget
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hm := hC.model
  have hvc := hm.c.g.b.a.vc_le8 hm.m0
  have hv0 := hm.vars
  have hlp : (Cut.pubPoint v.m0p.variableCount v.pc).length = v.m0p.variableCount := by simp [Cut.pubPoint]
  have e912 := hO.sl_toNat (o := 912) (by decide)
  obtain ⟨⟨hpt, -, -⟩, h20, h26, h2427, -⟩ := hC.point
  have e840 : Cut.sl V.R0 832 + 8#64 = Cut.sl V.R0 840 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have hEL := elist8c hpt
  rw [e840] at hEL
  -- the point's buffer: one block of `k.bP` at its pointer
  have hpt' := hpt
  unfold EVecAtH PVecAtH at hpt'
  obtain ⟨cap, buf, -, hle, -, -, hbuf, hpre⟩ := hpt'.header
  have ep : Cut.sl V.R0 832 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = Cut.sl V.R0 840 := e840
  rw [ep] at hbuf
  simp only [List.length_map, hlp, GenF.Layouts.E.byteSize] at hle hbuf
  obtain ⟨-, b0, rfl, hba, hbs⟩ := hbuf.resolve_left (by omega)
  have hb0 : b0 ∈ k.bP := hpre.subset (List.mem_singleton_self b0)
  have hb0i := (hC.heap.fresh b0 (List.mem_append_right _ hb0)).2
  unfold InHeapB at hb0i
  have hb0l : b0 ∈ lv := heapAt_mem8 hC.heap (List.mem_append_right _ hb0)
  have hal := le_alignSize (16 * cap)
  -- the evaluation: two values at one point
  have hmle : Model.multilinearEvalRust [Model.eNew (M.getMem (V.sp + 872#64)), Model.eNew (M.getMem (V.sp + 880#64))]
      [Model.ofLimbsW (r .x24, r .x27)] = some (Cut.pubV8 V.pi v.pc n) := by
    obtain ⟨-, -, i2, i3⟩ := hC.item
    rw [hO.sl_eq] at i2 i3
    rw [i2, i3, h2427, Model.ofLimbsW_limbs]
    exact Cut.mle_eq8 V.pi v.pc n
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h20 h26)
  rv_introT hR
  rv_symTH hp stop [1568, 1614] with [hL, hnC, hnE]
    using [hcc (Cut.pubPoint v.m0p.variableCount v.pc) lv [] τ, hec]
  · exact hfr.static
  · rw [hlp]; rfl
  · exact hEL.2
  · refine .inr ⟨by rw [← hba]; exact hb0i.2.2, hWs.heap (by rw [← hba]; omega)
      (by rw [hlp, ← hba]; simp only [GenF.Layouts.E.byteSize]; omega),
      .inl (by rw [hlp, ← hba]; simp only [GenF.Layouts.E.byteSize]; omega)⟩
  · exact .inr (.inr ⟨b0, hb0l, by rw [← hba], by rw [hlp, ← hba, hbs]; simp only [eB, GenF.Layouts.E.byteSize]; omega⟩)
  · exact .inr (.inl ⟨.inr (by rw [e912]; omega), .inr (by rw [e912]; omega)⟩)
  · exact .inr (.inr (by rw [e912, hlp, ← hba]; simp only [eB, GenF.Layouts.E.byteSize]; omega))
  · exact hτ
  · intro fr st r' m' hs hacc
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hs.2 ?_⟩ hacc
    -- Budget note: the clone's `HeapStop` (no `Room` for `alignSize (16 variable_count)` above `τ`) goes to
    -- `¬ Room` for `walkP` above the entry's `τ`, by `Cut.budget_own` at `j = 8` with own `ocPub n n`
    -- (`Cut.ocPub_clone`, `RunC.ocPub_le8` at `k = n + 1 ≤ 2`, `p = n ≤ 3`).
    have ho := hm.c.ocPub_le8 hm.m0 (k := n + 1) (p := n) (by have := hC.idx; omega) (by have := hC.idx; omega)
    rw [Cut.ocPub_clone] at ho
    have hb := Cut.budget_own hbud ho
    have e : (BitVec.ofNat 64 v.m0p.variableCount).toNat = v.m0p.variableCount := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x12, e] at hR ⊢
    simp only [allocP, GenF.Layouts.E.byteSize, show 16 * v.m0p.variableCount ≠ 0 by omega, ↓reduceIte] at hb
    simp only [eB, GenF.Layouts.E.byteSize]
    unfold Room at hR ⊢
    omega
  · exfalso; rw [hmle] at hret2_16; rw [hret2_16.1] at hc_1; exact hc_1 rfl
  · exfalso; rw [hmle] at hret2_16; rw [hret2_16.1] at hc_1; exact hc_1 rfl
  · rw [hmle] at hret2_16
    obtain ⟨b, lv', hT, e824, e808⟩ := t8c_of hO hC hτ hbud hret1_14 hret1_16 hret1_15 hret1_17 hret2_14 hret2_16
      hret2_15 hret2_17 (r' := Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    rw [e824, e808] at hc
    exact k807 _ _ _ _ (hT.s807 hc)
  · rw [hmle] at hret2_16
    obtain ⟨b, lv', hT, e824, e808⟩ := t8c_of hO hC hτ hbud hret1_14 hret1_16 hret1_15 hret1_17 hret2_14 hret2_16
      hret2_15 hret2_17 (r' := Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    rw [e824, e808] at hc
    exact k784 _ _ _ _ (hT.s784 hc)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.t8c_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t8c_of

/-- info: 'Rv64mc.ProofF.Walk.seg8cA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8cA

end Rv64mc.ProofF.Walk
