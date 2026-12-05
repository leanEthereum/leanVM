/-
  Rv64mcFaithful.ProofF.Walk.P8TA

  **P8's first segment** (labels 709 to 724): from `CT`, `sample` (711), `committed(0)` read from the layout's
  placements (713 to 720, its `None` to label 811), `from_elem(0, variable_count)` (724) into `sp + 0x340`, to
  `S725`.

  ## Main definitions

  * `S725`, `S811`
  * `Sp8`

  ## Main results

  * `s811_of8`, `seg8A`
-/

import Rv64mcFaithful.ProofF.Walk.P8Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 725**: `from_elem` returned; `CT`'s frame and claims, the challenge sampled (`v.pc`, `v.t6`),
`MEMORY_0`'s placement `v.m0p`, the public claims the Model's, the zero point at `sp + 0x340` owning `k.bP`, its
charge (`ocPub` at `0`, `0`). -/
structure S725 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunC V.bc V.pi V.pf v
  sample : Model.TM.sample.run v.t5 = some (v.pc, v.t6)
  m0 : v.l.committed 0 = some v.m0p
  pcs : v.pcs = [0, 1].filterMap (Cut.pubClaim V.pi v.pc (Cut.pubPoint v.m0p.variableCount v.pc))
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (v.bus.claims ++ Model.tableClaimsRust v.evs) k.bC ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (Cut.capT v.bus v.evs)
  regs : r .x23 = V.R0 .x10 ∧ (r .x24, r .x27) = Model.limbs v.pc
  point : EVecAtH M (Cut.sl V.R0 0x340) (List.replicate v.m0p.variableCount (0#64, 0#64)) k.bP ∧
    M.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 v.m0p.variableCount
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t6
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP) 8
    (Cut.ocPub v.bus v.evs v.m0p.variableCount 0 0)

/-- **Label 811**: `committed(0)` is `None`; `CT`'s frame, claims and heap. -/
structure S811 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunC V.bc V.pi V.pf v
  none : v.l.committed 0 = none
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (v.bus.claims ++ Model.tableClaimsRust v.evs) k.bC
  slotReg : r .x23 = V.R0 .x10
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC) 8
    (Cut.ocTables v.bus v.evs v.evs.length 0)

/-- The sponge's words, `sample`'s writes. -/
abbrev Sp8 (V : Ent) (a : Word) : Prop :=
  (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Sponge.byteSize

/-- **`S811` from `CT`** past `sample`, whose writes are the stack below `sp` and the sponge. -/
theorem s811_of8 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (hC : V.on Cut.CT lv r M v k) (hn : v.l.committed 0 = none)
    (hf : FrameW (StackW V.env V.sp (Sp8 V)) M M') (h2 : r' .x2 = V.sp) (h23 : r' .x23 = V.R0 .x10)
    (hst : V.env.Static M') (hcd : M'.code = M.code) : S811 V v k lv r' M' := by
  have hfrn := hO.frn
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have hW : ∀ a, StackW V.env V.sp (Sp8 V) a → V.env.stackLimit.toNat ≤ a.toNat := fun a ha => by
    rcases ha with ha | ha
    · exact ha.1
    · unfold Sp8 at ha; rw [e248] at ha; omega
  have hwf : FrameW (WS V lv (Sp8 V)) M M' := ws8_stk (FrameW.refl _ M) hf (le_refl _) fun a ha => ha
  have hB := bk_stk hC.heap hf hW
  have hks : ∀ o, o < 248 ∨ (576 ≤ o ∧ o < 0x620) →
      M'.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho => hf _ fun h => by
    have := hO.sl_toNat (o := o) (by omega)
    unfold StackW Sp8 at h; rw [e248] at h; simp only [GenF.Layouts.Sponge.byteSize] at h; omega
  refine ⟨hO.fix8_keep ⟨hC.md, hC.root, hC.ood⟩ hC.heap (fun b hb => List.mem_append_left _ hb) hwf
    (fun a ha => ?_) (fun b hb => ?_) h2 hst hcd, hC.model, hn,
    claims_keep8 hC.claims.1 ?_ ?_ ?_ fun y ⟨b, hb, hm⟩ => hB y ⟨b, List.mem_append_right _ hb, hm⟩,
    h23, heapAt_stk hC.heap hf hW⟩
  · unfold O8; unfold Sp8 at ha; obtain ⟨h1, h2⟩ := ha; simp only [GenF.Layouts.Sponge.byteSize] at h2
    rw [e248] at h1 h2; omega
  · rcases List.mem_append.1 hb with hb | hb
    · exact heapAt_mem8 hC.heap (List.mem_append_left _ hb)
    · exact heapAt_sub hC.heap b hb
  · rw [hO.sl_eq]; exact hks 0x328 (by omega)
  · rw [hO.sl_eq, BitVec.add_assoc]; exact hks 0x330 (by omega)
  · rw [hO.sl_eq, BitVec.add_assoc]; exact hks 0x338 (by omega)

set_option rv_sym.heap true in
/-- **Labels 709 to 724**: `sample`, `committed(0)`, `from_elem`, to `S725`; `committed(0)`'s `None` to `S811`. -/
theorem seg8A (hO : Ok V L need) (hK : ∀ v k lv r M, S725 V v k lv r M → At V 1450 r M)
    (hE : ∀ v k lv r M, S811 V v k lv r M → At V 1622 r M) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hC : V.on Cut.CT lv r M v k) : At V 1418 r M := by
  have hfr := hC.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hly := V.env.layout
  have hsl := V.env.stat_le_stack
  obtain ⟨nS, hsc, hnS⟩ := hO.callees.sample
  obtain ⟨nF, hfc, hnF⟩ := hO.callees.fromElem
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  obtain ⟨τ, hτ, hbud⟩ := hC.heap.budget
  have hτ0 := hτ
  obtain ⟨g, hA, hown0, hgτ⟩ := hτ0
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e832 := hO.sl_toNat (o := 832) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htA : TranscriptAtH V.env M (V.sp + 248#64) v.t5 V.pbs := etA ▸ hC.transcript.at_
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hC.md.layout; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  have hLm : ∀ b ∈ k.bL, InHeapB V.env b := fun b hb => (hC.heap.fresh b (by simp [Cut.Bk.toM, Cut.Bk.toB, hb])).2
  obtain ⟨hz, hnz⟩ := plc8 hWsp hLA hLm (pa := V.sp + 1360#64) (by rw [BitVec.add_assoc]; rfl)
  have e16 : V.sp + 1360#64 + 16#64 = V.sp + 1376#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : V.sp + 1360#64 + 8#64 = V.sp + 1368#64 := by rw [BitVec.add_assoc]; rfl
  rw [e16] at hz; rw [e16, e8] at hnz
  have hsome : M.getMem (V.sp + 1376#64) ≠ 0#64 → ¬ (M.getMem (M.getMem (V.sp + 1368#64)) &&& 1#64 = 0#64) →
      ∃ m0, v.l.committed 0 = some m0 ∧
        M.getMem (M.getMem (V.sp + 1368#64) + 8#64) = BitVec.ofNat 64 m0.variableCount := fun h1 h2 => by
    obtain ⟨-, -, -, hiff, hopt⟩ := hnz h1
    rcases hcm : v.l.committed 0 with _ | m0
    · exact absurd (hiff.2 hcm) h2
    · rw [hcm] at hopt
      obtain ⟨-, -, hvw, -⟩ := hopt
      exact ⟨m0, rfl, by simpa [GenF.Layouts.OptionPlacement.Some.f0, GenF.Layouts.Placement.variables] using hvw⟩
  have h8 : ∀ (h1 : M.getMem (V.sp + 1376#64) ≠ 0#64),
      (M.getMem (V.sp + 1368#64) + 8#64).toNat = (M.getMem (V.sp + 1368#64)).toNat + 8 := fun h1 =>
    toNat_add_ofNat (k := 8) (by have := (hnz h1).2.1; omega)
  unfold At Layout.Frame.At
  have hR := And.intro h2 hC.slotReg
  rv_introT hR
  rv_symTH hp stop [1450, 1622] with [hL, hnS, hnF] using [hsc v.t5.sponge, hfc lv [] τ]
  all_goals try (have hk1 : ∀ y : Word, y.toNat < V.env.stackLimit.toNat → m1.getMem y = M.getMem y :=
    fun y hy => hret1_14 y fun h => by unfold StackW at h; rw [e248] at h; omega)
  · exact hfr.static
  · simpa using htA.sponge
  · exact hE v k lv _ m1 (s811_of8 hO hC (hz hc) hret1_14 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) hret1_15
      hret1_19)
  · have := (hnz hc).1; rw [inWindow_iff] at this ⊢; omega
  · exact (hnz hc).2.2.1
  · rw [hk1 _ (by have := (hnz hc_1).2.1; omega)] at hc
    exact hE v k lv _ m1 (s811_of8 hO hC ((hnz hc_1).2.2.2.1.1 hc) hret1_14 (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x23 ..) hret1_15 hret1_19)
  · have := (hnz hc_1).1; rw [inWindow_iff] at this ⊢; rw [h8 hc_1]; omega
  · have := (hnz hc_1).2.2.1; rw [h8 hc_1]; omega
  · exact .inr (.inl ⟨.inr (by rw [e832]; omega), .inr (by rw [e832]; omega)⟩)
  · rw [hk1 _ (by have := (hnz hc_1).2.1; omega)] at hc
    obtain ⟨m0, hm, hv⟩ := hsome hc_1 hc
    have hvc := hC.model.g.b.a.vc_le8 hm
    rw [hk1 _ (by have := (hnz hc_1).2.1; rw [h8 hc_1]; omega), hv]
    simp only [eB, GenF.Layouts.E.byteSize, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · exact ⟨g, alloc_stk5 (V := V) hA hret1_14 (fun a ha => by
      rcases ha with ha | ha
      · exact ha.1
      · rw [e248] at ha; omega), hown0, hgτ⟩
  · intro fr st r' m' hs hacc
    rw [hk1 _ (by have := (hnz hc_1).2.1; omega)] at hc
    obtain ⟨m0, hm, hv⟩ := hsome hc_1 hc
    have hvc := hC.model.g.b.a.vc_le8 hm
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x11] at hs
    rw [hk1 _ (by have := (hnz hc_1).2.1; rw [h8 hc_1]; omega), hv] at hs
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hs.2 ?_⟩ hacc
    -- Budget note: `from_elem`'s `HeapStop` (no `Room` for the public point's `allocP (16 variable_count)` above
    -- `τ`) goes to `¬ Room` for `walkP` above the entry's `τ`, by `Cut.budget_own` at `j = 8` with own
    -- `ocTables` (`ocPub_zero`, `RunC.ocPub_le8`).
    have ho := hC.model.ocPub_le8 hm (k := 0) (p := 0) (by omega) (by omega)
    rw [Cut.ocPub_zero] at ho
    have hb := Cut.budget_own hbud ho
    have e : (BitVec.ofNat 64 m0.variableCount).toNat = m0.variableCount := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e, show eB = GenF.Layouts.E.byteSize from rfl]
    unfold Room at hR ⊢
    omega
  · rw [hk1 _ (by have := (hnz hc_1).2.1; omega)] at hc
    obtain ⟨m0, hm, hv⟩ := hsome hc_1 hc
    have hvc := hC.model.g.b.a.vc_le8 hm
    have hv1 : m1.getMem (M.getMem (V.sp + 1368#64) + 8#64) = BitVec.ofNat 64 m0.variableCount := by
      rw [hk1 _ (by have := (hnz hc_1).2.1; rw [h8 hc_1]; omega), hv]
    have e : (BitVec.ofNat 64 m0.variableCount).toNat = m0.variableCount := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨g', lv', hA', hPR, ⟨bufs, hperm, hnew, hvec⟩, hcap⟩ := hret2_16
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hv1, e] at hPR hvec hcap
    have hcap' : m2.getMem (V.sp + 832#64) = BitVec.ofNat 64 m0.variableCount := by
      simpa [GenF.Layouts.Vec.cap] using hcap
    have hf2 : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp
        (fun a => (V.sp + 832#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 832#64).toNat + vecB)) m1 m2 := hret2_14
    have hWS : ∀ a, StackW V.env V.sp (Sp8 V) a → V.env.stackLimit.toNat ≤ a.toNat := fun a ha => by
      rcases ha with ha | ha
      · exact ha.1
      · unfold Sp8 at ha; rw [e248] at ha; omega
    have hH1 := heapAt_stk hC.heap hret1_14 hWS
    have hτ1 : HeapPre V.env.alloc lv [] τ m1 := ⟨g, alloc_stk5 (V := V) hA hret1_14 hWS, hown0, hgτ⟩
    have hW : FrameW (WS V lv (O8 V.sp)) M m2 :=
      ws8_mw (ws8_stk (FrameW.refl _ M) hret1_14 (le_refl _) fun a ha => by
          unfold O8; obtain ⟨h1, h2⟩ := ha; simp only [GenF.Layouts.Sponge.byteSize] at h2; rw [e248] at h1 h2
          omega)
        hf2 (le_refl _) (fun a ha => by
          unfold O8; obtain ⟨h1, h2⟩ := ha; simp only [vecB, GenF.Layouts.Vec.byteSize] at h2
          rw [e832] at h1 h2; omega) fun b hb => hb
    have hcd : m2.code = M.code := hret2_17.trans hret1_19
    have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lv := fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact heapAt_mem8 hC.heap (List.mem_append_left _ hb)
      · exact heapAt_sub hC.heap b hb
    have hk2 : ∀ o, o < 0x620 → (o < 248 ∨ 576 ≤ o) → (o < 832 ∨ 856 ≤ o) →
        m2.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h2 h3 => by
      have := hO.sl_toNat (o := o) h1
      rw [hf2 _ (hO.mw_frame (by omega) fun h => by simp only [vecB, GenF.Layouts.Vec.byteSize] at h; omega)]
      exact hret1_14 _ fun h => by unfold StackW at h; simp only [GenF.Layouts.Sponge.byteSize] at h; omega
    have hB : BK M m2 (k.toM ++ k.bC) := fun y hy => by
      rw [hf2 y (hO.mw_blk hH1 (fun a ha => by rw [e832] at ha; omega) hy)]
      exact bk_stk hC.heap hret1_14 hWS y hy
    have htr1 : Cut.Tr V.env V.pbs V.R0 m1 { v.t5 with sponge := v.t5.sponge.sample.2 } :=
      hO.tr_sponge5 hC.transcript hret1_14 (fun a ha => by
        rcases ha with ha | ha
        · omega
        · simp only [GenF.Layouts.Sponge.byteSize] at ha; omega) hret1_18
    have htr2 := hO.tr_ws (fun a ha => by simp only [vecB, GenF.Layouts.Vec.byteSize] at ha; omega)
      (fun a ha => by simp only [vecB, GenF.Layouts.Vec.byteSize, GenF.Layouts.Transcript.byteSize] at ha ⊢; omega)
      htr1 hf2 (heapAt_sub hC.heap)
    have ho := hC.model.ocPub_le8 hm (k := 0) (p := 0) (by omega) (by omega)
    rw [Cut.ocPub_zero] at ho
    refine hK (v.pub8 V.pi v.t5.sponge.sample.1 m0 { v.t5 with sponge := v.t5.sponge.sample.2 })
      { k with bP := bufs } lv' _ m2
      ⟨((hO.fix8_keep ⟨hC.md, hC.root, hC.ood⟩ hC.heap (fun b hb => List.mem_append_left _ hb) hW
          (fun a ha => ha) hlvp (Tactic.rf_get_x2 ..) hret2_15 hcd).pub8 _ m0 _).bk8 k.bC bufs,
        hC.model.pub8 V.pi _ m0 _, rfl, hm, rfl,
        ⟨claims_keep8 hC.claims.1 ?_ ?_ ?_ fun y ⟨b, hb, hm⟩ => hB y ⟨b, List.mem_append_right _ hb, hm⟩,
          ?_⟩,
        ⟨Tactic.rf_get_x23 .., rfl⟩,
        ⟨by rw [hO.sl_eq]; exact hvec, by rw [hO.sl_eq]; exact hcap'⟩, htr2, ?_⟩
    · rw [hO.sl_eq]; exact hk2 0x328 (by omega) (by omega) (by omega)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact hk2 0x330 (by omega) (by omega) (by omega)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact hk2 0x338 (by omega) (by omega) (by omega)
    · refine Eq.trans ?_ hC.claims.2
      rw [hO.sl_eq]; exact hk2 0x328 (by omega) (by omega) (by omega)
    · rw [Cut.ocPub_zero]
      exact heapAt_own8 hH1 hτ1 hbud hA' hPR hperm hnew ho

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.s811_of8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s811_of8

/-- info: 'Rv64mc.ProofF.Walk.seg8A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8A

end Rv64mc.ProofF.Walk
