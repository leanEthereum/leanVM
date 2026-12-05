/-
  Rv64mcFaithful.ProofF.Walk.P10A

  **P10's first segment** (labels 908 to 934): from `C9` where `ring_switch` returned, the ring weight copied to
  `sp + 0x3c0` (913 to 925), `committed(QKECCAK)` read from the layout's placements (918, 926 to 932, its `None`
  to label 1033), `Box::new_uninit` (934), to `S935`.

  ## Main definitions

  * `m10c`, `Cp10`, `S935`

  ## Main results

  * `m10c_frame`, `Fix8.r10`, `keep10`, `s1033_of10`, `box_le10`, `s935_of10`, `seg10A`
-/

import Rv64mcFaithful.ProofF.Walk.P10Keep
import Rv64mcFaithful.ProofF.Walk.P10E

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move ring_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The memory at label 926**: the ring weight's six words at `sp + 0x428` copied to `sp + 0x3c0` (labels 913 to
925, in the code's order). -/
def m10c (M : MachineState) (sp : Word) : MachineState :=
  (((((M.setMem (sp + 992#64) (M.getMem (sp + 1096#64))).setMem (sp + 1000#64) (M.getMem (sp + 1104#64))).setMem
    (sp + 960#64) (M.getMem (sp + 1064#64))).setMem (sp + 968#64) (M.getMem (sp + 1072#64))).setMem
    (sp + 976#64) (M.getMem (sp + 1080#64))).setMem (sp + 984#64) (M.getMem (sp + 1088#64))

/-- The ring weight's copy at `sp + 0x3c0`, the only frame words labels 908 to 934 write. -/
abbrev Cp10 (sp a : Word) : Prop := sp.toNat + 0x3c0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x3f0

/-- **The copy's frame and words**: `m10c` writes `Cp10` alone and holds the ring weight's words at `0x3c0`. -/
theorem m10c_frame (hO : Ok V L need) (M : MachineState) :
    FrameW (Cp10 V.sp) M (m10c M V.sp) ∧ WK M (m10c M V.sp) (Cut.sl V.R0 0x428) (Cut.sl V.R0 0x3c0) 48 := by
  have hs : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  refine ⟨?_, fun o ho h8 => ?_⟩
  · unfold m10c
    refine ((((((FrameW.refl _ M).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_ <;>
      (unfold Cp10; rw [hs _ (by decide)]; omega)
  · rw [hO.sl_eq, hO.sl_eq, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    unfold m10c
    obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
    all_goals simp (disch := exact hO.sl_ne (by decide) (by decide) (of_decide_eq_true rfl)) only [Nat.reduceAdd,
      MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]

/-- **`Fix8` does not read step 7's values.** -/
theorem Fix8.r10 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (rs : E × Model.RingWeightRust) (t : Model.TState) (q : Model.PlacementRust) : Fix8 V (v.r10 rs t q) k r M :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩

/-- **`C9`'s frame, point, claims and transcript kept** by a run within `WS` over the copy's words: `Fix8`, the
frame words outside `Cp10`, the blocks held. -/
theorem keep10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bW lv : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {oc : Nat} {t : Model.TState} {out : Word → Prop} (hF : Fix8 V v k r M)
    (hpt : Cut.PubPt V.R0 M v k.bP) (hcl : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC)
    (htr : Cut.Tr V.env V.pbs V.R0 M t)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) 10 oc)
    (hf : FrameW (WS V lv out) M M') (hout : ∀ a, out a → Cp10 V.sp a) (h2 : r' .x2 = V.sp)
    (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Fix8 V v k r' M' ∧ Cut.PubPt V.R0 M' v k.bP ∧ ColumnClaimsAtH M' (Cut.sl V.R0 0x328) v.claims k.bC ∧
      Cut.Tr V.env V.pbs V.R0 M' t ∧
      (∀ o, o < 0x620 → (o + 8 ≤ 0x3c0 ∨ 0x3f0 ≤ o) → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o)) ∧
      BK M M' (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) := by
  have hfrn := hO.frn
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have ks : ∀ o, o < 0x620 → (o + 8 ≤ 0x3c0 ∨ 0x3f0 ≤ o) →
      M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o h1 h3 => by
    rw [hO.sl_eq]
    refine hf _ (hO.mw_frame (by rw [hO.sl_toNat h1]; omega) fun ho => ?_)
    have := hout _ ho
    unfold Cp10 at this
    rw [hO.sl_toNat h1] at this
    omega
  have bk : BK M M' (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) := fun y hy =>
    hf y (hO.mw_blk hH (fun a ha => (hout a ha).1.trans' (by omega)) hy)
  have bks : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) → BK M M' bs :=
    fun bs hs y ⟨b, hb, hm⟩ => bk y ⟨b, hs b hb, hm⟩
  have wk : ∀ o n, o + n ≤ 0x3c0 → n % 8 = 0 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n :=
    fun o n h1 h8 o' h4 h5 => by
      rw [Rv64mc.ProofF.Layout.addN]; exact ks _ (by omega) (by omega)
  have hmM : ∀ b ∈ k.toM, b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW := fun b hb =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lv := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact heapAt_mem8 hH (hmM b hb)
    · exact heapAt_sub hH b hb
  have hfix := (hO.fix10_keep hF hH hmM hf
    (fun a ha => by have := hout a ha; unfold O10w; omega) hlvp h2 hst hcd).2.2
    (fun a ha => by have := hout a ha; unfold O10; omega)
  obtain ⟨hpe, hp340, hpc0⟩ := hpt
  refine ⟨hfix, ⟨evec_move hpe (wk _ _ (by decide) (by decide)) (bks _ fun b hb =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))),
      by rw [ks 0x340 (by decide) (by decide)]; exact hp340,
      by rw [ks 0xc0 (by decide) (by decide), ks 0x348 (by decide) (by decide)]; exact hpc0⟩,
    claims_keep8 hcl (ks 0x328 (by decide) (by decide)) ?_ ?_ (bks _ fun b hb =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))),
    hO.tr_ws (fun a ha => by have := hout a ha; omega)
      (fun a ha => by have := hout a ha; simp only [GenF.Layouts.Transcript.byteSize]; omega) htr hf
      (heapAt_sub hH), ks, bk⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide) (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide) (by decide)

/-- **`S1033` from `C9`** where `ring_switch` returned and `committed(QKECCAK)` is `None`, at the copy's memory. -/
theorem s1033_of10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r r' : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C9 lv r M v k) (hq : v.l.committed 4 = none) {w : Model.RingWeightRust}
    {bW : List Hole} {t8 : Model.TState} (hRW : RingWeightOwnsH M (Cut.sl V.R0 0x428) w bW)
    (htr : Cut.Tr V.env V.pbs V.R0 M t8)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) 10
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length)))
    (h2 : r' .x2 = V.sp) (h19 : r' .x19 = r .x19) (h22 : r' .x22 = r .x22) (h25 : r' .x25 = r .x25)
    (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) : S1033 V v k bW lv r' (m10c M V.sp) := by
  have hfrn := hO.frn
  obtain ⟨hf, hwk⟩ := m10c_frame hO M
  have hW : ∀ a, Cp10 V.sp a → V.env.stackLimit.toNat ≤ a.toNat := fun a ha => by omega
  have hst : V.env.Static (m10c M V.sp) := by
    exact V.env.static_frameW hC.md.fr.static (m10c_frame hO M).1 fun a ha => by
      have := V.env.layout; have := V.env.stat_le_stack; unfold Cp10 at ha; omega
  have hcd : (m10c M V.sp).code = M.code := by unfold m10c; simp only [MachineState.code_setMem]
  obtain ⟨hfix, hpt, hcl, -, ks, bk⟩ := keep10 hO ⟨hC.md, hC.root, hC.ood⟩ hC.point hC.claims.1 htr hH
    (hf.mono fun a ha => .inr (.inl ha)) (fun a ha => ha) h2 hst hcd
  obtain ⟨c, e19, -, hc, -, hK⟩ := hC.slices
  refine ⟨hfix, hC.model, hC.ringF, hq, hpt, hcl, ⟨c, h19.trans e19, hc, h22 ▸ hK⟩,
    ⟨h2, h25.trans hC.rg.1, ?_, ?_⟩, ⟨w, ring_move hRW hwk fun y hy => bk y ?_⟩, _, heapAt_stk hH hf hW⟩
  · rw [h26, hC.rg.2.1, ks 0x50 (by decide) (by decide)]
  · rw [h27, hC.rg.2.2, ks 0x48 (by decide) (by decide)]
  · obtain ⟨b, hb, hm⟩ := hy; exact ⟨b, List.mem_append_right _ hb, hm⟩

/-- **Label 935**: `Box::new_uninit` returned the block `b` at `a0`; `C9`'s frame, point, claims and slices at the
Model's values past `committed(QKECCAK)` (`RunR`), the ring switch's value in `s5`, `s2`, `QKECCAK`'s placement in
`s0`, `s1`, the ring weight at `sp + 0x3c0` owning `bW`, the transcript at `t8`, the heap holding `b`, charged. -/
structure S935 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bW : List Hole) (b : Hole) (lv : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunR V.bc V.pi V.pf v
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  regs : r .x2 = V.sp ∧ r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE ∧
    (r .x21, r .x18) = Model.limbs v.rs.1 ∧ r .x8 = BitVec.ofNat 64 v.q.variableCount ∧ r .x9 = v.q.index ∧
    v.q.variableCount < 2 ^ 64
  rw : RingWeightOwnsH M (Cut.sl V.R0 0x3c0) v.rs.2 bW
  tr : Cut.Tr V.env V.pbs V.R0 M v.t8
  box : b.addr = (r .x10).toNat ∧ b.size = alignSize GenF.Layouts.StackClaim.byteSize ∧ InHeapB V.env b
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW ++ [b]) 10
    (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
      alignSize GenF.Layouts.StackClaim.byteSize)

/-- **The ring claim's box within `walk`'s own buffers** past `committed(QKECCAK)`: the public phase's charge and
the box's, below `ocOpen`. -/
theorem box_le10 {v : Cut.V} (h : Cut.RunR V.bc V.pi V.pf v) :
    Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) + alignSize 80 ≤
      walkOwnP V.bc V.pi V.pf := by
  have := Cut.ocOpen_le h
  unfold Cut.ocOpen at this
  exact (Nat.le_add_right _ _).trans this

/-- **`S935` from `C9`** where `ring_switch` returned and `committed(QKECCAK)` is `q`, past the copy and
`Box::new_uninit`'s frame and post. -/
theorem s935_of10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C9 lv r M v k) {rt : E} {w : Model.RingWeightRust} {t8 : Model.TState}
    (hs : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 = some ((rt, w), t8))
    {q : Model.PlacementRust} (hq : v.l.committed 4 = some q) {bW : List Hole}
    (hRW : RingWeightOwnsH M (Cut.sl V.R0 0x428) w bW) (hET : EAtH M (Cut.sl V.R0 0x418) (Model.limbs rt))
    (htr : Cut.Tr V.env V.pbs V.R0 M t8)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) 10
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length)))
    {τ : Nat} (hτ : HeapPre V.env.alloc lv [] τ (m10c M V.sp))
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 10 +
      Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length))
    {r1 : Reg → Word} {m1 : MachineState} {g' : LHeap} {lv' : List Hole}
    (hf1 : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp fun _ => False) (m10c M V.sp) m1)
    (hst : V.env.Static m1) (hcd : m1.code = M.code) (hA' : AllocAt V.env.alloc m1 g' lv')
    (hPR : PostRel lv [] τ (alignSize 80) lv')
    {rb : Reg → Word} (hpost : ∃ b : Hole, lv'.Perm (b :: lv) ∧ b ∉ lv ∧ b.addr = (rb .x10).toNat ∧
      b.size = alignSize 80 ∧ InHeapB V.env b) (h10 : r1 .x10 = rb .x10)
    (h2 : r1 .x2 = V.sp) (h8 : r1 .x8 = BitVec.ofNat 64 q.variableCount) (h9 : r1 .x9 = q.index)
    (hqv : q.variableCount < 2 ^ 64)
    (h18 : r1 .x18 = M.getMem (V.sp + 1056#64)) (h21 : r1 .x21 = M.getMem (V.sp + 1048#64))
    (h19 : r1 .x19 = r .x19) (h22 : r1 .x22 = r .x22) (h23 : r1 .x23 = r .x23) (h24 : r1 .x24 = r .x24)
    (hK : ∀ v k bW b lv r M, S935 V v k bW b lv r M → At V 1870 r M) : At V 1870 r1 m1 := by
  have hfrn := hO.frn
  obtain ⟨hf, hwk⟩ := m10c_frame hO M
  have hW : ∀ a, Cp10 V.sp a → V.env.stackLimit.toNat ≤ a.toNat := fun a ha => by omega
  have hf' : FrameW (WS V lv (Cp10 V.sp)) M m1 :=
    ws8_mw (hf.mono fun a ha => .inr (.inl ha)) hf1 (le_refl _) (fun a ha => ha.elim) fun b hb => hb
  have hH6 := heapAt_stk hH hf hW
  obtain ⟨hfix, hpt, hcl, htr', ks, bk⟩ := keep10 hO ⟨hC.md, hC.root, hC.ood⟩ hC.point hC.claims.1 htr hH hf'
    (fun a ha => ha) h2 hst hcd
  obtain ⟨b, hperm, hnew, hba, hbs, hbi⟩ := hpost
  have hR := hC.model.runR10 hC.ringF hs hq
  have ho : Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) + alignSize 80 ≤
      walkOwnP V.bc V.pi V.pf := box_le10 (v := v.r10 (rt, w) t8 q) hR
  have hh := heapAt_own8 hH6 hτ hbud hA' hPR (bufs := [b]) hperm
    (fun b' hb' => by rw [List.mem_singleton.1 hb']; exact hnew) ho
  obtain ⟨c, e19, hlen, hc, -, hKb⟩ := hC.slices
  have hm1 : ∀ o, o < 0x620 → (o + 8 ≤ 0x3c0 ∨ 0x3f0 ≤ o) → m1.getMem (V.sp + BitVec.ofNat 64 o) =
      M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 => by
    have := ks o h1 h3; rwa [hO.sl_eq] at this
  refine hK _ _ _ b _ _ _ ⟨hfix.r10 _ _ _, hR, hpt, hcl, ⟨c, h19.trans e19, hlen, hc, h22 ▸ hKb⟩,
    ⟨h2, h23.trans hC.pos.1, h24.trans hC.pos.2, ?_, h8, h9, hqv⟩, ?_, htr', ⟨hba.trans (by rw [h10]), hbs, hbi⟩,
    hh⟩
  · obtain ⟨e0, e8⟩ := hET
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e0 e8
    have e0' : M.getMem (V.sp + 1048#64) = (Model.limbs rt).1 := by rw [← hO.sl_eq]; exact e0
    have e8' : M.getMem (V.sp + 1056#64) = (Model.limbs rt).2 := by
      rw [show V.sp + 1056#64 = Cut.sl V.R0 0x418 + 8#64 by rw [hO.sl_eq, BitVec.add_assoc]; rfl]; exact e8
    show (r1 .x21, r1 .x18) = Model.limbs rt
    rw [h21, h18, e0', e8']
  · refine ring_move hRW (fun o ho h8 => ?_) fun y hy => bk y ?_
    · rw [← hwk o ho h8]
      refine hf1 _ (hO.mw_frame ?_ fun h => h)
      rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hO.sl_toNat (by omega)]; omega
    · obtain ⟨b, hb, hm⟩ := hy; exact ⟨b, List.mem_append_right _ hb, hm⟩

set_option rv_sym.heap true in
/-- **Labels 908 to 934**: from `C9` where `ring_switch` returned, the ring weight copied, `committed(QKECCAK)`
read (its `None` to label 1033 and `E1053`), `Box::new_uninit`, to `S935`. -/
theorem seg10A (hO : Ok V L need) (hE : KE1053 V)
    (hK : ∀ v k bW b lv r M, S935 V v k bW b lv r M → At V 1870 r M) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hC : V.on Cut.C9 lv r M v k) {rt : E} {w : Model.RingWeightRust}
    {t8 : Model.TState} (hs : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 = some ((rt, w), t8)) :
    At V 1816 r M := by
  have hres := hC.result
  rw [hs] at hres
  obtain ⟨htag, hET, bW, hRW, htr, hH⟩ := hres
  have hfr := hC.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nB, hbox, hnB⟩ := hO.callees.box
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  obtain ⟨τ, hτ, hbud⟩ := hH.budget
  have e1064 : M.getMem (V.sp + 1064#64) ≠ 18446744073709551615#64 := by
    have := htag; rw [hO.sl_eq] at this; exact this
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hC.md.layout; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  have hLm : ∀ b ∈ k.bL, InHeapB V.env b := fun b hb => (hH.fresh b (by simp [Cut.Bk.toM, Cut.Bk.toB, hb])).2
  obtain ⟨hz, hnz⟩ := plc10 hWsp hLA hLm (pa := V.sp + 1360#64) (by rw [BitVec.add_assoc]; rfl)
  have e16 : V.sp + 1360#64 + 16#64 = V.sp + 1376#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : V.sp + 1360#64 + 8#64 = V.sp + 1368#64 := by rw [BitVec.add_assoc]; rfl
  rw [e16] at hz; rw [e16, e8] at hnz
  have hly := V.env.layout
  have hge : 5#64 ≤ M.getMem (V.sp + 1376#64) → ¬ (M.getMem (V.sp + 1376#64)).toNat < 5 := fun h => by
    rw [BitVec.le_def] at h; simp only [BitVec.toNat_ofNat] at h; omega
  have hlt : M.getMem (V.sp + 1376#64) < 5#64 → (M.getMem (V.sp + 1376#64)).toNat < 5 := fun h => by
    rw [BitVec.lt_def] at h; simpa using h
  have ha : ∀ (h5 : 5#64 ≤ M.getMem (V.sp + 1376#64)) (o : Nat), o ≤ 120 →
      (M.getMem (V.sp + 1368#64) + BitVec.ofNat 64 o).toNat = (M.getMem (V.sp + 1368#64)).toNat + o :=
    fun h5 o ho => toNat_add_ofNat (by have := (hnz (hge h5)).2.1; omega)
  obtain ⟨hf6, -⟩ := m10c_frame hO M
  have hkh : ∀ y : Word, y.toNat < V.sp.toNat + 0x3c0 → (m10c M V.sp).getMem y = M.getMem y :=
    fun y hy => hf6 y fun h => by unfold Cp10 at h; omega
  unfold m10c at hkh
  have hW6 : ∀ a, Cp10 V.sp a → V.env.stackLimit.toNat ≤ a.toNat := fun a ha => by omega
  have hsq : ∀ (h5 : 5#64 ≤ M.getMem (V.sp + 1376#64)),
      ¬ (M.getMem (M.getMem (V.sp + 1368#64) + 96#64) &&& 1#64 = 0#64) → ∃ q, v.l.committed 4 = some q :=
    fun h5 hc => by
      rcases h : v.l.committed 4 with _ | q
      · exact absurd ((hnz (hge h5)).2.2.2.1.2 h) hc
      · exact ⟨q, rfl⟩
  -- the facts only the closers read wait here, out of the executor's context
  have stash : True → _ := fun _ => And.intro hC (And.intro hET (And.intro hRW (And.intro htr (And.intro hH
    (And.intro hbud (And.intro hτ (And.intro hf6 hW6)))))))
  clear hC hET hRW htr hH hbud hf6 hW6 hLA hLm htag
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [2066, 1870, 2106] with [hL, hnB, e1064] using [hbox lv [] τ]
  all_goals obtain ⟨hC, hET, hRW, htr, hH, hbud, hτ, hf6, hW6⟩ := stash trivial
  all_goals try exact absurd hc e1064
  · -- 926: fewer than five placements
    exact seg10Q hO hE (s1033_of10 hO hC (hz (hlt hc)) hRW htr hH (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
  · have := (hnz (hge hc)).1; rw [inWindow_iff] at this ⊢; rw [ha hc 96 (by decide)]; omega
  · rw [ha hc 96 (by decide)]; have := (hnz (hge hc)).2.2.1; omega
  · -- 930: placement `4`'s tag clear
    rw [hkh _ (by rw [ha hc_2 96 (by decide)]; have := (hnz (hge hc_2)).2.1; omega)] at hc
    exact seg10Q hO hE (s1033_of10 hO hC ((hnz (hge hc_2)).2.2.2.1.1 hc) hRW htr hH (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..))
  · have := (hnz (hge hc_2)).1; rw [inWindow_iff] at this ⊢; rw [ha hc_2 104 (by decide)]; omega
  · rw [ha hc_2 104 (by decide)]; have := (hnz (hge hc_2)).2.2.1; omega
  · have := (hnz (hge hc_2)).1; rw [inWindow_iff] at this ⊢; rw [ha hc_2 112 (by decide)]; omega
  · rw [ha hc_2 112 (by decide)]; have := (hnz (hge hc_2)).2.2.1; omega
  · exact V.env.static_frameW hC.md.fr.static hf6 fun a ha => by
      unfold Cp10 at ha; have := V.env.stat_le_stack; omega
  · obtain ⟨g, hA, -, hgτ⟩ := hτ
    exact ⟨g, alloc_stk5 hA hf6 hW6, fun b hb => by simp at hb, hgτ⟩
  all_goals rw [hkh _ (by rw [ha hc_2 96 (by decide)]; have := (hnz (hge hc_2)).2.1; omega)] at hc
  all_goals obtain ⟨q, hq⟩ := hsq hc_2 hc
  · -- Budget note: the box's `HeapStop` (no `Room` for its `alignSize 80` bytes above `τ`) is `¬ Room` for `walkP`
    -- above the entry's `τ`, by `Cut.budget_own` at `j = 10` with own `ocPub` and the box (`box_le10`).
    have ho : Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) + alignSize 80 ≤
        walkOwnP V.bc V.pi V.pf := box_le10 (v := v.r10 (rt, w) t8 q) (hC.model.runR10 hC.ringF hs hq)
    have hb := Cut.budget_own hbud ho
    rintro fr st r' m' ⟨h10, hnr⟩ hacc
    exact hO.hstop fr st r' m' ⟨h10, .inl fun hR' => hnr (by unfold Room at hR' ⊢; simp only [boxB]; omega)⟩ hacc
  · have hopt := (hnz (hge hc_2)).2.2.2.2
    rw [hq] at hopt
    obtain ⟨-, hqv, hvw, hix⟩ := hopt
    simp only [GenF.Layouts.OptionPlacement.Some.f0, GenF.Layouts.Placement.variables,
      GenF.Layouts.Placement.index, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at hvw hix
    obtain ⟨g, hA, -, hgτ⟩ := hτ
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    have hb104 : (M.getMem (V.sp + 1368#64) + 104#64).toNat < V.sp.toNat + 0x3c0 := by
      rw [ha hc_2 104 (by decide)]; have := (hnz (hge hc_2)).2.1; omega
    have hb112 : (M.getMem (V.sp + 1368#64) + 112#64).toNat < V.sp.toNat + 0x3c0 := by
      rw [ha hc_2 112 (by decide)]; have := (hnz (hge hc_2)).2.1; omega
    refine s935_of10 hO hC hs hq hRW hET htr hH ⟨g, alloc_stk5 hA hf6 hW6, fun b hb => by simp at hb, hgτ⟩ hbud
      hret1_14 hret1_15 (hret1_17.trans (by simp only [MachineState.code_setMem])) hA' hPR hpost
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x2 ..)
      (by rw [Tactic.rf_get_x8, hkh _ hb104]; exact hvw) (by rw [Tactic.rf_get_x9, hkh _ hb112]; exact hix)
      hqv (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) hK

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.m10c_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.m10c_frame

/-- info: 'Rv64mc.ProofF.Walk.Fix8.r10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Fix8.r10

/-- info: 'Rv64mc.ProofF.Walk.keep10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.keep10

/-- info: 'Rv64mc.ProofF.Walk.s1033_of10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.s1033_of10

/-- info: 'Rv64mc.ProofF.Walk.box_le10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.box_le10

/-- info: 'Rv64mc.ProofF.Walk.s935_of10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.s935_of10

/-- info: 'Rv64mc.ProofF.Walk.seg10A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10A

end Rv64mc.ProofF.Walk
