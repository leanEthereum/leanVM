import Rv64mcFaithful.ProofF.Layout.Tables.T18

/-!
# `tables`, part T30: `JUMP`'s operands, `bytecode` and first memory flush (labels 2538 to 2626)

From `CJ3` at label 2538 to `CJ4` at label 2627: two `constant(ZERO)` operands (inlined allocations of a 40-byte
terms' buffer each, `T18.allocZ`), the operands' buffer filled from the frame slots `sp + 0xf0`, `0x4c0`, `0x508` and
the two constants, its header at `sp + 0x508`, `bytecode` on `jF0`, `prod(FP, O_C, 0)` into `sp + 0x460`,
`memory_cols` on `jF1` with `&[V_COND]`.

## Main definitions

* `T30.V1`, `T30.V2`, `T30.V3`: the cuts at labels 2557, 2578, 2602
* `T30.X0`, `T30.X1`: the states before and after the `prod`

## Main results

* in `T30`: `finA`, `finB`, `moveS`, `tailC`, `tailP`, `tailM`, `segA` to `segF`
* `gT30`: `GT30 cT30`
-/

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T30

variable {V : Ent} {L : Link} {need : Nat}

theorem regK_rf {r : Reg → Word} : T27.RegK r r := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **After the first `constant(ZERO)`'s terms' buffer** (label 2557): its pointer in `s8`. -/
def V1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ob c0 c1 c2 z0,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0) r M g lv ∧
    T29.TJ V r M bK bT b3 ∧ FlushesAtH M (sl V.sp 0x120) jF0 bF ∧ OpBuf (r .x22) ob ∧
    FormAtH M (sl V.sp 0xf0) (jOps.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0x4c0) (jOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x508) (jOps.getD 2 {}) c2 ∧ TermBufH M (r .x24) (constantRust 0) z0 ∧
    (r .x24).toNat + 40 ≤ 0x78000000

/-- **`V1` from labels 2538 to 2556's run**: the allocation's facts, the term's words. -/
theorem finA (hO : Ok V L need) {D : Nat} {bK bT b3 bF c0 c1 c2 : List Hole} {ob : Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv)
    (hT : T29.TJ V r M bK bT b3) (hF : FlushesAtH M (sl V.sp 0x120) jF0 bF) (hob : OpBuf (r .x22) ob)
    (h0 : FormAtH M (sl V.sp 0xf0) (jOps.getD 0 {}) c0) (h1 : FormAtH M (sl V.sp 0x4c0) (jOps.getD 1 {}) c1)
    (h2' : FormAtH M (sl V.sp 0x508) (jOps.getD 2 {}) c2) {m1 M' : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1) (hst1 : V.env.Static m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (m1.setMem 2684362760#64 v) M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64) (hcd : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hr : T27.RegK r r') (h22 : r' .x22 = r .x22) (h24 : r' .x24 = Q) :
    V1 V (D + alignSize 40) r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  obtain ⟨hB', hK1, hK2, hTB, h40, -⟩ := T18.allocZ hO hB hf1 hst1 (FrameW.refl _ _) (o2 := 0x460) (n2 := 0)
    (by decide) (by decide) hD hf2 w0 w8 w16 w24 w32 hcd h2
  have hK := T18.kpO_trans hK1 hK2 (by decide) (by decide)
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hoa, hos, h8⟩ := hob
  refine ⟨bK, bT, b3, bF, ob, c0, c1, c2, _, hB',
    hT.keep hK (by decide) (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) hr,
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    ⟨by rw [h22]; exact hoa, hos, by rw [h22]; exact h8⟩,
    hK.form (by decide) (by decide) h0 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) h1 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) h2' (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [h24]; exact hTB, by rw [h24]; exact h40⟩

set_option rv_sym.heap true in
/-- **Labels 2538 to 2556**: the first `constant(ZERO)`'s terms' 40 bytes allocated (halting on `Err`, the part's
stop), its term stored, to `V1`. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 40 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CJ3 D r M g lv)
    (k : ∀ r M g lv, V1 V (D + alignSize 40) r M g lv → At V 5114 r M) : At V 5076 r M := by
  obtain ⟨bK, bT, b3, bF, ob, c0, c1, c2, hB, hAlc, hKe, hF3, hT3, hF, hob, h0, h1, h2'⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA' : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA'
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1128#64).toNat = (V.sp + 1120#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1136#64).toNat = (V.sp + 1120#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [5114] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     rw [show (40#64 : Word).toNat = 40 from rfl]
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1120#64) rfl
    have hD := hN.done (V.sp + 1136#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 1120#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 1120#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have eA : (2684362760#64 : Word).toNat = 0xa0002008 := rfl
  refine k _ _ _ _ (finA hO hB ⟨hAlc, hKe, hF3, hT3⟩ hF hob h0 h1 h2' hret1_14 hret1_15 hD ?_ (by rdZ)
    (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..)
    ⟨(Tactic.rf_get_x8 ..).trans hAlc.2.symm, (Tactic.rf_get_x9 ..).trans hAlc.1.symm, Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩ (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..))
  iterate 5 refine FrameW.setMem ?_ ?_
  · exact FrameW.refl _ _
  all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)

/-- **After the second `constant(ZERO)`'s terms' buffer** (label 2578): its pointer in `a2`, the first's in `s8`,
`a0` the word at `sp + 0x100`, `s9 = 1`. -/
def V2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ob c0 c1 c2 z0 z1,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1) r M g lv ∧
    T29.TJ V r M bK bT b3 ∧ FlushesAtH M (sl V.sp 0x120) jF0 bF ∧ OpBuf (r .x22) ob ∧
    FormAtH M (sl V.sp 0xf0) (jOps.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0x4c0) (jOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x508) (jOps.getD 2 {}) c2 ∧ TermBufH M (r .x24) (constantRust 0) z0 ∧
    (r .x24).toNat + 40 ≤ 0x78000000 ∧ TermBufH M (r .x12) (constantRust 0) z1 ∧
    (r .x12).toNat + 40 ≤ 0x78000000 ∧ r .x10 = M.getMem (sl V.sp 0x100) ∧ r .x25 = 1#64

/-- **`V2` from labels 2557 to 2577's run**: the allocation's facts and the term's words. -/
theorem finB (hO : Ok V L need) {D : Nat} {bK bT b3 bF c0 c1 c2 z0 : List Hole} {ob : Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0) r M g lv)
    (hT : T29.TJ V r M bK bT b3) (hF : FlushesAtH M (sl V.sp 0x120) jF0 bF) (hob : OpBuf (r .x22) ob)
    (h0 : FormAtH M (sl V.sp 0xf0) (jOps.getD 0 {}) c0) (h1 : FormAtH M (sl V.sp 0x4c0) (jOps.getD 1 {}) c1)
    (h2' : FormAtH M (sl V.sp 0x508) (jOps.getD 2 {}) c2) (hz0 : TermBufH M (r .x24) (constantRust 0) z0)
    (hz0' : (r .x24).toNat + 40 ≤ 0x78000000) {m1 M'' M' : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1) (hst1 : V.env.Static m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (m1.setMem 2684362760#64 v) M')
    (hf3 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) M'' M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64) (hcd : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hr : T27.RegK r r') (h22 : r' .x22 = r .x22)
    (h24 : r' .x24 = r .x24) (h12 : r' .x12 = Q) (h10 : r' .x10 = M''.getMem (sl V.sp 0x100))
    (h25 : r' .x25 = 1#64) :
    V2 V (D + alignSize 40) r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  have hfr := hO.fr
  obtain ⟨hB', hK1, hK2, hTB, h40, -⟩ := T18.allocZ hO hB hf1 hst1 (FrameW.refl _ _) (o2 := 0x460) (n2 := 0)
    (by decide) (by decide) hD hf2 w0 w8 w16 w24 w32 hcd h2
  have hK := T18.kpO_trans hK1 hK2 (by decide) (by decide)
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hlo := blk_lo hO hB'.heap.1 (List.mem_cons_self ..)
  simp only at hlo
  have e100 := sl_toNat hO (o := 0x100) (by decide)
  obtain ⟨hoa, hos, h8⟩ := hob
  refine ⟨bK, bT, b3, bF, ob, c0, c1, c2, z0, _, hB',
    hT.keep hK (by decide) (by decide) (fun b hb => hin b (by
      simp only [List.mem_append] at hb ⊢; rcases hb with (h | h) | h <;> simp [h])) hr,
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (by simp [hb])),
    ⟨by rw [h22]; exact hoa, hos, by rw [h22]; exact h8⟩,
    hK.form (by decide) (by decide) h0 (fun b hb => hin b (by simp [hb])),
    hK.form (by decide) (by decide) h1 (fun b hb => hin b (by simp [hb])),
    hK.form (by decide) (by decide) h2' (fun b hb => hin b (by simp [hb])),
    by rw [h24]; exact T7.termBuf_keep hK hz0 (by omega) fun b hb => hin b (by simp [hb]),
    by rw [h24]; exact hz0', by rw [h12]; exact hTB, by rw [h12]; exact h40, ?_, h25⟩
  rw [h10, hf3.getMem fun h => by omega]

set_option rv_sym.heap true in
/-- **Labels 2557 to 2577**: the second `constant(ZERO)`'s terms' 40 bytes allocated (halting on `Err`, the part's
stop), the term stored, to `V2`. -/
theorem segB (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 40 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V1 V D r M g lv)
    (k : ∀ r M g lv, V2 V (D + alignSize 40) r M g lv → At V 5156 r M) : At V 5114 r M := by
  obtain ⟨bK, bT, b3, bF, ob, c0, c1, c2, z0, hB, hT, hF, hob, h0, h1, h2', hz0, hz0'⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA' : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA'
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1128#64).toNat = (V.sp + 1120#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1136#64).toNat = (V.sp + 1120#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hT.1.1 hT.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [5156] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     rw [show (40#64 : Word).toNat = 40 from rfl]
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1120#64) rfl
    have hD := hN.done (V.sp + 1136#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 1120#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 1120#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have eA : (2684362760#64 : Word).toNat = 0xa0002008 := rfl
  refine k _ _ _ _ (finB hO hB hT hF hob h0 h1 h2' hz0 hz0' hret1_14 hret1_15 hD ?_ ?_ (by rdZ) (by rdZ)
    (by rdZ) (by rdZ) (by rdZ) (by simp only [MachineState.code_setMem, hret1_17])
    (Tactic.rf_get_x2 ..) ⟨(Tactic.rf_get_x8 ..).trans hT.1.2.symm, (Tactic.rf_get_x9 ..).trans hT.1.1.symm,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x25 ..))
  · iterate 5 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)
  · iterate 2 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)

/-- **`JUMP`'s operands moved into the buffer** (label 2602): `s4 = 5`, `s9 = 1`. -/
def V3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ob es,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ es.flatten) r M g lv ∧
    T29.TJ V r M bK bT b3 ∧ FlushesAtH M (sl V.sp 0x120) jF0 bF ∧ OpBuf (r .x22) ob ∧ r .x20 = 5#64 ∧
    r .x25 = 1#64 ∧ Layout.ArrH 24 FormAtH M (r .x22) jOps es

/-- **Labels 2578 to 2601's stores**: from `V2` at `M`, the three `Form`s at frame slots and the two constants'
headers over their terms' buffers stored into the buffer's slots (the memory `M1` differing from `M` only in the
buffer), to `V3`. -/
theorem moveS (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V2 V D r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (fun a => (r .x22).toNat ≤ a.toNat ∧ a.toNat < (r .x22).toNat + 0x78) M M1)
    (w00 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 0)) = M.getMem (sl V.sp 0xf0))
    (w08 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 0 + 8)) = M.getMem (sl V.sp 0xf8))
    (w016 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 0 + 16)) = r .x10)
    (w10 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 1)) = M.getMem (sl V.sp 0x4c0))
    (w18 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 1 + 8)) = M.getMem (sl V.sp 0x4c8))
    (w116 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 1 + 16)) = M.getMem (sl V.sp 0x4d0))
    (w20 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 2)) = M.getMem (sl V.sp 0x508))
    (w28 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 2 + 8)) = M.getMem (sl V.sp 0x510))
    (w216 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 2 + 16)) = M.getMem (sl V.sp 0x518))
    (w30 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 3)) = r .x25)
    (w38 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 3 + 8)) = r .x24)
    (w316 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 3 + 16)) = r .x25)
    (w40 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 4)) = r .x25)
    (w48 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 4 + 8)) = r .x12)
    (w416 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * 4 + 16)) = r .x25)
    (hcode : M1.code = M.code) (h2 : r1 .x2 = V.sp) (hr : T27.RegK r r1) (h22 : r1 .x22 = r .x22)
    (h20 : r1 .x20 = 5#64) (h25' : r1 .x25 = r .x25) : V3 V D r1 M1 g lv := by
  obtain ⟨bK, bT, b3, bF, ob, c0, c1, c2, z0, z1, hB, hT, hFl, ⟨hoa, hos, h8⟩, hc0, hc1, hc2, hz0, hz0', hz1,
    hz1', h10, h25⟩ := hC
  have hfr := hO.fr
  have hA := hB.heap.1
  have hp := hB.heap.2.1
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1, b ∈ lv := fun b hb =>
    hp.symm.subset (List.mem_append_left _ hb)
  have hnd : (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1).Nodup :=
    (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  have hob : ob ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 := by simp
  have hobl := hin ob hob
  have hbh := blk_heap hO hA hobl
  have hal := le_alignSize' 0x78
  have hno : ob ∉ bK ++ bT ++ b3 ++ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1) := by
    have : (bK ++ bT ++ b3 ++ bF ++ ob :: (c0 ++ c1 ++ c2 ++ z0 ++ z1)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 this)).1
  have hne : ∀ b, b ∈ bK ++ bT ++ b3 ++ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1) →
      b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 ∧ b ≠ ob := fun b hb =>
    ⟨by
      simp only [List.mem_append] at hb ⊢
      rcases hb with ((((h | h) | h) | h) | ((((h | h) | h) | h) | h)) <;> simp [h], fun he => hno (he ▸ hb)⟩
  have hfo : FrameW (fun a => ob.Mem a.toNat) M M1 :=
    hf.mono fun a ha => by simp only [Hole.Mem, Hole.stop]; omega
  have hB1 := base_storeB hO hB hob hfo hcode h2
  have hK1 : KpO V (bK ++ bT ++ b3 ++ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1)) 0x600 0 M M1 :=
    ⟨fun o' ho' _ => hf _ fun hw => by have := sl_toNat hO ho'; omega, fun c hc y hy => by
      have h' := hne c hc
      have hd := Layout.live_disj hA hobl (hin c h'.1) (Ne.symm h'.2)
      simp only [Disj, Hole.Mem, Hole.stop] at hd hy
      exact hf y (by omega)⟩
  have hkc : ∀ cs, (∀ c ∈ cs, c ∈ c0 ++ c1 ++ c2 ++ z0 ++ z1) → ∀ y, Layout.InBlocks cs y →
      M1.getMem y = M.getMem y := fun cs hcs y ⟨c, hc, hm⟩ =>
    hK1.2 c (List.mem_append_right _ (hcs c hc)) y hm
  have m0 := T24.mv (j := 0) hc0 w00 w08 (w016.trans h10) (hkc c0 fun c hc => by simp [hc])
  have m1 := T24.mv (j := 1) hc1 w10 w18 w116 (hkc c1 fun c hc => by simp [hc])
  have m2 := T24.mv (j := 2) hc2 w20 w28 w216 (hkc c2 fun c hc => by simp [hc])
  have k0 := T7.termBuf_keep hK1 hz0 (by omega) fun b hb => by simp [hb]
  have k1 := T7.termBuf_keep hK1 hz1 (by omega) fun b hb => by simp [hb]
  have e8 : ∀ j, r .x22 + BitVec.ofNat 64 (24 * j) + 8#64 = r .x22 + BitVec.ofNat 64 (24 * j + 8) := fun j => by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN]
  have e16 : ∀ j, r .x22 + BitVec.ofNat 64 (24 * j) + 16#64 = r .x22 + BitVec.ofNat 64 (24 * j + 16) := fun j => by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN]
  have m3 : FormAtH M1 (r .x22 + BitVec.ofNat 64 (24 * 3)) (constantRust 0) z0 :=
    T14.formAtH_of_termBuf k0 (by omega) (w30.trans h25) (by rw [e8]; exact w38)
      (by rw [e16]; exact w316.trans h25)
  have m4 : FormAtH M1 (r .x22 + BitVec.ofNat 64 (24 * 4)) (constantRust 0) z1 :=
    T14.formAtH_of_termBuf k1 (by omega) (w40.trans h25) (by rw [e8]; exact w48)
      (by rw [e16]; exact w416.trans h25)
  have eB : bK ++ bT ++ b3 ++ bF ++ [ob] ++ ([c0] ++ [c1] ++ [c2] ++ [z0] ++ [z1]).flatten =
      bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 := by simp
  refine ⟨bK, bT, b3, bF, ob, [c0] ++ [c1] ++ [c2] ++ [z0] ++ [z1], by rw [eB]; exact hB1,
    hT.keep hK1 (by decide) (by decide) (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) hr,
    hK1.flushes (by decide) (by decide) hFl (fun b hb => by simp [hb]), ⟨by rw [h22]; exact hoa, hos,
    by rw [h22]; exact h8⟩, h20, h25'.trans h25, ?_⟩
  rw [h22]
  exact ((((Layout.ArrH.nil.snoc m0).snoc m1).snoc m2).snoc m3).snoc m4

set_option rv_sym.heap true in
/-- **Labels 2578 to 2601**: `JUMP`'s operands moved into the buffer. -/
theorem segC (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V2 V D r M g lv) (k : ∀ r M g lv, V3 V D r M g lv → At V 5204 r M) : At V 5156 r M := by
  obtain ⟨_, _, _, _, ob, _, _, _, _, _, hB, -, -, ⟨hoa, hos, h8⟩, -⟩ := id hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x78
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x78 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x78 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [5204]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    first | omega | (rw [e22 _ (by decide)]; omega)
  refine k _ _ _ _ (moveS hO hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 ..⟩ (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..))
  t2_mem e22

/-- **After `bytecode`**: the flushes `F` at `sp + 0x120`; `s9 = 1`, `s6 = 4`, `s4 = 5`. -/
def X0 (V : Ent) (F : Flushes) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF) r M g lv ∧
    T29.TJ V r M bK bT b3 ∧ r .x25 = 1#64 ∧ r .x22 = 4#64 ∧ r .x20 = 5#64 ∧ FlushesAtH M (sl V.sp 0x120) F bF

/-- **After the `prod`**: its address `a` at `sp + 0x460`, the epilogue's opcodes, beside `X0`'s facts. -/
def X1 (V : Ent) (F : Flushes) (a : Form) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ba, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ ba) r M g lv ∧
    T29.TJ V r M bK bT b3 ∧ Ops r ∧ FlushesAtH M (sl V.sp 0x120) F bF ∧ FormAtH M (sl V.sp 0x460) a ba

theorem jOps_length : jOps.length = 5 := rfl

/-- **The header `(5, s6, 5)` and `bytecode`**: from `V3` at `M`, the header stored at `sp + 0x508` (the memory
`M2` differing from `M` only in `[0x508, 0x520)`), `bytecode(&mut sp[0x120], CNT_BC, 4, sp[0x508])`, to `X0 jF1`. -/
theorem tailC (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP jF0.push.length jF0.pull.length JumpCol.cntBc 4 jOps ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : V3 V D r M g lv)
    {r1 : Reg → Word} {M2 : MachineState} (hf : FrameW (FW V 0x508 0x520) M M2)
    (hh0 : M2.getMem (sl V.sp 0x508) = r .x20) (hh8 : M2.getMem (sl V.sp 0x510) = r .x22)
    (hh16 : M2.getMem (sl V.sp 0x518) = r .x20) (hcode : M2.code = M.code) (h2 : r1 .x2 = V.sp)
    (hr : T27.RegK r r1) (h20 : r1 .x20 = r .x20) (h25 : r1 .x25 = r .x25) (h22 : r1 .x22 = 4#64)
    (h10 : r1 .x10 = sl V.sp 0x120) (h11 : r1 .x11 = 11#64) (h12 : r1 .x12 = 4#64)
    (h13 : r1 .x13 = sl V.sp 0x508) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.bytecode.idx)
    (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, X0 V jF1 (D + bytecodeP jF0.push.length jF0.pull.length JumpCol.cntBc 4 jOps) r M g lv →
      At V pc' r M) :
    At V pc r1 M2 := by
  subst hpc
  have hO' := hO.toOk
  have hfr := hO'.fr
  obtain ⟨bK, bT, b3, bF, ob, es, hB, hT, hFl, ⟨hoa, hos, h8⟩, h5, h1, hE⟩ := hQ
  have hA := hB.heap.1
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ es.flatten, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hbh := blk_heap hO' hA hobl
  have hal := le_alignSize' 0x78
  have hB2 := base_keep hO' hB hf (by decide) (by decide) hcode h2
  have hK2 : KpO V lv 0x508 24 M M2 :=
    ⟨fun o' ho' hw => fw_out hO' hf ho' (by omega), fun c hc a ha => hf a (fw_blk hO' hA hc a (by
      simp only [Hole.Mem, Hole.stop] at ha; exact ha.2))⟩
  have hT2 := hT.keep hK2 (by decide) (by decide)
    (fun b hb => hin b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))) regK_rf
  have hF2 := hK2.flushes (by decide) (by decide) hFl fun b hb => hin b (by simp [hb])
  have hE2 : Layout.ArrH 24 FormAtH M2 (r .x22) jOps es :=
    Layout.ArrH.keepF hE (by rw [jOps_length]; omega) fun y hy => hf y fun hw => by
      unfold FW at hw
      rcases hy with hy | ⟨b, hb, hm⟩
      · rw [jOps_length] at hy; omega
      · have := blk_heap hO' hA (hin b (by simp [hb])); simp only [Hole.Mem, Hole.stop] at hm; omega
  have hV : FormsAtH M2 (sl V.sp 0x508) jOps ([ob] ++ es.flatten) := by
    refine Layout.VecAtH.of_arr (cap := 5) ?_ ?_ ?_ (by rw [jOps_length]) (by decide)
      (by simp only [GenF.Layouts.Form.byteSize]; omega) (.inr ⟨by decide, ob, rfl, hoa, by rw [hos]; rfl⟩) hE2
    · rw [sl, Layout.addN]; exact hh0.trans h5
    · rw [sl, Layout.addN]; exact hh8
    · rw [sl, Layout.addN, jOps_length]; exact hh16.trans h5
  refine bytecode_call hO hP hS hB2 (Bo := bK ++ bT ++ b3) (List.Perm.of_eq (by simp)) hi hc (o := 0x120)
    (ov := 0x508) (by decide) (by decide) (by decide) (by decide) (by decide) h10 (by rw [h11]; rfl)
    (by rw [h12]; rfl) h13 hF2 hV fun r' M' g' lv' bs hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, a22, -, -, a25, -, -⟩ := id habi
  exact k r' M' g' lv' ⟨bK, bT, b3, bs, hB', hT2.keep hK (by decide) (by decide) (fun b hb => hb)
    (hr.trans (T27.RegK.of_abi habi)), a25.trans (h25.trans h1), a22.trans h22, a20.trans (h20.trans h5), hF'⟩

set_option rv_sym.heap true in
/-- **Labels 2602 to 2610**: the header, `bytecode`'s arguments, `s6 = 4`. -/
theorem segD (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP jF0.push.length jF0.pull.length JumpCol.cntBc 4 jOps ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : V3 V D r M g lv)
    (k : ∀ r M g lv, X0 V jF1 (D + bytecodeP jF0.push.length jF0.pull.length JumpCol.cntBc 4 jOps) r M g lv →
      At V 5224 r M) :
    At V 5204 r M := by
  have hO' := hO.toOk
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hQ
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [5223]
  refine tailC hO hP hS hQ ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x22 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..)
    (by body_at) (callee_site hL.bytecode hL.s172 (Tactic.rf_get_x1 ..)) rfl k
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fw_sl hO' (by decide) (by decide) (by decide)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]

/-- **The `prod(FP, O_C, 0)` into `sp + 0x460`**, from `X0` to `X1`. -/
theorem tailP (hO : Ok V L need) {F : Flushes} {a : Form} {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : X0 V F D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : T27.RegK r r1) (h20 : r1 .x20 = r .x20) (h22 : r1 .x22 = r .x22)
    (h25 : r1 .x25 = r .x25) (h26 : r1 .x26 = 2#64) (h10 : r1 .x10 = sl V.sp 0x460)
    (ha : prodRust (r1 .x11).toNat (r1 .x12).toNat (r1 .x13).toNat = a) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, X1 V F a (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bF, hB, hT, o25, o22, o20, hF⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, a22, -, -, a25, a26, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, b3, bF, bc, hB',
    hT.keep hK (by decide) (by decide) (fun b hb => hin b (List.mem_append_left _ hb))
      (hr.trans (T27.RegK.of_abi habi)),
    ⟨a25.trans (h25.trans o25), a26.trans h26, a22.trans (h22.trans o22), a20.trans (h20.trans o20)⟩,
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [ha] at hF'
  exact hF'

/-- **The `memory_cols(&mut sp[0x120], sp[0x460], CNT_C, &[V_COND])`**, from `X1` to `CJ4`. -/
theorem tailM (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP jF1.push.length jF1.pull.length (prodRust JumpCol.fp JumpCol.oC 0) JumpCol.cntC
      [JumpCol.vCond] ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V jF1 (prodRust JumpCol.fp JumpCol.oC 0) D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : T31.RegJ r r1) (h10 : r1 .x10 = sl V.sp 0x120)
    (h11 : r1 .x11 = sl V.sp 0x460) (h12 : (r1 .x12).toNat = JumpCol.cntC)
    (h13 : DataWords V.env (r1 .x13) GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words)
    (h14 : r1 .x14 = 1#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.memoryCols.idx) (hpc : pc + 1 = pc')
    (k : From V (V.on CJ4 (D + memoryColsP jF1.push.length jF1.pull.length (prodRust JumpCol.fp JumpCol.oC 0)
      JumpCol.cntC [JumpCol.vCond])) pc') : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bF, ba, hB, hT, hOps, hF, hA⟩ := hC
  refine memoryCols_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ bT ++ b3) (bF := bF) (abs := ba)
    (cols := GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words)
    (List.Perm.of_eq (by simp)) hi hc (o := 0x120) (oa := 0x460) (by decide) (by decide) (by decide) (by decide)
    (by decide) h10 h11 h12 h13 h14 (by decide) (by decide) hF hA fun r' M' g' lv' bs hB' hF' habi hK => ?_
  have hr' := hr.trans (T31.RegJ.of_abi habi)
  obtain ⟨hAl, hKe, hF3, hT3⟩ := hT.keep hK (by decide) (by decide) (fun b hb => hb) hr'.1
  exact k r' M' g' lv' ⟨bK, bT, b3, bs, hB', hAl, T31.Ops.regs hOps hr', hKe, hF3, hT3, hF'⟩

theorem regJ_rf {r1 : Reg → Word} : T31.RegJ r1 r1 := T31.RegJ.refl

set_option rv_sym.heap true in
/-- **Labels 2612 to 2617**: `prod(FP, O_C, 0)`'s arguments, `s10 = 2`. -/
theorem segE (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : X0 V jF1 D r M g lv)
    (k : ∀ r M g lv, X1 V jF1 (prodRust JumpCol.fp JumpCol.oC 0) (D + prodP) r M g lv → At V 5238 r M) :
    At V 5224 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5237]
  exact tailP hO (pc' := 5238) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..]; rfl)
    (by body_at) (callee_site hL.prod hL.s173 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2619 to 2625**: `memory_cols`' arguments, `&[V_COND]`. -/
theorem segF (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP jF1.push.length jF1.pull.length (prodRust JumpCol.fp JumpCol.oC 0) JumpCol.cntC
      [JumpCol.vCond] ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V jF1 (prodRust JumpCol.fp JumpCol.oC 0) D r M g lv)
    (k : From V (V.on CJ4 (D + memoryColsP jF1.push.length jF1.pull.length (prodRust JumpCol.fp JumpCol.oC 0)
      JumpCol.cntC [JumpCol.vCond])) 5254) : At V 5238 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5253]
  exact tailM hO (pc' := 5254) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO.fx.d5) (Tactic.rf_get_x14 ..)
    (by body_at) (callee_site hL.memoryCols hL.s174 (Tactic.rf_get_x1 ..)) rfl k

end T30

open T30 in
theorem gT30 : GT30 cT30 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + alignSize 40 + alignSize 40 + bytecodeP jF0.push.length jF0.pull.length JumpCol.cntBc 4 jOps +
      prodP + memoryColsP jF1.push.length jF1.pull.length (prodRust JumpCol.fp JumpCol.oC 0) JumpCol.cntC
      [JumpCol.vCond] = D + cT30 := by
    unfold cT30; omega
  refine segA hO' (by unfold cT30; omega) hS hC fun r M g lv h => ?_
  refine segB hO' (by unfold cT30; omega) hS h fun r M g lv h => ?_
  refine segC hO' h fun r M g lv h => ?_
  refine segD hO (by unfold cT30; omega) hS h fun r M g lv h => ?_
  refine segE hO' (by unfold cT30; omega) hS h fun r M g lv h => ?_
  refine segF hO (by unfold cT30; omega) hS h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT30
