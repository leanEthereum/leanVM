import Rv64mcFaithful.ProofF.Layout.Tables.T24
import Rv64mcFaithful.ProofF.Layout.Tables.T31
import Rv64mcFaithful.ProofF.Layout.Tables.T14
import Rv64mcFaithful.ProofF.Layout.Tables.T7

/-!
# `tables`, part T18: `SET`'s table (labels 1430 to 1563)

From `CS1` at label 1430 to `CS2` at label 1564: two `constant(ZERO)` operands (inlined allocations of a 40-byte
terms' buffer each), the operands' buffer filled, `bytecode` on `sF0`, `prod(FP, O, 0)`, `memory_cols` on `sF1`, the
flushes moved through `sp + 0x460` to `sp + 0xc0`, and the padding's 0x70 bytes allocated and zeroed, its pointer at
`sp + 0x18`.

## Main definitions

* `T18.U1`, `T18.U2`, `T18.U3`, `T18.W0`, `T18.W1`: the cuts at labels 1450, 1474, 1498, 1507 (and 1521), 1513
* `T18.PK`, `T18.RegP`: what the part keeps from label 1474 on, and the registers it reads

## Main results

* `T18.allocZ`: an inlined `constant(0)` allocation, with frame stores between the return and the `used` store
* `T18.kpO_trans`: `KpO` over a window composed with `KpO` over a smaller one
* `T18.fin18`: `CS2` from the moves, the padding's allocation and `memset`
* `gT18`: `GT18 cT18`
-/

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T18

variable {V : Ent} {L : Link} {need : Nat}

/-- **An inlined allocation of `constant(0)`'s terms' buffer** (40 bytes, the allocator's result in the slot
`sp + 0x460`), stores into the frame slots `[o2, o2 + n2)` between the return and the `used` store, then the term
`([], 0)` stored in the new block: `Base` at `D + alignSize 40` with the block added, the frame kept outside the
result's slot up to the return and outside `[o2, o2 + n2)` after it, the buffer as a `TermBufH`. -/
theorem allocZ (hO : Ok V L need) {D o2 n2 : Nat} {B : List Hole} {r r' : Reg → Word}
    {M m1 mX M' : MachineState} {g g' : LHeap} {lv : List Hole} {Q v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1) (hst1 : V.env.Static m1)
    (hX : FrameW (FW V o2 (o2 + n2)) m1 mX) (ho1 : 0x18 ≤ o2) (ho2 : o2 + n2 ≤ 0x460)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (mX.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (mX.setMem 2684362760#64 v) M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64)
    (hcd : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40) (B ++ [⟨Q.toNat, alignSize 40⟩]) r' M' g'
        (⟨Q.toNat, alignSize 40⟩ :: lv) ∧ KpO V lv 0x460 24 M m1 ∧ KpO V lv o2 n2 m1 M' ∧
      TermBufH M' Q (constantRust 0) [⟨Q.toNat, alignSize 40⟩] ∧ Q.toNat + 40 ≤ 0x78000000 ∧
      Q.toNat % 8 = 0 := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have a40 : alignSize 40 = 40 := by decide
  rw [i11] at hlo
  rw [i12, a40] at hhi
  have hx2 := hB.hsp
  have hA := hB.heap.1
  have hblk : ∀ a : Word, Q.toNat ≤ a.toNat → a.toNat < Q.toNat + 40 →
      (⟨Q.toNat, alignSize 40⟩ : Hole).Mem a.toNat := fun a h1 h3 => by
    simp only [Hole.Mem, Hole.stop, a40]; omega
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1120#64 + 8).toNat = V.sp.toNat + 0x468 := by rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + 1120#64 + 16).toNat = V.sp.toNat + 0x470 := by rw [BitVec.toNat_add, e0]; simp; omega
  have eA : (2684362760#64 : Word).toNat = 0xa0002008 := rfl
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  rw [i1] at hwf
  -- after the return: the extra stores, `used`, the block
  have hf3 : FrameW (fun a => FW V o2 (o2 + n2) a ∨ a = 2684362760#64 ∨
      (Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40)) m1 M' :=
    FrameW.trans (FrameW.trans (hX.mono fun a h => .inl h) ((FrameW.refl _ _).setMem (.inr (.inl rfl)))
      fun a h => h) hf2 fun a h => .inr (.inr h)
  have hA' : AllocAt V.env.alloc M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) :=
    allocAt_frame hD.mem hf2 fun a ha => hD.keepA (hblk a ha.1 ha.2)
  have hst : V.env.Static M' := V.env.static_frameW hst1 hf3 fun a ha => by
    rcases ha with ha | rfl | ha
    · unfold FW at ha; omega
    · rw [eA]; omega
    · omega
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x460 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x460 + 24) r M) M m1 := hf1.mono fun a ha => by
    rcases ha with h | rfl | rfl | rfl
    · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
  have hK1 := kpO_of_frame hO hx2 (fun a ha => ha) hA hFr
  have hFr' : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + o2 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + o2 + (0x478 - o2)) r M) M M' := FrameW.trans (hFr.mono fun a ha => by
        rcases ha with h | h | h | h
        · exact .inl h
        · exact .inr (.inl ⟨by omega, by omega⟩)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))) hf3 fun a ha => by
    rcases ha with ha | rfl | ha
    · unfold FW at ha; exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · exact (hD.stepW (sp := V.sp) (hblk a ha.1 ha.2)).heapW (fun b hb _ => hb) (by rw [hx2])
  obtain ⟨hB', -⟩ := base_call hO hB (regs := r) (bufs := [⟨Q.toNat, alignSize 40⟩]) hx2 (fun a ha => ha) ho1
    (by omega) hA' (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr' hst hcd h2
  have hK2 : KpO V lv o2 n2 m1 M' := by
    refine ⟨fun o' h1 h3 => hf3 _ fun h => ?_, fun c hc a ha => hf3 _ fun h => ?_⟩
    · have := sl_toNat hO h1
      rcases h with h | h | h
      · unfold FW at h; omega
      · have := congrArg BitVec.toNat h; rw [eA] at this; omega
      · omega
    · have hb := blk_heap hO hA hc
      have ha' := ha
      simp only [Hole.Mem, Hole.stop] at ha'
      rcases h with h | h | h
      · unfold FW at h; omega
      · have := congrArg BitVec.toNat h; rw [eA] at this; omega
      · have hd := Layout.live_disj hD.mem (List.mem_cons_of_mem _ hc) (List.mem_cons_self ..)
          (fun he => hD.fresh (he ▸ hc))
        simp only [Disj, Hole.stop, a40] at hd
        omega
  refine ⟨hB', hK1, hK2, ⟨([], 0), _, [], rfl, rfl, rfl, rfl,
    T14.termAtH_const w0 w8 w16 (w24.trans (by rw [limbs_zero]; rfl)) (w32.trans (by rw [limbs_zero]; rfl))⟩,
    by omega, hal8⟩

/-- **Two `KpO`s compose** when the second's window lies within the first's. -/
theorem kpO_trans {lv : List Hole} {o n o' n' : Nat} {M1 M2 M3 : MachineState} (h : KpO V lv o n M1 M2)
    (h' : KpO V lv o' n' M2 M3) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : KpO V lv o n M1 M3 :=
  ⟨fun x hx hw => (h'.1 x hx (by omega)).trans (h.1 x hx hw),
    fun c hc a ha => (h'.2 c hc a ha).trans (h.2 c hc a ha)⟩

/-- **After the first `constant(ZERO)`'s terms' buffer** (label 1450): its pointer in `s6`. -/
def U1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ob c0 c1 c2 z0,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0) r M g lv ∧
    T17.TK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) sF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0x4c0) (sOps.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0x508) (sOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x538) (sOps.getD 2 {}) c2 ∧ TermBufH M (r .x22) (constantRust 0) z0 ∧
    (r .x22).toNat + 40 ≤ 0x78000000

/-- **`U1` from labels 1430 to 1449's run**: the allocation's facts, the term's words. -/
theorem finA (hO : Ok V L need) {D : Nat} {bK b0 b1 bF c0 c1 c2 : List Hole} {ob : Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv)
    (hT : T17.TK V r M bK b0 b1) (hF : FlushesAtH M (sl V.sp 0x120) sF0 bF) (hob : OpBuf (r .x20) ob)
    (h0 : FormAtH M (sl V.sp 0x4c0) (sOps.getD 0 {}) c0) (h1 : FormAtH M (sl V.sp 0x508) (sOps.getD 1 {}) c1)
    (h2' : FormAtH M (sl V.sp 0x538) (sOps.getD 2 {}) c2) {m1 M' : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1) (hst1 : V.env.Static m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (m1.setMem 2684362760#64 v) M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64) (hcd : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hr : T17.RK r r') (h20 : r' .x20 = r .x20) (h22 : r' .x22 = Q) :
    U1 V (D + alignSize 40) r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  obtain ⟨hB', hK1, hK2, hTB, h40, -⟩ := allocZ hO hB hf1 hst1 (FrameW.refl _ _) (o2 := 0x460) (n2 := 0)
    (by decide) (by decide) hD hf2 w0 w8 w16 w24 w32 hcd h2
  have hK := kpO_trans hK1 hK2 (by decide) (by decide)
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hoa, hos, h8⟩ := hob
  have hobl : ob ∈ lv := hin ob (by simp)
  refine ⟨bK, b0, b1, bF, ob, c0, c1, c2, _, hB',
    hT.keep hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) hr,
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    ⟨by rw [h20]; exact hoa, hos, by rw [h20]; exact h8⟩,
    hK.form (by decide) (by decide) h0 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) h1 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) h2' (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [h22]; exact hTB, by rw [h22]; exact h40⟩

set_option hygiene false in
/-- Two words of an allocation's run apart, by their numbers (through the facts named in it). -/
macro "nevZ" : tactic =>
  `(tactic| (
    intro hh
    have hh2 := congrArg BitVec.toNat hh
    try simp only [q8, q16, q24, q32, eA, s20, s28] at hh2
    omega))

set_option hygiene false in
/-- A word read back from an allocation's run: past the stores elsewhere (`nevZ`), to the store at the address. -/
macro "rdZ" : tactic =>
  `(tactic| (
    repeat rw [MachineState.getMem_setMem_ne (by nevZ)]
    rw [MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
/-- **Labels 1430 to 1449**: the first `constant(ZERO)`'s terms' 40 bytes allocated (halting on `Err`, the part's
stop), its term stored, to `U1`. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 40 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CS1 D r M g lv)
    (k : ∀ r M g lv, U1 V (D + alignSize 40) r M g lv → At V 2900 r M) : At V 2860 r M := by
  obtain ⟨bK, b0, b1, bF, ob, c0, c1, c2, hB, hAlc, h23, hKe, hT0, hT1, hF, hob, h0, h1, h2'⟩ := hC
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
  rv_symTH hp stop [2900] with [hL] using [ha, hH]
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
  refine k _ _ _ _ (finA hO hB ⟨hAlc, h23, hKe, hT0, hT1⟩ hF hob h0 h1 h2' hret1_14 hret1_15 hD ?_ (by rdZ)
    (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..)
    ⟨(Tactic.rf_get_x8 ..).trans hAlc.2.symm, (Tactic.rf_get_x9 ..).trans hAlc.1.symm, Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x20 ..)
    (Tactic.rf_get_x22 ..))
  iterate 5 refine FrameW.setMem ?_ ?_
  · exact FrameW.refl _ _
  all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)

/-- The callee-saved registers `PK` reads: the allocator's, `s2`, `s3`, `s5`, `s7`. -/
def RegP (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x21 = r .x21 ∧ r' .x23 = r .x23

/-- **What every state of the part keeps from label 1474 on**: the allocator's registers, `s2 = 8`,
`s7 = sp + 0x520`, the result's buffer and `KECCAK`'s table, `XOR`'s and `MUL`'s tables with their paddings'
pointers at `sp + 0x28` and `sp + 0x20`. -/
def PK (V : Ent) (r : Reg → Word) (M : MachineState) (bK b0 b1 : List Hole) : Prop :=
  Alc r ∧ r .x18 = 8#64 ∧ r .x23 = sl V.sp 0x520 ∧ Kept V.sp r M bK ∧
    TabAt M (sl V.sp 0x60) (M.getMem (sl V.sp 0x28)) (tab 0) b0 ∧
    TabAt M (sl V.sp 0x90) (M.getMem (sl V.sp 0x20)) (tab 1) b1

theorem RegP.of_abi {sp : Word} {r r' : Reg → Word} (h : AbiRegs sp r r') : RegP r r' := by
  obtain ⟨-, a8, a9, a18, a19, -, a21, -, a23, -⟩ := h
  exact ⟨a8, a9, a18, a19, a21, a23⟩

theorem RegP.trans {r r' r'' : Reg → Word} (h : RegP r r') (h' : RegP r' r'') : RegP r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- **`PK` kept** by a memory that keeps the frame slots in `[0x20, 0xc0)` and the tables' blocks. -/
theorem PK.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK b0 b1 : List Hole}
    (h : PK V r Ms bK b0 b1) (hK : KpO V lk o n Ms M) (hw : 0xc0 ≤ o ∨ o + n ≤ 0x20)
    (hbs : ∀ b ∈ bK ++ b0 ++ b1, b ∈ lk) (hr : RegP r r') : PK V r' M bK b0 b1 := by
  obtain ⟨⟨h9, h8⟩, h18, h23, hKe, hT0, hT1⟩ := h
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  refine ⟨⟨r9.trans h9, r8.trans h8⟩, r18.trans h18, r23.trans h23,
    hK.kept (by omega) hKe (fun b hb => hbs b (by simp [hb])) r21 r19, ?_, ?_⟩
  · rw [hK.1 _ (by decide) (by omega)]
    exact hK.tabAt (by decide) (by omega) hT0 fun b hb => hbs b (by simp [hb])
  · rw [hK.1 _ (by decide) (by omega)]
    exact hK.tabAt (by decide) (by omega) hT1 fun b hb => hbs b (by simp [hb])

/-- **After the second `constant(ZERO)`'s terms' buffer** (label 1474): its pointer in `a2`, the first's in `s6`,
`a0` the word at `sp + 0x4d0`, `a1 = 1`. -/
def U2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ob c0 c1 c2 z0 z1,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1) r M g lv ∧
    PK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) sF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0x4c0) (sOps.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0x508) (sOps.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x538) (sOps.getD 2 {}) c2 ∧ TermBufH M (r .x22) (constantRust 0) z0 ∧
    (r .x22).toNat + 40 ≤ 0x78000000 ∧ TermBufH M (r .x12) (constantRust 0) z1 ∧
    (r .x12).toNat + 40 ≤ 0x78000000 ∧ r .x10 = M.getMem (sl V.sp 0x4d0) ∧ r .x11 = 1#64

/-- **`U2` from labels 1450 to 1473's run**: the allocation's facts, the paddings' pointers and the term's words. -/
theorem finB (hO : Ok V L need) {D : Nat} {bK b0 b1 bF c0 c1 c2 z0 : List Hole} {ob : Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0) r M g lv)
    (hT : T17.TK V r M bK b0 b1) (hF : FlushesAtH M (sl V.sp 0x120) sF0 bF) (hob : OpBuf (r .x20) ob)
    (h0 : FormAtH M (sl V.sp 0x4c0) (sOps.getD 0 {}) c0) (h1 : FormAtH M (sl V.sp 0x508) (sOps.getD 1 {}) c1)
    (h2' : FormAtH M (sl V.sp 0x538) (sOps.getD 2 {}) c2) (hz0 : TermBufH M (r .x22) (constantRust 0) z0)
    (hz0' : (r .x22).toNat + 40 ≤ 0x78000000) {m1 M'' M' : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1) (hst1 : V.env.Static m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g'
      (((m1.setMem (V.sp + 32#64) (r .x25)).setMem (V.sp + 40#64) (r .x24)).setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40)
      (((m1.setMem (V.sp + 32#64) (r .x25)).setMem (V.sp + 40#64) (r .x24)).setMem 2684362760#64 v) M')
    (hf3 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) M'' M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64)
    (p20 : M'.getMem (sl V.sp 0x20) = r .x25) (p28 : M'.getMem (sl V.sp 0x28) = r .x24) (hcd : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hr : T17.RK r r') (h18 : r' .x18 = 8#64) (h20 : r' .x20 = r .x20)
    (h22 : r' .x22 = r .x22) (h12 : r' .x12 = Q) (h10 : r' .x10 = M''.getMem (sl V.sp 0x4d0))
    (h11 : r' .x11 = 1#64) :
    U2 V (D + alignSize 40) r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  have hfr := hO.fr
  obtain ⟨hB', hK1, hK2, hTB, h40, -⟩ := allocZ hO hB hf1 hst1 (o2 := 0x20) (n2 := 0x10)
    ((FrameW.refl _ _).setMem (fw_sl hO (by decide) (by decide) (by decide))
      |>.setMem (fw_sl hO (by decide) (by decide) (by decide))) (by decide) (by decide) hD hf2 w0 w8 w16 w24 w32
    hcd h2
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hlo := blk_lo hO hB'.heap.1 (List.mem_cons_self ..)
  simp only at hlo
  have e4d0 := sl_toNat hO (o := 0x4d0) (by decide)
  obtain ⟨hoa, hos, h8⟩ := hob
  obtain ⟨⟨h9', h8'⟩, h23, hKe, hT0, hT1⟩ := hT
  obtain ⟨r8, r9, r19, r21, r23, -⟩ := hr
  have hZ := T7.termBuf_keep hK2 (T7.termBuf_keep hK1 hz0 (by omega) fun b hb => hin b (by simp [hb]))
    (by omega) (fun b hb => hin b (by simp [hb]))
  refine ⟨bK, b0, b1, bF, ob, c0, c1, c2, z0, _, hB', ⟨⟨r9.trans h9', r8.trans h8'⟩, h18, r23.trans h23,
    hK2.kept (by decide) (hK1.kept (by decide) hKe (fun b hb => hin b (by simp [hb])) rfl rfl)
      (fun b hb => hin b (by simp [hb])) r21 r19, ?_, ?_⟩,
    hK2.flushes (by decide) (by decide) (hK1.flushes (by decide) (by decide) hF fun b hb => hin b (by simp [hb]))
      (fun b hb => hin b (by simp [hb])),
    ⟨by rw [h20]; exact hoa, hos, by rw [h20]; exact h8⟩,
    hK2.form (by decide) (by decide) (hK1.form (by decide) (by decide) h0 fun b hb => hin b (by simp [hb]))
      (fun b hb => hin b (by simp [hb])),
    hK2.form (by decide) (by decide) (hK1.form (by decide) (by decide) h1 fun b hb => hin b (by simp [hb]))
      (fun b hb => hin b (by simp [hb])),
    hK2.form (by decide) (by decide) (hK1.form (by decide) (by decide) h2' fun b hb => hin b (by simp [hb]))
      (fun b hb => hin b (by simp [hb])),
    by rw [h22]; exact hZ, by rw [h22]; exact hz0', by rw [h12]; exact hTB, by rw [h12]; exact h40, ?_, h11⟩
  · rw [p28]
    exact hK2.tabAt (by decide) (by decide) (hK1.tabAt (by decide) (by decide) hT0 fun b hb => hin b (by simp [hb]))
      (fun b hb => hin b (by simp [hb]))
  · rw [p20]
    exact hK2.tabAt (by decide) (by decide) (hK1.tabAt (by decide) (by decide) hT1 fun b hb => hin b (by simp [hb]))
      (fun b hb => hin b (by simp [hb]))
  · rw [h10, hf3.getMem fun h => by omega]

set_option rv_sym.heap true in
/-- **Labels 1450 to 1473**: the second `constant(ZERO)`'s terms' 40 bytes allocated (halting on `Err`, the part's
stop), `XOR`'s and `MUL`'s paddings' pointers stored at `sp + 0x28` and `sp + 0x20`, the term stored, to `U2`. -/
theorem segB (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 40 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : U1 V D r M g lv)
    (k : ∀ r M g lv, U2 V (D + alignSize 40) r M g lv → At V 2948 r M) : At V 2900 r M := by
  obtain ⟨bK, b0, b1, bF, ob, c0, c1, c2, z0, hB, hT, hF, hob, h0, h1, h2', hz0, hz0'⟩ := hC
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
  have s20 : (V.sp + 32#64).toNat = V.sp.toNat + 0x20 := toNat_add_ofNat (by omega)
  have s28 : (V.sp + 40#64).toNat = V.sp.toNat + 0x28 := toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro hT.1.1 hT.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2948] with [hL] using [ha, hH]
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
  have hD' := (hD.under (s' := V.sp + 32#64) (w := r .x25) (.inr (by omega)) (.inr (by omega))).under
    (s' := V.sp + 40#64) (w := r .x24) (.inr (by omega)) (.inr (by omega))
  refine k _ _ _ _ (finB hO hB hT hF hob h0 h1 h2' hz0 hz0' hret1_14 hret1_15 hD' ?_ ?_ (by rdZ) (by rdZ)
    (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by simp only [MachineState.code_setMem, hret1_17])
    (Tactic.rf_get_x2 ..) ⟨(Tactic.rf_get_x8 ..).trans hT.1.2.symm, (Tactic.rf_get_x9 ..).trans hT.1.1.symm,
      Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
    (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x11 ..))
  · iterate 5 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)
  · iterate 2 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)

/-- **`SET`'s operands moved into the buffer** (label 1498). -/
def U3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ob es,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ es.flatten) r M g lv ∧
    PK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) sF0 bF ∧ OpBuf (r .x20) ob ∧ r .x10 = 5#64 ∧
    Layout.ArrH 24 FormAtH M (r .x20) sOps es

/-- **Labels 1474 to 1497's stores**: from `U2` at `M`, the three `Form`s at frame slots and the two constants'
headers over their terms' buffers stored into the buffer's slots (the memory `M1` differing from `M` only in the
buffer), to `U3`. -/
theorem moveS (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : U2 V D r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (fun a => (r .x20).toNat ≤ a.toNat ∧ a.toNat < (r .x20).toNat + 0x78) M M1)
    (w00 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 0)) = M.getMem (sl V.sp 0x4c0))
    (w08 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 0 + 8)) = M.getMem (sl V.sp 0x4c8))
    (w016 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 0 + 16)) = r .x10)
    (w10 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 1)) = M.getMem (sl V.sp 0x508))
    (w18 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 1 + 8)) = M.getMem (sl V.sp 0x510))
    (w116 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 1 + 16)) = M.getMem (sl V.sp 0x518))
    (w20 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 2)) = M.getMem (sl V.sp 0x538))
    (w28 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 2 + 8)) = M.getMem (sl V.sp 0x540))
    (w216 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 2 + 16)) = M.getMem (sl V.sp 0x548))
    (w30 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 3)) = r .x11)
    (w38 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 3 + 8)) = r .x22)
    (w316 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 3 + 16)) = r .x11)
    (w40 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 4)) = r .x11)
    (w48 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 4 + 8)) = r .x12)
    (w416 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 4 + 16)) = r .x11)
    (hcode : M1.code = M.code) (h2 : r1 .x2 = V.sp) (hr : RegP r r1) (h20 : r1 .x20 = r .x20)
    (h10' : r1 .x10 = 5#64) : U3 V D r1 M1 g lv := by
  obtain ⟨bK, b0, b1, bF, ob, c0, c1, c2, z0, z1, hB, hT, hFl, ⟨hoa, hos, h8⟩, hc0, hc1, hc2, hz0, hz0', hz1,
    hz1',
    h10, h11⟩ := hC
  have hfr := hO.fr
  have hA := hB.heap.1
  have hp := hB.heap.2.1
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1, b ∈ lv := fun b hb =>
    hp.symm.subset (List.mem_append_left _ hb)
  have hnd : (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1).Nodup :=
    (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  have hob : ob ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 := by simp
  have hobl := hin ob hob
  have hbh := blk_heap hO hA hobl
  have hal := le_alignSize' 0x78
  have hno : ob ∉ bK ++ b0 ++ b1 ++ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1) := by
    have : (bK ++ b0 ++ b1 ++ bF ++ ob :: (c0 ++ c1 ++ c2 ++ z0 ++ z1)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 this)).1
  have hne : ∀ b, b ∈ bK ++ b0 ++ b1 ++ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1) →
      b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 ∧ b ≠ ob := fun b hb =>
    ⟨by
      simp only [List.mem_append] at hb ⊢
      rcases hb with ((((h | h) | h) | h) | ((((h | h) | h) | h) | h)) <;> simp [h], fun he => hno (he ▸ hb)⟩
  have hfo : FrameW (fun a => ob.Mem a.toNat) M M1 :=
    hf.mono fun a ha => by simp only [Hole.Mem, Hole.stop]; omega
  have hB1 := base_storeB hO hB hob hfo hcode h2
  have hK1 : KpO V (bK ++ b0 ++ b1 ++ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1)) 0x600 0 M M1 :=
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
  have e8 : ∀ j, r .x20 + BitVec.ofNat 64 (24 * j) + 8#64 = r .x20 + BitVec.ofNat 64 (24 * j + 8) := fun j => by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN]
  have e16 : ∀ j, r .x20 + BitVec.ofNat 64 (24 * j) + 16#64 = r .x20 + BitVec.ofNat 64 (24 * j + 16) := fun j => by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN]
  have m3 : FormAtH M1 (r .x20 + BitVec.ofNat 64 (24 * 3)) (constantRust 0) z0 :=
    T14.formAtH_of_termBuf k0 (by omega) (w30.trans h11) (by rw [e8]; exact w38)
      (by rw [e16]; exact w316.trans h11)
  have m4 : FormAtH M1 (r .x20 + BitVec.ofNat 64 (24 * 4)) (constantRust 0) z1 :=
    T14.formAtH_of_termBuf k1 (by omega) (w40.trans h11) (by rw [e8]; exact w48)
      (by rw [e16]; exact w416.trans h11)
  have eB : bK ++ b0 ++ b1 ++ bF ++ [ob] ++ ([c0] ++ [c1] ++ [c2] ++ [z0] ++ [z1]).flatten =
      bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 := by simp
  refine ⟨bK, b0, b1, bF, ob, [c0] ++ [c1] ++ [c2] ++ [z0] ++ [z1], by rw [eB]; exact hB1,
    hT.keep hK1 (by decide) (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) hr,
    hK1.flushes (by decide) (by decide) hFl (fun b hb => by simp [hb]), ⟨by rw [h20]; exact hoa, hos,
    by rw [h20]; exact h8⟩, h10', ?_⟩
  rw [h20]
  exact ((((Layout.ArrH.nil.snoc m0).snoc m1).snoc m2).snoc m3).snoc m4

set_option rv_sym.heap true in
/-- **Labels 1474 to 1497**: `SET`'s operands moved into the buffer. -/
theorem segC (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : U2 V D r M g lv) (k : ∀ r M g lv, U3 V D r M g lv → At V 2996 r M) : At V 2948 r M := by
  obtain ⟨_, _, _, _, ob, _, _, _, _, _, hB, -, -, ⟨hoa, hos, h8⟩, -⟩ := id hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x78
  have hx20 : 0x20000000 ≤ (r .x20).toNat ∧ (r .x20).toNat + 0x78 ≤ 0x78000000 := by omega
  have e20 : ∀ o, o < 0x78 → (r .x20 + BitVec.ofNat 64 o).toNat = (r .x20).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [2996]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    first | omega | (rw [e20 _ (by decide)]; omega)
  refine k _ _ _ _ (moveS hO hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x20 ..) (Tactic.rf_get_x10 ..))
  t2_mem e20

/-- **Before a `prod`**: the flushes `F` at `sp + 0x120`. -/
def W0 (V : Ent) (F : Flushes) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF) r M g lv ∧ PK V r M bK b0 b1 ∧
    FlushesAtH M (sl V.sp 0x120) F bF

/-- **After a `prod`**: its address `a` at `sp + 0x460` beside `W0`'s facts. -/
def W1 (V : Ent) (F : Flushes) (a : Form) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ba, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ ba) r M g lv ∧
    PK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) F bF ∧ FormAtH M (sl V.sp 0x460) a ba

theorem sOps_length : sOps.length = 5 := rfl

/-- **The header `(5, s4, 5)` and `bytecode`**: from `U3` at `M`, the header stored at `sp + 0x538` (the memory
`M2` differing from `M` only in `[0x538, 0x550)`), `bytecode(&mut sp[0x120], CNT_BC, 2, sp[0x538])`, to `W0 sF1`. -/
theorem tailC (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP sF0.push.length sF0.pull.length SetCol.cntBc 2 sOps ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : U3 V D r M g lv)
    {r1 : Reg → Word} {M2 : MachineState} (hf : FrameW (FW V 0x538 0x550) M M2)
    (hh0 : M2.getMem (sl V.sp 0x538) = r .x10) (hh8 : M2.getMem (sl V.sp 0x540) = r .x20)
    (hh16 : M2.getMem (sl V.sp 0x548) = r .x10) (hcode : M2.code = M.code) (h2 : r1 .x2 = V.sp)
    (hr : RegP r r1) (h10 : r1 .x10 = sl V.sp 0x120) (h11 : r1 .x11 = 6#64) (h12 : r1 .x12 = 2#64)
    (h13 : r1 .x13 = sl V.sp 0x538) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.bytecode.idx)
    (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W0 V sF1 (D + bytecodeP sF0.push.length sF0.pull.length SetCol.cntBc 2 sOps) r M g lv →
      At V pc' r M) :
    At V pc r1 M2 := by
  subst hpc
  have hO' := hO.toOk
  have hfr := hO'.fr
  obtain ⟨bK, b0, b1, bF, ob, es, hB, hT, hFl, ⟨hoa, hos, h8⟩, h5, hE⟩ := hQ
  have hA := hB.heap.1
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ es.flatten, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hbh := blk_heap hO' hA hobl
  have hal := le_alignSize' 0x78
  have hB2 := base_keep hO' hB hf (by decide) (by decide) hcode h2
  have hK2 : KpO V lv 0x538 24 M M2 :=
    ⟨fun o' ho' hw => fw_out hO' hf ho' (by omega), fun c hc a ha => hf a (fw_blk hO' hA hc a (by
      simp only [Hole.Mem, Hole.stop] at ha; exact ha.2))⟩
  have hT2 := hT.keep hK2 (by decide)
    (fun b hb => hin b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hF2 := hK2.flushes (by decide) (by decide) hFl fun b hb => hin b (by simp [hb])
  have hE2 : Layout.ArrH 24 FormAtH M2 (r .x20) sOps es :=
    Layout.ArrH.keepF hE (by rw [sOps_length]; omega) fun y hy => hf y fun hw => by
      unfold FW at hw
      rcases hy with hy | ⟨b, hb, hm⟩
      · rw [sOps_length] at hy; omega
      · have := blk_heap hO' hA (hin b (by simp [hb])); simp only [Hole.Mem, Hole.stop] at hm; omega
  have hV : FormsAtH M2 (sl V.sp 0x538) sOps ([ob] ++ es.flatten) := by
    refine Layout.VecAtH.of_arr (cap := 5) ?_ ?_ ?_ (by rw [sOps_length]) (by decide)
      (by simp only [GenF.Layouts.Form.byteSize]; omega) (.inr ⟨by decide, ob, rfl, hoa, by rw [hos]; rfl⟩) hE2
    · rw [sl, Layout.addN]; exact hh0.trans h5
    · rw [sl, Layout.addN]; exact hh8
    · rw [sl, Layout.addN, sOps_length]; exact hh16.trans h5
  refine bytecode_call hO hP hS hB2 (Bo := bK ++ b0 ++ b1) (List.Perm.of_eq (by simp)) hi hc (o := 0x120)
    (ov := 0x538) (by decide) (by decide) (by decide) (by decide) (by decide) h10 (by rw [h11]; rfl)
    (by rw [h12]; rfl) h13 hF2 hV fun r' M' g' lv' bs hB' hF' habi hK => ?_
  exact k r' M' g' lv' ⟨bK, b0, b1, bs, hB', hT2.keep hK (by decide) (fun b hb => hb)
    (hr.trans (RegP.of_abi habi)), hF'⟩

set_option rv_sym.heap true in
/-- **Labels 1498 to 1505**: the header, `bytecode`'s arguments. -/
theorem segD (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP sF0.push.length sF0.pull.length SetCol.cntBc 2 sOps ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : U3 V D r M g lv)
    (k : ∀ r M g lv, W0 V sF1 (D + bytecodeP sF0.push.length sF0.pull.length SetCol.cntBc 2 sOps) r M g lv →
      At V 3014 r M) :
    At V 2996 r M := by
  have hO' := hO.toOk
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hQ
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [3013]
  refine tailC hO hP hS hQ ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..)
    (by body_at) (callee_site hL.bytecode hL.s88 (Tactic.rf_get_x1 ..)) rfl k
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fw_sl hO' (by decide) (by decide) (by decide)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]

/-- **A `prod(a1, a2, a3)` into `sp + 0x460`**, from `W0` to `W1`. -/
theorem tailP (hO : Ok V L need) {F : Flushes} {a : Form} {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W0 V F D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RegP r r1) (h10 : r1 .x10 = sl V.sp 0x460)
    (ha : prodRust (r1 .x11).toNat (r1 .x12).toNat (r1 .x13).toNat = a) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W1 V F a (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, b0, b1, bF, hB, hT, hF⟩ := hC
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  refine k r' M' g' lv' ⟨bK, b0, b1, bF, bc, hB',
    hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) (hr.trans (RegP.of_abi habi)),
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [ha] at hF'
  exact hF'

/-- **A `memory_cols(&mut sp[0x120], sp[0x460], cnt, cols)`**, from `W1` to `W0`. -/
theorem tailM (hO : OkP V L need) {F : Flushes} {a : Form} {cols : List Word} {cl : List Nat} {cnt D P : Nat}
    (hcl : cols.map BitVec.toNat = cl)
    (hP : D + memoryColsP F.push.length F.pull.length a cnt cl ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W1 V F a D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RegP r r1) (h10 : r1 .x10 = sl V.sp 0x120)
    (h11 : r1 .x11 = sl V.sp 0x460) (h12 : (r1 .x12).toNat = cnt) (h13 : DataWords V.env (r1 .x13) cols)
    (h14 : r1 .x14 = BitVec.ofNat 64 cols.length) (hl1 : 1 ≤ cols.length) (hl2 : cols.length < 2 ^ 64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.memoryCols.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W0 V (FlushesRust.memoryCols F a cnt cl)
      (D + memoryColsP F.push.length F.pull.length a cnt cl) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc hcl
  obtain ⟨bK, b0, b1, bF, ba, hB, hT, hF, hA⟩ := hC
  refine memoryCols_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ b0 ++ b1) (bF := bF) (abs := ba)
    (List.Perm.of_eq (by simp)) hi hc (o := 0x120) (oa := 0x460) (by decide) (by decide) (by decide) (by decide)
    (by decide) h10 h11 h12 h13 h14 hl1 hl2 hF hA fun r' M' g' lv' bs hB' hF' habi hK => ?_
  exact k r' M' g' lv' ⟨bK, b0, b1, bs, hB', hT.keep hK (by decide) (fun b hb => hb) (hr.trans (RegP.of_abi habi)),
    hF'⟩

theorem regP_rf {r1 : Reg → Word} : RegP r1 r1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option rv_sym.heap true in
/-- **Labels 1507 to 1511**: `prod(FP, O, 0)`'s arguments. -/
theorem segE (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W0 V sF1 D r M g lv)
    (k : ∀ r M g lv, W1 V sF1 (prodRust SetCol.fp SetCol.o 0) (D + prodP) r M g lv → At V 3026 r M) :
    At V 3014 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [3025]
  exact tailP hO (pc' := 3026) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x10 ..)
    (by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..]; rfl)
    (by body_at) (callee_site hL.prod hL.s89 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1513 to 1519**: `memory_cols`' arguments, `&K`. -/
theorem segF (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP sF1.push.length sF1.pull.length (prodRust SetCol.fp SetCol.o 0) SetCol.cnt SetCol.k ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : W1 V sF1 (prodRust SetCol.fp SetCol.o 0) D r M g lv)
    (k : ∀ r M g lv, W0 V flushesSetRust (D + memoryColsP sF1.push.length sF1.pull.length
      (prodRust SetCol.fp SetCol.o 0) SetCol.cnt SetCol.k) r M g lv → At V 3042 r M) : At V 3026 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [3041]
  exact tailM hO (cols := GenF.Verifier.Layout.Tables.d_c16_fd223b85_words) (pc' := 3042) rfl hP hS hC
    (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO.fx.dK) (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    (by body_at) (callee_site hL.memoryCols hL.s90 (Tactic.rf_get_x1 ..)) rfl k

/-- The frame slots of the two moves: `[0x460, 0x490)` and `[0xc0, 0xf0)`. -/
def os0 : List Nat := [0x460, 0x468, 0x470, 0x478, 0x480, 0x488]
def os1 : List Nat := [0xc0, 0xc8, 0xd0, 0xd8, 0xe0, 0xe8]

theorem pad2 : (tab 2).padding.map Model.limbs = List.replicate 7 (0#64, 0#64) := by
  rw [show (tab 2).padding = List.replicate 7 0 from rfl, List.map_replicate, Model.limbs_zero]; rfl

theorem tab2_flushes : (tab 2).flushes = flushesSetRust := rfl

/-- **`CS2` from labels 1521 to 1563**: the moves' frames and words, the allocation's block, its pointer stored at
`sp + 0x18`, `memset`'s zeros. -/
theorem fin18 (hO : Ok V L need) {D : Nat} {bK b0 b1 bF : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF) r M g lv)
    (hT : PK V r M bK b0 b1) (hF : FlushesAtH M (sl V.sp 0x120) flushesSetRust bF)
    {M0 m1 m2 M' : MachineState} {pp v : Word} {g' : LHeap} (hf0 : FrameW (SW V os0) M M0)
    (hmv : ∀ o, o < 48 → o % 8 = 0 →
      M0.getMem (sl V.sp 0x460 + BitVec.ofNat 64 o) = M.getMem (sl V.sp 0x120 + BitVec.ofNat 64 o))
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 288#64 ∨ a = V.sp + 288#64 + 8 ∨
      a = V.sp + 288#64 + 16) M0 m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 112 8 pp.toNat g' (m1.setMem 2684362760#64 v))
    (hf3 : FrameW (StackW V.env V.sp (fun a => pp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < pp.toNat + 112))
      ((m1.setMem 2684362760#64 v).setMem (V.sp + 24#64) pp) m2)
    (hz : ∀ k < 112, m2.getByte (pp + BitVec.ofNat 64 k) = 0#8) (hst : V.env.Static m2)
    (hf4 : FrameW (SW V os1) m2 M')
    (hmv2 : ∀ o, o < 48 → o % 8 = 0 →
      M'.getMem (sl V.sp 0xc0 + BitVec.ofNat 64 o) = m2.getMem (sl V.sp 0x460 + BitVec.ofNat 64 o))
    (hc : M'.code = M.code) {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hr : RegP r r') :
    V.on CS2 (D + alignSize 112) r' M' g' (⟨pp.toNat, alignSize 112⟩ :: lv) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  have I := imgFacts hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, -, -⟩ := I
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have a112 : alignSize 112 = 112 := by decide
  rw [a112] at hhi
  have hx2 := hB.hsp
  have hA := hB.heap.1
  have hbs : ∀ b ∈ bK ++ b0 ++ b1 ++ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbs' : ∀ b ∈ bK ++ b0 ++ b1, b ∈ lv := fun b hb => hbs b (List.mem_append_left _ hb)
  have hbl := blk_lo hO hD.mem (b := ⟨pp.toNat, alignSize 112⟩) (by simp)
  simp only [a112] at hbl
  have e288 : (V.sp + 288#64).toNat = V.sp.toNat + 288 := toNat_add_ofNat (by omega)
  have e24 : (V.sp + 24#64).toNat = V.sp.toNat + 24 := toNat_add_ofNat (by omega)
  have hsw0 : ∀ a, SW V os0 a → V.sp.toNat + 0x460 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x490 := fun a ha => by
    have := sw_within (lo := 0x460) (hi := 0x490) (a := 0) (n := 0) hO (os := os0) (by decide) a ha; omega
  have hsw1 : ∀ a, SW V os1 a → V.sp.toNat + 0xc0 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xf0 := fun a ha => by
    have := sw_within (lo := 0xc0) (hi := 0xf0) (a := 0) (n := 0) hO (os := os1) (by decide) a ha; omega
  have hblk : ∀ a : Word, pp.toNat / 8 * 8 ≤ a.toNat → a.toNat < pp.toNat + 112 →
      (⟨pp.toNat, alignSize 112⟩ : Hole).Mem a.toNat := fun a h1 h3 => by
    simp only [Hole.Mem, Hole.stop, a112]; omega
  have hsA : (V.env.alloc.heap ≤ (2684362760#64 : Word).toNat ∧
      (2684362760#64 : Word).toNat < V.env.alloc.heap + V.env.alloc.statSize) :=
    ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩
  -- the allocator after each piece
  have hA0 : AllocAt V.env.alloc M0 g lv := allocAt_frame hA hf0 fun a ha => by
    have := hsw0 a ha; exact keepA_out hA.1 (by omega)
  have hA1 : AllocAt V.env.alloc ((m1.setMem 2684362760#64 v).setMem (V.sp + 24#64) pp) g'
      (⟨pp.toNat, alignSize 112⟩ :: lv) :=
    allocAt_frame hD.mem ((FrameW.refl (· = V.sp + 24#64) _).setMem rfl) fun a ha => by
      subst ha; exact keepA_out hD.mem.1 (by omega)
  have hA2 : AllocAt V.env.alloc m2 g' (⟨pp.toNat, alignSize 112⟩ :: lv) := allocAt_frame hA1 hf3 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact keepA_out hD.mem.1 (by omega)
    · exact hD.keepA (hblk a h1 h3)
  have hA3 : AllocAt V.env.alloc M' g' (⟨pp.toNat, alignSize 112⟩ :: lv) := allocAt_frame hA2 hf4 fun a ha => by
    have := hsw1 a ha; exact keepA_out hD.mem.1 (by omega)
  -- the frame kept by each piece
  have K0 : KpO V lv 0x460 0x30 M M0 :=
    kpO_of_frame hO hx2 (Out := fun _ _ a => V.sp.toNat + 0x460 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x460 + 0x30)
      (fun a ha => ha) hA (hf0.mono fun a ha => .inr (.inl (hsw0 a ha)))
  have K1 : KpO V lv 0x120 0x18 M0 (m1.setMem 2684362760#64 v) := by
    refine kpO_of_frame hO hx2 (Out := fun _ _ a => V.sp.toNat + 0x120 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x120 + 0x18) (fun a ha => ha) hA0
      ((hf1.mono fun a ha => ?_).setMem (.inr (.inr (.inl hsA))))
    rcases ha with h | rfl | rfl | rfl
    · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · have : (V.sp + 288#64 + 8).toNat = V.sp.toNat + 296 := by rw [BitVec.toNat_add, e288]; simp; omega
      exact .inr (.inl ⟨by omega, by omega⟩)
    · have : (V.sp + 288#64 + 16).toNat = V.sp.toNat + 304 := by rw [BitVec.toNat_add, e288]; simp; omega
      exact .inr (.inl ⟨by omega, by omega⟩)
  have K2 : KpO V lv 0x18 8 (m1.setMem 2684362760#64 v) m2 := by
    refine kpO_of_frameO hO hx2 (own := [⟨pp.toNat, alignSize 112⟩])
      (Out := fun _ _ a => V.sp.toNat + 0x18 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x18 + 8) (fun a ha => ha) hD.mem
      (fun c hc => ⟨List.mem_cons_of_mem _ hc, fun h => hD.fresh (by rw [List.mem_singleton] at h; exact h ▸ hc)⟩)
      (FrameW.trans ((FrameW.refl _ _).setMem (.inr (.inl ⟨by omega, by omega⟩))) hf3 fun a ha => ?_)
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
    · refine (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb hn => ?_) (by rw [hx2])
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd (List.mem_singleton_self _) hn
      · exact hb
  have K3 : KpO V (⟨pp.toNat, alignSize 112⟩ :: lv) 0xc0 0x30 m2 M' :=
    kpO_of_frameO hO hx2 (own := [])
      (Out := fun _ _ a => V.sp.toNat + 0xc0 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xc0 + 0x30) (fun a ha => ha) hA2
      (fun c hc => ⟨hc, by simp⟩) (hf4.mono fun a ha => .inr (.inl (hsw1 a ha)))
  -- the whole run: `Out` the slots `[0x18, 0x490)`
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x18 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x18 + 0x478) r M) M M' := by
    refine FrameW.trans (FrameW.trans (((FrameW.trans (hf0.mono fun a ha => ?_) hf1 fun a ha => ?_).setMem
      (.inr (.inr (.inl hsA)))).setMem (.inr (.inl ⟨by omega, by omega⟩))) hf3 fun a ha => ?_) hf4 fun a ha => ?_
    · have := hsw0 a ha; exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 288#64 + 8).toNat = V.sp.toNat + 296 := by rw [BitVec.toNat_add, e288]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 288#64 + 16).toNat = V.sp.toNat + 304 := by rw [BitVec.toNat_add, e288]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
    · have := hsw1 a ha; exact .inr (.inl ⟨by omega, by omega⟩)
  have hst' : V.env.Static M' := V.env.static_frameW hst hf4 fun a ha => by have := hsw1 a ha; omega
  obtain ⟨hB', -⟩ := base_call hO hB (regs := r) (bufs := [⟨pp.toNat, alignSize 112⟩]) hx2 (fun a ha => ha)
    (by decide) (by decide) hA3 (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst' hc h2
  have hT' := (((hT.keep K0 (by decide) hbs' regP_rf).keep K1 (by decide) hbs' regP_rf).keep K2 (by decide) hbs'
    regP_rf).keep K3 (by decide) (fun b hb => List.mem_cons_of_mem _ (hbs' b hb)) hr
  -- the padding and its pointer
  have hzw := Rv64mc.Proof.Bytecode.StartsB.starts_zero (K := 13) (M := m2) hal8 (by omega) hz
  have hzw' : ∀ j, j < 14 → M'.getMem (pp + BitVec.ofNat 64 (8 * j)) = 0#64 := fun j hj => by
    rw [K3.2 ⟨pp.toNat, alignSize 112⟩ (by simp) _ ?_]
    · exact hzw j (by omega)
    · simp only [Hole.Mem, Hole.stop, a112]; rw [toNat_add_ofNat (by omega)]; omega
  have hpad : EBufH M' pp ((tab 2).padding.map Model.limbs) [⟨pp.toNat, alignSize 112⟩] := by
    rw [pad2]
    refine ⟨by simp only [List.length_replicate, GenF.Layouts.E.byteSize]; omega,
      .inr ⟨by decide, _, rfl, rfl, by simp only [List.length_replicate, GenF.Layouts.E.byteSize]⟩,
      fun k hk => ?_⟩
    simp only [List.length_replicate] at hk
    simp only [List.getElem_replicate, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, addN]
    exact ⟨by rw [show 16 * k + 0 = 8 * (2 * k) by omega]; exact hzw' _ (by omega),
      by rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hzw' _ (by omega)⟩
  have hp18 : M'.getMem (sl V.sp 0x18) = pp := by
    rw [K3.1 0x18 (by decide) (by decide)]
    rw [hf3.getMem (a := sl V.sp 0x18) fun h => by
      rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · have := sl_toNat hO (o := 0x18) (by decide); omega
      · have := sl_toNat hO (o := 0x18) (by decide); omega]
    exact MachineState.getMem_setMem_eq ..
  have hFl : FlushesAtH M' (sl V.sp 0xc0) flushesSetRust bF := by
    refine flushesAtH_move hF (fun o ho h8' => ?_) fun y ⟨c, hc, hm⟩ => ?_
    · have h1 := hmv o ho h8'
      rw [hmv2 o ho h8']
      rw [show sl V.sp 0x460 + BitVec.ofNat 64 o = sl V.sp (0x460 + o) from addN _ _ _] at h1 ⊢
      rw [K2.1 _ (by omega) (by omega), K1.1 _ (by omega) (by omega)]
      exact h1
    · have hl := hbs c (by simp [hc])
      exact (K3.2 c (List.mem_cons_of_mem _ hl) y hm).trans ((K2.2 c hl y hm).trans ((K1.2 c hl y hm).trans
        (K0.2 c hl y hm)))
  obtain ⟨hAl, h18, h23, hKe, hT0, hT1⟩ := hT'
  refine ⟨bK, b0 ++ b1 ++ (bF ++ [⟨pp.toNat, alignSize 112⟩]), by simpa only [List.append_assoc] using hB', hAl,
    h18, h23, hKe, ⟨b0, b1, bF ++ [_], hT0, hT1, ⟨bF, [_], by rw [tab2_flushes]; exact hFl,
    by rw [hp18]; exact hpad,
    rfl⟩, rfl⟩⟩

set_option rv_sym.heap true in
/-- **Labels 1521 to 1563**: the flushes moved to `sp + 0x460`, the padding allocated (halting on `Err`, the part's
stop), its pointer stored at `sp + 0x18`, zeroed, the flushes moved to `sp + 0xc0`, to `CS2`. -/
theorem segG (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0x70 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W0 V flushesSetRust D r M g lv)
    (k : From V (V.on CS2 (D + alignSize 0x70)) 3128) : At V 3042 r M := by
  obtain ⟨bK, b0, b1, bF, hB, hT, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have hA := hT.1
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nM, hM, hnM⟩ := hO.callees.memset
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3128] with [hL, hnM] using [ha, hM, hH]
  · have hss := V.env.stat_le_stack
    have hlay := V.env.layout
    refine V.env.static_frameW hB.static (W := SW V os0) (by fw_tac) fun a ha => ?_
    have := sw_within (lo := 0x460) (hi := 0x490) (a := 0) (n := 0) hO (os := os0) (by decide) a ha
    omega
  on_goal 3 =>
    have e296 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    have hn := AffErr.of_eq hret1_16 e296 hc
    intro fr st r' m' h10 hacc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    have a112 : alignSize 112 = 112 := by decide
    unfold Room at hr ⊢
    rw [show (112#64 : Word).toNat = 112 from rfl]
    omega
  all_goals
    have e288 : (V.sp + 288#64).toNat = V.sp.toNat + 288 := toNat_add_ofNat (by omega)
    have e296 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), e288]
    have e304 : (V.sp + 304#64).toNat = (V.sp + 288#64).toNat + 16 := by
      rw [toNat_add_ofNat (by omega), e288]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e296 hc
    have hq := hN.ptr (V.sp + 288#64) rfl
    have hD := hN.done (V.sp + 304#64) e304
    have e112 : (112#64 : Word).toNat = 112 := rfl
    have e8 : (8#64 : Word).toNat = 8 := rfl
    have a112 : alignSize 112 = 112 := by decide
    simp only [e112, e8] at hD
    try simp only [e112] at hret2_14 hret2_16 hret2_17
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    rw [a112] at hhi
    rw [← hq] at hlo hhi hal8
  · exact .inr (.inr ⟨by omega, by omega⟩)
  · subst hq
    refine k _ _ _ _ (fin18 hO hB hT hF (by fw_tac) ?_ hret1_14 hD hret2_14 (fun k hk => (hret2_16 k hk).trans rfl)
      hret2_15 (by fw_tac) ?_ (by simp only [MachineState.code_setMem, hret2_18, hret1_17]) (Tactic.rf_get_x2 ..)
      ⟨(Tactic.rf_get_x8 ..).trans hA.2.symm, (Tactic.rf_get_x9 ..).trans hA.1.symm, Tactic.rf_get_x18 ..,
        Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..⟩)
    all_goals
      intro o ho h8
      obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
      all_goals simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc,
        BitVec.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]

end T18

open T18 in
theorem gT18 : GT18 cT18 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + alignSize 40 + alignSize 40 + bytecodeP sF0.push.length sF0.pull.length SetCol.cntBc 2 sOps +
      prodP + memoryColsP sF1.push.length sF1.pull.length (prodRust SetCol.fp SetCol.o 0) SetCol.cnt SetCol.k +
      alignSize 0x70 = D + cT18 := by
    unfold cT18; omega
  refine segA hO' (by unfold cT18; omega) hS hC fun r M g lv h => ?_
  refine segB hO' (by unfold cT18; omega) hS h fun r M g lv h => ?_
  refine segC hO' h fun r M g lv h => ?_
  refine segD hO (by unfold cT18; omega) hS h fun r M g lv h => ?_
  refine segE hO' (by unfold cT18; omega) hS h fun r M g lv h => ?_
  refine segF hO (by unfold cT18; omega) hS h fun r M g lv h => ?_
  refine segG hO' (by omega) hS h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT18
