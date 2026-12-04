/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.F2

  **F2 of `flushes_arith`** (`GF2`, labels 70 to 170): two `constant(ZERO)` operands (an inlined allocation of a
  40-byte terms' buffer each into `sp + 0xf0`, `halt` on `Err`, the part's stop), the five operands moved into their
  buffer, its header `(5, s4, 5)` at `sp + 0x48`, `bytecode` on `aF0`, then `prod(FP, O_A, 0)` and `memory_cols` with
  `VA`, `prod(FP, O_B, 0)` and `memory_cols` with `VB`, from `C70` to `C171` (`Tables/T30.lean`'s shape).

  ## Main definitions

  * `F2.U1`, `F2.U2`: after each constant's terms' buffer (labels 89, 111)
  * `F2.V3`: the operands moved into their buffer (label 134)
  * `F2.X1`, `F2.X2`: after a `prod`; a `Flushes` at `sp + 0x18` (after `bytecode` and each `memory_cols`)

  ## Main results

  * `F2.termBuf_keepB`, `F2.allocZ`, `F2.mvF`: a terms' buffer kept, an inlined constant's allocation, a `Form`
    moved into a buffer's slot
  * `F2.segA` to `F2.segH`, `F2.tailC`
  * `gF2`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.F1
import Rv64mcFaithful.ProofF.Layout.Tables.T30

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl OpBuf TermBufH getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)

namespace F2

variable {V : Ent} {L : Link} {need : Nat}

/-! ## Helpers -/

/-- **A terms' buffer is kept** where its blocks, among `lv`, are. -/
theorem termBuf_keepB {lv : List Hole} {Ms M : MachineState}
    (hk : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a) {p : Word} {f : Form} {bs : List Hole}
    (h : TermBufH Ms p f bs) (hp : p.toNat + 40 < 2 ^ 64) (hbs : ∀ b ∈ bs, b ∈ lv) : TermBufH M p f bs := by
  obtain ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩ := h
  have a40 : alignSize 40 = 40 := by decide
  refine ⟨t, b, bt, ht, rfl, hba, hbz, termAtH_congr hT hp (fun y h1 h2 => hk b (hbs b (by simp)) y ?_)
    fun y ⟨x, hx, hm⟩ => hk x (hbs x (by simp [hx])) y hm⟩
  simp only [Hole.Mem, Hole.stop]; omega

/-- **A `Form` at a frame slot moved into slot `j` of a buffer at `p`** with its three header words. -/
theorem mvF {M M1 : MachineState} {p : Word} {a j : Nat} {f : Form} {bs : List Hole}
    (hF : FormAtH M (sl V.sp a) f bs) (w0 : M1.getMem (p + BitVec.ofNat 64 (24 * j)) = M.getMem (sl V.sp a))
    (w8 : M1.getMem (p + BitVec.ofNat 64 (24 * j + 8)) = M.getMem (sl V.sp (a + 8)))
    (w16 : M1.getMem (p + BitVec.ofNat 64 (24 * j + 16)) = M.getMem (sl V.sp (a + 16)))
    (hk : ∀ y, Layout.InBlocks bs y → M1.getMem y = M.getMem y) :
    FormAtH M1 (p + BitVec.ofNat 64 (24 * j)) f bs := by
  refine Layout.formAtH_move hF w0 ?_ ?_ hk
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN, w8, Tables.sl_add8]
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN, w16, sl, Layout.addN]

/-- A store into the heap window hits no code. -/
theorem nc_heapF (hO : Ok V L need) {M : MachineState} (hc : M.code = V.m0.code) {x : Word}
    (h1 : 0x10000000 ≤ x.toNat) (h2 : x.toNat + 8 ≤ 0x78000000) : noCodeAt M x 8 = true :=
  (hO.pre.2.after hc).noCodeAt (inWindow_iff.2 (by omega)) (by decide)

/-- **An inlined allocation of `constant(0)`'s terms' buffer** (40 bytes, the allocator's result in the slot
`sp + 0xf0`), then the term `([], 0)` stored in the new block: `Base` at `D + alignSize 40` with the block added, the
frame and the blocks in use kept outside the result's slot, the buffer as a `TermBufH`. -/
theorem allocZ (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word}
    {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole} {Q v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp 0xf0 ∨ a = sl V.sp 0xf0 + 8 ∨
      a = sl V.sp 0xf0 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (m1.setMem 2684362760#64 v) M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64)
    (hcd : M'.code = M.code) (h2 : r' .x2 = V.sp) (h9 : r' .x9 = V.R0 .x10) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40) (B ++ [⟨Q.toNat, alignSize 40⟩]) r' M' g'
        (⟨Q.toNat, alignSize 40⟩ :: lv) ∧
      KpG V lv (fun o' => (0xf0 ≤ o' ∧ o' < 0xf0 + 24) ∨ (0xf0 ≤ o' ∧ o' < 0xf0)) M M' ∧
      TermBufH M' Q (constantRust 0) [⟨Q.toNat, alignSize 40⟩] ∧ Q.toNat + 40 ≤ 0x78000000 := by
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have a40 : alignSize 40 = 40 := by decide
  rw [i11] at hlo
  rw [i12, a40] at hhi
  have hf2' : FrameW (fun a => (Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + alignSize 40) ∨ FW V 0xf0 0xf0 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M' :=
    hf2.mono fun a h => .inl ⟨h.1, by rw [a40]; exact h.2⟩
  have hst' : V.env.Static M' := V.env.static_frameW hst hf2 fun a ha => by omega
  obtain ⟨hB', hK⟩ := fa_allocG hO (lo := 0xf0) (hi := 0x108) (o := 0xf0) (w0 := 0xf0) (w1 := 0xf0)
    (by decide) le_rfl (by decide) le_rfl (by decide) hB hf1 hD hf2' hst' hcd h2 h9
  exact ⟨hB', hK, ⟨([], 0), _, [], rfl, rfl, rfl, rfl, Tables.T14.termAtH_const w0 w8 w16
    (w24.trans (by rw [limbs_zero]; rfl)) (w32.trans (by rw [limbs_zero]; rfl))⟩, by omega⟩

/-! ## The two constants -/

/-- **After the first `constant(ZERO)`'s terms' buffer** (label 89): its pointer in `s5`. -/
def U1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob c0 c1 c2 z0, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0) r M g lv ∧
    Alc r ∧ r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧ FlushesAtH M (sl V.sp 0x18) aF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0xc0) (arithOperands.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0xd8) (arithOperands.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x120) (arithOperands.getD 2 {}) c2 ∧ TermBufH M (r .x21) (constantRust 0) z0 ∧
    (r .x21).toNat + 40 ≤ 0x78000000

/-- **`U1` from labels 70 to 88's run**. -/
theorem finA (hO : Ok V L need) {D : Nat} {bF c0 c1 c2 : List Hole} {ob : Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv)
    (hF : FlushesAtH M (sl V.sp 0x18) aF0 bF) (hob : OpBuf (r .x20) ob)
    (h0 : FormAtH M (sl V.sp 0xc0) (arithOperands.getD 0 {}) c0)
    (h1 : FormAtH M (sl V.sp 0xd8) (arithOperands.getD 1 {}) c1)
    (h2' : FormAtH M (sl V.sp 0x120) (arithOperands.getD 2 {}) c2) {m1 M' : MachineState} {Q v : Word}
    {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp 0xf0 ∨ a = sl V.sp 0xf0 + 8 ∨
      a = sl V.sp 0xf0 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (m1.setMem 2684362760#64 v) M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64) (hcd : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h9 : r' .x9 = V.R0 .x10) (hA : Alc r')
    (h18 : r' .x18 = V.R0 .x12) (h19 : r' .x19 = V.R0 .x11) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = Q) :
    U1 V (D + alignSize 40) r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  obtain ⟨hB', hK, hTB, h40⟩ := allocZ hO hB hf1 hD hst hf2 w0 w8 w16 w24 w32 hcd h2 h9
  have hin : ∀ b ∈ bF ++ [ob] ++ c0 ++ c1 ++ c2, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hoa, hos, h8⟩ := hob
  exact ⟨bF, ob, c0, c1, c2, _, hB', hA, h18, h19,
    hK.flushes (by decide) (fun o' h => by omega) hF (fun b hb => hin b (by simp [hb])),
    ⟨by rw [h20]; exact hoa, hos, by rw [h20]; exact h8⟩,
    hK.form (by decide) (fun o' h => by omega) h0 (fun b hb => hin b (by simp [hb])),
    hK.form (by decide) (fun o' h => by omega) h1 (fun b hb => hin b (by simp [hb])),
    hK.form (by decide) (fun o' h => by omega) h2' (fun b hb => hin b (by simp [hb])),
    by rw [h21]; exact hTB, by rw [h21]; exact h40⟩

set_option rv_sym.heap true in
/-- **Labels 70 to 88**: the first `constant(ZERO)`'s terms' 40 bytes allocated (halting on `Err`, the part's
stop), its term stored, to `U1`. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 40 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on C70 D r M g lv)
    (k : ∀ r M g lv, U1 V (D + alignSize 40) r M g lv → At V 178 r M) : At V 140 r M := by
  obtain ⟨bF, ob, c0, c1, c2, hB, hAlc, h18, h19, hF, hob, h0, h1, h2'⟩ := hC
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
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [178] with [hL] using [ha, hH]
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
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 240#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 240#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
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
  refine k _ _ _ _ (finA hO hB hF hob h0 h1 h2' hret1_14 hD (V.env.static_setMem hret1_15 (by rw [eA']; omega))
    ?_ (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by simp only [MachineState.code_setMem, hret1_17])
    (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret)
    ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x8 ..⟩ ((Tactic.rf_get_x18 ..).trans h18)
    ((Tactic.rf_get_x19 ..).trans h19) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..))
  iterate 5 refine FrameW.setMem ?_ ?_
  · exact FrameW.refl _ _
  all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)

/-- **After the second `constant(ZERO)`'s terms' buffer** (label 111): its pointer in `a2`, the first's in `s5`,
`col(O_A, 0)`'s header in `a4` to `a6`. -/
def U2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob c0 c1 c2 z0 z1,
    Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1) r M g lv ∧
    Alc r ∧ r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧ FlushesAtH M (sl V.sp 0x18) aF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0xc0) (arithOperands.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0xd8) (arithOperands.getD 1 {}) c1 ∧
    FormAtH M (sl V.sp 0x120) (arithOperands.getD 2 {}) c2 ∧ TermBufH M (r .x21) (constantRust 0) z0 ∧
    (r .x21).toNat + 40 ≤ 0x78000000 ∧ TermBufH M (r .x12) (constantRust 0) z1 ∧
    (r .x12).toNat + 40 ≤ 0x78000000 ∧ r .x14 = M.getMem (sl V.sp 0xc0) ∧ r .x15 = M.getMem (sl V.sp 0xc8) ∧
    r .x16 = M.getMem (sl V.sp 0xd0)

/-- **`U2` from labels 89 to 110's run**. -/
theorem finB (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : U1 V D r M g lv) {m1 M' : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp 0xf0 ∨ a = sl V.sp 0xf0 + 8 ∨
      a = sl V.sp 0xf0 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) (m1.setMem 2684362760#64 v) M')
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 0#64) (w32 : M'.getMem (Q + 32#64) = 0#64) (hcd : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h9 : r' .x9 = V.R0 .x10) (hA : Alc r')
    (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h12 : r' .x12 = Q) (h14 : r' .x14 = M'.getMem (sl V.sp 0xc0)) (h15 : r' .x15 = M'.getMem (sl V.sp 0xc8))
    (h16 : r' .x16 = M'.getMem (sl V.sp 0xd0)) :
    U2 V (D + alignSize 40) r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  obtain ⟨bF, ob, c0, c1, c2, z0, hB, -, o18, o19, hF, hob, h0, h1, h2', hz0, hz0'⟩ := hC
  obtain ⟨hB', hK, hTB, h40⟩ := allocZ hO hB hf1 hD hst hf2 w0 w8 w16 w24 w32 hcd h2 h9
  have hin : ∀ b ∈ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hoa, hos, h8⟩ := hob
  exact ⟨bF, ob, c0, c1, c2, z0, _, hB', hA, h18.trans o18, h19.trans o19,
    hK.flushes (by decide) (fun o' h => by omega) hF (fun b hb => hin b (by simp [hb])),
    ⟨by rw [h20]; exact hoa, hos, by rw [h20]; exact h8⟩,
    hK.form (by decide) (fun o' h => by omega) h0 (fun b hb => hin b (by simp [hb])),
    hK.form (by decide) (fun o' h => by omega) h1 (fun b hb => hin b (by simp [hb])),
    hK.form (by decide) (fun o' h => by omega) h2' (fun b hb => hin b (by simp [hb])),
    by rw [h21]; exact termBuf_keepB hK.2 hz0 (by omega) fun b hb => hin b (by simp [hb]),
    by rw [h21]; exact hz0', by rw [h12]; exact hTB, by rw [h12]; exact h40, h14, h15, h16⟩

set_option rv_sym.heap true in
/-- **Labels 89 to 110**: the second `constant(ZERO)`'s terms' 40 bytes allocated (halting on `Err`, the part's
stop), `col(O_A, 0)`'s header read, the term stored, to `U2`. -/
theorem segB (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 40 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : U1 V D r M g lv)
    (k : ∀ r M g lv, U2 V (D + alignSize 40) r M g lv → At V 222 r M) : At V 178 r M := by
  obtain ⟨_, _, _, _, _, _, hB, hAlc, -⟩ := id hC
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
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have s192 : (V.sp + 192#64).toNat = V.sp.toNat + 192 := fa_sl_toNat hO (by decide)
  have s200 : (V.sp + 200#64).toNat = V.sp.toNat + 200 := fa_sl_toNat hO (by decide)
  have s208 : (V.sp + 208#64).toNat = V.sp.toNat + 208 := fa_sl_toNat hO (by decide)
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [222] with [hL] using [ha, hH]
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
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 240#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 240#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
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
  refine k _ _ _ _ (finB hO hC hret1_14 hD (V.env.static_setMem hret1_15 (by rw [eA']; omega))
    ?_ (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by rdZ) (by simp only [MachineState.code_setMem, hret1_17])
    (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret)
    ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x8 ..⟩ (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x12 ..) ?_ ?_ ?_)
  · iterate 5 refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)
  all_goals
    simp only [Tactic.rf, sl]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]

/-! ## The operands' buffer and `bytecode` -/

/-- **The operands moved into their buffer** (label 134). -/
def V3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob es, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ es.flatten) r M g lv ∧ Alc r ∧
    r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧ FlushesAtH M (sl V.sp 0x18) aF0 bF ∧ OpBuf (r .x20) ob ∧
    Layout.ArrH 24 FormAtH M (r .x20) arithOperands es ∧ r .x11 = 5#64

/-- **Labels 111 to 133's stores**: from `U2` at `M`, the three `Form`s at frame slots and the two constants'
headers over their terms' buffers stored into the buffer (the memory `M1` differing from `M` only there), to
`V3`. -/
theorem moveS (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : U2 V D r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (fun a => (r .x20).toNat ≤ a.toNat ∧ a.toNat < (r .x20).toNat + 0x78) M M1)
    (w00 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 0)) = r .x14)
    (w08 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 0 + 8)) = r .x15)
    (w016 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 0 + 16)) = r .x16)
    (w10 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 1)) = M.getMem (sl V.sp 0xd8))
    (w18 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 1 + 8)) = M.getMem (sl V.sp 0xe0))
    (w116 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 1 + 16)) = M.getMem (sl V.sp 0xe8))
    (w20 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 2)) = M.getMem (sl V.sp 0x120))
    (w28 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 2 + 8)) = M.getMem (sl V.sp 0x128))
    (w216 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 2 + 16)) = M.getMem (sl V.sp 0x130))
    (w30 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 3)) = 1#64)
    (w38 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 3 + 8)) = r .x21)
    (w316 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 3 + 16)) = 1#64)
    (w40 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 4)) = 1#64)
    (w48 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 4 + 8)) = r .x12)
    (w416 : M1.getMem (r .x20 + BitVec.ofNat 64 (24 * 4 + 16)) = 1#64)
    (hcode : M1.code = M.code) (h2 : r1 .x2 = V.sp) (h9 : r1 .x9 = V.R0 .x10) (hA : Alc r1)
    (h18 : r1 .x18 = r .x18) (h19 : r1 .x19 = r .x19) (h20 : r1 .x20 = r .x20) (h11 : r1 .x11 = 5#64) :
    V3 V D r1 M1 g lv := by
  obtain ⟨bF, ob, c0, c1, c2, z0, z1, hB, -, o18, o19, hFl, ⟨hoa, hos, h8⟩, hc0, hc1, hc2, hz0, hz0', hz1,
    hz1', x14, x15, x16⟩ := hC
  have hfr := hO.fr
  have hA0 := hB.heap.1
  have hp := hB.heap.2.1
  have hin : ∀ b ∈ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1, b ∈ lv := fun b hb =>
    hp.symm.subset (List.mem_append_left _ hb)
  have hnd : (bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1).Nodup :=
    (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA0.1.2.2.1))).1
  have hob : ob ∈ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 := by simp
  have hobl := hin ob hob
  have hbh := fa_blk_bd hO hA0 hobl
  have hal := le_alignSize 0x78
  have hno : ob ∉ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1) := by
    have : (bF ++ ob :: (c0 ++ c1 ++ c2 ++ z0 ++ z1)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 this)).1
  have hne : ∀ b, b ∈ bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1) →
      b ∈ bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 ∧ b ≠ ob := fun b hb =>
    ⟨by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | ((((h | h) | h) | h) | h) <;> simp [h], fun he => hno (he ▸ hb)⟩
  have hfo : FrameW (fun a => ob.Mem a.toNat) M M1 :=
    hf.mono fun a ha => by simp only [Hole.Mem, Hole.stop]; omega
  have hB1 := fa_base_storeB hO hB hob hfo hcode h2 h9
  have hK1 : KpO V (bF ++ (c0 ++ c1 ++ c2 ++ z0 ++ z1)) 0x1a0 0 M M1 :=
    ⟨fun o' ho' _ => hf _ fun hw => by
      have := fa_sl_toNat hO (o := o') (by exact ho'); simp only [Ent.g] at hw; omega, fun c hc y hy => by
      have h' := hne c hc
      have hd := Layout.live_disj hA0 hobl (hin c h'.1) (Ne.symm h'.2)
      simp only [Disj, Hole.Mem, Hole.stop] at hd hy
      exact hf y (by omega)⟩
  have hkc : ∀ cs, (∀ c ∈ cs, c ∈ c0 ++ c1 ++ c2 ++ z0 ++ z1) → ∀ y, Layout.InBlocks cs y →
      M1.getMem y = M.getMem y := fun cs hcs y ⟨c, hc, hm⟩ =>
    hK1.2 c (List.mem_append_right _ (hcs c hc)) y hm
  have m0 := mvF (j := 0) hc0 (w00.trans x14) (w08.trans x15) (w016.trans x16)
    (hkc c0 fun c hc => by simp [hc])
  have m1 := mvF (j := 1) hc1 w10 w18 w116 (hkc c1 fun c hc => by simp [hc])
  have m2 := mvF (j := 2) hc2 w20 w28 w216 (hkc c2 fun c hc => by simp [hc])
  have k0 := termBuf_keepB hK1.2 hz0 (by omega) fun b hb => by simp [hb]
  have k1 := termBuf_keepB hK1.2 hz1 (by omega) fun b hb => by simp [hb]
  have e8 : ∀ j, r .x20 + BitVec.ofNat 64 (24 * j) + 8#64 = r .x20 + BitVec.ofNat 64 (24 * j + 8) := fun j => by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN]
  have e16 : ∀ j, r .x20 + BitVec.ofNat 64 (24 * j) + 16#64 = r .x20 + BitVec.ofNat 64 (24 * j + 16) := fun j => by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN]
  have m3 : FormAtH M1 (r .x20 + BitVec.ofNat 64 (24 * 3)) (constantRust 0) z0 :=
    Tables.T14.formAtH_of_termBuf k0 (by omega) w30 (by rw [e8]; exact w38) (by rw [e16]; exact w316)
  have m4 : FormAtH M1 (r .x20 + BitVec.ofNat 64 (24 * 4)) (constantRust 0) z1 :=
    Tables.T14.formAtH_of_termBuf k1 (by omega) w40 (by rw [e8]; exact w48) (by rw [e16]; exact w416)
  have eB : bF ++ [ob] ++ ([c0] ++ [c1] ++ [c2] ++ [z0] ++ [z1]).flatten =
      bF ++ [ob] ++ c0 ++ c1 ++ c2 ++ z0 ++ z1 := by simp
  refine ⟨bF, ob, [c0] ++ [c1] ++ [c2] ++ [z0] ++ [z1], by rw [eB]; exact hB1, hA, h18.trans o18, h19.trans o19,
    hK1.flushes (by decide) (by decide) hFl (fun b hb => by simp [hb]), ⟨by rw [h20]; exact hoa, hos,
    by rw [h20]; exact h8⟩, ?_, h11⟩
  rw [h20]
  exact ((((Layout.ArrH.nil.snoc m0).snoc m1).snoc m2).snoc m3).snoc m4

set_option rv_sym.heap true in
/-- **Labels 111 to 133**: the operands moved into the buffer. -/
theorem segC (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : U2 V D r M g lv) (k : ∀ r M g lv, V3 V D r M g lv → At V 268 r M) : At V 222 r M := by
  obtain ⟨_, ob, _, _, _, _, _, hB, hAlc, -, -, -, ⟨hoa, hos, h8⟩, -⟩ := id hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := fa_blk_bd hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize 0x78
  have hx20 : 0x20000000 ≤ (r .x20).toNat ∧ (r .x20).toNat + 0x78 ≤ 0x78000000 := by omega
  have e20 : ∀ o, o < 0x78 → (r .x20 + BitVec.ofNat 64 o).toNat = (r .x20).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [268]
  all_goals try refine nc_heapF hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    first | omega | (rw [e20 _ (by decide)]; omega)
  refine k _ _ _ _ (moveS hO hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret)
    ⟨(Tactic.rf_get_x22 ..).trans hAlc.1, (Tactic.rf_get_x8 ..).trans hAlc.2⟩ (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x11 ..))
  t2_mem e20

/-! ## The two `prod`s and `memory_cols` -/

/-- **After a `prod`**: its address `a` at `sp + 0xf0` beside `F` at `sp + 0x18`. -/
def X1 (V : Ent) (F : Flushes) (a : Form) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ bF ba, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ ba) r M g lv ∧ Alc r ∧ r .x18 = V.R0 .x12 ∧
    FlushesAtH M (sl V.sp 0x18) F bF ∧ FormAtH M (sl V.sp 0xf0) a ba

/-- **A `Flushes` at `sp + 0x18`** with the allocator's registers and `multiply` in `s2`. -/
def X2 (V : Ent) (F : Flushes) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D bF r M g lv ∧ Alc r ∧ r .x18 = V.R0 .x12 ∧
    FlushesAtH M (sl V.sp 0x18) F bF

theorem arithOperands_length : arithOperands.length = 5 := rfl

/-- **The header `(5, s4, 5)` and `bytecode`**: from `V3` at `M`, the header stored at `sp + 0x48` (the memory `M2`
differing from `M` only in `[0x48, 0x60)`), `bytecode(&mut sp[0x18], CNT_BC, opcode, sp[0x48])`, to `X2`. -/
theorem tailC (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP 1 1 ArithCol.cntBc V.op arithOperands ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : V3 V D r M g lv)
    {r1 : Reg → Word} {M2 : MachineState} (hf : FrameW (FW V 0x48 0x60) M M2)
    (hh0 : M2.getMem (sl V.sp 0x48) = 5#64) (hh8 : M2.getMem (sl V.sp 0x50) = r .x20)
    (hh16 : M2.getMem (sl V.sp 0x58) = 5#64) (hcode : M2.code = M.code) (h2 : r1 .x2 = V.sp)
    (h9 : r1 .x9 = V.R0 .x10) (hA1 : Alc r1) (h18 : r1 .x18 = r .x18) (h10 : r1 .x10 = sl V.sp 0x18)
    (h11 : r1 .x11 = 12#64) (h12 : r1 .x12 = r .x19) (h13 : r1 .x13 = sl V.sp 0x48) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.bytecode.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, X2 V (aF1 V.op) (D + bytecodeP 1 1 ArithCol.cntBc V.op arithOperands) r M g lv →
      At V pc' r M) :
    At V pc r1 M2 := by
  subst hpc
  have hO' := hO.toOk
  have hfr := hO'.fr
  obtain ⟨bF, ob, es, hB, -, o18, o19, hFl, ⟨hoa, hos, h8⟩, hE, -⟩ := hQ
  have hA := hB.heap.1
  have hin : ∀ b ∈ bF ++ [ob] ++ es.flatten, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hbh := fa_blk_bd hO' hA hobl
  have hal := le_alignSize 0x78
  have hB2 := fa_base_keep hO' hB hf (by decide) hcode h2 h9
  have hK2 : KpO V lv 0x48 24 M M2 :=
    ⟨fun o' ho' hw => Frame.fw_out hO'.ctx hf ho' (by omega), fun c hc a ha => hf a (Frame.fw_blk hO'.ctx hA hc a
      (by simp only [Hole.Mem, Hole.stop] at ha; exact ha.2))⟩
  have hF2 := hK2.flushes (by decide) (by decide) hFl fun b hb => hin b (by simp [hb])
  have hE2 : Layout.ArrH 24 FormAtH M2 (r .x20) arithOperands es :=
    Layout.ArrH.keepF hE (by rw [arithOperands_length]; omega) fun y hy => hf y fun hw => by
      unfold FW Frame.FW at hw
      simp only [Ent.g] at hw
      rcases hy with hy | ⟨b, hb, hm⟩
      · rw [arithOperands_length] at hy; omega
      · have := fa_blk_bd hO' hA (hin b (by simp [hb])); simp only [Hole.Mem, Hole.stop] at hm; omega
  have hV : FormsAtH M2 (sl V.sp 0x48) arithOperands ([ob] ++ es.flatten) := by
    refine Layout.VecAtH.of_arr (cap := 5) ?_ ?_ ?_ (by rw [arithOperands_length]) (by decide)
      (by simp only [GenF.Layouts.Form.byteSize]; omega) (.inr ⟨by decide, ob, rfl, hoa, by rw [hos]; rfl⟩) hE2
    · rw [sl, Layout.addN]; exact hh0
    · rw [sl, Layout.addN]; exact hh8
    · rw [sl, Layout.addN, arithOperands_length]; exact hh16
  refine fa_bytecode_call hO (f := aF0) (cnt := ArithCol.cntBc) (opc := V.op) hP hS hB2 (Bo := [])
    (List.Perm.of_eq (by simp)) hi hc (o := 0x18) (ov := 0x48) (by decide) (by decide) (by decide) (by decide) h10
    (by rw [h11]; rfl) (by rw [h12, o19]) h13 hF2 hV fun r' M' g' lv' bs hB' hF' habi _ => k r' M' g' lv'
      ⟨bs, hB', F1.alc_abi hA1 habi, habi.2.2.2.1.trans (h18.trans o18), hF'⟩

set_option rv_sym.heap true in
/-- **Labels 134 to 142**: the header, `bytecode`'s arguments. -/
theorem segD (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP 1 1 ArithCol.cntBc V.op arithOperands ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hQ : V3 V D r M g lv)
    (k : ∀ r M g lv, X2 V (aF1 V.op) (D + bytecodeP 1 1 ArithCol.cntBc V.op arithOperands) r M g lv →
      At V 286 r M) :
    At V 268 r M := by
  have hO' := hO.toOk
  obtain ⟨_, _, _, hB, hAlc, -, -, -, -, -, h11⟩ := id hQ
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [285]
  refine tailC hO hP hS hQ ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    ((Tactic.rf_get_x9 ..).trans hB.sret) ⟨(Tactic.rf_get_x22 ..).trans hAlc.1, (Tactic.rf_get_x8 ..).trans hAlc.2⟩
    (Tactic.rf_get_x18 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    (Tactic.rf_get_x13 ..) (by body_at) (callee_site hL.bytecode hL.s9 (Tactic.rf_get_x1 ..)) rfl k
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fa_fw_sl hO' (by decide) (by decide) (by decide)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]
  all_goals exact h11

set_option rv_sym.heap true in
/-- **Labels 143 to 148**: `prod(FP, O_A, 0)` into `sp + 0xf0`. -/
theorem segE (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : X2 V (aF1 V.op) D r M g lv)
    (k : ∀ r M g lv, X1 V (aF1 V.op) (prodRust ArithCol.fp ArithCol.oA 0) (D + prodP) r M g lv → At V 298 r M) :
    At V 286 r M := by
  obtain ⟨bF, hB, hA, h18, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [297]
  refine fa_prod_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.prod hL.s10 (Tactic.rf_get_x1 ..)) (o := 0xf0) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bF, bc, hB',
      F1.alc_abi ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), hK.flushes (by decide) (by decide) hF hin, ?_⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 149 to 156**: `memory_cols(&mut sp[0x18], sp[0xf0], CNT_A, VA)`. -/
theorem segF (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP 2 2 (prodRust ArithCol.fp ArithCol.oA 0) ArithCol.cntA ArithCol.va ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V (aF1 V.op) (prodRust ArithCol.fp ArithCol.oA 0) D r M g lv)
    (k : ∀ r M g lv, X2 V (aF2 V.op)
      (D + memoryColsP 2 2 (prodRust ArithCol.fp ArithCol.oA 0) ArithCol.cntA ArithCol.va) r M g lv →
      At V 314 r M) : At V 298 r M := by
  have hO' := hO.toOk
  obtain ⟨bF, ba, hB, hA, h18, hF, hFa⟩ := hC
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [313]
  exact fa_memoryCols_call hO (f := aF1 V.op) (cols := GenF.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (cnt := ArithCol.cntA) hP hS (base_regs hO' hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (Bo := []) (bF := bF) (abs := ba) (List.Perm.of_eq (by simp)) (by body_at)
    (callee_site hL.memoryCols hL.s11 (Tactic.rf_get_x1 ..)) (o := 0x18) (oa := 0xf0) (by decide) (by decide)
    (by decide) (by decide) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO'.fx.dVA) (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    hF hFa fun r' M' g' lv' bs hB' hF' habi _ => k r' M' g' lv' ⟨bs, hB',
      F1.alc_abi ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), hF'⟩

set_option rv_sym.heap true in
/-- **Labels 157 to 162**: `prod(FP, O_B, 0)` into `sp + 0xf0`. -/
theorem segG (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : X2 V (aF2 V.op) D r M g lv)
    (k : ∀ r M g lv, X1 V (aF2 V.op) (prodRust ArithCol.fp ArithCol.oB 0) (D + prodP) r M g lv → At V 326 r M) :
    At V 314 r M := by
  obtain ⟨bF, hB, hA, h18, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [325]
  refine fa_prod_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.prod hL.s12 (Tactic.rf_get_x1 ..)) (o := 0xf0) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bF, bc, hB',
      F1.alc_abi ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), hK.flushes (by decide) (by decide) hF hin, ?_⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 163 to 170**: `memory_cols(&mut sp[0x18], sp[0xf0], CNT_B, VB)`, to `C171`. -/
theorem segH (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP 3 3 (prodRust ArithCol.fp ArithCol.oB 0) ArithCol.cntB ArithCol.vb ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V (aF2 V.op) (prodRust ArithCol.fp ArithCol.oB 0) D r M g lv)
    (k : From V (V.on C171 (D + memoryColsP 3 3 (prodRust ArithCol.fp ArithCol.oB 0) ArithCol.cntB ArithCol.vb))
      342) : At V 326 r M := by
  have hO' := hO.toOk
  obtain ⟨bF, ba, hB, hA, h18, hF, hFa⟩ := hC
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [341]
  exact fa_memoryCols_call hO (f := aF2 V.op) (cols := GenF.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (cnt := ArithCol.cntB) hP hS (base_regs hO' hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (Bo := []) (bF := bF) (abs := ba) (List.Perm.of_eq (by simp)) (by body_at)
    (callee_site hL.memoryCols hL.s13 (Tactic.rf_get_x1 ..)) (o := 0x18) (oa := 0xf0) (by decide) (by decide)
    (by decide) (by decide) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO'.fx.dVB) (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    hF hFa fun r' M' g' lv' bs hB' hF' habi _ => k r' M' g' lv' ⟨bs, hB',
      F1.alc_abi ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), hF'⟩

end F2

open F2 in
theorem gF2 : GF2 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + alignSize 40 + alignSize 40 + bytecodeP 1 1 ArithCol.cntBc V.op arithOperands + prodP +
      memoryColsP 2 2 (prodRust ArithCol.fp ArithCol.oA 0) ArithCol.cntA ArithCol.va + prodP +
      memoryColsP 3 3 (prodRust ArithCol.fp ArithCol.oB 0) ArithCol.cntB ArithCol.vb = D + cF2 V.op := by
    simp only [cF2, GenF.Layouts.VecUsizeE.byteSize]; omega
  refine segA hO' (by omega) hS hC fun r M g lv h => ?_
  refine segB hO' (by omega) hS h fun r M g lv h => ?_
  refine segC hO' h fun r M g lv h => ?_
  refine segD hO (by omega) hS h fun r M g lv h => ?_
  refine segE hO' (by omega) hS h fun r M g lv h => ?_
  refine segF hO (by omega) hS h fun r M g lv h => ?_
  refine segG hO' (by omega) hS h fun r M g lv h => ?_
  refine segH hO (by omega) hS h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.gF2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.gF2
