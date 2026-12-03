/-
  Rv64mcFaithful.ProofF.Layout.Tables.T16

  **T16 of `tables`** (`GT16`, labels 1292 to 1385): the result's buffer (`0x1e0` bytes, the inlined
  `GlobalAlloc::alloc` with its result in `sp + 0x120`, `halt` on `Err`, the part's stop), its pointer in `s5`; then
  `XOR`'s and `MUL`'s tables: each `flushes_arith` into `sp + 0x120` (`flushesArith_call`), its padding (`0xd0` bytes
  allocated the same way, its pointer in `s8`, then `s9`, zeroed by `memset`), its flushes moved to `sp + 0x60`, then
  `sp + 0x90`; finally `Flushes::default()` at `sp + 0x120`, from `CP` to `CF`.

  ## Main definitions

  * `T16.S1`: after `flushes_arith(XOR, false)`; `T16.P2`: `XOR`'s padding zeroed; `T16.S2`: after
    `flushes_arith(MUL, true)`; `T16.P3`: `MUL`'s padding zeroed

  ## Main results

  * in `T16`: `allocS` (an inlined allocation into a frame slot), `padS` (an inlined allocation zeroed by `memset`),
    `moveT` (a table's flushes moved from `sp + 0x120`), `pad0`, `pad1`, `fl0`, `fl1`, `kept5`, `tailA`, `tailB`,
    `segA`, `segB1`, `segB2`, `segC1`, `segC2`
  * `gT16`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallCl
import Rv64mcFaithful.ProofF.Layout.Tables.CallAS
import Rv64mcFaithful.ProofF.Layout.Tables.T26
import Rv64mcFaithful.ProofF.Layout.Tables.T6
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.Proof.Bytecode.StartsB

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T16

/-- **After `flushes_arith(XOR, false)`** (label 1311): its flushes at `sp + 0x120`. -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bX, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bX) r M g lv ∧ Alc r ∧ Kept V.sp r M bK ∧
    FlushesAtH M (sl V.sp 0x120) (flushesArithRust 0 false) bX

/-- **`XOR`'s padding zeroed** (label 1330): its buffer at `s8`. -/
def P2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bX bp, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bX ++ bp) r M g lv ∧ Alc r ∧ Kept V.sp r M bK ∧
    FlushesAtH M (sl V.sp 0x120) (flushesArithRust 0 false) bX ∧
    EBufH M (r .x24) ((tab 0).padding.map Model.limbs) bp

/-- **After `flushes_arith(MUL, true)`** (label 1347): `XOR`'s table at `sp + 0x60` and `s8`, `MUL`'s flushes at
`sp + 0x120`. -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 bX, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ bX) r M g lv ∧ Alc r ∧ Kept V.sp r M bK ∧
    TabAt M (sl V.sp 0x60) (r .x24) (tab 0) b0 ∧ FlushesAtH M (sl V.sp 0x120) (flushesArithRust 1 true) bX

/-- **`MUL`'s padding zeroed** (label 1368): its buffer at `s9`; `s2 = 8`, `s7 = sp + 0x520`. -/
def P3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 bX bp, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ bX ++ bp) r M g lv ∧ Alc r ∧
    r .x18 = 8#64 ∧ r .x23 = sl V.sp 0x520 ∧ Kept V.sp r M bK ∧ TabAt M (sl V.sp 0x60) (r .x24) (tab 0) b0 ∧
    FlushesAtH M (sl V.sp 0x120) (flushesArithRust 1 true) bX ∧
    EBufH M (r .x25) ((tab 1).padding.map Model.limbs) bp

variable {V : Ent} {L : Link} {need : Nat}

theorem fl0 : (tab 0).flushes = flushesArithRust 0 false := rfl

theorem fl1 : (tab 1).flushes = flushesArithRust 1 true := rfl

/-- `KECCAK`'s table is table 5. -/
theorem kept5 {M : MachineState} {p : Word} {bF bp : List Hole}
    (hF : FlushesAtH M (sl V.sp 0x30) flushesKeccakRust bF) (hP : EBufH M p (keccakPaddingRust.map Model.limbs) bp) :
    TabAt M (sl V.sp 0x30) p (tab 5) (bF ++ bp) :=
  ⟨bF, bp, hF, hP, rfl⟩

theorem pad0 : (tab 0).padding.map Model.limbs = List.replicate 13 (0#64, 0#64) := by
  rw [show (tab 0).padding = List.replicate 13 0 from rfl, List.map_replicate, Model.limbs_zero]; rfl

theorem pad1 : (tab 1).padding.map Model.limbs = List.replicate 13 (0#64, 0#64) := by
  rw [show (tab 1).padding = List.replicate 13 0 from rfl, List.map_replicate, Model.limbs_zero]; rfl

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + o`**, `used` updated after it: `Base` at
`D + alignSize s` with the block added, and `KpO` for the blocks in use before. -/
theorem allocS (hO : Ok V L need) {D s o : Nat} (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598) {B : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + BitVec.ofNat 64 o ∨
      a = V.sp + BitVec.ofNat 64 o + 8 ∨ a = V.sp + BitVec.ofNat 64 o + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v)) (hc : m1.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' (m1.setMem 2684362760#64 v)
      g' (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv o 24 M (m1.setMem 2684362760#64 v) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have e0 : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := toNat_add_ofNat (by omega)
  have e8 : (V.sp + BitVec.ofNat 64 o + 8).toNat = V.sp.toNat + o + 8 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + BitVec.ofNat 64 o + 16).toNat = V.sp.toNat + o + 16 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + o ≤ a.toNat ∧
      a.toNat < V.sp.toNat + o + 24) r M) M (m1.setMem 2684362760#64 v) := by
    refine (hf1.mono fun a ha => ?_).setMem ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
  exact base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) ho1 ho2
    hD.mem (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst
    (by simp only [MachineState.code_setMem, hc]) h2

/-- **Label 1310**: `flushes_arith(XOR, false)` into `sp + 0x120`, to `S1`. -/
theorem tailA (hO : OkP V L need) {D P : Nat} (hP : D + flushesArithP 0 false ≤ P) (hS : Stops V P)
    {bK : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D bK r M g lv) (hAlc : Alc r) (hKe : Kept V.sp r M bK)
    (h10 : r .x10 = sl V.sp 0x120) (h11 : r .x11 = 0#64) (h12 : r .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.flushesArith.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S1 V (D + flushesArithP 0 false) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  have hin : ∀ b ∈ bK, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine flushesArith_call hO hP hS hB hi hc (os := 0x120) (by decide) (by decide) (by decide) h10
    (by rw [h11]; rfl) (by rw [h12]; rfl) fun r' M' g' lv' bs hB' hF' habi hK => ?_
  obtain ⟨-, a8, a9, -, a19, -, a21, -, -, -, -, -, -⟩ := id habi
  exact k r' M' g' lv' ⟨bK, bs, hB', ⟨a9.trans hAlc.1, a8.trans hAlc.2⟩,
    hK.kept (.inl (by decide)) hKe hin a21 a19,
    hF'⟩

/-- **An inlined allocation of `0xd0` bytes, its result in the slot `sp + 0x460`**, `used` updated, the block zeroed
by `memset`: `Base` at `D + alignSize 0xd0` with the block added, `KpO` for the blocks in use before, and the block
a padding of thirteen zeros. -/
theorem padS (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M m1 m3 : MachineState}
    {g g' : LHeap} {lv : List Hole} {pp v : Word} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 208 8 pp.toNat g' (m1.setMem 2684362760#64 v))
    (hf3 : FrameW (StackW V.env V.sp (fun a => pp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < pp.toNat + 208))
      (m1.setMem 2684362760#64 v) m3)
    (hz : ∀ k < 208, m3.getByte (pp + BitVec.ofNat 64 k) = 0#8) (hst3 : V.env.Static m3) (hc : m3.code = M.code)
    (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 208) (B ++ [⟨pp.toNat, alignSize 208⟩]) r' m3 g'
        (⟨pp.toNat, alignSize 208⟩ :: lv) ∧ KpO V lv 0x460 24 M m3 ∧
      EBufH m3 pp (List.replicate 13 (0#64, 0#64)) [⟨pp.toNat, alignSize 208⟩] := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have a208 : alignSize 208 = 208 := by decide
  rw [a208] at hhi
  have hx2 := hB.hsp
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have hblk : ∀ a : Word, pp.toNat / 8 * 8 ≤ a.toNat → a.toNat < pp.toNat + 208 →
      (⟨pp.toNat, alignSize 208⟩ : Hole).Mem a.toNat := fun a h1 h3 => by
    simp only [Hole.Mem, Hole.stop, a208]; omega
  have hA3 : AllocAt V.env.alloc m3 g' (⟨pp.toNat, alignSize 208⟩ :: lv) := allocAt_frame hD.mem hf3 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact keepA_out hD.mem.1 (by omega)
    · exact hD.keepA (hblk a h1 h3)
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x460 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x460 + 24) r M) M m3 := by
    refine FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf3 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 1120#64 + 8).toNat = V.sp.toNat + 0x468 := by rw [BitVec.toNat_add, e0]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 1120#64 + 16).toNat = V.sp.toNat + 0x470 := by rw [BitVec.toNat_add, e0]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
  obtain ⟨hB', hK⟩ := base_call hO hB (regs := r) (bufs := [⟨pp.toNat, alignSize 208⟩]) hx2 (fun a ha => ha)
    (by decide) (by decide) hA3 (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst3 hc h2
  refine ⟨hB', hK, by simp only [List.length_replicate, GenF.Layouts.E.byteSize]; omega,
    .inr ⟨by decide, _, rfl, rfl, by simp only [List.length_replicate, GenF.Layouts.E.byteSize]⟩, fun k hk => ?_⟩
  have hzw := Rv64mc.Proof.Bytecode.StartsB.starts_zero (K := 25) (M := m3) hal8 (by omega) hz
  simp only [List.length_replicate] at hk
  simp only [List.getElem_replicate, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, addN]
  exact ⟨by rw [show 16 * k + 0 = 8 * (2 * k) by omega]; exact hzw _ (by omega),
    by rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hzw _ (by omega)⟩

set_option rv_sym.heap true in
/-- **Labels 1292 to 1309**: the result's buffer allocated (halting on `Err`, the part's stop), its pointer in `s5`,
`used` updated, `flushes_arith(XOR, false)`'s arguments. -/
theorem segA (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT16)) {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hC : V.on CP D r M g lv)
    (k : ∀ r M g lv, S1 V (D + alignSize 0x1e0 + flushesArithP 0 false) r M g lv → At V 2622 r M) :
    At V 2584 r M := by
  obtain ⟨bF, bp, hB, hAlc, hF, hP⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 288#64).toNat = V.sp.toNat + 0x120 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 304#64).toNat = (V.sp + 288#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2621] with [hL] using [ha, hH]
  · exact hB.static
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 288#64) rfl
    have hD := hN.done (V.sp + 304#64) e16
    simp only [show (480#64 : Word).toNat = 480 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hal8 := hD.al8
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 304#64)) (by rw [eA]; omega)
    obtain ⟨hB', hK⟩ := allocS hO' (o := 0x120) (by decide) (by decide) hB hret1_14 hD hst hret1_17
      (Tactic.rf_get_x2 ..)
    have hin : ∀ b ∈ bF ++ bp, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
    refine tailA hO (by unfold cT16; omega) hS (base_perm hB' List.perm_append_comm)
      ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩
      ⟨_, bF ++ bp, by rw [Tactic.rf_get_x21], rfl, by rw [Tactic.rf_get_x21]; exact hal8,
        by rw [Tactic.rf_get_x19]; exact hK.tabAt (by decide) (by decide) (kept5 hF hP) hin, rfl⟩
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
      (callee_site hL.flushesArith hL.s73 (Tactic.rf_get_x1 ..)) rfl k
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    unfold cT16 at hr
    rw [show (480#64 : Word).toNat = 480 from rfl]
    omega

set_option rv_sym.heap true in
/-- **Labels 1311 to 1329**: `XOR`'s padding allocated (halting on `Err`, the part's stop), its pointer in `s8`,
`used` updated, zeroed by `memset`, to `P2`. -/
theorem segB1 (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0xd0 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, P2 V (D + alignSize 0xd0) r M g lv → At V 2660 r M) : At V 2622 r M := by
  obtain ⟨bK, bX, hB, hAlc, hKe, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nM, hM, hnM⟩ := hO.callees.memset
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1128#64).toNat = (V.sp + 1120#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1136#64).toNat = (V.sp + 1120#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hinK : ∀ b ∈ bK, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  have hinX : ∀ b ∈ bX, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  unfold At
  rv_introT hR
  rv_symTH hp stop [2660] with [hL, hnM] using [ha, hM, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       rw [show (208#64 : Word).toNat = 208 from rfl]
       omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1120#64) rfl
    have hD := hN.done (V.sp + 1136#64) e16
    simp only [show (208#64 : Word).toNat = 208 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    try simp only [show (208#64 : Word).toNat = 208 from rfl] at hret2_14 hret2_16 hret2_17
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have a208 : alignSize 208 = 208 := by decide
    rw [a208] at hhi
    rw [← hq] at hlo hhi hal8
  · subst hq
    simp only [show (208#64 : Word).toNat = 208 from rfl]
    exact .inr (.inr ⟨by omega, by omega⟩)
  · subst hq
    obtain ⟨hB', hK, hpad⟩ := padS hO hB hret1_14 hD hret2_14 (fun k hk => (hret2_16 k hk).trans rfl) hret2_15
      (by simp only [MachineState.code_setMem, hret2_18, hret1_17]) (Tactic.rf_get_x2 ..)
    refine k _ _ _ _ ⟨bK, bX, [_], hB', ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩,
      hK.kept (.inl (by decide)) hKe hinK (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..),
      hK.flushes (by decide) (by decide) hF hinX, ?_⟩
    rw [Tactic.rf_get_x24, pad0]; exact hpad

/-- **Label 1346**: `flushes_arith(MUL, true)` into `sp + 0x120`, to `S2`. -/
theorem tailB (hO : OkP V L need) {D P : Nat} (hP : D + flushesArithP 1 true ≤ P) (hS : Stops V P)
    {bK b0 : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0) r M g lv) (hAlc : Alc r) (hKe : Kept V.sp r M bK)
    (hT : TabAt M (sl V.sp 0x60) (r .x24) (tab 0) b0)
    (h10 : r .x10 = sl V.sp 0x120) (h11 : r .x11 = 1#64) (h12 : r .x12 = 1#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.flushesArith.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S2 V (D + flushesArithP 1 true) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  have hinK : ∀ b ∈ bK, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  have hin0 : ∀ b ∈ b0, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  refine flushesArith_call hO hP hS hB hi hc (os := 0x120) (by decide) (by decide) (by decide) h10
    (by rw [h11]; rfl) (by rw [h12]; rfl) fun r' M' g' lv' bs hB' hF' habi hK => ?_
  obtain ⟨-, a8, a9, -, a19, -, a21, -, -, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, b0, bs, hB', ⟨a9.trans hAlc.1, a8.trans hAlc.2⟩,
    hK.kept (.inl (by decide)) hKe hinK a21 a19, ?_, hF'⟩
  rw [a24]; exact hK.tabAt (by decide) (.inl (by decide)) hT hin0

/-- **A table's flushes moved** from `sp + 0x120` to `sp + d` by stores into the slots `os` (from `sp + lo`, below
`sp + lo + n`), its padding at `p`: `Base`, `Kept` and `KpO` kept, the table at `sp + d`. -/
theorem moveT (hO : Ok V L need) {os : List Nat} {lo n d : Nat} (hos : ∀ o ∈ os, lo ≤ o ∧ o < lo + n)
    (h1 : 0x60 ≤ lo) (h3 : lo + n ≤ 0x598) {t : TableRust} {p : Word} {D : Nat} {bK bX bp : List Hole}
    {B : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (hin : ∀ b ∈ bK ++ bX ++ bp, b ∈ lv)
    (hKe : Kept V.sp r M bK)
    (hF : FlushesAtH M (sl V.sp 0x120) t.flushes bX) (hE : EBufH M p (t.padding.map Model.limbs) bp)
    (hf : FrameW (SW V os) M M')
    (hw : ∀ o, o < 48 → o % 8 = 0 → M'.getMem (sl V.sp d + BitVec.ofNat 64 o) =
      M.getMem (sl V.sp 0x120 + BitVec.ofNat 64 o))
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv ∧ KpO V lv lo n M M' ∧
      Kept V.sp r' M' bK ∧ TabAt M' (sl V.sp d) p t (bX ++ bp) := by
  have hK := T6.kpO_sw (lo := lo) (n := n) hO hB.heap.1 hf hos
  refine ⟨base_keepW hO hB hf (fun x hx => (sw_within (a := 0) (n := 0) hO (fun o ho => by
      have := hos o ho; omega) x hx).imp_right And.left) hc h2, hK,
    hK.kept (.inl h1) hKe (fun b hb => hin b (by simp [hb])) h21 h19,
    bX, bp, flushesAtH_move hF hw fun y ⟨c, hc, hm⟩ => hK.2 c (hin c (by simp [hc])) y hm,
    Rv64mc.ProofF.Layout.Tables.ebuf_keep hE fun c hc a ha => hK.2 c (hin c (by simp [hc])) a ha, rfl⟩

/-- The frame slots labels 1336 to 1341 store into. -/
abbrev osB : List Nat := [0x60, 0x68, 0x70, 0x78, 0x80, 0x88]

set_option rv_sym.heap true in
/-- **Labels 1330 to 1345**: `XOR`'s flushes moved to `sp + 0x60`, `flushes_arith(MUL, true)`'s arguments. -/
theorem segB2 (hO : OkP V L need) {D P : Nat} (hP : D + flushesArithP 1 true ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : P2 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + flushesArithP 1 true) r M g lv → At V 2694 r M) : At V 2660 r M := by
  obtain ⟨bK, bX, bp, hB, hAlc, hKe, hF, hE⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have hWs : WindowsH V.env V.top M := hO'.pre.2.after hB.code
  unfold At
  rv_introT hR
  rv_symTH hp stop [2693]
  all_goals try (with_reducible refine sl_win hO' ?_); decide
  all_goals try (with_reducible refine sl_al hO' ?_ ?_) <;> decide
  all_goals try (with_reducible refine sl_nc hO' ?_ ?_) <;>
    first | decide | simp only [MachineState.code_setMem, hB.code]
  have hf : FrameW (SW V osB) M ((((((M.setMem (V.sp + 96#64) (M.getMem (V.sp + 288#64))).setMem (V.sp + 104#64)
      (M.getMem (V.sp + 296#64))).setMem (V.sp + 112#64) (M.getMem (V.sp + 304#64))).setMem (V.sp + 120#64)
      (M.getMem (V.sp + 312#64))).setMem (V.sp + 128#64) (M.getMem (V.sp + 320#64))).setMem (V.sp + 136#64)
      (M.getMem (V.sp + 328#64))) := by fw_tac
  have H := fun (r' : Reg → Word) (h2 : r' .x2 = V.sp) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) =>
    moveT hO' (lo := 0x60) (n := 0x30) (d := 0x60) (by decide) (by decide) (by decide) hB
      (fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)) hKe
      (by rw [fl0]; exact hF) hE hf (fun o h1 h2 => by
        interval_cases o <;> (try omega) <;>
          simp (disch := decide) only [sl, addN, Nat.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.code_setMem]) h2 h19 h21
  refine tailB hO hP hS (bK := bK) (b0 := bX ++ bp) (g := g) (lv := lv) ?_
    ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩ ?_ ?_ (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.flushesArith hL.s76 (Tactic.rf_get_x1 ..)) rfl k
  · rw [← List.append_assoc]; refine (H _ ?_ ?_ ?_).1
    exacts [Tactic.rf_get_x2 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..]
  · refine (H _ ?_ ?_ ?_).2.2.1
    exacts [Tactic.rf_get_x2 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..]
  · rw [Tactic.rf_get_x24]; exact (H r h2 rfl rfl).2.2.2

set_option rv_sym.heap true in
/-- **Labels 1347 to 1367**: `MUL`'s padding allocated (halting on `Err`, the part's stop), its pointer in `s9`,
`used` updated, zeroed by `memset`, `s2 = 8`, `s7 = sp + 0x520`, to `P3`. -/
theorem segC1 (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0xd0 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, P3 V (D + alignSize 0xd0) r M g lv → At V 2736 r M) : At V 2694 r M := by
  obtain ⟨bK, b0, bX, hB, hAlc, hKe, hT, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nM, hM, hnM⟩ := hO.callees.memset
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1128#64).toNat = (V.sp + 1120#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1136#64).toNat = (V.sp + 1120#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hinK : ∀ b ∈ bK, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  have hin0 : ∀ b ∈ b0, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  have hinX : ∀ b ∈ bX, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp [hb])
  unfold At
  rv_introT hR
  rv_symTH hp stop [2736] with [hL, hnM] using [ha, hM, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       rw [show (208#64 : Word).toNat = 208 from rfl]
       omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1120#64) rfl
    have hD := hN.done (V.sp + 1136#64) e16
    simp only [show (208#64 : Word).toNat = 208 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    try simp only [show (208#64 : Word).toNat = 208 from rfl] at hret2_14 hret2_16 hret2_17
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have a208 : alignSize 208 = 208 := by decide
    rw [a208] at hhi
    rw [← hq] at hlo hhi hal8
  · subst hq
    simp only [show (208#64 : Word).toNat = 208 from rfl]
    exact .inr (.inr ⟨by omega, by omega⟩)
  · subst hq
    obtain ⟨hB', hK, hpad⟩ := padS hO hB hret1_14 hD hret2_14 (fun k hk => (hret2_16 k hk).trans rfl) hret2_15
      (by simp only [MachineState.code_setMem, hret2_18, hret1_17]) (Tactic.rf_get_x2 ..)
    refine k _ _ _ _ ⟨bK, b0, bX, [_], hB', ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, Tactic.rf_get_x18 ..,
      Tactic.rf_get_x23 .., hK.kept (.inl (by decide)) hKe hinK (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..), ?_,
      hK.flushes (by decide) (by decide) hF hinX, ?_⟩
    · rw [Tactic.rf_get_x24]; exact hK.tabAt (by decide) (.inl (by decide)) hT hin0
    · rw [Tactic.rf_get_x25, pad1]; exact hpad

/-- The frame slots labels 1374 to 1385 store into. -/
abbrev osC : List Nat := [0x90, 0x98, 0xa0, 0xa8, 0xb0, 0xb8, 0x120, 0x128, 0x130, 0x138, 0x140, 0x148]

set_option rv_sym.heap true in
/-- **Labels 1368 to 1385**: `MUL`'s flushes moved to `sp + 0x90`, `Flushes::default()` at `sp + 0x120`, to `CF`. -/
theorem segC2 (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : P3 V D r M g lv) (k : ∀ r M g lv, V.on CF D r M g lv → At V 2772 r M) : At V 2736 r M := by
  obtain ⟨bK, b0, bX, bp, hB, hAlc, h18, h23, hKe, hT, hF, hE⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hin : ∀ b ∈ bK ++ b0 ++ bX ++ bp, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hR := And.intro h2 (And.intro hAlc.1 (And.intro hAlc.2 h18))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2772]
  all_goals try (with_reducible refine sl_nc hO ?_ ?_) <;>
    first | decide | simp only [MachineState.code_setMem, hB.code]
  have hf : FrameW (SW V osC) M ((((((((((((M.setMem (V.sp + 144#64) (M.getMem (V.sp + 288#64))).setMem
      (V.sp + 152#64) (M.getMem (V.sp + 296#64))).setMem (V.sp + 160#64) (M.getMem (V.sp + 304#64))).setMem
      (V.sp + 168#64) (M.getMem (V.sp + 312#64))).setMem (V.sp + 176#64) (M.getMem (V.sp + 320#64))).setMem
      (V.sp + 184#64) (M.getMem (V.sp + 328#64))).setMem (V.sp + 288#64) 0#64).setMem (V.sp + 296#64) 8#64).setMem
      (V.sp + 304#64) 0#64).setMem (V.sp + 312#64) 0#64).setMem (V.sp + 320#64) 8#64).setMem (V.sp + 328#64) 0#64) := by
    fw_tac
  have H := fun (r' : Reg → Word) (h2 : r' .x2 = V.sp) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) =>
    moveT hO (lo := 0x90) (n := 0xc0) (d := 0x90) (bK := bK) (bX := bX) (bp := bp) (by decide) (by decide)
      (by decide) hB
      (fun b hb => hin b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with (h | h) | h <;> simp only [h, true_or, or_true]))
      hKe (by rw [fl1]; exact hF) hE hf
      (fun o h1 h2 => by
        interval_cases o <;> (try omega) <;>
          simp (disch := decide) only [sl, addN, Nat.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.code_setMem]) h2 h19 h21
  refine k _ _ g lv ⟨bK, b0, bX ++ bp, ?_, ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩,
    (Tactic.rf_get_x23 ..).trans h23, ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc]; refine (H _ ?_ ?_ ?_).1
    exacts [Tactic.rf_get_x2 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..]
  · refine (H _ ?_ ?_ ?_).2.2.1
    exacts [Tactic.rf_get_x2 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..]
  · rw [Tactic.rf_get_x24]
    exact (H r h2 rfl rfl).2.1.tabAt (by decide) (.inl (by decide)) hT fun b hb => hin b (by simp [hb])
  · rw [Tactic.rf_get_x25]; exact (H r h2 rfl rfl).2.2.2
  · apply flushes_default <;>
      simp (disch := decide) only [sl, addN, Nat.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]

end T16

open T16 in
theorem gT16 : GT16 cT16 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  refine segA hO hS hC fun r M g lv h => ?_
  refine segB1 hO' (P := D + cT16) (by unfold cT16; omega) hS h fun r M g lv h => ?_
  refine segB2 hO (P := D + cT16) (by unfold cT16; omega) hS h fun r M g lv h => ?_
  refine segC1 hO' (P := D + cT16) (by unfold cT16; omega) hS h fun r M g lv h => ?_
  rw [show D + alignSize 0x1e0 + flushesArithP 0 false + alignSize 0xd0 + flushesArithP 1 true + alignSize 0xd0 =
    D + cT16 by unfold cT16; omega] at h
  exact segC2 hO' h hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT16
