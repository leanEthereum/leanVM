/-
  Rv64mcFaithful.ProofF.Layout.Tables.T26

  **T26 of `tables`** (`GT26`, labels 2200 to 2302): `store` dropped (`T26a.drops`), then `DEREF`'s padding: `0xe0`
  bytes allocated by the inlined `GlobalAlloc::alloc` (`allocate_first_fit` through `AffSpecT.site`, `halt` on
  `Err`, the part's stop), zeroed by `memset`, and `DEREF`'s table assembled: its flushes moved from `sp + 0xf0` to
  `sp + 0x538`, `Flushes::default()` at `sp + 0x120` (`JUMP`'s), to `CD5`.

  ## Main definitions

  * `os26`: the frame slots of the last stores

  ## Main results

  * `ebuf_keep`, `tabAt_keepS`, `flushes_keepS`, `kept_keepS`, `fin3_keepS`: values kept from the cut
  * `flushes_default`, `pad3`, `fin26`: `CD5` from the run's facts
  * `tail26`: labels 2266 to 2302
  * `gT26`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T26a
import Rv64mcFaithful.ProofF.Layout.Tables.Call
import Rv64mcFaithful.ProofF.Layout.Tables.Move
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.Proof.Bytecode.StartsB

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A padding buffer kept** by a memory that keeps the words of its block. -/
theorem ebuf_keep {M M' : MachineState} {p : Word} {es : List (Word × Word)} {bs : List Hole} (h : EBufH M p es bs)
    (hk : ∀ b ∈ bs, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a) : EBufH M' p es bs := by
  obtain ⟨hov, hbuf, hel⟩ := h
  refine ⟨hov, hbuf, fun k hk1 => ?_⟩
  obtain ⟨e0, e1⟩ := hel k hk1
  rcases hbuf with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hal := le_alignSize' (GenF.Layouts.E.byteSize * es.length)
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at *
  have hpk : (p + BitVec.ofNat 64 (16 * k)).toNat = p.toNat + 16 * k := toNat_add_ofNat (by omega)
  have kw : ∀ o, o < 16 → M'.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) =
      M.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) := fun o ho => by
    have e : (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o).toNat = p.toNat + 16 * k + o := by
      rw [toNat_add_ofNat (by omega), hpk]
    exact hk _ (List.mem_singleton_self _) _ (by simp only [Hole.Mem, Hole.stop, hca, hcs]; omega)
  exact ⟨(kw 0 (by decide)).trans e0, (kw 8 (by decide)).trans e1⟩

section Keep

variable {lv : List Hole} {Ms M : MachineState}
  (hs : ∀ o, o < 0x120 → M.getMem (sl V.sp o) = Ms.getMem (sl V.sp o))
  (hb : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a)
include hs hb

/-- **A finished table kept** by a memory that keeps the frame slots below `0x120` and the blocks in use. -/
theorem tabAt_keepS {o : Nat} (ho : o + 48 ≤ 0x120) {pa : Word} {t : TableRust} {bs : List Hole}
    (h : TabAt Ms (sl V.sp o) pa t bs) (hbs : ∀ b ∈ bs, b ∈ lv) : TabAt M (sl V.sp o) pa t bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  exact ⟨b1, b2, flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by rw [addN]; exact hs _ (by omega))) h1
      fun b hb' x h1 h2 h => h (hb b (hbs b (by simp [hb'])) x ⟨h1, h2⟩),
    ebuf_keep h2 fun b hb' a ha => hb b (hbs b (by simp [hb'])) a ha, rfl⟩

theorem flushes_keepS {o : Nat} (ho : o + 48 ≤ 0x120) {f : Flushes} {bs : List Hole}
    (h : FlushesAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp o) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by rw [addN]; exact hs _ (by omega))) h
    fun b hb' x h1 h2 h => h (hb b (hbs b hb') x ⟨h1, h2⟩)

theorem kept_keepS {R r : Reg → Word} {bs : List Hole} (h : Kept V.sp R Ms bs) (hbs : ∀ b ∈ bs, b ∈ lv)
    (h19 : r .x19 = R .x19) (h21 : r .x21 = R .x21) : Kept V.sp r M bs := by
  obtain ⟨b, bk, h1, h2, h3, ht, rfl⟩ := h
  exact ⟨b, bk, by rw [h21]; exact h1, h2, by rw [h21]; exact h3,
    by rw [h19]; exact tabAt_keepS hs hb (by decide) ht fun c hc => hbs c (by simp [hc]), rfl⟩

theorem fin3_keepS {bs : List Hole} (h : Fin3 V.sp Ms bs) (hbs : ∀ b ∈ bs, b ∈ lv) : Fin3 V.sp M bs := by
  obtain ⟨b0, b1, b2, t0, t1, t2, rfl⟩ := h
  refine ⟨b0, b1, b2, ?_, ?_, ?_, rfl⟩
  · rw [hs 0x28 (by decide)]; exact tabAt_keepS hs hb (by decide) t0 fun c hc => hbs c (by simp [hc])
  · rw [hs 0x20 (by decide)]; exact tabAt_keepS hs hb (by decide) t1 fun c hc => hbs c (by simp [hc])
  · rw [hs 0x18 (by decide)]; exact tabAt_keepS hs hb (by decide) t2 fun c hc => hbs c (by simp [hc])

end Keep

/-- **`Flushes::default()`**: two empty vectors, capacity `0`, the dangling pointer `8`. -/
theorem flushes_default {M : MachineState} {a : Word} (h0 : M.getMem (a + BitVec.ofNat 64 0) = 0#64)
    (h8 : M.getMem (a + BitVec.ofNat 64 8) = 8#64) (h16 : M.getMem (a + BitVec.ofNat 64 16) = 0#64)
    (h24 : M.getMem (a + BitVec.ofNat 64 24) = 0#64) (h32 : M.getMem (a + BitVec.ofNat 64 32) = 8#64)
    (h40 : M.getMem (a + BitVec.ofNat 64 40) = 0#64) : FlushesAtH M a {} [] := by
  refine ⟨[], [], ⟨0, 8#64, [], [], ?_, ?_, ?_, le_rfl, by decide, by decide, .inl ⟨rfl, rfl⟩, rfl,
    fun k h => absurd h (by simp), rfl⟩, ⟨0, 8#64, [], [], ?_, ?_, ?_, le_rfl, by decide, by decide,
    .inl ⟨rfl, rfl⟩, rfl, fun k h => absurd h (by simp), rfl⟩, rfl⟩ <;>
  simp only [GenF.Layouts.Flushes.push, GenF.Layouts.Flushes.pull, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
    GenF.Layouts.Vec.len, addN, Nat.add_zero, Nat.reduceAdd, List.length_nil] <;>
  assumption


/-- The frame slots labels 2285 to 2302 store into. -/
abbrev os26 : List Nat := [0x538, 0x540, 0x548, 0x550, 0x558, 0x560, 0x120, 0x128, 0x130, 0x138, 0x140, 0x148]

theorem pad3 : (tab 3).padding.map Model.limbs = List.replicate 14 (0#64, 0#64) := by
  rw [show (tab 3).padding = List.replicate 14 0 from rfl, List.map_replicate, Model.limbs_zero]; rfl

/-- **`CD5` from labels 2266 to 2302**: the allocation's block, `memset`'s zeros, the stores' frame and words. -/
theorem fin26 (hO : Ok V L need) {D : Nat} {R : Reg → Word} {Ms : MachineState} {bK bT bF : List Hole}
    (hKe : Kept V.sp R Ms bK) (hF3 : Fin3 V.sp Ms bT) (hF : FlushesAtH Ms (sl V.sp 0xf0) flushesDerefRust bF)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bF) r M g lv) (hK : Kp V lv Ms M)
    {m1 m3 M' : MachineState} {pp v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 288#64 ∨ a = V.sp + 288#64 + 8 ∨
      a = V.sp + 288#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 224 8 pp.toNat g' (m1.setMem 2684362760#64 v))
    (hf3 : FrameW (StackW V.env V.sp (fun a => pp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < pp.toNat + 224))
      (m1.setMem 2684362760#64 v) m3)
    (hz : ∀ k < 224, m3.getByte (pp + BitVec.ofNat 64 k) = 0#8) (hst3 : V.env.Static m3)
    (hf4 : FrameW (SW V os26) m3 M') (hc : M'.code = M.code)
    (hmv : ∀ o, o < 48 → o % 8 = 0 →
      M'.getMem (sl V.sp 0x538 + BitVec.ofNat 64 o) = M'.getMem (sl V.sp 0xf0 + BitVec.ofNat 64 o))
    (hdf : FlushesAtH M' (sl V.sp 0x120) {} [])
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hA : Alc r') (h19 : r' .x19 = R .x19) (h21 : r' .x21 = R .x21)
    (h18 : r' .x18 = pp) : V.on CD5 (D + cT26) r' M' g' (⟨pp.toNat, alignSize 224⟩ :: lv) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  have I := imgFacts hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := I
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have a224 : alignSize 224 = 224 := by decide
  rw [a224] at hhi
  have hbs : ∀ b ∈ bK ++ bT ++ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have e288 : (V.sp + 288#64).toNat = V.sp.toNat + 288 := toNat_add_ofNat (by omega)
  have hsw : ∀ a, SW V os26 a → V.sp.toNat + 0x120 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x570 := fun a ha => by
    have := sw_within (lo := 0x120) (hi := 0x570) (a := 0) (n := 0) hO (os := os26) (by decide) a ha; omega
  have hblk : ∀ a : Word, pp.toNat / 8 * 8 ≤ a.toNat → a.toNat < pp.toNat + 224 →
      (⟨pp.toNat, alignSize 224⟩ : Hole).Mem a.toNat := fun a h1 h3 => by
    simp only [Hole.Mem, Hole.stop, a224]; omega
  -- the allocator after `memset` and the stores
  have hA3 : AllocAt V.env.alloc m3 g' (⟨pp.toNat, alignSize 224⟩ :: lv) := allocAt_frame hD.mem hf3 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact keepA_out hD.mem.1 (by omega)
    · exact hD.keepA (hblk a h1 h3)
  have hA4 : AllocAt V.env.alloc M' g' (⟨pp.toNat, alignSize 224⟩ :: lv) := allocAt_frame hA3 hf4 fun a ha => by
    have := hsw a ha; exact keepA_out hA3.1 (by omega)
  -- the run's frame, as a heap contract's owning nothing with its `Out` the slots `[0x120, 0x570)`
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x120 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x120 + 0x450) r M) M M' := by
    have hx2 := hB.hsp
    refine FrameW.trans (FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf3 fun a ha => ?_) hf4 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 288#64 + 8).toNat = V.sp.toNat + 296 := by rw [BitVec.toNat_add, e288]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 288#64 + 16).toNat = V.sp.toNat + 304 := by rw [BitVec.toNat_add, e288]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
    · have := hsw a ha; exact .inr (.inl ⟨by omega, by omega⟩)
  have hst : V.env.Static M' := V.env.static_frameW hst3 hf4 fun a ha => by have := hsw a ha; omega
  obtain ⟨hB', hKO⟩ := base_call hO hB (regs := r) (bufs := [⟨pp.toNat, alignSize 224⟩]) hB.hsp (fun a ha => ha)
    (by decide) (by decide) hA4 (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst hc h2
  -- the words kept from the cut
  have hs : ∀ o, o < 0x120 → M'.getMem (sl V.sp o) = Ms.getMem (sl V.sp o) := fun o ho =>
    (hKO.1 o (by omega) (by omega)).trans (hK.1 o (by omega))
  have hb : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M'.getMem a = Ms.getMem a := fun c hc a ha =>
    (hKO.2 c hc a ha).trans (hK.2 c hc a ha)
  -- the padding
  have hzw := Rv64mc.Proof.Bytecode.StartsB.starts_zero (K := 27) (M := m3) hal8 (by omega) hz
  have hpad : EBufH M' pp ((tab 3).padding.map Model.limbs) [⟨pp.toNat, alignSize 224⟩] := by
    rw [pad3]
    refine ⟨by simp only [List.length_replicate, GenF.Layouts.E.byteSize]; omega,
      .inr ⟨by decide, _, rfl, rfl, by simp only [List.length_replicate, GenF.Layouts.E.byteSize]⟩, fun k hk => ?_⟩
    simp only [List.length_replicate] at hk
    simp only [List.getElem_replicate, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, addN]
    have hw : ∀ i, i ≤ 27 → M'.getMem (pp + BitVec.ofNat 64 (8 * i)) = 0#64 := fun i hi => by
      have e : (pp + BitVec.ofNat 64 (8 * i)).toNat = pp.toNat + 8 * i := toNat_add_ofNat (by omega)
      rw [hf4 _ fun h => by have := hsw _ h; omega]
      exact hzw i hi
    exact ⟨by rw [show 16 * k + 0 = 8 * (2 * k) by omega]; exact hw _ (by omega),
      by rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hw _ (by omega)⟩
  refine ⟨bK, bT, bF ++ [⟨pp.toNat, alignSize 224⟩], by
      rw [show cT26 = alignSize 224 from rfl]; simpa only [List.append_assoc] using hB', hA,
    kept_keepS hs hb hKe (fun c hc => hbs c (by simp [hc])) h19 h21,
    fin3_keepS hs hb hF3 (fun c hc => hbs c (by simp [hc])), ⟨bF, [_], ?_, by rw [h18]; exact hpad, rfl⟩, hdf⟩
  exact flushesAtH_move (flushes_keepS hs hb (by decide) hF fun c hc => hbs c (by simp [hc])) hmv fun _ _ => rfl

set_option rv_sym.heap true in
/-- **Labels 2266 to 2302**: from the drops' end, `DEREF`'s padding allocated (halting on `Err`, the part's stop),
zeroed, and its table assembled, to `CD5`. -/
theorem tail26 (hO : Ok V L need) {D : Nat} (hS : Stops V (D + cT26)) (k : From V (V.on CD5 (D + cT26)) 4606)
    {R : Reg → Word} {Ms : MachineState} {bK bT bF : List Hole} (hKe : Kept V.sp R Ms bK) (hF3 : Fin3 V.sp Ms bT)
    (hF : FlushesAtH Ms (sl V.sp 0xf0) flushesDerefRust bF) {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hZ : Z0 V D Ms R (bK ++ bT ++ bF) r M g lv) : At V 4532 r M := by
  obtain ⟨hB, hA, h19, h21, hK⟩ := hZ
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
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4606] with [hL, hnM] using [ha, hM, hH]
  · exact hB.static
  · have e296 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    have hn := AffErr.of_eq hret1_16 e296 hc
    intro fr st r' m' h10 hacc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    unfold cT26 at hr
    rw [show (224#64 : Word).toNat = 224 from rfl]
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
    have e224 : (224#64 : Word).toNat = 224 := rfl
    have e8 : (8#64 : Word).toNat = 8 := rfl
    have a224 : alignSize 224 = 224 := by decide
    simp only [e224, e8] at hD
    try simp only [e224] at hret3_14 hret3_16 hret3_17
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    rw [a224] at hhi
    rw [← hq] at hlo hhi hal8
  · exact .inr (.inr ⟨by omega, by omega⟩)
  · subst hq
    refine k _ _ _ _ (fin26 hO hKe hF3 hF hB hK hret1_14 hD hret3_14 (fun k hk => (hret3_16 k hk).trans rfl)
      hret3_15 (by fw_tac) (by simp only [MachineState.code_setMem, hret3_18, hret1_17]) ?_ ?_ rfl ⟨rfl, rfl⟩ h19
      h21 rfl)
    · intro o ho h8
      obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
      all_goals simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc,
        BitVec.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]
    · refine flushes_default ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
          getMem_sl_ne, MachineState.getMem_setMem_eq]

theorem gT26 : GT26 := by
  intro V L need hO D hS k r M g lv hC
  exact drops hO hC fun _ _ _ hKe hF3 hF _ _ _ _ hZ => tail26 hO hS k hKe hF3 hF hZ

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT26
