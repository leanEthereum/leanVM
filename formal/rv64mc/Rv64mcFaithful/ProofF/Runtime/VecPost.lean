/-
  Rv64mcFaithful.ProofF.Runtime.VecPost

  **A new `Vec<E>` moved to `sret`** (no code): the result header's three stores at `sret` over a memory holding the
  buffer's block `B` (new since the entry, its words the elements `es`), the allocator, the entry's frame (`StepW`)
  and the saved registers give the frame of `HeapW … Out`, the static data, the saved registers, and `HeapPost` with
  `FreshEVec`. The exits of both `concat`s.

  ## Main definitions

  * `VecOut`, `memV`

  ## Main results

  * `sret_where`, `vec_post`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Layout.Concat.Exit
import Rv64mcFaithful.ProofF.Shared.Lemmas.Concat

namespace Rv64mc.ProofF.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Layout.Concat (getMem_setMem_nat')
open Rv64mc.ProofF.Shared.Concat (Saved)

/-- The write set of a function returning a `Vec` at `sret`, besides the heap's: the result's slot. -/
abbrev VecOut : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB

/-- The result's header `(c, q, l)` stored at `s`. -/
abbrev memV (M : MachineState) (s c q l : Word) : MachineState :=
  ((M.setMem s c).setMem (s + 8#64) q).setMem (s + 16#64) l

variable {env : EnvH} {live : List Hole} {top ret : Word} {R0 : Reg → Word}

/-- **Where the result's slot lies**: at and above the entry `sp`, or inside a block in use at entry. -/
theorem sret_where (hsr : SretOk env live R0) (hsp : R0 .x2 = top) :
    (R0 .x10).toNat % 8 = 0 ∧ ((top.toNat ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
      (∃ b0 ∈ live, b0.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b0.stop)) := by
  obtain ⟨hd, h8, ho⟩ := hsr
  refine ⟨h8, ?_⟩
  have e1 : (R0 .x10).toNat / 8 * 8 = (R0 .x10).toNat := by omega
  have e2 : ((R0 .x10).toNat + 24 + 7) / 8 * 8 = (R0 .x10).toNat + 24 := by omega
  simp only [DstOk, vecB, GenF.Layouts.Vec.byteSize] at hd ho
  rw [e1, e2, hsp] at hd
  rcases ho with ho | ho | ⟨b, hb, h1, h2⟩
  · omega
  · rcases hd with hd | hd | hd
    · omega
    · exact .inl hd
    · omega
  · exact .inr ⟨b, hb, h1, by simp only [Hole.stop]; omega⟩

/-- **The exit's memory and heap**: the header `(N, q, N)` stored at `sret` over a memory holding the buffer `B` of
the `N` elements `es`; the frame of `HeapW … VecOut`, the static data, the saved registers, and `HeapPost` with
`FreshEVec` and the capacity `N`. -/
theorem vec_post {m0 M : MachineState} {g : LHeap} {lv B : List Hole} {τ : Nat} {q c l : Word}
    {es : List (Word × Word)} (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0)
    (hsp : R0 .x2 = top) (hsr : SretOk env live R0) (hc : c = BitVec.ofNat 64 es.length)
    (hl : l = BitVec.ofNat 64 es.length) (hB : BufH q (eB * es.length) B) (hperm : lv.Perm (B ++ live))
    (hBl : ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + allocP (eB * es.length)) (hqlt : q.toNat + eB * es.length < 2 ^ 64)
    (hels : EListAtH M q es) (hA : AllocAt env.alloc M g lv) (hfr : FrameW (StepW env live top) m0 M)
    (hsv : Saved top ret R0 M) (hst : env.Static M) :
    FrameW (HeapW env live [] VecOut R0 m0) m0 (memV M (R0 .x10) c q l) ∧ env.Static (memV M (R0 .x10) c q l) ∧
    Saved top ret R0 (memV M (R0 .x10) c q l) ∧
    HeapPost env.alloc live [] τ (allocP (eB * es.length))
      (fun live' => FreshEVec live R0 (memV M (R0 .x10) c q l) live' es ∧
        (memV M (R0 .x10) c q l).getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 es.length)
      (memV M (R0 .x10) c q l) := by
  obtain ⟨-, hwhere⟩ := sret_where hsr hsp
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hhe := hw.heapEnd_le
  have hlay := env.layout
  have hcan := hA.1.2.2.1
  have hlvb : ∀ b ∈ lv, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hcan.block b hb
    have := hA.1.1
    have := hA.1.2.1
    exact ⟨by omega, by omega⟩
  have hliveL : ∀ b ∈ live, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hBL : ∀ b ∈ B, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)
  generalize hs : R0 .x10 = s at *
  have hs24 : s.toNat + 24 < 2 ^ 64 := by
    rcases hwhere with ⟨-, h⟩ | ⟨b, hb, -, h⟩
    · omega
    · have := hlvb b (hliveL b hb); omega
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hfar : ∀ y : Word, (y.toNat + 8 ≤ s.toNat ∨ s.toNat + 24 ≤ y.toNat) →
      (memV M s c q l).getMem y = M.getMem y := fun y hy => by
    unfold memV
    rw [getMem_setMem_nat' (by rw [e16]; omega), getMem_setMem_nat' (by rw [e8]; omega),
      getMem_setMem_nat' (by omega)]
  -- a word of the buffer's block misses the slot
  have hBk : ∀ y : Word, (∃ b ∈ B, b.addr ≤ y.toNat ∧ y.toNat < b.stop) →
      (memV M s c q l).getMem y = M.getMem y := fun y ⟨b, hb, hm1, hm2⟩ => by
    have hb2 := hlvb b (hBL b hb)
    simp only [Hole.stop] at hm2 hb2
    unfold memV
    have hne : ∀ j, j < 24 → y.toNat ≠ s.toNat + j := fun j hj he => by
      rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
      · omega
      · have := hcan.eq_of_mem (List.mem_append_right _ (hBL b hb)) (List.mem_append_right _ (hliveL b0 hb0))
          (x := y.toNat) (by simp only [Hole.Mem, Hole.stop]; omega)
          (by simp only [Hole.Mem, Hole.stop] at h2 ⊢; omega)
        exact (hBl b hb).1 (this ▸ hb0)
    rw [getMem_setMem_nat' (by rw [e16]; exact (hne 16 (by omega)).symm),
      getMem_setMem_nat' (by rw [e8]; exact (hne 8 (by omega)).symm), getMem_setMem_nat' (hne 0 (by omega)).symm]
  have hout : ∀ a : Word, a = s ∨ a = s + 8#64 ∨ a = s + 16#64 → VecOut R0 m0 a := fun a ha => by
    unfold VecOut; rw [hs]; simp only [vecB, GenF.Layouts.Vec.byteSize]
    rcases ha with rfl | rfl | rfl <;> omega
  have hstatic : ∀ a : Word, a = s ∨ a = s + 8#64 ∨ a = s + 16#64 →
      a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := fun a ha => by
    rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
    · rcases ha with rfl | rfl | rfl <;> omega
    · have := hlvb b0 (hliveL b0 hb0); rcases ha with rfl | rfl | rfl <;> omega
  have hfrX : FrameW (fun a => a = s ∨ a = s + 8#64 ∨ a = s + 16#64) M (memV M s c q l) :=
    ((((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl)))
  have hc' : (memV M s c q l).getMem (s + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 es.length := by
    rw [show s + BitVec.ofNat 64 GenF.Layouts.Vec.cap = s from BitVec.add_zero s]
    unfold memV
    rw [getMem_setMem_nat' (by rw [e16]; omega), getMem_setMem_nat' (by rw [e8]; omega),
      MachineState.getMem_setMem_eq, hc]
  refine ⟨fun a ha => ?_, ?_, ?_, g, lv, ?_, ⟨fun b hb _ => hliveL b hb, fun b hb hbl => ?_⟩, ⟨B, hperm,
    fun b hb => (hBl b hb).1, ?_⟩, hc'⟩
  · rw [hfrX a fun h => ha (Or.inr (Or.inl (hout a h)))]
    exact hfr a fun h => ha (StepW.heapW h (fun b hb _ => hb) (by rw [hsp]))
  · exact EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hst (hstatic _ (.inl rfl)))
      (hstatic _ (.inr (.inl rfl)))) (hstatic _ (.inr (.inr rfl)))
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
    have hk : ∀ c : Word, ∀ n, (top + c).toNat = top.toNat - n → 8 ≤ n → n ≤ 64 →
        (memV M s _ _ _).getMem (top + c) = M.getMem (top + c) := fun c n hc h1 h2 => hfar _ (by
      rw [hc]
      rcases hwhere with ⟨h1', -⟩ | ⟨b0, hb0, -, h2'⟩
      · omega
      · have := hlvb b0 (hliveL b0 hb0); omega)
    exact ⟨(hk _ 8 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s1,
      (hk _ 16 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s2,
      (hk _ 24 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s3,
      (hk _ 32 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s4,
      (hk _ 40 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s5,
      (hk _ 48 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s6,
      (hk _ 56 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s7,
      (hk _ 64 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s8⟩
  · refine allocAt_keep' hA hfrX fun a ha => ⟨?_, fun g' hg' hm => ?_⟩
    · rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
      · rcases ha with rfl | rfl | rfl <;> omega
      · have := hlvb b0 (hliveL b0 hb0); rcases ha with rfl | rfl | rfl <;> omega
    · rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
      · have hh := hcan.hole g' hg'
        have ht := hA.1.2.1
        simp only [Hole.Mem, Hole.stop] at hm hh
        rcases ha with rfl | rfl | rfl <;> omega
      · refine (hcan.hole_live hg' (hliveL b0 hb0)).not_mem hm ?_
        simp only [Hole.Mem, Hole.stop] at h2 ⊢
        rcases ha with rfl | rfl | rfl <;> omega
  · exact (hBl b (by
      rcases List.mem_append.1 (hperm.mem_iff.1 hb) with h | h
      · exact h
      · exact absurd h hbl)).2
  · -- the vector moved to the slot
    rw [hs]
    have hp : (memV M s c q l).getMem (s + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q := by
      rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl]
      unfold memV
      rw [getMem_setMem_nat' (by rw [e16, e8]; omega), MachineState.getMem_setMem_eq]
    have hl' : (memV M s c q l).getMem (s + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 es.length := by
      rw [show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl]
      unfold memV
      rw [MachineState.getMem_setMem_eq, hl]
    obtain ⟨hlt, hel⟩ := hels
    have hS64 : es.length < 2 ^ 64 := by
      simp only [eB, GenF.Layouts.E.byteSize] at hqlt; omega
    refine ⟨es.length, q, B, List.replicate es.length [], hc', hp, hl', le_refl _, hS64, hqlt, hB,
      by rw [List.length_replicate], fun t ht ht' => ⟨?_, by simp⟩, by simp⟩
    obtain ⟨e0, e1⟩ := hel t ht
    simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
    simp only [eB, GenF.Layouts.E.byteSize] at hqlt
    have hB0 : ∃ b ∈ B, b.addr = q.toNat ∧ 16 * es.length ≤ b.size := by
      rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, h1, h2⟩
      · simp only [eB, GenF.Layouts.E.byteSize] at h0; omega
      · exact ⟨b, List.mem_singleton_self _, h1, by rw [h2]; exact le_alignSize _⟩
    obtain ⟨b, hb, hba, hbs⟩ := hB0
    have ea : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat (by omega)
    refine ⟨?_, ?_⟩
    · rw [hBk _ ⟨b, hb, by rw [BitVec.add_zero, ea]; omega, by rw [BitVec.add_zero, ea]; simp only [Hole.stop]; omega⟩]
      exact e0
    · rw [hBk _ ⟨b, hb, by rw [toNat_add_ofNat (by omega), ea]; omega,
        by rw [toNat_add_ofNat (by omega), ea]; simp only [Hole.stop]; omega⟩]
      exact e1

end Rv64mc.ProofF.Runtime
