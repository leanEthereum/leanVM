/-
  Rv64mcFaithful.ProofF.Runtime.ConcatVec.Stg

  **The buffer's state through the run** (no code): the state after the header's stores (`stg0`), a store to the
  frame's length slot (`Stg.store`), and elements appended after those already copied (`Stg.app`).

  ## Main results

  * `Stg.buf_word`, `Stg.q_top`, `stg0`, `Stg.store`, `Stg.app`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatVec.Defs

namespace Rv64mc.ProofF.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Layout.Concat (Saved vOf saved_keep)

variable {env : EnvH} {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ N : Nat}
  {done : List (Word × Word)} {q : Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **The buffer's words**: inside its block, in the heap, not protected at entry. -/
theorem Stg.buf_word (hS : Stg env top ret R0 m0 live τ N done q M g lv) {y : Nat} (h1 : q.toNat ≤ y)
    (h2 : y < q.toNat + 16 * N) :
    ∃ b ∈ lv, b ∉ live ∧ b.Mem y ∧ env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ ¬ Prot live [] y := by
  obtain ⟨B, hB, hperm, hBl⟩ := hS.buf
  have hcan := hS.mem.1.2.2.1
  obtain ⟨b, hb, hba, hbs⟩ : ∃ b ∈ B, b.addr = q.toNat ∧ 16 * N ≤ b.size := by
    rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, h1, h2⟩
    · simp only [eB, GenF.Layouts.E.byteSize] at h0; omega
    · exact ⟨b, List.mem_singleton_self _, h1, by rw [h2]; exact le_alignSize _⟩
  have hbl : b ∈ lv := hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hk := hcan.block b hbl
  have e1 := hS.mem.1.1
  have e2 := hS.mem.1.2.1
  have hm : b.Mem y := by simp only [Hole.Mem, Hole.stop]; omega
  refine ⟨b, hbl, (hBl b hb).1, hm, by omega, by simp only [Hole.stop] at hk ⊢; omega, ?_⟩
  rintro ⟨b', hb', -, hm'⟩
  have := hcan.eq_of_mem (List.mem_append_right _ hbl)
    (List.mem_append_right _ (hperm.mem_iff.2 (List.mem_append_right _ hb'))) hm hm'
  exact (hBl b hb).1 (this ▸ hb')

/-- **The buffer lies in the heap**, unless it is empty. -/
theorem Stg.q_top (hS : Stg env top ret R0 m0 live τ N done q M g lv) :
    N = 0 ∨ (env.alloc.bottom ≤ q.toNat ∧ q.toNat + 16 * N ≤ env.alloc.top) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact .inl h
  obtain ⟨b, -, -, hm, hbb, hbt, -⟩ := hS.buf_word (y := q.toNat) le_rfl (by omega)
  obtain ⟨b', -, -, hm', -, hbt', -⟩ := hS.buf_word (y := q.toNat + 16 * N - 1) (by omega) (by omega)
  simp only [Hole.Mem, Hole.stop] at hm hbt hm' hbt'
  exact .inr ⟨by omega, by omega⟩

/-- **A word of a block in use at entry misses the buffer.** -/
theorem Stg.live_off (hS : Stg env top ret R0 m0 live τ N done q M g lv) {b : Hole} (hb : b ∈ live) {y : Nat}
    (hm : b.addr ≤ y ∧ y < b.stop) : y < q.toNat ∨ q.toNat + 16 * N ≤ y := by
  by_contra h
  obtain ⟨-, -, -, -, -, -, hnp⟩ := hS.buf_word (y := y) (by omega) (by omega)
  exact hnp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop] at hm ⊢; omega⟩

/-- **A store to the frame's length slot** keeps the state. -/
theorem Stg.store (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0)
    (hS : Stg env top ret R0 m0 live τ N done q M g lv) (v : Word) :
    Stg env top ret R0 m0 live τ N done q (M.setMem (top + 18446744073709551544#64) v) g lv := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hlay := env.layout
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e88 : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have hqt := hS.q_top
  have hq := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hq
  have hdl := hS.dle
  refine ⟨?_, ?_, hS.buf, hS.qlt, hS.q8, hS.dle, ?_, ?_, hS.hi, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e72, e88]; omega))]; exact hS.cap
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e72, e80]; omega))]; exact hS.ptr
  · obtain ⟨hlt, hel⟩ := hS.els
    refine ⟨hlt, fun t ht => ?_⟩
    obtain ⟨e0, e1⟩ := hel t ht
    simp only [GenF.Layouts.E.byteSize] at hlt ht ⊢
    have ea : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat (by omega)
    unfold EAtH
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.add_zero, ea, e72]; omega))]
      exact e0
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega), ea, e72]; omega))]
      exact e1
  · refine allocAt_keep hS.mem ((FrameW.refl _ _).setMem (W := fun a =>
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ⟨by omega, by omega⟩) fun a ha => ⟨by omega, by omega⟩
  · exact hS.frame.setMem (StepW.stack (by omega) (by omega))
  · exact saved_keep (by omega) hS.saved fun a h1 h2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · exact EnvH.static_setMem_stack hS.static (by omega)
  · rw [MachineState.code_setMem, hS.code]

/-- **Elements appended**: from `Stg … done`, a memory `M1` changed only on the callee's stack below `top - 96` and
on the buffer's range after `done`, holding `zs` there. -/
theorem Stg.app (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0)
    (hS : Stg env top ret R0 m0 live τ N done q M g lv) {zs : List (Word × Word)} (hn : done.length + zs.length ≤ N)
    {M1 : MachineState}
    (hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * done.length ≤ a.toNat ∧ a.toNat < q.toNat + 16 * (done.length + zs.length))) M M1)
    (hel1 : ∀ t (ht : t < zs.length), EAtH M1 (q + BitVec.ofNat 64 (16 * (done.length + t))) zs[t])
    (hst1 : env.Static M1) (hcd1 : M1.code = M.code) :
    Stg env top ret R0 m0 live τ N (done ++ zs) q M1 g lv := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hlay := env.layout
  have hqt := hS.q_top
  have hqlt := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e88 : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  -- the writes: the callee's stack, or the buffer's words
  have hWb : ∀ a : Word, (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * done.length ≤ a.toNat ∧ a.toNat < q.toNat + 16 * (done.length + zs.length)) →
      StepW env live top a ∧ ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ∀ h ∈ g.list.holes, ¬ h.Mem a.toNat := fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨StepW.stack h1 (by omega), by omega, fun h hh hm => ?_⟩
      have hh1 := hS.mem.1.2.2.1.hole h hh
      have hh2 := hS.mem.1.2.1
      simp only [Hole.Mem, Hole.stop] at hm hh1
      omega
    · obtain ⟨b, hb, -, hm, hbb, hbt, hnp⟩ := hS.buf_word (y := a.toNat) (by omega) (by omega)
      simp only [Hole.Mem, Hole.stop] at hm hbt
      refine ⟨.inr (.inr (.inr ⟨by omega, by omega, hnp⟩)), by omega, fun h hh hm' => ?_⟩
      exact (hS.mem.1.2.2.1.hole_live hh hb).not_mem hm' (by simp only [Hole.Mem, Hole.stop]; omega)
  have hkeep : ∀ a : Word, top.toNat - 96 ≤ a.toNat → a.toNat < top.toNat → M1.getMem a = M.getMem a :=
    fun a h1 h2 => hfr1 a fun h => by
      rcases h with ⟨-, h⟩ | ⟨h', h⟩
      · omega
      · omega
  refine ⟨?_, ?_, hS.buf, hS.qlt, hS.q8, by simp only [List.length_append]; omega, ?_, ?_, hS.hi, ?_, ?_, hst1, ?_⟩
  · rw [hkeep _ (by rw [e88]; omega) (by rw [e88]; omega)]; exact hS.cap
  · rw [hkeep _ (by rw [e80]; omega) (by rw [e80]; omega)]; exact hS.ptr
  · obtain ⟨-, hel⟩ := hS.els
    refine ⟨by simp only [List.length_append, GenF.Layouts.E.byteSize]; omega, fun t ht => ?_⟩
    simp only [List.length_append] at ht
    simp only [GenF.Layouts.E.byteSize]
    have ea : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat (by omega)
    rcases Nat.lt_or_ge t done.length with htk | htk
    · -- an element copied before: kept
      have hx := hel t htk
      rw [List.getElem_append_left htk]
      unfold EAtH at hx ⊢
      simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [hfr1 _ fun h => by
          rcases h with ⟨h, -⟩ | ⟨h, -⟩
          · rw [BitVec.add_zero, ea] at h; omega
          · rw [BitVec.add_zero, ea] at h; omega]
        exact hx.1
      · rw [hfr1 _ fun h => by
          rcases h with ⟨h, -⟩ | ⟨h, -⟩
          · rw [toNat_add_ofNat (by omega), ea] at h; omega
          · rw [toNat_add_ofNat (by omega), ea] at h; omega]
        exact hx.2
    · -- an element of `zs`: written
      have ht' : t - done.length < zs.length := by omega
      have hx := hel1 (t - done.length) ht'
      rw [show done.length + (t - done.length) = t by omega] at hx
      rw [List.getElem_append_right htk]
      exact hx
  · exact allocAt_keep' hS.mem hfr1 fun a ha => (hWb a ha).2
  · exact hS.frame.trans hfr1 fun a ha => (hWb a ha).1
  · exact saved_keep (by omega) hS.saved fun a h1 h2 => hkeep a (by omega) h2
  · rw [hcd1, hS.code]

/-- **The state after the header's stores**: capacity `N`, the buffer `ptr`, length `0`, stored in the frame's slots
over a memory with the buffer `B` in use. -/
theorem stg0 (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0) {B : List Hole} {ptr : Word}
    (hA : AllocAt env.alloc M g lv) (hhi : g.list.hi ≤ τ + allocP (eB * N))
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hst : env.Static M)
    (hcode : M.code = m0.code) (hB : BufH ptr (eB * N) B) (hpt : ptr.toNat + eB * N < 2 ^ 64)
    (hp8 : N = 0 ∨ ptr.toNat % 8 = 0) (hperm : lv.Perm (B ++ live))
    (hBn : ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + allocP (eB * N)) :
    Stg env top ret R0 m0 live τ N [] ptr
      (((M.setMem (vOf top) (BitVec.ofNat 64 N)).setMem (top + 18446744073709551536#64) ptr).setMem
        (top + 18446744073709551544#64) 0#64) g lv := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eV : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have n2 : top + 18446744073709551536#64 ≠ vOf top := Tactic.ne_of_toNat (by omega)
  have hW : ∀ a : Word, env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => ⟨by omega, by omega⟩
  refine Stg.store hstk hw ⟨?_, ?_, ⟨B, hB, hperm, hBn⟩, hpt, hp8, Nat.zero_le _, ⟨by simp; omega, fun k h => absurd h
    (by simp)⟩, allocAt_keep hA (((FrameW.refl _ _).setMem (W := fun a =>
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩) hW,
    hhi, (hf.setMem (StepW.stack (by omega) (by omega))).setMem (StepW.stack (by omega) (by omega)),
    saved_keep (by omega) hsv fun a h1 h2 => ?_,
    EnvH.static_setMem_stack (EnvH.static_setMem_stack hst (by omega)) (by omega),
    by simp only [MachineState.code_setMem, hcode]⟩ 0#64
  · rw [MachineState.getMem_setMem_ne n2.symm, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

end Rv64mc.ProofF.Runtime.ConcatVec
