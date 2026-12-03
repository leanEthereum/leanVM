/-
  Rv64mcFaithful.ProofF.Runtime.VecStage

  **A new `Vec<E>` being filled in a `concat`'s frame** (no code; both `[&[E]]::concat` and `[Vec<E>; 2]::concat`):
  the state once the buffer is allocated (`VecStg`): the vector's capacity `N` and buffer `q` in the frame's slots
  `top - 88` and `top - 80`, the buffer's block new since the entry and ending below `τ + allocP (16 N)`, its first
  words the elements copied so far, the frame's saved registers, and the memory changed only where the entry's blocks
  in use are not (`StepW`). It is reached from the inlined allocation (`VecStg.alloc`, or `stg0` with no buffer),
  kept by a store to the length slot (`VecStg.store`), and grown by a copy (`VecStg.copy_els`, `VecStg.app`).

  ## Main definitions

  * `VecStg`

  ## Main results

  * `allocP_eB`, `stop_room`: the buffer's peak, and no room where the allocator found none
  * `VecStg.buf_word`, `VecStg.q_top`, `VecStg.live_off`: where the buffer lies
  * `stg0`, `VecStg.alloc`, `VecStg.store`, `VecStg.copy_els`, `VecStg.app`
-/

import Rv64mcFaithful.ProofF.Runtime.VecPost
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Shared.Concat (Saved saved_keep)
open Rv64mc.ProofF.Layout.Concat (vOf)
open Rv64mc.ProofF.Auto (AffNew)

/-- **The state once the buffer is allocated**: the vector's capacity `N` and buffer `q` in the frame's slots, the
buffer's block `B` new since the entry and ending below `τ + allocP (16 N)`, its first words the elements `done`, the
allocator in memory with `B` and the entry's blocks in use, the memory written only where `StepW` of the entry
says, the saved registers, the static data, the code. -/
structure VecStg (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ N : Nat)
    (done : List (Word × Word)) (q : Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  cap : M.getMem (vOf top) = BitVec.ofNat 64 N
  ptr : M.getMem (top + 18446744073709551536#64) = q
  buf : ∃ B, BufH q (eB * N) B ∧ lv.Perm (B ++ live) ∧ ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + allocP (eB * N)
  qlt : q.toNat + eB * N < 2 ^ 64
  q8 : N = 0 ∨ q.toNat % 8 = 0
  dle : done.length ≤ N
  els : EListAtH M q done
  mem : AllocAt env.alloc M g lv
  hi : g.list.hi ≤ τ + allocP (eB * N)
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code

variable {env : EnvH} {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ N : Nat}
  {done : List (Word × Word)} {q : Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **The buffer's peak**: its aligned size. -/
theorem allocP_eB {N : Nat} (h : N ≠ 0) : allocP (eB * N) = alignSize (16 * N) := by
  unfold allocP; simp only [eB, GenF.Layouts.E.byteSize]; split
  · omega
  · rfl

/-- **No room for the buffer** where the allocator found none (the `HeapStop` side's room arithmetic). -/
theorem stop_room {M : MachineState} {g : LHeap} {S : Nat} (hA : AllocAt env.alloc M g live) (hτ : g.list.hi ≤ τ)
    (hS : S ≠ 0) (hn : galloc g (16 * S) 8 = none) : ¬ Room env.alloc τ (allocP (eB * S)) := by
  rw [allocP_eB hS]
  exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn

/-- **The buffer's words**: inside its block, in the heap, not protected at entry. -/
theorem VecStg.buf_word (hS : VecStg env top ret R0 m0 live τ N done q M g lv) {y : Nat} (h1 : q.toNat ≤ y)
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
theorem VecStg.q_top (hS : VecStg env top ret R0 m0 live τ N done q M g lv) :
    N = 0 ∨ (env.alloc.bottom ≤ q.toNat ∧ q.toNat + 16 * N ≤ env.alloc.top) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact .inl h
  obtain ⟨b, -, -, hm, hbb, hbt, -⟩ := hS.buf_word (y := q.toNat) le_rfl (by omega)
  obtain ⟨b', -, -, hm', -, hbt', -⟩ := hS.buf_word (y := q.toNat + 16 * N - 1) (by omega) (by omega)
  simp only [Hole.Mem, Hole.stop] at hm hbt hm' hbt'
  exact .inr ⟨by omega, by omega⟩

/-- **A word of a block in use at entry misses the buffer.** -/
theorem VecStg.live_off (hS : VecStg env top ret R0 m0 live τ N done q M g lv) {b : Hole} (hb : b ∈ live) {y : Nat}
    (hm : b.addr ≤ y ∧ y < b.stop) : y < q.toNat ∨ q.toNat + 16 * N ≤ y := by
  by_contra h
  obtain ⟨-, -, -, -, -, -, hnp⟩ := hS.buf_word (y := y) (by omega) (by omega)
  exact hnp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop] at hm ⊢; omega⟩

/-- **A store to the frame's length slot** keeps the state. -/
theorem VecStg.store (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0)
    (hS : VecStg env top ret R0 m0 live τ N done q M g lv) (v : Word) :
    VecStg env top ret R0 m0 live τ N done q (M.setMem (top + 18446744073709551544#64) v) g lv := by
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

/-- **Elements appended**: from `VecStg … done`, a memory `M1` changed only on the callee's stack below `top - 96`
and on the buffer's range after `done`, holding `zs` there. -/
theorem VecStg.app (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0)
    (hS : VecStg env top ret R0 m0 live τ N done q M g lv) {zs : List (Word × Word)}
    (hn : done.length + zs.length ≤ N) {M1 : MachineState}
    (hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * done.length ≤ a.toNat ∧ a.toNat < q.toNat + 16 * (done.length + zs.length))) M M1)
    (hel1 : ∀ t (ht : t < zs.length), EAtH M1 (q + BitVec.ofNat 64 (16 * (done.length + t))) zs[t])
    (hst1 : env.Static M1) (hcd1 : M1.code = M.code) :
    VecStg env top ret R0 m0 live τ N (done ++ zs) q M1 g lv := by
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

/-- **A copy to the buffer**: `memcpy` of `16 |zs|` bytes from an 8-aligned `zs` to the buffer after `n` elements
(`q + (n << 4)`) puts `zs` there. -/
theorem VecStg.copy_els (hS : VecStg env top ret R0 m0 live τ N done q M g lv) {n : Nat} {zs : List (Word × Word)}
    (hn : n + zs.length ≤ N) (hne : zs ≠ []) {P : Word} {mS m1 : MachineState} (hP8 : P.toNat % 8 = 0)
    (hel : EListAtH mS P zs)
    (hb : ∀ j, j < 16 * zs.length →
      m1.getByte (q + BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 j) = mS.getByte (P + BitVec.ofNat 64 j)) :
    ∀ t (ht : t < zs.length), EAtH m1 (q + BitVec.ofNat 64 (16 * (n + t))) zs[t] := by
  have hqlt := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  have hpos := List.length_pos_iff.2 hne
  have hq8 : q.toNat % 8 = 0 := by rcases hS.q8 with h | h <;> omega
  have hd : (q + BitVec.ofNat 64 n <<< 4).toNat = q.toNat + 16 * n := by
    rw [shl4_eq, toNat_add_ofNat (by omega)]
  obtain ⟨hsn, he⟩ := hel
  simp only [GenF.Layouts.E.byteSize] at hsn he
  have hc := copy_pairs (es := zs) (by rw [hd]; omega) hP8 (by rw [hd]; omega) hsn hb he
  intro t ht
  have e : q + BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 (16 * t) = q + BitVec.ofNat 64 (16 * (n + t)) := by
    rw [shl4_eq, addK_addK, Nat.mul_add]
  rw [← e]
  exact hc t ht

/-- **The state after the header's stores**: capacity `N`, the buffer `ptr`, length `0`, stored in the frame's slots
over a memory with the buffer `B` in use. -/
theorem stg0 (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0) {B : List Hole} {ptr : Word}
    (hA : AllocAt env.alloc M g lv) (hhi : g.list.hi ≤ τ + allocP (eB * N))
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hst : env.Static M)
    (hcode : M.code = m0.code) (hB : BufH ptr (eB * N) B) (hpt : ptr.toNat + eB * N < 2 ^ 64)
    (hp8 : N = 0 ∨ ptr.toNat % 8 = 0) (hperm : lv.Perm (B ++ live))
    (hBn : ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + allocP (eB * N)) :
    VecStg env top ret R0 m0 live τ N [] ptr
      (((M.setMem (vOf top) (BitVec.ofNat 64 N)).setMem (top + 18446744073709551536#64) ptr).setMem
        (top + 18446744073709551544#64) 0#64) g lv := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eV : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have n2 : top + 18446744073709551536#64 ≠ vOf top := Tactic.ne_of_toNat (by omega)
  have hW : ∀ a : Word, env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => ⟨by omega, by omega⟩
  refine VecStg.store hstk hw ⟨?_, ?_, ⟨B, hB, hperm, hBn⟩, hpt, hp8, Nat.zero_le _,
    ⟨by simp; omega, fun k h => absurd h (by simp)⟩, allocAt_keep hA (((FrameW.refl _ _).setMem (W := fun a =>
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩) hW,
    hhi, (hf.setMem (StepW.stack (by omega) (by omega))).setMem (StepW.stack (by omega) (by omega)),
    saved_keep (by omega) hsv fun a h1 h2 => ?_,
    EnvH.static_setMem_stack (EnvH.static_setMem_stack hst (by omega)) (by omega),
    by simp only [MachineState.code_setMem, hcode]⟩ 0#64
  · rw [MachineState.getMem_setMem_ne n2.symm, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **The inlined allocation's `Ok` branch**: from `allocate_first_fit`'s frame and `AffNew` for `16 N` bytes with
its result in the slot at `top - 88`, the caller's `used` store keeps the entry's frame, and the header's three
stores after it give the state with no element copied. -/
theorem VecStg.alloc (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) (hw : WindowsH env top m0)
    (hae : env.alloc = AllocEnv.image) {A : Word} (eA : A.toNat = env.alloc.heap) {m1 : MachineState} {g' : LHeap}
    {al q : Nat}
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hcode : M.code = m0.code)
    (h14 : FrameW (fun a => StepW env live (top + 18446744073709551520#64) a ∨ a = top + 18446744073709551528#64 ∨
      a = top + 18446744073709551528#64 + 8 ∨ a = top + 18446744073709551528#64 + 16) M m1)
    (h15 : env.Static m1) (h17 : m1.code = M.code)
    (hNw : AffNew env g live τ (16 * N) al q g' (top + 18446744073709551528#64).toNat A m1) (hN0 : N ≠ 0) :
    FrameW (StepW env live top) m0 (m1.setMem A (m1.getMem A + m1.getMem (top + 18446744073709551544#64))) ∧
    VecStg env top ret R0 m0 live τ N [] (m1.getMem (top + 18446744073709551528#64))
      ((((m1.setMem A (m1.getMem A + m1.getMem (top + 18446744073709551544#64))).setMem (vOf top)
        (BitVec.ofNat 64 N)).setMem (top + 18446744073709551536#64) (m1.getMem (top + 18446744073709551528#64))).setMem
        (top + 18446744073709551544#64) 0#64) g' ([⟨q, alignSize (16 * N)⟩] ++ live) := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨-, i2, -⟩ := imgFacts hae
  have hsl := env.stackLimit.isLt
  have eV : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have s8 : (top + 18446744073709551528#64 + 8).toNat = top.toNat - 80 := by
    rw [BitVec.toNat_add, eV]; simp; omega
  have s16 : (top + 18446744073709551528#64 + 16).toNat = top.toNat - 72 := by
    rw [BitVec.toNat_add, eV]; simp; omega
  have hq := hNw.ptr (top + 18446744073709551528#64) rfl
  have hD := hNw.done (top + 18446744073709551544#64) (by rw [e72, eV]; omega)
  have hP := allocP_eB hN0
  have hfA : FrameW (StepW env live top) m0
      (m1.setMem A (m1.getMem A + m1.getMem (top + 18446744073709551544#64))) := by
    refine (hf.trans h14 fun a ha => ?_).setMem (StepW.static (by rw [eA]) (by rw [eA]; omega))
    rcases ha with h | rfl | rfl | rfl
    · exact h.mono (fun b hb => hb) (by rw [eS]; omega)
    · exact StepW.stack (by omega) (by omega)
    · exact StepW.stack (by rw [s8]; omega) (by rw [s8]; omega)
    · exact StepW.stack (by rw [s16]; omega) (by rw [s16]; omega)
  have hsvA : Saved top ret R0 (m1.setMem A (m1.getMem A + m1.getMem (top + 18446744073709551544#64))) := by
    refine saved_keep (by omega) hsv fun a h1 h2 => ?_
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
    refine h14 a ?_
    rintro (h | rfl | rfl | rfl)
    · rcases h with h | h | h | h
      · rw [eS] at h; omega
      · exact h
      · omega
      · omega
    · omega
    · rw [s8] at h1; omega
    · rw [s16] at h1; omega
  refine ⟨hfA, stg0 hstk hw hD.mem (by rw [hP]; exact hD.top) hfA hsvA
    (EnvH.static_setMem h15 (StepW.static_apart (StepW.static (lv := live) (sp := top) (by rw [eA])
      (by rw [eA]; omega))))
    (by simp only [MachineState.code_setMem, h17, hcode])
    (.inr ⟨by simp only [eB, GenF.Layouts.E.byteSize]; omega, _, rfl, hq.symm, rfl⟩)
    (by rw [hq]; have := hD.hi; have := le_alignSize (16 * N); simp only [eB, GenF.Layouts.E.byteSize]; omega)
    (.inr (by rw [hq]; exact hD.al8)) (List.Perm.refl _)
    (by
      simp only [List.mem_singleton]
      rintro b rfl
      refine ⟨hD.fresh, ?_⟩
      have := hD.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
      have := hD.top
      rw [hP]; omega)⟩

end Rv64mc.ProofF.Runtime
