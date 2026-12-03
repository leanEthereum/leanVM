/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Next

  **One slice appended** (the copy loop's state, no code): from the state after `k` slices (`Stg … k`), a memory that
  changed only on the callee's stack and on the `k`-th slice's range of the buffer, which now holds its limbs, then
  the length's store at `top - 72`, give the state after `k + 1` slices (`Stg.next`). The words of a block new since
  the entry are not protected at entry (`Stg.not_prot`).

  ## Main results

  * `Stg.not_prot`, `Stg.next`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Exit

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.ProofF.Layout.Concat (Saved vOf saved_keep)
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

/-- **`16 n` as the code computes it**, a shift by four. -/
theorem shl4 {n : Nat} (h : 16 * n < 2 ^ 64) : (BitVec.ofNat 64 n <<< 4).toNat = 16 * n := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **A copy of `16 |es|` bytes of `E`s** from `s` to `d`, both 8-aligned: the `E`s at `d`. -/
theorem elist_copy {M m1 : MachineState} {d s : Word} {es : List (Word × Word)} (hd : d.toNat % 8 = 0)
    (hs : s.toNat % 8 = 0) (hdn : d.toNat + 16 * es.length < 2 ^ 64) (hel : EListAtH M s es)
    (hb : ∀ j, j < 16 * es.length → m1.getByte (d + BitVec.ofNat 64 j) = M.getByte (s + BitVec.ofNat 64 j)) :
    ∀ t (ht : t < es.length), EAtH m1 (d + BitVec.ofNat 64 (16 * t)) es[t] := by
  obtain ⟨hsn, he⟩ := hel
  simp only [GenF.Layouts.E.byteSize] at hsn he
  intro t ht
  obtain ⟨e0, e1⟩ := he t ht
  unfold EAtH
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
  rw [addK_addK] at e0 e1
  rw [addK_addK, addK_addK, word_of_bytes hd hs (by omega) (by omega) (by omega) (by omega) hb, e0,
    word_of_bytes hd hs (by omega) (by omega) (by omega) (by omega) hb, e1]
  exact ⟨rfl, rfl⟩

/-- **The buffer's words**: inside its block, in the heap, not protected at entry. -/
theorem Stg.buf_word {k : Nat} {q : Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss k q M g lv) {y : Nat} (h1 : q.toNat ≤ y)
    (h2 : y < q.toNat + 16 * ss.flatten.length) :
    ∃ b ∈ lv, b ∉ live ∧ b.Mem y ∧ env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ ¬ Prot live [] y := by
  obtain ⟨B, hB, hperm, hBl⟩ := hS.buf
  have hcan := hS.mem.1.2.2.1
  obtain ⟨b, hb, hba, hbs⟩ : ∃ b ∈ B, b.addr = q.toNat ∧ 16 * ss.flatten.length ≤ b.size := by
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
theorem Stg.q_top {k : Nat} {q : Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss k q M g lv) :
    ss.flatten.length = 0 ∨ (env.alloc.bottom ≤ q.toNat ∧ q.toNat + 16 * ss.flatten.length ≤ env.alloc.top) := by
  rcases Nat.eq_zero_or_pos ss.flatten.length with h | h
  · exact .inl h
  obtain ⟨b, -, -, hm, hbb, hbt, -⟩ := hS.buf_word (y := q.toNat) le_rfl (by omega)
  obtain ⟨b', -, -, hm', -, hbt', -⟩ := hS.buf_word (y := q.toNat + 16 * ss.flatten.length - 1) (by omega) (by omega)
  simp only [Hole.Mem, Hole.stop] at hm hbt hm' hbt'
  exact .inr ⟨by omega, by omega⟩

/-- **The state after `k + 1` slices**: from `Stg … k`, a memory `M1` changed only on the callee's stack below
`top - 96` and on the `k`-th slice's range of the buffer, holding that slice's limbs there, then the length's store. -/
theorem Stg.next (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) {q : Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hS : Stg env top ret R0 m0 live τ ss k q M g lv)
    {M1 : MachineState}
    (hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * preLen ss k ≤ a.toNat ∧ a.toNat < q.toNat + 16 * preLen ss (k + 1))) M M1)
    (hel1 : ∀ t (ht : t < ss[k].length),
      EAtH M1 (q + BitVec.ofNat 64 (16 * (preLen ss k + t))) (Model.limbs ss[k][t]))
    (hst1 : env.Static M1) (hcd1 : M1.code = M.code) :
    Stg env top ret R0 m0 live τ ss (k + 1) q
      (M1.setMem (top + 18446744073709551544#64) (BitVec.ofNat 64 (preLen ss (k + 1)))) g lv := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hstk := F.stk
  have hlay := env.layout
  have hS16 := F.total_le
  have hpk : (ss.take (k + 1)).flatten.length ≤ ss.flatten.length := preLen_le ss (k + 1)
  have hps : (ss.take (k + 1)).flatten.length = (ss.take k).flatten.length + ss[k].length := preLen_succ hk
  have hml : ((ss.take (k + 1)).flatten.map Model.limbs).length = (ss.take (k + 1)).flatten.length :=
    List.length_map ..
  have hqt := hS.q_top
  have hpk' : preLen ss (k + 1) ≤ ss.flatten.length := preLen_le ss (k + 1)
  have hps' : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hk
  have hml' : ((ss.take (k + 1)).flatten.map Model.limbs).length = preLen ss (k + 1) := List.length_map ..
  have hqlt := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e88 : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  -- the writes: the callee's stack, or the buffer's words
  have hWb : ∀ a : Word, (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * preLen ss k ≤ a.toNat ∧ a.toNat < q.toNat + 16 * preLen ss (k + 1)) →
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
  have hfr2 : FrameW (fun a => ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * preLen ss k ≤ a.toNat ∧ a.toNat < q.toNat + 16 * preLen ss (k + 1))) ∨
        a = top + 18446744073709551544#64) M
      (M1.setMem (top + 18446744073709551544#64) (BitVec.ofNat 64 (preLen ss (k + 1)))) :=
    (hfr1.mono fun a ha => .inl ha).setMem (.inr rfl)
  have hkeep : ∀ a : Word, top.toNat - 96 ≤ a.toNat → a.toNat < top.toNat → a.toNat ≠ top.toNat - 72 →
      (M1.setMem (top + 18446744073709551544#64) (BitVec.ofNat 64 (preLen ss (k + 1)))).getMem a = M.getMem a :=
    fun a h1 h2 h3 => hfr2 a fun h => by
      rcases h with (⟨-, h⟩ | ⟨h', h⟩) | rfl
      · omega
      · omega
      · rw [e72] at h3; exact h3 rfl
  refine ⟨?_, ?_, ?_, hS.buf, hS.qlt, hS.q8, ?_, ?_, hS.hi, ?_, ?_, ?_, ?_⟩
  · rw [hkeep _ (by rw [e88]; omega) (by rw [e88]; omega) (by rw [e88]; omega)]; exact hS.cap
  · rw [hkeep _ (by rw [e80]; omega) (by rw [e80]; omega) (by rw [e80]; omega)]; exact hS.ptr
  · exact MachineState.getMem_setMem_eq ..
  · obtain ⟨-, hel⟩ := hS.els
    refine ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega, fun t ht => ?_⟩
    simp only [List.length_map] at ht
    simp only [GenF.Layouts.E.byteSize]
    have hq8 : ss.flatten.length = 0 ∨ q.toNat % 8 = 0 := hS.q8
    have ea : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat (by omega)
    rcases Nat.lt_or_ge t (preLen ss k) with htk | htk
    · -- an earlier slice's element: kept
      have hx := hel t (by rw [List.length_map]; exact htk)
      simp only [List.getElem_map] at hx ⊢
      have hget : ((ss.take (k + 1)).flatten)[t]'ht = ((ss.take k).flatten)[t]'htk := by
        simp only [flatten_take_succ hk]; exact List.getElem_append_left _
      rw [hget]
      unfold EAtH at hx ⊢
      simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [hfr2 _ fun h => by
          rcases h with (⟨h, -⟩ | ⟨h, -⟩) | h
          · rw [BitVec.add_zero, ea] at h; omega
          · rw [BitVec.add_zero, ea] at h; omega
          · have := congrArg BitVec.toNat h; rw [BitVec.add_zero, ea, e72] at this; omega]
        exact hx.1
      · rw [hfr2 _ fun h => by
          rcases h with (⟨h, -⟩ | ⟨h, -⟩) | h
          · rw [toNat_add_ofNat (by omega), ea] at h; omega
          · rw [toNat_add_ofNat (by omega), ea] at h; omega
          · have := congrArg BitVec.toNat h; rw [toNat_add_ofNat (by omega), ea, e72] at this; omega]
        exact hx.2
    · -- the `k`-th slice's element: written
      have ht' : t - preLen ss k < ss[k].length := by omega
      have hx := hel1 (t - preLen ss k) ht'
      rw [show preLen ss k + (t - preLen ss k) = t by omega] at hx
      simp only [List.getElem_map]
      have hget : ((ss.take (k + 1)).flatten)[t]'ht = ss[k][t - preLen ss k] := by
        simp only [flatten_take_succ hk]
        rw [List.getElem_append_right htk]
      rw [hget]
      unfold EAtH at hx ⊢
      simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.add_zero, ea, e72]; omega))]
        exact hx.1
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega), ea, e72]; omega))]
        exact hx.2
  · exact allocAt_keep' hS.mem hfr2 fun a ha => by
      rcases ha with ha | rfl
      · exact (hWb a ha).2
      · refine ⟨by rw [e72]; omega, fun h hh hm => ?_⟩
        have hh1 := hS.mem.1.2.2.1.hole h hh
        have hh2 := hS.mem.1.2.1
        simp only [Hole.Mem, Hole.stop] at hm hh1
        rw [e72] at hm
        omega
  · refine hS.frame.trans hfr2 fun a ha => ?_
    rcases ha with ha | rfl
    · exact (hWb a ha).1
    · exact StepW.stack (by rw [e72]; omega) (by rw [e72]; omega)
  · exact saved_keep (by omega) hS.saved fun a h1 h2 => hkeep a (by omega) h2 (by omega)
  · exact EnvH.static_setMem_stack hst1 (by rw [e72]; omega)
  · rw [MachineState.code_setMem, hcd1, hS.code]

end Rv64mc.ProofF.Runtime.ConcatSlice

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

/-- **The buffer's start for slice `k`**, as the code computes it. -/
theorem Stg.dst {k : Nat} (hk : k < ss.length) {q : Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss k q M g lv) :
    (q + BitVec.ofNat 64 (preLen ss k) <<< 4).toNat = q.toNat + 16 * preLen ss k := by
  have hqlt := hS.qlt
  have hpk : preLen ss (k + 1) ≤ ss.flatten.length := preLen_le ss (k + 1)
  have hps : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hk
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  rw [BitVec.toNat_add, shl4 (by omega)]
  omega

/-- **The `k`-th slice's limbs copied** after the first `k` slices' in the buffer. -/
theorem copy_els (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) {q : Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hS : Stg env top ret R0 m0 live τ ss k q M g lv)
    (hne : ss[k] ≠ []) {m1 : MachineState}
    (hb : ∀ j, j < 16 * ss[k].length → m1.getByte (q + BitVec.ofNat 64 (preLen ss k) <<< 4 + BitVec.ofNat 64 j) =
      M.getByte (M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 j)) :
    ∀ t (ht : t < ss[k].length),
      EAtH m1 (q + BitVec.ofNat 64 (16 * (preLen ss k + t))) (Model.limbs ss[k][t]) := by
  have hl := F.arr_lt
  have hP : M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) = m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) :=
    F.arr_kept hS.frame (by omega)
  obtain ⟨hP8, hPw, -, -⟩ := F.slice_facts hk hne
  have hqlt := hS.qlt
  have hpk : preLen ss (k + 1) ≤ ss.flatten.length := preLen_le ss (k + 1)
  have hps : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hk
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  have hd := hS.dst hk
  have hpos : 0 < ss[k].length := List.length_pos_iff.2 hne
  have hq8 : q.toNat % 8 = 0 := by rcases hS.q8 with h | h <;> omega
  rw [hP] at hb
  have hc := elist_copy (es := ss[k].map Model.limbs) (by rw [hd]; omega) hP8 (by rw [hd, List.length_map]; omega)
    (F.slice_kept hS.frame hk) (by rw [List.length_map]; exact hb)
  intro t ht
  have h := hc t (by rw [List.length_map]; exact ht)
  rw [List.getElem_map] at h
  have e : q + BitVec.ofNat 64 (preLen ss k) <<< 4 + BitVec.ofNat 64 (16 * t) =
      q + BitVec.ofNat 64 (16 * (preLen ss k + t)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by omega), hd, toNat_add_ofNat (by omega)]
    ring
  rwa [e] at h

end Rv64mc.ProofF.Runtime.ConcatSlice
