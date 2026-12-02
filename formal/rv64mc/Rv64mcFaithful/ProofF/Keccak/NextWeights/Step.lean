/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.Step

  **One pass of the loop's state**: from the loop's head (`LI`'s memory facts at `M`), the three `clmul` calls'
  frames (each keeping every word outside its stack, and every word at and above the caller's `sp`) and the two stores
  of the product into the buffer, the memory facts again with one product more (`step_core`): the frame's words, the
  write set from the entry, the allocator with the buffer in use, the static data, the code, the products.

  ## Main results

  * `sl_keep`, `step_core`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.State

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap

/-- **The frame's words are kept** by a memory equal on the frame. -/
theorem sl_keep {top ret q cw : Word} {regs : Reg → Word} {M M' : MachineState} (ht : 176 ≤ top.toNat)
    (h : Sl top ret regs q cw M) (hk : ∀ a : Word, top.toNat - 176 ≤ a.toNat → a.toNat < top.toNat →
      M'.getMem a = M.getMem a) : Sl top ret regs q cw M' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h
  have r : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 176 → 0 < k →
      M'.getMem (top + c) = M.getMem (top + c) := fun c k hc hk0 hk1 =>
    hk _ (by rw [toNat_neg hc (by omega)]; omega) (by rw [toNat_neg hc (by omega)]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r _ 8 rfl (by decide) (by decide)]; exact s1
  · rw [r _ 16 rfl (by decide) (by decide)]; exact s2
  · rw [r _ 24 rfl (by decide) (by decide)]; exact s3
  · rw [r _ 32 rfl (by decide) (by decide)]; exact s4
  · rw [r _ 40 rfl (by decide) (by decide)]; exact s5
  · rw [r _ 48 rfl (by decide) (by decide)]; exact s6
  · rw [r _ 56 rfl (by decide) (by decide)]; exact s7
  · rw [r _ 64 rfl (by decide) (by decide)]; exact s8
  · rw [r _ 72 rfl (by decide) (by decide)]; exact s9
  · rw [r _ 80 rfl (by decide) (by decide)]; exact s10
  · rw [r _ 88 rfl (by decide) (by decide)]; exact s11
  · rw [r _ 96 rfl (by decide) (by decide)]; exact s12
  · rw [r _ 104 rfl (by decide) (by decide)]; exact s13
  · rw [r _ 160 rfl (by decide) (by decide)]; exact s14
  · rw [r _ 176 rfl (by decide) (by decide)]; exact s15
  · rw [r _ 168 rfl (by decide) (by decide)]; exact s16

/-- **The loop's bounds and the lane weights' pointer stored** (labels 57 to 63) keep the frame's other words. -/
theorem sl_st3 {top ret q cw v1 v2 v3 : Word} {regs : Reg → Word} {M : MachineState} (ht : 176 ≤ top.toNat)
    (h : Sl top ret regs q cw M) :
    Sl top ret regs q cw (((M.setMem (top + 0xffffffffffffff70#64) v1).setMem (top + 0xffffffffffffff78#64)
      v2).setMem (top + 0xffffffffffffff68#64) v3) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := h
  have e1 : (top + 0xffffffffffffff70#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e2 : (top + 0xffffffffffffff78#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have e3 : (top + 0xffffffffffffff68#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have r : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 176 → k ≠ 144 → k ≠ 136 → k ≠ 152 →
      (((M.setMem (top + 0xffffffffffffff70#64) v1).setMem (top + 0xffffffffffffff78#64) v2).setMem
        (top + 0xffffffffffffff68#64) v3).getMem (top + c) = M.getMem (top + c) := fun c k hc hk h1 h2 h3 => by
    have ec : (top + c).toNat = top.toNat - k := toNat_neg hc (by omega)
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by rw [ec, e3]; omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by rw [ec, e2]; omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by rw [ec, e1]; omega))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r _ 8 rfl (by decide) (by decide) (by decide) (by decide)]; exact s1
  · rw [r _ 16 rfl (by decide) (by decide) (by decide) (by decide)]; exact s2
  · rw [r _ 24 rfl (by decide) (by decide) (by decide) (by decide)]; exact s3
  · rw [r _ 32 rfl (by decide) (by decide) (by decide) (by decide)]; exact s4
  · rw [r _ 40 rfl (by decide) (by decide) (by decide) (by decide)]; exact s5
  · rw [r _ 48 rfl (by decide) (by decide) (by decide) (by decide)]; exact s6
  · rw [r _ 56 rfl (by decide) (by decide) (by decide) (by decide)]; exact s7
  · rw [r _ 64 rfl (by decide) (by decide) (by decide) (by decide)]; exact s8
  · rw [r _ 72 rfl (by decide) (by decide) (by decide) (by decide)]; exact s9
  · rw [r _ 80 rfl (by decide) (by decide) (by decide) (by decide)]; exact s10
  · rw [r _ 88 rfl (by decide) (by decide) (by decide) (by decide)]; exact s11
  · rw [r _ 96 rfl (by decide) (by decide) (by decide) (by decide)]; exact s12
  · rw [r _ 104 rfl (by decide) (by decide) (by decide) (by decide)]; exact s13
  · rw [r _ 160 rfl (by decide) (by decide) (by decide) (by decide)]; exact s14
  · rw [r _ 176 rfl (by decide) (by decide) (by decide) (by decide)]; exact s15
  · rw [r _ 168 rfl (by decide) (by decide) (by decide) (by decide)]; exact s16

/-- **One pass's memory facts**: the product `c` stored, every earlier one and the frame kept. -/
theorem step_core {env : EnvH} {top ret : Word} {regs : Reg → Word} {m M m1 m2 m3 : MachineState}
    {live : List Hole} {h1 : LHeap} {B : Hole} {A q w18 w28 v0 v1 : Word} {ws zs : List E} {s n c : Nat}
    (hroom : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hcn : c < n) (hB : B = ⟨q.toNat, 16 * n⟩)
    (hqb : env.alloc.bottom ≤ q.toNat ∧ q.toNat + 16 * n ≤ env.alloc.top ∧ q.toNat % 8 = 0)
    (hSl : Sl top ret regs q (BitVec.ofNat 64 n) M) (hSA : M.getMem (top + 0xffffffffffffff70#64) = A)
    (hS28 : M.getMem (top + 0xffffffffffffff78#64) = w28) (hS18 : M.getMem (top + 0xffffffffffffff68#64) = w18)
    (hF : FrameW (Wr env top live) m M) (hAt : AllocAt env.alloc M h1 (B :: live)) (hcode : M.code = m.code)
    (hel : ∀ j < c, EAtH M (q + BitVec.ofNat 64 (16 * j)) (Model.limbs (prod ws zs (s + j))))
    (k1 : ∀ a, ¬ StackW env (top + 0xffffffffffffff50#64) (fun _ => False) a → m1.getMem a = M.getMem a)
    (k1' : ∀ a : Word, top + 0xffffffffffffff50#64 ≤ a → m1.getMem a = M.getMem a)
    (k2 : ∀ a, ¬ StackW env (top + 0xffffffffffffff50#64) (fun _ => False) a → m2.getMem a = m1.getMem a)
    (k2' : ∀ a : Word, top + 0xffffffffffffff50#64 ≤ a → m2.getMem a = m1.getMem a)
    (k3 : ∀ a, ¬ StackW env (top + 0xffffffffffffff50#64) (fun _ => False) a → m3.getMem a = m2.getMem a)
    (k3' : ∀ a : Word, top + 0xffffffffffffff50#64 ≤ a → m3.getMem a = m2.getMem a)
    (hs3 : env.Static m3) (c3 : m3.code = m2.code) (c2 : m2.code = m1.code) (c1 : m1.code = M.code)
    (hv : v0 = (Model.limbs (prod ws zs (s + c))).1 ∧ v1 = (Model.limbs (prod ws zs (s + c))).2) :
    let M' := (m3.setMem (q + BitVec.ofNat 64 (16 * c)) v0).setMem (q + BitVec.ofNat 64 (16 * c + 8)) v1
    Sl top ret regs q (BitVec.ofNat 64 n) M' ∧ M'.getMem (top + 0xffffffffffffff70#64) = A ∧
      M'.getMem (top + 0xffffffffffffff78#64) = w28 ∧ M'.getMem (top + 0xffffffffffffff68#64) = w18 ∧
      FrameW (Wr env top live) m M' ∧ AllocAt env.alloc M' h1 (B :: live) ∧ env.Static M' ∧ M'.code = m.code ∧
      ∀ j < c + 1, EAtH M' (q + BitVec.ofNat 64 (16 * j)) (Model.limbs (prod ws zs (s + j))) := by
  intro M'
  have hly := env.layout
  have hsS := env.stat_le_stack
  have hok := env.alloc_ok
  have hsp : (top + 0xffffffffffffff50#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have hBc := hAt.1.2.2.1
  rw [hB] at hBc
  have e0 : (q + BitVec.ofNat 64 (16 * c)).toNat = q.toNat + 16 * c := toNat_add_ofNat (by omega)
  have e8 : (q + BitVec.ofNat 64 (16 * c + 8)).toNat = q.toNat + 16 * c + 8 := toNat_add_ofNat (by omega)
  -- the frame's words and every word at or above `sp`
  have rdS : ∀ a : Word, top.toNat - 176 ≤ a.toNat → M'.getMem a = M.getMem a := fun a ha => by
    have hle : top + 0xffffffffffffff50#64 ≤ a := by rw [BitVec.le_def, hsp]; exact ha
    rw [st2 (ne_of_toNat (by rw [e0]; omega)) (ne_of_toNat (by rw [e8]; omega)), k3' a hle, k2' a hle, k1' a hle]
  -- a word of the heap below `sp`
  have rdH : ∀ a : Word, a.toNat < env.alloc.top → a ≠ q + BitVec.ofNat 64 (16 * c) →
      a ≠ q + BitVec.ofNat 64 (16 * c + 8) → M'.getMem a = M.getMem a := fun a ha h0 h1 => by
    have hn : ¬ StackW env (top + 0xffffffffffffff50#64) (fun _ => False) a := by
      rintro (⟨h, -⟩ | h)
      · omega
      · exact h
    rw [st2 h0 h1, k3 a hn, k2 a hn, k1 a hn]
  -- what the pass writes, from `M`
  have hW : FrameW (fun a => StackW env (top + 0xffffffffffffff50#64) (fun _ => False) a ∨
      (q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + 16 * n)) M M' := by
    refine FrameW.setMem (FrameW.setMem ?_ (.inr ⟨by rw [e0]; omega, by rw [e0]; omega⟩))
      (.inr ⟨by rw [e8]; omega, by rw [e8]; omega⟩)
    intro a ha
    have hn : ¬ StackW env (top + 0xffffffffffffff50#64) (fun _ => False) a := fun h => ha (.inl h)
    rw [k3 a hn, k2 a hn, k1 a hn]
  have hB' : ∀ a : Word, q.toNat ≤ a.toNat → a.toNat < q.toNat + 16 * n →
      (∀ b ∈ live, ¬ b.Mem a.toNat) ∧ ∀ g ∈ h1.list.holes, ¬ g.Mem a.toNat := fun a h1 h2 =>
    fresh_apart hBc ⟨h1, by simp only [Hole.stop]; omega⟩
  refine ⟨sl_keep (by omega) hSl fun a h _ => rdS a h,
    by rw [rdS _ (by rw [toNat_neg (k := 144) rfl (by omega)]; omega)]; exact hSA,
    by rw [rdS _ (by rw [toNat_neg (k := 136) rfl (by omega)]; omega)]; exact hS28,
    by rw [rdS _ (by rw [toNat_neg (k := 152) rfl (by omega)]; omega)]; exact hS18, ?_, ?_, ?_, ?_, ?_⟩
  · refine hF.trans hW fun a ha => ?_
    rcases ha with (⟨h1, h2⟩ | h) | ⟨h1, h2⟩
    · exact .inl ⟨h1, by omega⟩
    · exact absurd h id
    · exact .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hm⟩ => (hB' a h1 h2).1 b hb hm⟩))
  · refine allocAt_keep' hAt hW fun a ha => ?_
    rcases ha with (⟨h1, h2⟩ | h) | ⟨h1, h2⟩
    · refine ⟨by omega, fun g hg hm => ?_⟩
      have hk := hAt.1.2.2.1.hole g hg
      have := hAt.1.2.1
      simp only [Hole.Mem, Hole.stop] at hm hk
      omega
    · exact absurd h id
    · exact ⟨by rcases hok.2.2.1 with h | h <;> omega, (hB' a h1 h2).2⟩
  · exact EnvH.static_setMem (EnvH.static_setMem hs3 (.inl (by rw [e0]; omega))) (.inl (by rw [e8]; omega))
  · simp only [M', MachineState.code_setMem]; rw [c3, c2, c1, hcode]
  · intro j hj
    by_cases hjc : j = c
    · subst hjc
      have n01 : q + BitVec.ofNat 64 (16 * j) ≠ q + BitVec.ofNat 64 (16 * j + 8) :=
        ne_of_toNat (by rw [e0, e8]; omega)
      refine ⟨?_, ?_⟩
      · show M'.getMem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0) = _
        rw [show q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 = q + BitVec.ofNat 64 (16 * j) from
          BitVec.add_zero _, MachineState.getMem_setMem_ne n01, MachineState.getMem_setMem_eq]
        exact hv.1
      · show M'.getMem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) = _
        rw [← add_ofNat_add, MachineState.getMem_setMem_eq]
        exact hv.2
    · obtain ⟨h0, h1⟩ := hel j (by omega)
      have ej : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat (by omega)
      refine ⟨?_, ?_⟩
      · rw [rdH _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega)
          (ne_of_toNat (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega))
          (ne_of_toNat (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega))]
        exact h0
      · rw [rdH _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega)
          (ne_of_toNat (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega))
          (ne_of_toNat (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega))]
        exact h1

end Rv64mc.ProofF.Keccak.NextWeights
