/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.MonoClone

  **A term's monomial cloned** (labels 95 to 114): the inlined `GlobalAlloc::alloc(8 n, 8)` (`site_ok`), then
  `memcpy` of the monomial's `n` words from `src` into the new block. The memory part only: the new block in use,
  fresh, its words the source's, and every word changed inside the form's clone's write set.

  ## Main results

  * `wf_mono`, `mono_clone`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Site
import Rv64mcFaithful.ProofF.Layout.AddScaled.Bytes

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier

/-- **A smaller set of blocks has a larger write set.** -/
theorem wf_mono {env : EnvH} {top : Word} {lv lv' : List Hole} (hs : ∀ b ∈ lv, b ∈ lv') {y : Word}
    (h : Wf env top lv' y) : Wf env top lv y := by
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun b hb => h3 b (hs b hb)⟩))

/-- **A monomial cloned**: from `allocate_first_fit`'s frame and post on `M` (`Ok`), the `used` store, and `memcpy`'s
frame and bytes into the new block from `src` (`n > 0` words inside a block in use), the new block in use and fresh,
the memory changed only in `Wf top lv`, and the new block's words the source's. -/
theorem mono_clone {env : EnvH} (hae : env.alloc = AllocEnv.image) {M m1 m3 : MachineState} {g : LHeap}
    {lv : List Hole} {τ' : Nat} {regs r' : Reg → Word} {top src : Word} {n : Nat} (hA : AllocAt env.alloc M g lv)
    (hf : ∀ a, ¬ AffW g.list.holes regs M a → m1.getMem a = M.getMem a)
    (hpost : AffPost g.list.holes regs M r' m1) (hτ : g.list.hi ≤ τ')
    (hsl : env.stackLimit.toNat + 176 ≤ top.toNat) (htp : top.toNat ≤ 0xc0000000)
    (h10 : regs .x10 = top + 18446744073709551488#64) (h11 : (regs .x11).toNat = env.alloc.heap + 8)
    (h12 : regs .x12 = 8#64) (h13 : (regs .x13).toNat = 8 * n)
    (hok : m1.getMem (top + 18446744073709551496#64) ≠ 0) (hs8 : src.toNat % 8 = 0)
    (hsb : ∃ c ∈ lv, c.addr ≤ src.toNat ∧ src.toNat + 8 * n ≤ c.stop)
    (hf3 : ∀ a, ¬ StackW env (top + 18446744073709551440#64)
        (fun a => (m1.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (m1.getMem (top + 18446744073709551488#64)).toNat + 8 * n) a →
      m3.getMem a = (m1.setMem 2684362760#64
        (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551504#64))).getMem a)
    (hby : ∀ k, k < 8 * n → m3.getByte (m1.getMem (top + 18446744073709551488#64) + BitVec.ofNat 64 k) =
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551504#64))).getByte
        (src + BitVec.ofNat 64 k)) :
    ∃ q g', galloc g (8 * n) 8 = some (q, g') ∧ (m1.getMem (top + 18446744073709551488#64)).toNat = q ∧
      AllocAt env.alloc m3 g' (⟨q, alignSize (8 * n)⟩ :: lv) ∧ (⟨q, alignSize (8 * n)⟩ : Hole) ∉ lv ∧
      g'.list.hi ≤ τ' + alignSize (8 * n) ∧ env.alloc.bottom ≤ q ∧ q + alignSize (8 * n) ≤ env.alloc.top ∧
      q % 8 = 0 ∧ FrameW (Wf env top lv) M m3 ∧
      m3.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) ∧
      ∀ i, i < n → m3.getMem (m1.getMem (top + 18446744073709551488#64) + BitVec.ofNat 64 (8 * i)) =
        M.getMem (src + BitVec.ofNat 64 (8 * i)) := by
  obtain ⟨q, g', hg, hq, hA2, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hfr2⟩ :=
    site_ok (lvk := lv) hae hA hf hpost hτ (fun b hb => hb) hsl htp h10 h11 h12 h13 hok
  set M2 := m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551504#64))
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hal := le_alignSize' (8 * n)
  have htl := env.staticLo.isLt
  have hcan2 := hA2.1.2.2.1
  have hdisj : ∀ c ∈ lv, Disj ⟨q, alignSize (8 * n)⟩ c :=
    fun c hc => (List.pairwise_cons.1 (List.pairwise_append.1 hcan2.disj).2.1).1 c hc
  have esp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  -- `memcpy`'s writes lie in the form's clone's write set and miss the static data and the holes
  have hW3 : ∀ a, StackW env (top + 18446744073709551440#64)
      (fun a => (m1.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (m1.getMem (top + 18446744073709551488#64)).toNat + 8 * n) a →
      Wf env top lv a ∧ (q ≤ a.toNat ∧ a.toNat < q + alignSize (8 * n) ∨
        env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 176) := by
    intro a ha
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [esp] at h2
      exact ⟨.inl ⟨h1, by omega⟩, .inr ⟨h1, h2⟩⟩
    · rw [hq] at h1 h2
      have h1' : q ≤ a.toNat := by omega
      refine ⟨.inr (.inr (.inr ⟨by omega, by omega, fun c hc hm =>
        (hdisj c hc).not_mem ⟨h1', by simp only [Hole.stop]; omega⟩ hm⟩)), .inl ⟨h1', by omega⟩⟩
  have hfr3 : FrameW (fun a => StackW env (top + 18446744073709551440#64)
      (fun a => (m1.getMem (top + 18446744073709551488#64)).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (m1.getMem (top + 18446744073709551488#64)).toNat + 8 * n) a) M2 m3 := fun a ha => hf3 a ha
  have hA3 : AllocAt env.alloc m3 g' (⟨q, alignSize (8 * n)⟩ :: lv) := by
    refine allocAt_keep' hA2 hfr3 fun a ha => ?_
    rcases (hW3 a ha).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hok := env.alloc_ok
      unfold AllocEnv.Ok at hok
      refine ⟨by omega, fun gh hgh hm => ?_⟩
      exact (hcan2.hole_live hgh (List.mem_cons_self ..)).not_mem hm ⟨h1, by simp only [Hole.stop]; omega⟩
    · refine ⟨by omega, fun gh hgh hm => ?_⟩
      have := hcan2.hole gh hgh
      have e1 := hA2.1.1
      have e2 := hA2.1.2.1
      simp only [Hole.Mem, Hole.stop] at hm this
      omega
  obtain ⟨c, hc, hc1, hc2⟩ := hsb
  obtain ⟨-, -, -, hck1, hck2⟩ := hA.1.2.2.1.block c hc
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.stop] at hc2
  refine ⟨q, g', hg, hq, hA3, hfresh, hhi, hqb, hqt, hq8,
    hfr2.trans (hfr3.mono fun a ha => (hW3 a ha).1) fun _ h => h, ?_, fun i hi => ?_⟩
  · -- the slot `sp + 40`: neither `allocate_first_fit`'s, nor the static data, nor `memcpy`'s
    have es : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
    have e10 : (regs .x10).toNat = top.toNat - 128 := by rw [h10]; exact toNat_neg rfl (by omega)
    obtain ⟨i1, i2, -⟩ := imgFacts hae
    have hok := env.alloc_ok
    unfold AllocEnv.Ok at hok
    generalize top + 18446744073709551480#64 = s136 at es ⊢
    rw [hf3 _ fun hw => ?_, getMem_setMem_nat (by rw [es]; show (2684362760 : Nat) ≠ _; omega), hf _ fun hw => ?_]
    · have t8 : (8 : Word).toNat = 8 := rfl
      have t16 : (16 : Word).toNat = 16 := rfl
      rcases hw with e | e | e | e | ⟨g0, hg0, hm⟩
      · rw [← e, es] at e10; omega
      · have := congrArg BitVec.toNat e; rw [BitVec.toNat_add, t8, es] at this; omega
      · have := congrArg BitVec.toNat e; rw [BitVec.toNat_add, t16, es] at this; omega
      · have := congrArg BitVec.toNat e; rw [BitVec.toNat_add, t8, es, h11, i1] at this; omega
      · have hk := hA.1.2.2.1.hole g0 hg0
        have e1' := hA.1.1
        have e2' := hA.1.2.1
        simp only [Hole.Mem, Hole.stop] at hm hk
        rw [es] at hm
        omega
    · rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [esp, es] at h2; omega
      · rw [hq, es] at h1 h2; omega
  have hlt1 : env.alloc.top < 2 ^ 64 := by have := hlay.1; omega
  have hcs : src.toNat + 8 * n ≤ env.alloc.top := by
    have h1 : src.toNat + 8 * n ≤ c.addr + c.size := hc2
    have h2 : c.addr + c.size ≤ env.alloc.top := e2 ▸ hck2
    omega
  have hsrcn : src.toNat + 8 * n < 2 ^ 64 := by omega
  rw [AddScaled.word_of_bytes (n := 8 * n) (o := 8 * i) (by rw [hq]; exact hq8) hs8 (by rw [hq]; omega) hsrcn
    (by omega) (by omega) hby]
  -- the source's words are kept up to `M2`
  have hy : (src + BitVec.ofNat 64 (8 * i)).toNat = src.toNat + 8 * i := toNat_add_ofNat (by omega)
  exact hfr2 _ (not_wf_block hsl hc (by omega) (by omega)
    ⟨by rw [hy]; omega, by simp only [Hole.stop]; rw [hy]; omega⟩)

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.mono_clone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.mono_clone
