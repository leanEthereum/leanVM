/-
  Rv64mcFaithful.ProofF.Runtime.CloneE.Defs

  **What the proof of `<Vec<E> as Clone>::clone` reads off its run** (wave T4), stated over the run's memories as
  numbers so that each is proved in a small context. The run: six saves (`mem0`), the inlined allocation of `16 n`
  bytes into the slot at `top - 72` (`used` raised: `memU`), the header's capacity and pointer stored at `sret`
  (`mem2`), `memcpy` of the source to the new block, the length stored at `sret + 16`.

  ## Main definitions

  * `memU`, `mem2`

  ## Main results

  * `not_step`, `not_step_saves`, `not_cpy`: words outside the allocation's and the copy's write sets
  * `mem2_keep`, `saves_keep`, `frame`: what the run keeps
  * `post`: the result `Vec<E>` and the heap after the run
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Bus.Shifted
import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Defs

namespace Rv64mc.ProofF.Runtime.CloneE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0 mem0_frame)
open Rv64mc.ProofF.Auto (KeepA AllocNew allocAt_frame keepA_out keepA_live)

/-- The memory after the allocation's `used` store. -/
abbrev memU (m1 : MachineState) (A w : Word) : MachineState := m1.setMem A (m1.getMem A + m1.getMem w)

/-- The memory before `memcpy`: the header's capacity `c` and pointer `qw` stored at `s`. -/
abbrev mem2 (m1 : MachineState) (A w s c qw : Word) : MachineState :=
  ((memU m1 A w).setMem s c).setMem (s + 8#64) qw

theorem slot8 {top : Word} (h : 80 ≤ top.toNat) : (top + 18446744073709551544#64 + 8).toNat = top.toNat - 64 := by
  have e : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_lt (by rw [e]; omega), e]; omega

theorem slot16 {top : Word} (h : 80 ≤ top.toNat) :
    (top + 18446744073709551544#64 + 16).toNat = top.toNat - 56 := by
  have e : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_lt (by rw [e]; omega), e]; omega

/-- `memcpy`'s destination as `DstOk` reads it: an 8-aligned block in the heap. -/
theorem dst_ok {q n top bot : Nat} (h8 : q % 8 = 0) (h1 : bot ≤ q) (h2 : q + 16 * n ≤ top) :
    bot ≤ q / 8 * 8 ∧ (q + 16 * n + 7) / 8 * 8 ≤ top := by omega

variable {env : EnvH} {live : List Hole} {regs : Reg → Word} {m m1 m3 : MachineState} {top ret A w s c qw sh : Word}
  {q n : Nat}

/-- **A word outside the entry's write set is outside the allocation's.** -/
theorem not_step (h2 : regs .x2 = top) (hst : env.stackLimit.toNat + 80 ≤ top.toNat) (y : Word)
    (hy : ¬ HeapW env live [] (fun _ _ _ => False) regs m y) :
    ¬ (StepW env live (top + 18446744073709551536#64) y ∨ y = top + 18446744073709551544#64 ∨
      y = top + 18446744073709551544#64 + 8 ∨ y = top + 18446744073709551544#64 + 16) := by
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have f64 := slot8 (top := top) (by omega)
  have f56 := slot16 (top := top) (by omega)
  rintro (h | h | h | h)
  · exact hy (h.heapW (fun b hb _ => hb) (by rw [h2, e80]; omega))
  · subst h; exact hy (HeapW.stack (by rw [e72]; omega) (by rw [e72, h2]; omega))
  · subst h; exact hy (HeapW.stack (by rw [f64]; omega) (by rw [f64, h2]; omega))
  · subst h; exact hy (HeapW.stack (by rw [f56]; omega) (by rw [f56, h2]; omega))

/-- **A save's word is outside the allocation's write set.** -/
theorem not_step_saves (hst : env.stackLimit.toNat + 80 ≤ top.toNat) (y : Word) (h1 : top.toNat - 48 ≤ y.toNat)
    (h2 : y.toNat < top.toNat) :
    ¬ (StepW env live (top + 18446744073709551536#64) y ∨ y = top + 18446744073709551544#64 ∨
      y = top + 18446744073709551544#64 + 8 ∨ y = top + 18446744073709551544#64 + 16) := by
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have f64 := slot8 (top := top) (by omega)
  have f56 := slot16 (top := top) (by omega)
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  have hs := env.stat_le_stack
  rintro (h | h | h | h)
  · rcases h with h | h | h | h
    · rw [e80] at h; omega
    · exact h
    · omega
    · omega
  · subst h; rw [e72] at h1; omega
  · subst h; rw [f64] at h1; omega
  · subst h; rw [f56] at h1; omega

/-- **A word off the callee's stack and the block is outside `memcpy`'s write set.** -/
theorem not_cpy (hst : env.stackLimit.toNat + 80 ≤ top.toNat) (hq : qw.toNat = q) (hq8 : q % 8 = 0)
    (hsh : sh.toNat = 16 * n) (y : Word) (h1 : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 80))
    (h2 : ¬ (q ≤ y.toNat ∧ y.toNat < q + 16 * n)) :
    ¬ StackW env (top + 18446744073709551536#64)
      (fun a => qw.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < qw.toNat + sh.toNat) y := by
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · rw [e80] at hb; exact h1 ⟨ha, hb⟩
  · rw [hq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hq8)] at ha
    rw [hq, hsh] at hb
    exact h2 ⟨ha, hb⟩

/-- **The memory before `memcpy`**, outside the entry's write set and the result's slot, is the entry's. -/
theorem mem2_keep (h2 : regs .x2 = top) (hst : env.stackLimit.toNat + 80 ≤ top.toNat)
    (hA : A.toNat = env.alloc.heap) (hs24 : s.toNat + 24 < 2 ^ 64)
    (h14 : ∀ a : Word, ¬ (StepW env live (top + 18446744073709551536#64) a ∨ a = top + 18446744073709551544#64 ∨
      a = top + 18446744073709551544#64 + 8 ∨ a = top + 18446744073709551544#64 + 16) →
      m1.getMem a = (mem0 m top ret regs).getMem a)
    (y : Word) (hy : ¬ HeapW env live [] (fun _ _ _ => False) regs m y)
    (hs : ¬ (s.toNat ≤ y.toNat ∧ y.toNat < s.toNat + 24)) : (mem2 m1 A w s c qw).getMem y = m.getMem y := by
  have es8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have hss : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.usedOff (by simp)).2; omega
  have hyA : y ≠ A := fun h => hy (HeapW.static (by rw [h, hA]) (by rw [h, hA]; omega))
  unfold mem2 memU
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es8]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne hyA,
    h14 y (not_step h2 hst y hy)]
  exact mem0_frame (env := env) (by omega) y fun h => hy (HeapW.stack (by omega) (by rw [h2]; exact h.2))

/-- **The final memory at the saves** is the saves'. -/
theorem saves_keep (hst : env.stackLimit.toNat + 80 ≤ top.toNat) (hA : A.toNat = env.alloc.heap)
    (hs24 : s.toNat + 24 < 2 ^ 64) (hsl : top.toNat ≤ s.toNat ∨ s.toNat + 24 ≤ env.alloc.top)
    (hqt : q + 16 * n ≤ env.alloc.top) (hq : qw.toNat = q) (hq8 : q % 8 = 0) (hsh : sh.toNat = 16 * n)
    (h14 : ∀ a : Word, ¬ (StepW env live (top + 18446744073709551536#64) a ∨ a = top + 18446744073709551544#64 ∨
      a = top + 18446744073709551544#64 + 8 ∨ a = top + 18446744073709551544#64 + 16) →
      m1.getMem a = (mem0 m top ret regs).getMem a)
    (h3 : ∀ a : Word, ¬ StackW env (top + 18446744073709551536#64)
      (fun a => qw.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < qw.toNat + sh.toNat) a →
      m3.getMem a = (mem2 m1 A w s c qw).getMem a) (v : Word)
    (y : Word) (h1 : top.toNat - 48 ≤ y.toNat) (h2 : y.toNat < top.toNat) :
    (m3.setMem (s + 16#64) v).getMem y = (mem0 m top ret regs).getMem y := by
  have es8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have es16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  have hss := env.stat_le_stack
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es16]; omega)),
    h3 y (not_cpy hst hq hq8 hsh y (by omega) (by omega))]
  unfold mem2 memU
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es8]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hA]; omega)), h14 y (not_step_saves hst y h1 h2)]

/-- **The run's frame**: a word outside the contract's write set (`HeapW` with the result's slot as `Out`) is kept. -/
theorem frame (h2 : regs .x2 = top) (h10 : regs .x10 = s) (hst : env.stackLimit.toNat + 80 ≤ top.toNat)
    (hA : A.toNat = env.alloc.heap) (hs24 : s.toNat + 24 < 2 ^ 64) (hq : qw.toNat = q) (hq8 : q % 8 = 0)
    (hsh : sh.toNat = 16 * n) (hblk : ∀ y : Word, q ≤ y.toNat → y.toNat < q + 16 * n → StepW env live top y)
    (h14 : ∀ a : Word, ¬ (StepW env live (top + 18446744073709551536#64) a ∨ a = top + 18446744073709551544#64 ∨
      a = top + 18446744073709551544#64 + 8 ∨ a = top + 18446744073709551544#64 + 16) →
      m1.getMem a = (mem0 m top ret regs).getMem a)
    (h3 : ∀ a : Word, ¬ StackW env (top + 18446744073709551536#64)
      (fun a => qw.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < qw.toNat + sh.toNat) a →
      m3.getMem a = (mem2 m1 A w s c qw).getMem a) (v : Word) :
    FrameW (HeapW env live [] (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
      regs m) m (m3.setMem (s + 16#64) v) := by
  intro y hy
  have es16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hy1 : ¬ (s.toNat ≤ y.toNat ∧ y.toNat < s.toNat + 24) := fun h =>
    hy (HeapW.out (by rw [h10]; exact ⟨h.1, by simp only [vecB, GenF.Layouts.Vec.byteSize]; exact h.2⟩))
  have hy0 : ¬ HeapW env live [] (fun _ _ _ => False) regs m y := fun h => hy (by
    rcases h with h | h | h | h
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h)))
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es16]; omega)),
    h3 y (not_cpy hst hq hq8 hsh y (fun h => hy (HeapW.stack h.1 (by rw [h2]; omega)))
      (fun h => hy ((hblk y h.1 h.2).heapW (fun b hb _ => hb) (by rw [h2])))),
    mem2_keep h2 hst hA hs24 h14 y hy0 hy1]

/-- A save's address, `k` bytes below `top`, is among the saves. -/
theorem save_rng {top c : Word} {k : Nat} (hc : (top + c).toNat = top.toNat - k) (h1 : 8 ≤ k) (h2 : k ≤ 48)
    (ht : 48 ≤ top.toNat) : top.toNat - 48 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := by omega

/-- **Where the result's slot lies**, as numbers: at and above `top`, or below the heap's end. -/
theorem sret_loc {g : LHeap} (hg : GhostOk env.alloc g live)
    (hw : (top.toNat ≤ s.toNat ∧ s.toNat + 24 ≤ 0xc0000000) ∨
      ∃ b0 ∈ live, b0.addr ≤ s.toNat ∧ s.toNat + 24 ≤ b0.stop) :
    (top.toNat ≤ s.toNat ∨ s.toNat + 24 ≤ env.alloc.top) ∧ s.toNat + 24 < 2 ^ 64 := by
  have hl := env.layout
  rcases hw with h | ⟨b0, hb0, h1, h2⟩
  · exact ⟨.inl h.1, by omega⟩
  · have hk := hg.2.2.1.block b0 hb0
    have := hg.1
    have := hg.2.1
    have := env.stackLimit.isLt
    simp only [Hole.stop] at *
    exact ⟨.inr (by omega), by omega⟩

/-- **The source's elements before `memcpy`**: the slice's words lie outside the entry's write set (`OffFree`, off
the callee's stack) and apart from the result's slot, so the allocation and the header's stores keep them. -/
theorem src_keep (h2 : regs .x2 = top) (hst : env.stackLimit.toNat + 80 ≤ top.toNat)
    (hA : A.toNat = env.alloc.heap) (hs24 : s.toNat + 24 < 2 ^ 64)
    (h14 : ∀ a : Word, ¬ (StepW env live (top + 18446744073709551536#64) a ∨ a = top + 18446744073709551544#64 ∨
      a = top + 18446744073709551544#64 + 8 ∨ a = top + 18446744073709551544#64 + 16) →
      m1.getMem a = (mem0 m top ret regs).getMem a)
    {g : LHeap} (hg : GhostOk env.alloc g live) {xs : List LeanVM.Parameters.E} {src len : Word} (hne : xs ≠ [])
    (hE : Contracts.ESliceH env (regs .x2) src len xs m) (hoff : OffFree env live src (eB * xs.length))
    (hap : xs = [] ∨ Apart s vecB src (eB * xs.length)) :
    src.toNat % 8 = 0 ∧ src.toNat + 16 * xs.length < 2 ^ 64 ∧
      ∀ k (h : k < xs.length), EAtH (mem2 m1 A w s c qw) (src + BitVec.ofNat 64 (16 * k)) (Model.limbs xs[k]) := by
  obtain ⟨-, ⟨hlt, hel⟩, hloc⟩ := hE
  obtain ⟨h8, -, hlo⟩ := hloc.resolve_left hne
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hlt hel hlo
  have hap' := hap.resolve_left hne
  simp only [Apart, vecB, GenF.Layouts.Vec.byteSize, eB, GenF.Layouts.E.byteSize] at hap'
  have hu := FromElemOpt.unwritten_of hg (regs := regs) (m := m) hlo hoff
  have hk : ∀ y : Word, src.toNat ≤ y.toNat → y.toNat < src.toNat + 16 * xs.length →
      (mem2 m1 A w s c qw).getMem y = m.getMem y := fun y h1 h2' =>
    mem2_keep h2 hst hA hs24 h14 y (hu y h1 h2') (by omega)
  refine ⟨h8, hlt, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := hel k (by simpa using hk')
  rw [List.getElem_map] at e0 e1
  have ea : (src + BitVec.ofNat 64 (16 * k)).toNat = src.toNat + 16 * k := toNat_add_ofNat (by omega)
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
  refine ⟨?_, ?_⟩
  · rw [hk _ (by rw [BitVec.add_zero, ea]; omega) (by rw [BitVec.add_zero, ea]; omega)]; exact e0
  · rw [hk _ (by rw [toNat_add_ofNat (by omega), ea]; omega) (by rw [toNat_add_ofNat (by omega), ea]; omega)]
    exact e1

/-- **The result and the heap after the run**: the new block `⟨q, alignSize (16 n)⟩` in use with the entry's blocks,
the `Vec<E>` of `xs` with capacity `n` at `s`, owning the block when `xs` is nonempty. -/
theorem post {g g' : LHeap} {τ : Nat} {src : Word} {xs : List LeanVM.Parameters.E}
    (hAN : AllocNew env g live g.list.hi (16 * xs.length) 8 q g' (memU m1 A w)) (hτ : g.list.hi ≤ τ)
    (hst : env.stackLimit.toNat + 80 ≤ top.toNat) (hq : qw.toNat = q) (hsh : sh.toNat = 16 * xs.length)
    (hs24 : s.toNat + 24 < 2 ^ 64)
    (hsl : top.toNat ≤ s.toNat ∨ ∃ b0 ∈ live, b0.addr ≤ s.toNat ∧ s.toNat + 24 ≤ b0.stop)
    (h3 : ∀ a : Word, ¬ StackW env (top + 18446744073709551536#64)
      (fun a => qw.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < qw.toNat + sh.toNat) a →
      m3.getMem a = (mem2 m1 A w s (BitVec.ofNat 64 xs.length) qw).getMem a)
    (hb : ∀ k < sh.toNat, m3.getByte (qw + BitVec.ofNat 64 k) =
      (mem2 m1 A w s (BitVec.ofNat 64 xs.length) qw).getByte (src + BitVec.ofNat 64 k))
    (hsrc : xs ≠ [] → src.toNat % 8 = 0 ∧ src.toNat + 16 * xs.length < 2 ^ 64 ∧
      ∀ k (h : k < xs.length), EAtH (mem2 m1 A w s (BitVec.ofNat 64 xs.length) qw)
        (src + BitVec.ofNat 64 (16 * k)) (Model.limbs xs[k])) :
    HeapPost env.alloc live [] τ (alignSize (16 * xs.length))
      (fun live' => ∃ b : Hole, live'.Perm (b :: live) ∧ b ∉ live ∧ b.size = alignSize (eB * xs.length) ∧
        (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)).getMem (s + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) =
          BitVec.ofNat 64 b.addr ∧
        (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)).getMem (s + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
          BitVec.ofNat 64 xs.length ∧
        EVecAtH (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)) s (xs.map Model.limbs)
          (if xs = [] then [] else [b]))
      (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)) := by
  have hl := env.layout
  have ho := env.alloc_ok.2.2.1
  have hss := env.stat_le_stack
  have hql := hAN.lo
  have hqh := hAN.hi
  have hq8 := hAN.al8
  have hal := le_alignSize (16 * xs.length)
  have hg' := hAN.mem.1
  have hlvb : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hg'.2.2.1.block b (List.mem_cons_of_mem _ hb)
    have := hg'.1
    have := hg'.2.1
    exact ⟨by omega, by omega⟩
  have hsq : s.toNat + 24 ≤ q ∨ q + alignSize (16 * xs.length) ≤ s.toNat := by
    rcases hsl with h | ⟨b0, hb0, h1, h2⟩
    · omega
    · have := hlvb b0 hb0
      have := disj_head hg'.2.2.1 hb0
      simp only [Disj, Hole.stop] at *; omega
  have hsT : top.toNat ≤ s.toNat ∨ s.toNat + 24 ≤ env.alloc.top := by
    rcases hsl with h | ⟨b0, hb0, h1, h2⟩
    · exact .inl h
    · have := hlvb b0 hb0; simp only [Hole.stop] at *; omega
  have es8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have es16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  -- the final memory off the length's word
  have hF : ∀ y : Word, y ≠ s + 16#64 →
      (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)).getMem y = m3.getMem y := fun y hy =>
    MachineState.getMem_setMem_ne hy
  -- the header's capacity and pointer
  have hS0 : (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)).getMem s = BitVec.ofNat 64 xs.length := by
    rw [hF _ (Tactic.ne_of_toNat (by rw [es16]; omega)),
      h3 s (not_cpy hst hq hq8 hsh s (by omega) (by omega))]
    unfold mem2
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es8]; omega)), MachineState.getMem_setMem_eq]
  have hS8 : (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)).getMem (s + 8#64) = BitVec.ofNat 64 q := by
    rw [hF _ (Tactic.ne_of_toNat (by rw [es16, es8]; omega)),
      h3 _ (not_cpy hst hq hq8 hsh _ (by rw [es8]; omega) (by rw [es8]; omega))]
    unfold mem2
    rw [MachineState.getMem_setMem_eq, ← hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the allocator after the run
  have hAf : AllocAt env.alloc (m3.setMem (s + 16#64) (BitVec.ofNat 64 xs.length)) g'
      (⟨q, alignSize (16 * xs.length)⟩ :: live) := by
    refine allocAt_frame hAN.mem (W := fun a => (s.toNat ≤ a.toNat ∧ a.toNat < s.toNat + 24) ∨
      StackW env (top + 18446744073709551536#64)
        (fun a => qw.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < qw.toNat + sh.toNat) a) (fun a ha => ?_) ?_
    · rw [hF _ (Tactic.ne_of_toNat (by rw [es16]; omega)), h3 a fun h => ha (.inr h)]
      unfold mem2
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hsl with h | ⟨b0, hb0, hb1, hb2⟩
        · exact keepA_out hg' ⟨by omega, by omega⟩
        · have := hlvb b0 hb0
          exact keepA_live hg' (by simp only [Hole.stop] at *; omega) (List.mem_cons_of_mem _ hb0)
            (by simp only [Hole.Mem, Hole.stop] at *; omega)
      · exact keepA_out hg' ⟨by omega, by omega⟩
      · rw [hq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hq8)] at h1
        rw [hq, hsh] at h2
        exact hAN.keepA (by simp only [Hole.Mem, Hole.stop]; omega)
  refine ⟨g', _, hAf, ⟨(hAN.postRel []).1, fun b hb hbl =>
    le_trans ((hAN.postRel []).2 b hb hbl) (Nat.add_le_add_right hτ _)⟩, ⟨q, alignSize (16 * xs.length)⟩,
    List.Perm.refl _, hAN.fresh, rfl, hS8, by simpa using hS0, ?_⟩
  -- the vector
  have hn64 : xs.length < 2 ^ 64 := by omega
  refine ⟨xs.length, qw, if xs = [] then [] else [⟨q, alignSize (16 * xs.length)⟩], List.replicate xs.length [],
    by simpa using hS0, by rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl, hS8, ← hq,
      BitVec.ofNat_toNat, BitVec.setWidth_eq], ?_, by simp, hn64, by
      simp only [GenF.Layouts.E.byteSize]; omega, ?_, by simp, fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
  · show (m3.setMem (s + 16#64) _).getMem (s + 16#64) = _
    rw [MachineState.getMem_setMem_eq, List.length_map]
  · by_cases hx : xs = []
    · subst hx; exact .inl ⟨by simp, by simp⟩
    · have hpos := List.length_pos_iff.2 hx
      exact .inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, ⟨q, alignSize (16 * xs.length)⟩, by simp [hx],
        hq.symm, rfl⟩
  · -- an element: copied by `memcpy`, then kept by the length's store
    have hx : xs ≠ [] := fun h => by simp [h] at hk
    obtain ⟨hs8, hsn, he⟩ := hsrc hx
    simp only [List.length_map] at hk
    have hc := copy_pairs (mS := mem2 m1 A w s (BitVec.ofNat 64 xs.length) qw) (mD := m3) (d := qw) (s := src)
      (es := xs.map Model.limbs) (by rw [hq]; exact hq8) hs8 (by rw [hq, List.length_map]; omega)
      (by rw [List.length_map]; exact hsn) (fun j hj => hb j (by rw [hsh]; simpa using hj))
      (fun k hk => by rw [List.getElem_map]; exact he k (by simpa using hk)) k (by simpa using hk)
    have ea : (qw + BitVec.ofNat 64 (16 * k)).toNat = q + 16 * k := by rw [toNat_add_ofNat (by omega), hq]
    obtain ⟨c0, c1⟩ := hc
    simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at c0 c1 ⊢
    refine ⟨?_, ?_⟩
    · rw [hF _ (Tactic.ne_of_toNat (by rw [es16, BitVec.add_zero, ea]; omega))]; exact c0
    · rw [hF _ (Tactic.ne_of_toNat (by rw [es16, toNat_add_ofNat (by omega), ea]; omega))]; exact c1

end Rv64mc.ProofF.Runtime.CloneE
