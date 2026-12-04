/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Mem

  **`table_sumcheck`'s memory between its parts** (`campaign/faithful/maps/table_sumcheck.md`, "Heap"). As
  `FromElemForms.Mm` (the thirteen saves in the frame's last 104 bytes, `mem0`), but the entry's memory is kept only
  outside a region `Out` as well, the slot and the transcript (`TableSumcheckOut regs m`), which `sumcheck` and
  `next_scalars` write. `Mx.call` is a callee's run, writing its stack, the frame below the saves and `Out`.

  ## Main definitions

  * `Mx`

  ## Main results

  * `Mx.mem0`, `Mx.keep`, `Mx.stk`, `Mx.up`, `Mx.blk`, `Mx.nodup`, `Mx.write`, `Mx.store`, `Mx.call`,
    `Mx.free`, `Mx.alloc`, `Mx.mono`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Basic

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Auto (AllocNew allocFacts)
open Rv64mc.ProofF.Bus.FromElemForms (mem0 mem0_frame)

/-- **The memory since the entry `m`**, `lv` in use and the top at most `τ'`: kept outside the frame below the saves,
`Out`, the allocator's static and the free heap; the saves at their slots; the static data, the windows, the code. -/
def Mx (env : EnvH) (Out : Word → Prop) (live lv : List Hole) (τ' : Nat) (top ret : Word) (regs : Reg → Word)
    (m M : MachineState) : Prop :=
  (∃ g, AllocAt env.alloc M g lv ∧ g.list.hi ≤ τ') ∧
  (∀ y, ¬ MayWriteH env.stackLimit env.alloc live [] (regs .x2) Out y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code

section Mx

variable {env : EnvH} {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
  {m M M' : MachineState}

/-- **`Mx` at the saves**, from the entry. -/
theorem Mx.mem0 {τ : Nat} {g : LHeap} (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hst : env.Static m) (hw : WindowsH env top m) :
    Mx env Out live live τ top ret regs m (mem0 m top ret regs) := by
  have hF := mem0_frame (env := env) (ret := ret) (regs := regs) (m := m) hlim
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  have hlay := env.layout
  refine ⟨⟨g, allocAt_keep hA hF fun a ⟨h1, h2⟩ => ⟨by omega, by omega⟩, hτ⟩, fun y hy => hF y fun h => hy ?_,
    fun _ _ _ => rfl, EnvH.static_frameW hst hF fun a ⟨h1, h2⟩ => by omega, hw.after ?_, ?_⟩
  · exact .inl ⟨by omega, by rw [hx2]; exact h.2⟩
  all_goals unfold FromElemForms.mem0; simp only [MachineState.code_setMem]

/-- **`Mx` survives** a run that writes only the stack below the saves, keeping the allocator. -/
theorem Mx.keep (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat)
    (hk : ∀ y : Word, ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) → M'.getMem y = M.getMem y)
    (hs : env.Static M') (hc : M'.code = M.code) : Mx env Out live lv τ' top ret regs m M' := by
  obtain ⟨⟨g, hA, hhi⟩, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hlay := env.layout
  refine ⟨⟨g, allocAt_keep (W := fun y => env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) hA
    (fun y hy => hk y hy) fun a ha => ⟨by omega, by omega⟩, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs,
    hW.after (by rw [hc]), hc.trans hcd⟩
  · by_cases hw : env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104
    · exact absurd (Or.inl ⟨hw.1, by rw [hx2]; omega⟩) hy
    · rw [hk y hw]; exact hFr y hy
  · rw [hk y (by omega)]; exact hSv y h1 h2

/-- **`Mx` survives a store** into the frame below the saves. -/
theorem Mx.stk (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) {a v : Word} (h1 : env.stackLimit.toNat ≤ a.toNat)
    (h2 : a.toNat < top.toNat - 104) : Mx env Out live lv τ' top ret regs m (M.setMem a v) := by
  have hl := env.layout
  exact h.keep hx2 hlim (fun y hy => MachineState.getMem_setMem_ne fun e => hy (e ▸ ⟨h1, h2⟩))
    (EnvH.static_setMem h.2.2.2.1 (by omega)) MachineState.code_setMem

/-- **A word of the caller's stack outside `Out` reads as at the entry.** -/
theorem Mx.up (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) {y : Word} (h1 : top.toNat ≤ y.toNat) (hO : ¬ Out y) :
    M.getMem y = m.getMem y := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env h.2.2.2.2.1
  refine h.2.1 y fun hw => ?_
  rcases hw with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [hx2] at h; omega
  · exact hO h
  · omega
  · omega

/-- **A block in use lies inside the heap**, 8-aligned. -/
theorem Mx.blk (h : Mx env Out live lv τ' top ret regs m M) {b : Hole} (hb : b ∈ lv) :
    env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact allocAt_block hA hb

/-- **The blocks in use are distinct.** -/
theorem Mx.nodup (h : Mx env Out live lv τ' top ret regs m M) : lv.Nodup := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact canon_nodup hA.1.2.2.1

/-- **`Mx` survives** a run writing only the stack below the saves, `Out` (apart from the saves and the heap's
allocator, and in the heap only inside the entry's blocks in use) and the blocks in use since the entry. -/
theorem Mx.write {W : Word → Prop} (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    (hW : ∀ y, W y → (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) ∨ Out y ∨
      ∃ b ∈ lv, b ∉ live ∧ b.Mem y.toNat)
    (hf : FrameW W M M') (hs : env.Static M') (hc : M'.code = M.code) : Mx env Out live lv τ' top ret regs m M' := by
  obtain ⟨⟨g, hA, hhi⟩, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hbl : ∀ b ∈ lv, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := fun b hb => by
    have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
    rw [hA.1.1, hA.1.2.1] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  refine ⟨⟨g, allocAt_keep' hA hf fun a ha => ?_, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs,
    hWn.after (by rw [hc]), hc.trans hcd⟩
  · rcases hW a ha with h | h | ⟨b, hb, -, hm⟩
    · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hA.1 hg0 hm; omega⟩
    · obtain ⟨-, o2, o3⟩ := hOs a h
      refine ⟨o2, fun g0 hg0 hm => ?_⟩
      have := hole_free hA.1 hg0 hm
      rcases o3 with o3 | ⟨b, hb, hbm⟩
      · exact o3 ⟨this.1, this.2.1⟩
      · exact this.2.2 b (hl b hb) hbm
    · have := hbl b hb
      have hm2 := hm
      simp only [Hole.Mem, Hole.stop] at hm2 this
      exact ⟨by omega, fun g0 hg0 hm' => (hole_free hA.1 hg0 hm').2.2 b hb hm⟩
  · by_cases hw : W y
    · exfalso
      rcases hW y hw with h | h | ⟨b, hb, hbn, hm⟩
      · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
      · exact hy (.inr (.inl h))
      · have := hbl b hb
        have hm2 := hm
        simp only [Hole.Mem, Hole.stop] at hm2 this
        refine hy (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b', hb', _, hm'⟩ => hbn ?_⟩)))
        rw [hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ (hl b' hb')) hm hm']
        exact hb'
    · rw [hf y hw]; exact hFr y hy
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hW y hw with h | h | ⟨b, hb, -, hm⟩
    · omega
    · exact (hOs y h).1 ⟨h1, h2⟩
    · have := hbl b hb
      simp only [Hole.Mem, Hole.stop] at hm this; omega

/-- **`Mx` survives a store** into a block in use since the entry. -/
theorem Mx.store (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {b : Hole} (hb : b ∈ lv) (hbn : b ∉ live) {a v : Word} (hm : b.Mem a.toNat) :
    Mx env Out live lv τ' top ret regs m (M.setMem a v) := by
  have hbb := h.blk hb
  simp only [Hole.Mem, Hole.stop] at hm
  exact h.write hx2 hlim hl hOs (W := (· = a)) (fun y hy => .inr (.inr ⟨b, hb, hbn, by
    rw [hy]; simp only [Hole.Mem, Hole.stop]; omega⟩)) (fun y hy => MachineState.getMem_setMem_ne hy)
    (EnvH.static_setMem h.2.2.2.1 (BusLayout.static_heap (by omega))) MachineState.code_setMem

/-- **`Mx` survives a call** entered below the saves, writing its stack, `Out'` (the frame below the saves or `Out`,
apart from the saves), the static data and the heap outside the blocks in use, and returning an allocator with `lv'`
in use. -/
theorem Mx.call {live lv0 lv' : List Hole} {τ'' : Nat} {sp : Word} {Out' : Word → Prop} {g' : LHeap}
    (h : Mx env Out live lv0 τ' top ret regs m M)
    (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hsp : sp.toNat ≤ top.toNat - 104)
    (hO : ∀ a, Out' a → (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨ Out a)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] sp Out') M M') (hA : AllocAt env.alloc M' g' lv')
    (hhi : g'.list.hi ≤ τ'') (hs : env.Static M') (hc : M'.code = M.code) :
    Mx env Out live lv' τ'' top ret regs m M' := by
  obtain ⟨-, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  refine ⟨⟨g', hA, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs, hWn.after (by rw [hc]), hc.trans hcd⟩
  · rw [hf y fun hw => ?_]
    · exact hFr y hy
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
    · rcases hO y h with h' | h'
      · exact hy (.inl ⟨h'.1, by rw [hx2]; omega⟩)
      · exact hy (.inr (.inl h'))
    · exact hy (.inr (.inr (.inl h)))
    · exact hy (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩)))
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · omega
    · rcases hO y h with h' | h'
      · omega
      · exact hOs y h' ⟨h1, h2⟩
    · omega
    · omega

/-- **A word of the slot or the transcript is safe from a callee's heap writes**: on the caller's stack, or inside an
entry block still in use; not the allocator's static word `A`. -/
theorem Mx.safe (h : Mx env Out live lv τ' top ret regs m M) (hl : ∀ b ∈ live, b ∈ lv) {lv' : List Hole}
    (hl' : ∀ b ∈ live, b ∈ lv') {sp y A : Word} (hlim : env.stackLimit.toNat ≤ top.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hA : A.toNat = env.alloc.heap)
    (hy : top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) : y ≠ A ∧ ¬ StepW env lv' sp y := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env h.2.2.2.2.1
  have hlay := env.layout
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  rcases hy with hy | ⟨b, hb, hm⟩
  · refine ⟨fun e => by rw [e, hA] at hy; omega, ?_⟩
    rintro (⟨-, h2⟩ | h | ⟨-, h2⟩ | ⟨-, h2, -⟩)
    · omega
    · exact h
    · omega
    · omega
  · have hbb := h.blk (hl b hb)
    simp only [Hole.Mem, Hole.stop] at hm
    refine ⟨fun e => by rw [e, hA] at hm; omega, ?_⟩
    rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩)
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hl' b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A word above `top` or of a block of `lv' ⊆ lv` is no step's write** with `lv'` in use. -/
theorem Mx.safeL (h : Mx env Out live lv τ' top ret regs m M) {lv' : List Hole} (hl' : ∀ b ∈ lv', b ∈ lv)
    {sp y A : Word} (hlim : env.stackLimit.toNat ≤ top.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hA : A.toNat = env.alloc.heap) (hy : top.toNat ≤ y.toNat ∨ ∃ b ∈ lv', b.Mem y.toNat) :
    y ≠ A ∧ ¬ StepW env lv' sp y := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env h.2.2.2.2.1
  have hlay := env.layout
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  rcases hy with hy | ⟨b, hb, hm⟩
  · refine ⟨fun e => by rw [e, hA] at hy; omega, ?_⟩
    rintro (⟨-, h2⟩ | h | ⟨-, h2⟩ | ⟨-, h2, -⟩)
    · omega
    · exact h
    · omega
    · omega
  · have hbb := h.blk (hl' b hb)
    simp only [Hole.Mem, Hole.stop] at hm
    refine ⟨fun e => by rw [e, hA] at hm; omega, ?_⟩
    rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩)
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A free and the store to `used` keep `Mx`**, the freed block out of the blocks in use: the free's call at `sp`
below the saves. -/
theorem Mx.free {rest : List Hole} {τ'' : Nat} {sp A v : Word} {m' : MachineState} {g' : LHeap}
    (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ rest) (hsp : sp.toNat ≤ top.toNat - 104)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    (hf : FrameW (StepW env rest sp) M m') (hAh : A.toNat = env.alloc.heap)
    (hA : AllocAt env.alloc (m'.setMem A v) g' rest) (hhi : g'.list.hi ≤ τ'') (hs : env.Static m')
    (hc : m'.code = M.code) : Mx env Out live rest τ'' top ret regs m (m'.setMem A v) := by
  have hsl := env.alloc_ok.2.2.2.2
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  have hlay := env.layout
  refine h.call (Out' := fun _ => False) hx2 hlim hl hsp (fun _ h => h.elim) hOs
    (hf.setMem (StepW.static (by omega) (by omega))) hA hhi (EnvH.static_setMem hs ?_)
    (MachineState.code_setMem.trans hc)
  rw [hAh]; rcases hsl with h | h
  · left; omega
  · right; omega

/-- **`Mx` after an allocation** into the slot at `top - 128` (the frame's `0x1c0`) by a call at `sp = top - 576`,
`used` raised at `A`: the new block in use, the top raised by its size. -/
theorem Mx.alloc {M0 m1 : MachineState} {A w : Word} {g g' : LHeap} {q s al : Nat}
    (h : Mx env Out live lv τ' top ret regs m M0) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 576 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hf : ∀ a, ¬ (StepW env lv (top + 18446744073709551040#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) →
      m1.getMem a = M0.getMem a)
    (hs1 : env.Static m1) (hc1 : m1.code = M0.code) (hA : A.toNat = env.alloc.heap)
    (hN : AllocNew env g lv τ' s al q g' (m1.setMem A (m1.getMem A + m1.getMem w))) :
    Mx env Out live (⟨q, alignSize s⟩ :: lv) (τ' + alignSize s) top ret regs m
      (m1.setMem A (m1.getMem A + m1.getMem w)) := by
  obtain ⟨-, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, -, -, -, -, -, -, -, w18⟩ := hW.winFacts
  have hlay := env.layout
  have hsl := env.alloc_ok.2.2.2.2
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e576 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hsw : ∀ a : Word, (a = top + 18446744073709551488#64 ∨ a = top + 18446744073709551488#64 + 8 ∨
      a = top + 18446744073709551488#64 + 16) → top.toNat - 128 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := by
    rintro a (rfl | rfl | rfl)
    · omega
    · rw [BitVec.toNat_add, e128, show (8 : Word).toNat = 8 from rfl]; omega
    · rw [BitVec.toNat_add, e128, show (16 : Word).toNat = 16 from rfl]; omega
  have hst' : A.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ A.toNat := by
    rw [hA]; rcases hsl with h | h
    · left; omega
    · right; omega
  have hne : ∀ y : Word, y.toNat ≠ env.alloc.heap → (m1.setMem A (m1.getMem A + m1.getMem w)).getMem y =
      m1.getMem y := fun y hy => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨⟨g', hN.mem, hN.top⟩, fun y hy => ?_, fun y h1 h2 => ?_, EnvH.static_setMem hs1 hst',
    hW.after (by simp [hc1, hcd]), by simp [hc1, hcd]⟩
  · have hyA : y.toNat ≠ env.alloc.heap := fun he => hy (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    rw [hne y hyA, hf y fun h => ?_]
    · exact hFr y hy
    rcases h with h | h
    · rcases h with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
      · exact hy (.inl ⟨h1, by rw [hx2]; omega⟩)
      · exact h.elim
      · exact hy (.inr (.inr (.inl h)))
      · exact hy (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩)))
    · have := hsw y h
      exact hy (.inl ⟨by omega, by rw [hx2]; omega⟩)
  · rw [hne y (by omega), hf y fun h => ?_]
    · exact hSv y h1 h2
    rcases h with h | h
    · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [e576] at h; omega
      · exact h
      · omega
      · omega
    · have := hsw y h; omega

/-- **`Mx` for a wider `Out`.** -/
theorem Mx.mono {Out' : Word → Prop} (h : Mx env Out live lv τ' top ret regs m M) (hO : ∀ a, Out a → Out' a) :
    Mx env Out' live lv τ' top ret regs m M := by
  obtain ⟨hA, hFr, hSv, hs, hW, hc⟩ := h
  refine ⟨hA, fun y hy => hFr y fun hw => hy ?_, hSv, hs, hW, hc⟩
  rcases hw with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (hO y h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end Mx

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.Mx.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mx.call

end Rv64mc.ProofF.Bus.TableSumcheck
