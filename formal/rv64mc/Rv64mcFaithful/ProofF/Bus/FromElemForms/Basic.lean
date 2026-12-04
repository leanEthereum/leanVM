/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Basic

  **`from_elem::<Vec<Form>>`: the state between its parts** (wave B2). The run saves thirteen registers in its 240
  bytes of frame (`mem0`); for `n ≠ 0` it allocates the rows' buffer `B` (`24 n` bytes, `allocate_first_fit` into
  `sp + 0x70`), clones the element into the first `n - 1` rows (a buffer of `k` empty forms each, none for `k = 0`)
  and moves it into the last; for `n = 0` it frees the element's blocks. `Mm` is the memory between the parts of the
  allocating path; `Fx` the facts fixed from the entry on; `RowsAt` the rows written so far.

  ## Main definitions

  * `mem0`, `Mm`, `Fx`, `cblk`, `FormEmpty`, `RowAt`, `RowsAt`, `rowsB`

  ## Main results

  * `mul24`, `mem0_frame`, `mem0_read`, `Mm.keep`, `Mm.write`, `Mm.store`, `Mm.mem0`, `Mm.alloc`, `perm_append_diff`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Defs
import Rv64mcFaithful.ProofF.Bus.BusLayout.Basic
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocNew allocFacts)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The memory after the thirteen saves**: `ra`, then `s0` to `s11`, below `top`. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)

/-- **The saves write the stack's last 104 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 104 ≤ top.toNat) :
    FrameW (fun a => top.toNat - 104 ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 104 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      top.toNat - 104 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem0
  exact (((((((((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl)).setMem
    (e 48 (by omega) (by omega) _ rfl)).setMem (e 56 (by omega) (by omega) _ rfl)).setMem
    (e 64 (by omega) (by omega) _ rfl)).setMem (e 72 (by omega) (by omega) _ rfl)).setMem
    (e 80 (by omega) (by omega) _ rfl)).setMem (e 88 (by omega) (by omega) _ rfl)).setMem
    (e 96 (by omega) (by omega) _ rfl)).setMem (e 104 (by omega) (by omega) _ rfl)

/-- **The saves read back**, each at its slot below `top`. -/
theorem mem0_read {m : MachineState} {top ret : Word} {regs : Reg → Word} (h : 104 ≤ top.toNat) :
    (mem0 m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551560#64) = regs .x21 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551552#64) = regs .x22 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551544#64) = regs .x23 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551536#64) = regs .x24 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551528#64) = regs .x25 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551520#64) = regs .x26 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551512#64) = regs .x27 := by
  have e : ∀ k, 8 ≤ k → k ≤ 104 → ∀ c : Word, c.toNat + k = 2 ^ 64 → (top + c).toNat = top.toNat - k :=
    fun k h1 h2 c hc => toNat_neg hc (by omega)
  have e8 := e 8 (by omega) (by omega) 18446744073709551608#64 rfl
  have e16 := e 16 (by omega) (by omega) 18446744073709551600#64 rfl
  have e24 := e 24 (by omega) (by omega) 18446744073709551592#64 rfl
  have e32 := e 32 (by omega) (by omega) 18446744073709551584#64 rfl
  have e40 := e 40 (by omega) (by omega) 18446744073709551576#64 rfl
  have e48 := e 48 (by omega) (by omega) 18446744073709551568#64 rfl
  have e56 := e 56 (by omega) (by omega) 18446744073709551560#64 rfl
  have e64 := e 64 (by omega) (by omega) 18446744073709551552#64 rfl
  have e72 := e 72 (by omega) (by omega) 18446744073709551544#64 rfl
  have e80 := e 80 (by omega) (by omega) 18446744073709551536#64 rfl
  have e88 := e 88 (by omega) (by omega) 18446744073709551528#64 rfl
  have e96 := e 96 (by omega) (by omega) 18446744073709551520#64 rfl
  have e104 := e 104 (by omega) (by omega) 18446744073709551512#64 rfl
  unfold mem0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104]; omega))]
   exact MachineState.getMem_setMem_eq)

/-- **The memory between the parts of the allocating path**: the allocator with `lv` in use and its top at most
`τ'`; the words outside the entry's write set (with nothing owned) and the saves kept; the static data, the windows
and the code. -/
def Mm (env : EnvH) (live lv : List Hole) (τ' : Nat) (top ret : Word) (regs : Reg → Word) (m M : MachineState) :
    Prop :=
  (∃ g, AllocAt env.alloc M g lv ∧ g.list.hi ≤ τ') ∧
  (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code

section Mm

variable {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word} {m M M' : MachineState}

/-- **`Mm` survives** a run that writes only the stack below the saves, keeping the allocator. -/
theorem Mm.keep (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat)
    (hk : ∀ y : Word, ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) → M'.getMem y = M.getMem y)
    (hs : env.Static M') (hc : M'.code = M.code) : Mm env live lv τ' top ret regs m M' := by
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

/-- **`Mm` survives a store** into the frame below the saves. -/
theorem Mm.stk (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) {a v : Word} (h1 : env.stackLimit.toNat ≤ a.toNat)
    (h2 : a.toNat < top.toNat - 104) : Mm env live lv τ' top ret regs m (M.setMem a v) := by
  have hl := env.layout
  refine h.keep hx2 hlim (fun y hy => MachineState.getMem_setMem_ne fun e => hy (e ▸ ⟨h1, h2⟩))
    (EnvH.static_setMem h.2.2.2.1 (by omega)) MachineState.code_setMem

/-- **`Mm` survives a store** into the frame below the saves, at `top - k`. -/
theorem Mm.stkc (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 240 ≤ top.toNat) {c v : Word} (k : Nat) (hc : c.toNat + k = 2 ^ 64)
    (h1 : 104 < k) (h2 : k ≤ 240) : Mm env live lv τ' top ret regs m ((M.setMem (top + c) v)) :=
  h.stk hx2 (by omega) (by rw [toNat_neg hc (by omega)]; omega) (by rw [toNat_neg hc (by omega)]; omega)

/-- **A word of the caller's stack reads as at the entry.** -/
theorem Mm.up (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) {y : Word} (h1 : top.toNat ≤ y.toNat) :
    M.getMem y = m.getMem y := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env h.2.2.2.2.1
  refine h.2.1 y fun hw => ?_
  rcases hw with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [hx2] at h; omega
  · exact h
  · omega
  · omega

/-- **A word of a block in use at the entry reads as at the entry.** -/
theorem Mm.inLive (h : Mm env live lv τ' top ret regs m M) {b : Hole} (hb : b ∈ live) (hbl : b ∈ lv) {y : Word}
    (hy : b.Mem y.toNat) : M.getMem y = m.getMem y := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := id h
  have hk := hA.1.2.2.1.mem (List.mem_append_right _ hbl)
  rw [hA.1.1, hA.1.2.1] at hk
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env h.2.2.2.2.1
  simp only [Hole.Mem, Hole.stop] at hy hk
  refine h.2.1 y fun hw => ?_
  rcases hw with ⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A block in use lies inside the heap.** -/
theorem Mm.blk (h : Mm env live lv τ' top ret regs m M) {b : Hole} (hb : b ∈ lv) :
    env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
  rw [hA.1.1, hA.1.2.1] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩

/-- **A block in use lies inside the heap**, 8-aligned. -/
theorem Mm.blk8 (h : Mm env live lv τ' top ret regs m M) {b : Hole} (hb : b ∈ lv) :
    env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact allocAt_block hA hb

/-- **`Mm` survives** a run writing only the stack below the saves and the blocks in use since the entry. -/
theorem Mm.write {W : Word → Prop} (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hW : ∀ y, W y → (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) ∨
      ∃ b ∈ lv, b ∉ live ∧ b.Mem y.toNat)
    (hf : FrameW W M M') (hs : env.Static M') (hc : M'.code = M.code) : Mm env live lv τ' top ret regs m M' := by
  obtain ⟨⟨g, hA, hhi⟩, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hbl : ∀ b ∈ lv, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := fun b hb => by
    have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
    rw [hA.1.1, hA.1.2.1] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  refine ⟨⟨g, allocAt_keep' hA hf fun a ha => ?_, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs,
    hWn.after (by rw [hc]), hc.trans hcd⟩
  · rcases hW a ha with h | ⟨b, hb, -, hm⟩
    · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hA.1 hg0 hm; omega⟩
    · have := hbl b hb
      have hm2 := hm
      simp only [Hole.Mem, Hole.stop] at hm2 this
      exact ⟨by omega, fun g0 hg0 hm' => (hole_free hA.1 hg0 hm').2.2 b hb hm⟩
  · by_cases hw : W y
    · exfalso
      rcases hW y hw with h | ⟨b, hb, hbn, hm⟩
      · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
      · have := hbl b hb
        have hm2 := hm
        simp only [Hole.Mem, Hole.stop] at hm2 this
        refine hy (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b', hb', _, hm'⟩ => hbn ?_⟩)))
        rw [hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ (hl b' hb')) hm hm']
        exact hb'
    · rw [hf y hw]; exact hFr y hy
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hW y hw with h | ⟨b, hb, -, hm⟩
    · omega
    · have := hbl b hb
      simp only [Hole.Mem, Hole.stop] at hm this; omega

/-- **`Mm` survives a store** into a block in use since the entry. -/
theorem Mm.store (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv) {b : Hole} (hb : b ∈ lv)
    (hbn : b ∉ live) {a v : Word} (hm : b.Mem a.toNat) : Mm env live lv τ' top ret regs m (M.setMem a v) := by
  have hbb := h.blk hb
  simp only [Hole.Mem, Hole.stop] at hm
  refine h.write hx2 hlim hl (W := (· = a)) (fun y hy => .inr ⟨b, hb, hbn, by
    rw [hy]; simp only [Hole.Mem, Hole.stop]; omega⟩) (fun y hy => MachineState.getMem_setMem_ne hy)
    (EnvH.static_setMem h.2.2.2.1 (BusLayout.static_heap (by omega))) MachineState.code_setMem

/-- **Words in two blocks in use are distinct.** -/
theorem Mm.ne_of_blk (h : Mm env live lv τ' top ret regs m M) {b c : Hole} (hb : b ∈ lv) (hc : c ∈ lv)
    (hbc : b ≠ c) {x y : Word} (hx : b.Mem x.toNat) (hy : c.Mem y.toNat) : x ≠ y := fun e => hbc (by
  subst e
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hc) hx hy)

/-- **The blocks in use are distinct.** -/
theorem Mm.nodup (h : Mm env live lv τ' top ret regs m M) : lv.Nodup := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact canon_nodup hA.1.2.2.1

/-- **`Mm` at the saves**, from the entry. -/
theorem Mm.mem0 {τ : Nat} {g : LHeap} (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hst : env.Static m) (hw : WindowsH env top m) :
    Mm env live live τ top ret regs m (mem0 m top ret regs) := by
  have hF := mem0_frame (env := env) (ret := ret) (regs := regs) (m := m) hlim
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  have hlay := env.layout
  refine ⟨⟨g, allocAt_keep hA hF fun a ⟨h1, h2⟩ => ⟨by omega, by omega⟩, hτ⟩, fun y hy => hF y fun h => hy ?_,
    fun _ _ _ => rfl, EnvH.static_frameW hst hF fun a ⟨h1, h2⟩ => by omega, hw.after ?_, ?_⟩
  · exact .inl ⟨by omega, by rw [hx2]; exact h.2⟩
  all_goals unfold FromElemForms.mem0; simp only [MachineState.code_setMem]

/-- **`Mm` after an inlined allocation** into the slot at `top - 128`, `used` raised at `A`: the new block in use,
the top raised by its size. -/
theorem Mm.alloc {M0 m1 : MachineState} {A w : Word} {g g' : LHeap} {q s al : Nat}
    (h : Mm env live lv τ' top ret regs m M0) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hf : ∀ a, ¬ (StepW env lv (top + 18446744073709551376#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) →
      m1.getMem a = M0.getMem a)
    (hs1 : env.Static m1) (hc1 : m1.code = M0.code) (hA : A.toNat = env.alloc.heap)
    (hN : AllocNew env g lv τ' s al q g' (m1.setMem A (m1.getMem A + m1.getMem w))) :
    Mm env live (⟨q, alignSize s⟩ :: lv) (τ' + alignSize s) top ret regs m
      (m1.setMem A (m1.getMem A + m1.getMem w)) := by
  obtain ⟨-, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, -, -, -, -, -, -, -, w18⟩ := hW.winFacts
  have hlay := env.layout
  have hsl := env.alloc_ok.2.2.2.2
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e240 : (top + 18446744073709551376#64).toNat = top.toNat - 240 := toNat_neg rfl (by omega)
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
    · exact hy (StepW.heapW h (fun b hb _ => hl b hb) (by rw [hx2, e240]; omega))
    · have := hsw y h
      exact hy (.inl ⟨by omega, by rw [hx2]; omega⟩)
  · rw [hne y (by omega), hf y fun h => ?_]
    · exact hSv y h1 h2
    rcases h with h | h
    · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [e240] at h; omega
      · exact h
      · omega
      · omega
    · have := hsw y h; omega

/-- **The allocation's call at `top - 240` writes no frame word** outside its slot at `top - 128`. -/
theorem nwA {lv : List Hole} (hw : WindowsH env top M) (hlim : env.stackLimit.toNat + 240 ≤ top.toNat) (a : Word)
    (h1 : top.toNat - 240 ≤ a.toNat) (h2 : a.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ a.toNat) :
    ¬(StepW env lv (top + 18446744073709551376#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hlay := env.layout
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e240 : (top + 18446744073709551376#64).toNat = top.toNat - 240 := toNat_neg (k := 240) rfl (by omega)
  rintro (h | h | h | h)
  · rcases h with h | h | h | h
    · rw [e240] at h; omega
    · exact h
    · omega
    · omega
  all_goals have := congrArg BitVec.toNat h
  · rw [e128] at this; omega
  all_goals rw [BitVec.toNat_add, e128] at this; simp at this; omega

/-- **The allocation's call writes no word below its slot** outside its step's write set. -/
theorem nwB {lv : List Hole} (hlim : env.stackLimit.toNat + 240 ≤ top.toNat) {y : Word}
    (hs : ¬ StepW env lv (top + 18446744073709551376#64) y) (h2 : y.toNat < top.toNat - 128) :
    ¬(StepW env lv (top + 18446744073709551376#64) y ∨ y = top + 18446744073709551488#64 ∨
      y = top + 18446744073709551488#64 + 8 ∨ y = top + 18446744073709551488#64 + 16) := by
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  rintro (h | h | h | h)
  · exact hs h
  all_goals have := congrArg BitVec.toNat h
  · rw [e128] at this; omega
  all_goals rw [BitVec.toNat_add, e128] at this; simp at this; omega

/-- **A step's write set misses every block in use.** -/
theorem stepW_blk {lv : List Hole} {sp y : Word} {b : Hole} (h : StepW env lv sp y) (hb : b ∈ lv)
    (hy : b.Mem y.toNat) (hbb : env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top) : False := by
  have hl := env.layout
  have f2 := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hy
  rcases h with h | h | h | ⟨-, -, h⟩
  · omega
  · exact h
  · omega
  · exact h ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

end Mm

/-- **What holds from the entry on**: the template, the callees' contracts and the stack they need, the entry, and
the continuations. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) (live : List Hole) (τ : Nat)
    (fs : List Form) (be : List Hole) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hD : L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_1.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_2.addr = 0xa0002008#64
  hF : AffSpecT env p L.allocateFirstFit.idx
  hDe : ∃ nD, DeallocSpecTC env p L.deallocate.idx nD ∧ 240 + nD ≤ need
  hH : HaltH env p L.halt.idx
  hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live be τ (fromElemFormsP (regs .x12).toNat fs.length)
        (FromElemFormsPost fs be live be τ regs m r' m') m')
      (HeapW env live be FromElemFormsOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩
  hstop : ∀ fr st r' m', HeapStop env.alloc τ (fromElemFormsP (regs .x12).toNat fs.length) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  x2 : regs .x2 = top
  stk : env.stackLimit.toNat + need ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  pre : FromElemFormsPre fs be live be τ regs m
  sub : ∀ b ∈ be, b ∈ live

/-- **The frame and the callees' stack** below `top`. -/
theorem Fx.lim {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole} (F : Fx env p i L need Q ret top rest regs m live τ fs be) :
    env.stackLimit.toNat + 240 ≤ top.toNat := by
  obtain ⟨nD, -, h⟩ := F.hDe
  have := F.stk
  omega

/-- **`24 w` as the code computes it**, `16 w + 8 w` by shifts. -/
theorem mul24 {w : Word} (_h : 24 * w.toNat < 2 ^ 64) : (w <<< 4) + (w <<< 3) = BitVec.ofNat 64 (24 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

/-! ## The rows -/

/-- **A clone's buffer of `k` forms at `c`.** -/
abbrev cblk (k c : Nat) : Hole := ⟨c, alignSize (GenF.Layouts.Form.byteSize * k)⟩

/-- **An empty form at `x`**: capacity `0`, the dangling pointer `8`, length `0` (`terms.to_vec()` of no term). -/
def FormEmpty (M : MachineState) (x : Word) : Prop :=
  M.getMem x = 0#64 ∧ M.getMem (x + 8#64) = 8#64 ∧ M.getMem (x + 16#64) = 0#64

/-- **Row `j` at `B + 24 j`**: `k` forms, its buffer at `c` holding `k` empty forms (for `k = 0` the dangling `8`). -/
def RowAt (M : MachineState) (B : Word) (k j c : Nat) : Prop :=
  M.getMem (B + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 k ∧
  M.getMem (B + BitVec.ofNat 64 (24 * j + 8)) = (if k = 0 then 8#64 else BitVec.ofNat 64 c) ∧
  M.getMem (B + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 k ∧
  ∀ t < k, FormEmpty M (BitVec.ofNat 64 c + BitVec.ofNat 64 (24 * t))

/-- **The first `r` rows**, row `j`'s buffer `cs[j]` (none for `k = 0`). -/
def RowsAt (M : MachineState) (B : Word) (k : Nat) (cs : List Nat) (r : Nat) : Prop :=
  ∀ j < r, RowAt M B k j (cs.getD j 0)

/-- **The clones' blocks**: one per row for `k ≠ 0`, none for `k = 0`. -/
def rowsB (k : Nat) (cs : List Nat) : List Hole := if k = 0 then [] else cs.map (cblk k)

/-- **A clone's buffer is among the clones' blocks.** -/
theorem cblk_mem {k j : Nat} {cs : List Nat} {X : List Hole} (hj : j < cs.length) :
    cblk k (cs.getD j 0) ∈ (cs.map (cblk k)).reverse ++ X := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem (List.getElem_mem hj)))

/-- **An empty form in a clone's buffer is kept** where the memory is kept on the buffer. -/
theorem FormEmpty.keep {M M' : MachineState} {c k t : Nat}
    (h : FormEmpty M (BitVec.ofNat 64 c + BitVec.ofNat 64 (24 * t)))
    (ht : t < k) (hco : c + 24 * k < 2 ^ 64)
    (hc : ∀ y : Word, (cblk k c).Mem y.toNat → M'.getMem y = M.getMem y) :
    FormEmpty M' (BitVec.ofNat 64 c + BitVec.ofNat 64 (24 * t)) := by
  obtain ⟨g1, g2, g3⟩ := h
  have hal' := le_alignSize (24 * k)
  have e0 : (BitVec.ofNat 64 c + BitVec.ofNat 64 (24 * t)).toNat = c + 24 * t := by
    rw [toNat_add_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have mC : ∀ o, o < 24 → M'.getMem (BitVec.ofNat 64 c + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) =
      M.getMem (BitVec.ofNat 64 c + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) := fun o ho =>
    hc _ (by simp only [Hole.Mem, Hole.stop, GenF.Layouts.Form.byteSize]; rw [toNat_add_lt (by omega), e0]; omega)
  have m0 := mC 0 (by omega)
  rw [BitVec.add_zero] at m0
  exact ⟨by rw [m0]; exact g1, by rw [mC 8 (by omega)]; exact g2, by rw [mC 16 (by omega)]; exact g3⟩

/-- **The rows are kept** where the memory is kept on their words in the rows' buffer and on the clones' buffers. -/
theorem RowsAt.keep' {M M' : MachineState} {B : Word} {k r : Nat} {cs : List Nat} (h : RowsAt M B k cs r)
    (hBo : B.toNat + 24 * r < 2 ^ 64)
    (hB : ∀ y : Word, B.toNat ≤ y.toNat → y.toNat < B.toNat + 24 * r → M'.getMem y = M.getMem y)
    (hco : k ≠ 0 → ∀ j < r, cs.getD j 0 + 24 * k < 2 ^ 64)
    (hc : k ≠ 0 → ∀ j < r, ∀ y : Word, (cblk k (cs.getD j 0)).Mem y.toNat → M'.getMem y = M.getMem y) :
    RowsAt M' B k cs r := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := h j hj
  have mB : ∀ o, o < 24 → M'.getMem (B + BitVec.ofNat 64 (24 * j + o)) = M.getMem (B + BitVec.ofNat 64 (24 * j + o)) :=
    fun o ho => hB _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega)
  refine ⟨?_, ?_, ?_, fun t ht => (h4 t ht).keep ht (hco (by omega) j hj) (hc (by omega) j hj)⟩
  · have := mB 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact h1
  · rw [mB 8 (by omega)]; exact h2
  · rw [mB 16 (by omega)]; exact h3

/-- **The rows are kept** where the memory is kept on the blocks in use, among them the rows' buffer and the
clones' buffers. -/
theorem RowsAt.keep {M M' : MachineState} {B : Word} {k n r : Nat} {cs : List Nat} {lv : List Hole}
    (h : RowsAt M B k cs r) (hr : r ≤ n) (hBl : (⟨B.toNat, alignSize (24 * n)⟩ : Hole) ∈ lv)
    (hcl : k ≠ 0 → ∀ j < r, cblk k (cs.getD j 0) ∈ lv) (hlo : ∀ b ∈ lv, b.addr + b.size < 2 ^ 64)
    (hm : ∀ b ∈ lv, ∀ y : Word, b.Mem y.toNat → M'.getMem y = M.getMem y) : RowsAt M' B k cs r := by
  have hB := hlo _ hBl
  have hal := le_alignSize (24 * n)
  have hal' := le_alignSize (24 * k)
  have h24 := Nat.mul_le_mul_left 24 hr
  dsimp only at hB
  refine h.keep' (by omega) (fun y h1 h2 => hm _ hBl _ ⟨h1, by simp only [Hole.stop]; omega⟩)
    (fun hk j hj => by have := hlo _ (hcl hk j hj); simp only [GenF.Layouts.Form.byteSize] at this; omega)
    fun hk j hj => hm _ (hcl hk j hj)

/-! ## The live set -/

/-- **Owned blocks put back in front**: `be ++ live.diff be` is `live` up to order, for distinct `be` in a
duplicate-free `live`. -/
theorem perm_append_diff : ∀ {be live : List Hole}, be.Nodup → live.Nodup → (∀ b ∈ be, b ∈ live) →
    (be ++ live.diff be).Perm live
  | [], live, _, _, _ => by simp
  | b :: be, live, hn, hl, hs => by
    have hb := hs b (List.mem_cons_self ..)
    have hn' := List.nodup_cons.1 hn
    have hsub : ∀ c ∈ be, c ∈ live.erase b := fun c hc =>
      (List.Nodup.mem_erase_iff hl).2 ⟨fun e => hn'.1 (e ▸ hc), hs c (List.mem_cons_of_mem _ hc)⟩
    have ih := perm_append_diff hn'.2 (hl.erase b) hsub
    rw [List.diff_cons, List.cons_append]
    exact (ih.cons b).trans (List.perm_cons_erase hb).symm

end Rv64mc.ProofF.Bus.FromElemForms
