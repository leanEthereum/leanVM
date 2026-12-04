/-
  Rv64mcFaithful.ProofF.Layout.Frame.Free

  **What a free keeps, for any frame** (`Tables/Free.lean` over `BaseG`): a `deallocate` of a block of `BaseG`'s `B`
  writes only below the frame, in the allocator's static, or in the heap outside the blocks still in use
  (`stepW_img`), so it keeps every frame slot (`stepW_sl`), every word of a block still in use (`stepW_blk`) and
  `BaseG` without the block (`base_free`). `Kp` records the words a run of frees keeps against a starting memory.

  ## Main definitions

  * `Kp`: the frame slots and the words of the blocks in use as in a starting memory

  ## Main results

  * `stepW_img`, `stepW_sl`, `stepW_blk`, `base_perm`, `base_free`
  * `Kp.refl`, `Kp.step`, `Kp.flushes`, `Kp.form`, `free_post`
-/

import Rv64mcFaithful.ProofF.Layout.Frame.Base

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl flushes_keepG frameW_ne)

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

/-- **A step's write set on the image**: the stack below `sp'`, the allocator's static, or the heap outside `lv`. -/
theorem stepW_img (hC : Ctx Λ V need fd) {lv : List Hole} {sp' a : Word} (h : StepW V.env lv sp' a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp'.toNat) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := by
  have hae := hC.hae
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl h
  · exact h.elim
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inl h)
  · rw [hae] at h1 h2; simp only [AllocEnv.image] at h1 h2
    exact .inr (.inr ⟨h1, h2, fun c hc hm => hp ⟨c, hc, by simp, hm⟩⟩)

/-- **A step from the frame's `sp` keeps every frame slot.** -/
theorem stepW_sl (hC : Ctx Λ V need fd) {lv : List Hole} {M M' : MachineState}
    (hF : FrameW (StepW V.env lv V.sp) M M') {o : Nat} (ho : o < Λ.fs) :
    M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := by
  have hfr := hC.fr
  have hss := V.env.stat_le_stack
  rw [hC.hae] at hss; simp only [AllocEnv.image] at hss
  have := sl_toNat hC ho
  exact hF _ fun hw => by rcases stepW_img hC hw with h | h | h <;> omega

/-- **A step keeps every word of a block in use after it.** -/
theorem stepW_blk (hC : Ctx Λ V need fd) {lv : List Hole} {M M' : MachineState} {g : LHeap}
    (hA : AllocAt V.env.alloc M g lv) {lv' : List Hole} (hl : ∀ c ∈ lv', c ∈ lv)
    (hF : FrameW (StepW V.env lv' V.sp) M M') {c : Hole} (hc : c ∈ lv') {a : Word} (ha : c.Mem a.toNat) :
    M'.getMem a = M.getMem a := by
  have hfr := hC.fr
  have hb := blk_heap hC hA (hl c hc)
  have ha' := ha
  simp only [Hole.Mem, Hole.stop] at ha'
  exact hF _ fun hw => by
    rcases stepW_img hC hw with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hc ha

/-- **`BaseG` is up to a permutation of its blocks.** -/
theorem base_perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (hp : B.Perm B') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B' r M g lv :=
  { hB with heap := ⟨hB.heap.1, hB.heap.2.1.trans (hp.append_right _), fun b hb => hB.heap.2.2.1 b
      (hp.symm.subset hb), hB.heap.2.2.2⟩ }

/-- **A free of a block of `B` keeps `BaseG`** without it, at the ghost `deallocate` gives, the registers' invariant
given. -/
theorem base_free (hC : Ctx Λ V need fd) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    {g : LHeap} {lv : List Hole} {b : Hole} {l' : HoleList} {u : Nat}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (hb : b ∈ B)
    (hd : g.list.deallocate b.addr b.size = some l') (hA : AllocAt V.env.alloc M2 ⟨l', u⟩ (lv.erase b))
    (hF : FrameW (StepW V.env (lv.erase b) V.sp) M M2) (hS : V.env.Static M2) (hc : M2.code = M.code)
    (h2 : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (B.erase b) r' M2 ⟨l', u⟩ (lv.erase b) := by
  obtain ⟨-, hkm, -, ⟨hA0, hp, hbs, hhi⟩, hF0, -, hcd⟩ := hB
  have hfr := hC.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  have hp' : (lv.erase b).Perm (B.erase b ++ V.live) := by
    rw [← List.erase_append_left _ hb]; exact hp.erase b
  have hlv : ∀ c ∈ V.live, c ∈ lv.erase b := fun c hc =>
    (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hc)).2 (hp.symm.subset (List.mem_append_right _ hc))
  refine ⟨h2, hC.km M M2 (fun o ho _ => stepW_sl hC hF ho) hkm, hkr, ⟨hA, hp', fun c hc => hbs c
    (List.mem_of_mem_erase hc), le_trans (Canon.dealloc_hi hA0.1.2.2.1 hbl hd) hhi⟩,
    FrameW.trans hF0 hF fun a h => h.mono hlv ?_, hS, hc.trans hcd⟩
  rw [hC.top]; omega

/-- **The frame slots and the words of the blocks in use `lv`** as in `Ms`. -/
def Kp (Λ : Lay) (V : Ent) (lv : List Hole) (Ms M : MachineState) : Prop :=
  (∀ o, o < Λ.fs → M.getMem (sl V.sp o) = Ms.getMem (sl V.sp o)) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

theorem Kp.refl (lv : List Hole) (M : MachineState) : Kp Λ V lv M M := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A step from the frame's `sp` keeps `Kp` for the blocks in use after it. -/
theorem Kp.step (hC : Ctx Λ V need fd) {lv lv' : List Hole} {Ms M M' : MachineState} {g : LHeap}
    (hK : Kp Λ V lv Ms M) (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ lv', c ∈ lv)
    (hF : FrameW (StepW V.env lv' V.sp) M M') : Kp Λ V lv' Ms M' :=
  ⟨fun o ho => (stepW_sl hC hF ho).trans (hK.1 o ho),
    fun c hc a ha => (stepW_blk hC hA hl hF hc ha).trans (hK.2 c (hl c hc) a ha)⟩

theorem Kp.flushes {lv : List Hole} {Ms M : MachineState} (hK : Kp Λ V lv Ms M) {o : Nat} (ho : o + 48 ≤ Λ.fs)
    {f : Flushes} {bs : List Hole} (hF : FlushesAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FlushesAtH M (sl V.sp o) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by rw [addN]; exact hK.1 _ (by omega))) hF
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem Kp.form {lv : List Hole} {Ms M : MachineState} (hK : Kp Λ V lv Ms M) {o : Nat} (ho : o + 24 ≤ Λ.fs)
    {f : Form} {bs : List Hole} (hF : FormAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FormAtH M (sl V.sp o) f bs :=
  hF.keep (frameW_ne Ms M) (fun k hk h => h (by rw [addN]; exact hK.1 _ (by omega)))
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

/-- **A free site of a block of `BaseG`'s `B`**: after `deallocate` and the `used` update, `BaseG` without the block
at any registers with `sp` and the registers' invariant, and `Kp` for the blocks still in use. -/
theorem free_post (hC : Ctx Λ V need fd) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} {b : Hole} {Ms : MachineState} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hb : b ∈ B) (hK : Kp Λ V lv Ms M) {regs r1 : Reg → Word} {m1 : MachineState} (h2 : regs .x2 = V.sp)
    (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) :
    ∃ g', (∀ r' : Reg → Word, r' .x2 = V.sp → Λ.Kr V.R0 r' →
      BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (B.erase b) r'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b)) ∧
      Kp Λ V (lv.erase b) Ms (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  have hbl : b ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hC.hae) hB.heap.1 hbl h10 h11 h13 hf hpost
    (a := 2684362760#64) (by rw [hC.hae]; rfl) rfl
  rw [h2] at hF4
  have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hC.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hS ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760; omega
  exact ⟨_, fun r' h2' hkr => base_free hC hB hb hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hc]) h2' hkr,
    hK.step hC hB.heap.1 (fun c hc => List.mem_of_mem_erase hc) hF4⟩

end Rv64mc.ProofF.Layout.Frame
