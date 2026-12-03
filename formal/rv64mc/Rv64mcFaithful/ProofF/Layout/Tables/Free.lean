/-
  Rv64mcFaithful.ProofF.Layout.Tables.Free

  **What a free inside `tables` keeps**: a `deallocate` of a block of `Base`'s `B` (`dealloc_site`) writes only
  below the frame, in the allocator's static, or in the heap outside the blocks still in use (`stepW_img`), so it
  keeps every frame slot (`stepW_sl`), every word of a block still in use (`stepW_blk`) and `Base` without the block
  (`base_free`). `Kp` records the words a run of frees keeps against a starting memory; a `Flushes` and the loop's
  slots are read back through it.

  ## Main definitions

  * `Kp`: the frame slots and the words of the blocks in use as in a starting memory

  ## Main results

  * `stepW_img`, `stepW_sl`, `stepW_blk`, `base_free`, `base_perm`
  * `Kp.refl`, `Kp.step`, `flushes_keepG`, `Kp.flushes`, `Kp.form`, `Kp.sideSlots`, `Kp.laneTabs`, `Kp.sideTup`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Lemmas

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A step's write set on the image**: the stack below `sp'`, the allocator's static, or the heap outside `lv`. -/
theorem stepW_img (hO : Ok V L need) {lv : List Hole} {sp' a : Word} (h : StepW V.env lv sp' a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp'.toNat) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := by
  have hae := hO.fx.hae
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl h
  · exact h.elim
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inl h)
  · rw [hae] at h1 h2; simp only [AllocEnv.image] at h1 h2
    exact .inr (.inr ⟨h1, h2, fun c hc hm => hp ⟨c, hc, by simp, hm⟩⟩)

/-- **A step from the frame's `sp` keeps every frame slot.** -/
theorem stepW_sl (hO : Ok V L need) {lv : List Hole} {M M' : MachineState} (hF : FrameW (StepW V.env lv V.sp) M M')
    {o : Nat} (ho : o < 0x600) : M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
  have := sl_toNat hO ho
  exact hF _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega

/-- **A step keeps every word of a block in use after it.** -/
theorem stepW_blk (hO : Ok V L need) {lv : List Hole} {M M' : MachineState} {g : LHeap}
    (hA : AllocAt V.env.alloc M g lv) {lv' : List Hole} (hl : ∀ c ∈ lv', c ∈ lv)
    (hF : FrameW (StepW V.env lv' V.sp) M M') {c : Hole} (hc : c ∈ lv') {a : Word} (ha : c.Mem a.toNat) :
    M'.getMem a = M.getMem a := by
  have hfr := hO.fr
  have hb := blk_heap hO hA (hl c hc)
  have ha' := ha
  simp only [Hole.Mem, Hole.stop] at ha'
  exact hF _ fun hw => by
    rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hc ha

/-- **`Base` is up to a permutation of its blocks.** -/
theorem base_perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (hp : B.Perm B') :
    Base V.env V.sp V.R0 V.m0 V.live V.τ D B' r M g lv :=
  { hB with heap := ⟨hB.heap.1, hB.heap.2.1.trans (hp.append_right _), fun b hb => hB.heap.2.2.1 b
      (hp.symm.subset hb), hB.heap.2.2.2⟩ }

/-- **A free of a block of `B` keeps `Base`** without it, at the ghost `deallocate` gives. -/
theorem base_free (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    {g : LHeap} {lv : List Hole} {b : Hole} {l' : HoleList} {u : Nat}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (hb : b ∈ B)
    (hd : g.list.deallocate b.addr b.size = some l') (hA : AllocAt V.env.alloc M2 ⟨l', u⟩ (lv.erase b))
    (hF : FrameW (StepW V.env (lv.erase b) V.sp) M M2) (hS : V.env.Static M2) (hc : M2.code = M.code)
    (h2 : r' .x2 = V.sp) : Base V.env V.sp V.R0 V.m0 V.live V.τ D (B.erase b) r' M2 ⟨l', u⟩ (lv.erase b) := by
  obtain ⟨-, hsv, hsr, ⟨hA0, hp, hbs, hhi⟩, hF0, -, hcd⟩ := hB
  have hfr := hO.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  have hp' : (lv.erase b).Perm (B.erase b ++ V.live) := by
    rw [← List.erase_append_left _ hb]; exact hp.erase b
  have hlv : ∀ c ∈ V.live, c ∈ lv.erase b := fun c hc =>
    (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hc)).2 (hp.symm.subset (List.mem_append_right _ hc))
  have e : ∀ o, o < 0x600 → M2.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho => stepW_sl hO hF ho
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  refine ⟨h2, ⟨(e _ (by decide)).trans s1, (e _ (by decide)).trans s2, (e _ (by decide)).trans s3,
    (e _ (by decide)).trans s4, (e _ (by decide)).trans s5, (e _ (by decide)).trans s6, (e _ (by decide)).trans s7,
    (e _ (by decide)).trans s8, (e _ (by decide)).trans s9, (e _ (by decide)).trans s10,
    (e _ (by decide)).trans s11, (e _ (by decide)).trans s12, (e _ (by decide)).trans s13⟩,
    (e _ (by decide)).trans hsr, ⟨hA, hp', fun c hc => hbs c (List.mem_of_mem_erase hc),
    le_trans (Canon.dealloc_hi hA0.1.2.2.1 hbl hd) hhi⟩, FrameW.trans hF0 hF fun a h => h.mono hlv ?_, hS,
    hc.trans hcd⟩
  rw [sp_add]; omega

/-- **The frame slots and the words of the blocks in use `lv`** as in `Ms`. -/
def Kp (V : Ent) (lv : List Hole) (Ms M : MachineState) : Prop :=
  (∀ o, o < 0x600 → M.getMem (sl V.sp o) = Ms.getMem (sl V.sp o)) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

theorem Kp.refl (lv : List Hole) (M : MachineState) : Kp V lv M M := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A step from the frame's `sp` keeps `Kp` for the blocks in use after it. -/
theorem Kp.step (hO : Ok V L need) {lv lv' : List Hole} {Ms M M' : MachineState} {g : LHeap}
    (hK : Kp V lv Ms M) (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ lv', c ∈ lv)
    (hF : FrameW (StepW V.env lv' V.sp) M M') : Kp V lv' Ms M' :=
  ⟨fun o ho => (stepW_sl hO hF ho).trans (hK.1 o ho),
    fun c hc a ha => (stepW_blk hO hA hl hF hc ha).trans (hK.2 c (hl c hc) a ha)⟩

/-- **A `Flushes` kept by a frame** that misses its six header words and its blocks. -/
theorem flushes_keepG {M M' : MachineState} {W : Word → Prop} {a : Word} (hf : FrameW W M M')
    (hh : ∀ o, o < 48 → ¬ W (a + BitVec.ofNat 64 o)) {f : Flushes} {bs : List Hole} (hF : FlushesAtH M a f bs)
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    FlushesAtH M' a f bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := hF
  have hb : ∀ (o : Nat) (fss : List (List Form)) (bs' : List Hole), o + 24 ≤ 48 → (∀ b ∈ bs', b ∈ b1 ++ b2) →
      FormVecsAtH M (a + BitVec.ofNat 64 o) fss bs' → FormVecsAtH M' (a + BitVec.ofNat 64 o) fss bs' :=
    fun o fss bs' ho hbs' h => by
      have nw : ∀ k, k < 24 → ¬ W (a + BitVec.ofNat 64 o + BitVec.ofNat 64 k) := fun k hk => by
        rw [addN]; exact hh _ (by omega)
      exact VecAtH.keep h hf ⟨nw _ (by decide), nw _ (by decide), nw _ (by decide)⟩
        (fun b hb => hbs b (hbs' b hb))
        fun _ _ _ _ hw hb' he => he.keep hf ⟨hw 0 (by decide), hw 8 (by decide), hw 16 (by decide)⟩ hb'
  exact ⟨b1, b2, hb _ _ _ (by decide) (fun b h => List.mem_append_left _ h) h1,
    hb _ _ _ (by decide) (fun b h => List.mem_append_right _ h) h2, rfl⟩

/-- The frame of the words that changed. -/
theorem frameW_ne (M M' : MachineState) : FrameW (fun a => M'.getMem a ≠ M.getMem a) M M' :=
  fun _ h => Classical.not_not.1 h

theorem Kp.flushes {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) {o : Nat} (ho : o + 48 ≤ 0x600)
    {f : Flushes} {bs : List Hole} (hF : FlushesAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FlushesAtH M (sl V.sp o) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by rw [addN]; exact hK.1 _ (by omega))) hF
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem Kp.form {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) {o : Nat} (ho : o + 24 ≤ 0x600)
    {f : Form} {bs : List Hole} (hF : FormAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FormAtH M (sl V.sp o) f bs :=
  hF.keep (frameW_ne Ms M) (fun k hk h => h (by rw [addN]; exact hK.1 _ (by omega)))
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem Kp.sideSlots {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) {s : Nat}
    (h : SideSlots V.sp Ms s) : SideSlots V.sp M s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  exact ⟨(hK.1 _ (by decide)).trans a1, (hK.1 _ (by decide)).trans a2, (hK.1 _ (by decide)).trans a3,
    (hK.1 _ (by decide)).trans a4, (hK.1 _ (by decide)).trans a5, (hK.1 _ (by decide)).trans a6,
    optU_keep (hK.1 _ (by decide)) (by rw [sl_add8]; exact hK.1 _ (by decide)) a7⟩

theorem Kp.laneTabs {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) (h : LaneTabs V.sp Ms) :
    LaneTabs V.sp M :=
  laneTabs_keep (fun o _ h2 => hK.1 o (by omega)) h

theorem Kp.sideTup {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) {t : Nat} (ht : t < 2)
    (h : SideTup V.sp Ms t) : SideTup V.sp M t :=
  sideTup_keep (fun o _ h2 => hK.1 o (by omega)) h

/-- **A free site of a block of `Base`'s `B`**: after `deallocate` and the `used` update, `Base` without the block
and `Kp` for the blocks still in use. -/
theorem free_post (hO : Ok V L need) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} {b : Hole} {Ms : MachineState} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hb : b ∈ B) (hK : Kp V lv Ms M) {regs r1 : Reg → Word} {m1 : MachineState} (h2 : regs .x2 = V.sp)
    (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) :
    ∃ g', Base V.env V.sp V.R0 V.m0 V.live V.τ D (B.erase b) (fun _ => V.sp)
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b) ∧
      Kp V (lv.erase b) Ms (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  have hbl : b ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.fx.hae) hB.heap.1 hbl h10 h11 h13 hf hpost
    (a := 2684362760#64) (by rw [hO.fx.hae]; rfl) rfl
  rw [h2] at hF4
  have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hO.fx.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hS ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760; omega
  exact ⟨_, base_free hO hB hb hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hc]) rfl,
    hK.step hO hB.heap.1 (fun c hc => List.mem_of_mem_erase hc) hF4⟩

end Rv64mc.ProofF.Layout.Tables
