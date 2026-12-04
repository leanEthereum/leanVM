/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.LCW0

  **What `GCW` shares**: where the result's 192 bytes at `sret` lie (`sret_hdr`: in a block of the entry's live set
  or above `top`), so that a step of the run never writes them (`sret_nw`); the memory side of `CR` (`MO`: the frame
  invariant, the ghost heap, the memory written only by `StepW` of the entry or in the result, the static data, the
  code) and its `Ok` arm (`LO`); `MO` through writes in the result and below `sp` (`mo_out`) and through a free
  (`mo_free`); `LO` through writes that keep the result and its blocks (`lo_keep`).

  ## Main definitions

  * `SR`, `Out`, `MO`, `LO`

  ## Main results

  * `sret_hdr`, `sret_nw`, `heapAt_perm`, `mo_out`, `mo_free`, `lo_keep`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BFree
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FErr
import Rv64mcFaithful.ProofF.Layout.BuildLayout.KCW0
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BPL0

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link)
open Rv64mc.ProofF.Auto (KeepA keepA_out keepA_live allocAt_frame)

namespace LCW

variable {V : Ent} {L : Link} {need : Nat}

/-- The result's 192 bytes at `sret`. -/
abbrev SR (V : Ent) (a : Word) : Prop :=
  (V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + GenF.Layouts.Layout.byteSize

/-- `CR`'s write set: `StepW` of the entry or the result. -/
abbrev Out (V : Ent) (a : Word) : Prop := StepW V.env V.live (V.sp + 0x240#64) a ∨ SR V a

/-- **`sret`'s 192 bytes**: aligned, above `top` or inside a block of the entry's live set. -/
theorem sret_hdr (hO : Ok V L need) : (V.R0 .x10).toNat % 8 = 0 ∧
    ((V.top.toNat ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 192 ≤ 0xc0000000) ∨
      ∃ b ∈ V.live, b.addr ≤ (V.R0 .x10).toNat ∧ (V.R0 .x10).toNat + 192 ≤ b.stop) := by
  have hH := hO.fx.pre.2.2.2.2.1
  rw [hO.fx.r0sp] at hH
  refine ⟨hH.1, ?_⟩
  rcases hH.2 with h | ⟨b, hb, -, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨b, hb, h1, h2⟩

/-- **A step from at most `top` never writes the result**, its blocks in use including the entry's. -/
theorem sret_nw (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ V.live, c ∈ lv) {sp' a : Word} (hsp : sp'.toNat ≤ V.top.toNat)
    (ha : SR V a) : ¬ StepW V.env lv sp' a := by
  intro hw
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.ctx.hae] at hss; simp only [AllocEnv.image] at hss
  obtain ⟨-, hH⟩ := sret_hdr hO
  simp only [SR, GenF.Layouts.Layout.byteSize] at ha
  rcases Frame.stepW_img hO.fx.ctx hw with h | h | ⟨h1, h2, h3⟩
  · rcases hH with ⟨h3, -⟩ | ⟨b, hb, h3, h4⟩
    · omega
    · have := Frame.blk_bd hO.fx.ctx hA (hl b hb); simp only [Hole.stop] at h4; omega
  · rcases hH with ⟨h3, -⟩ | ⟨b, hb, h3, h4⟩
    · omega
    · have := Frame.blk_bd hO.fx.ctx hA (hl b hb); simp only [Hole.stop] at h4; omega
  · rcases hH with ⟨h4, -⟩ | ⟨b, hb, h4, h5⟩
    · omega
    · exact h3 b (hl b hb) (by simp only [Hole.Mem, Hole.stop] at h5 ⊢; omega)

/-- **A word of the result keeps the allocator and the static data, and is off the frame.** -/
theorem sret_any (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ V.live, c ∈ lv) {a : Word} (ha : SR V a) :
    KeepA V.env g a ∧ (a.toNat < V.env.staticLo.toNat ∨ V.env.staticHi.toNat ≤ a.toNat) ∧
      (a.toNat < V.env.stackLimit.toNat ∨ V.top.toNat ≤ a.toNat) := by
  have hfr := hO.fr
  have hwf := (hO.pre.2 : WindowsH V.env V.top V.m0).winFacts
  unfold WinFacts at hwf
  have hss := V.env.stat_le_stack
  have hae := hO.fx.ctx.hae
  have htop : V.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  obtain ⟨-, hH⟩ := sret_hdr hO
  simp only [SR, GenF.Layouts.Layout.byteSize] at ha
  rcases hH with ⟨h1, -⟩ | ⟨c, hc, h1, h2⟩
  · refine ⟨keepA_out hA.1 ⟨.inr (by omega), .inr (by omega)⟩, .inr (by omega), .inr (by omega)⟩
  · have hb := Frame.blk_bd hO.fx.ctx hA (hl c hc)
    simp only [Hole.stop] at h2
    refine ⟨keepA_live hA.1 (.inl (by omega)) (hl c hc) (by simp only [Hole.Mem, Hole.stop]; omega),
      .inl (by omega), .inl (by omega)⟩

/-- **`HeapAt` is up to a permutation of its blocks.** -/
theorem heapAt_perm {env : EnvH} {live : List Hole} {τ D : Nat} {B B' : List Hole} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : HeapAt env live τ D B M g lv) (hp : B.Perm B') : HeapAt env live τ D B' M g lv :=
  ⟨h.1, h.2.1.trans (hp.append_right _), fun b hb => h.2.2.1 b (hp.symm.subset hb), h.2.2.2⟩

/-- **`CR`'s memory side**: the frame invariant, the ghost heap over `B`, the memory written only in `Out`, the
static data, the code. -/
def MO (V : Ent) (D : Nat) (B : List Hole) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Km V.sp V.R0 M ∧ HeapAt V.env V.live V.τ D B M g lv ∧ FrameW (Out V) V.m0 M ∧ V.env.Static M ∧
    M.code = V.m0.code

/-- **`CR`'s `Ok` arm** at the blocks `bL`. -/
def LO (V : Ent) (bL : List Hole) (M : MachineState) : Prop :=
  ∃ l, buildLayoutRust (nbc V.m0 V.R0) (V.R0 .x12) V.rows = some l ∧ M.getMem (V.R0 .x10) ≠ buildLayoutErrTag ∧
    LayoutAtH M (V.R0 .x10) l (V.R0 .x11) bL

/-- **`MO` from `BaseG` through writes in the result and below `sp`.** -/
theorem mo_out (hO : Ok V L need) {D : Nat} {B : List Hole} {r : Reg → Word} {M M' : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW (fun a => SR V a ∨ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) M M')
    (hc : M'.code = M.code) : MO V D B M' g lv := by
  have hC := hO.fx.ctx
  have hfr := hO.fr
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hae := hC.hae
  have hwf := (hO.pre.2 : WindowsH V.env V.top V.m0).winFacts
  unfold WinFacts at hwf
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨hC.km M M' (fun o ho _ => hf _ fun h => ?_) hB.km,
    ⟨allocAt_frame hB.heap.1 hf fun a ha => ?_, hB.heap.2⟩,
    FrameW.trans (hB.frame.mono fun a h => Or.inl h) hf fun a ha => ?_,
    V.env.static_frameW hB.static hf fun a ha => ?_, hc.trans hB.code⟩
  · have e := Frame.sl_toNat hC ho
    rcases h with h | h
    · have := (sret_any hO hB.heap.1 hl h).2.2; simp only at ho; omega
    · simp only at ho; omega
  · rcases ha with h | h
    · exact (sret_any hO hB.heap.1 hl h).1
    · exact keepA_out hB.heap.1.1 ⟨.inr (by rw [hae]; simp only [AllocEnv.image]; omega),
        .inr (by rw [hae]; simp only [AllocEnv.image]; omega)⟩
  · rcases ha with h | h
    · exact .inr h
    · exact .inl (StepW.stack h.1 (by rw [toNat_add_ofNat (by omega)]; omega))
  · rcases ha with h | h
    · exact (sret_any hO hB.heap.1 hl h).2.1
    · exact .inr (by omega)

/-- **`MO` through a free of one of its blocks**: `deallocate` and the `used` update, `MO` without the block, the
frame slots and the words of the blocks still in use kept (`Kp`), and the result's words kept. -/
theorem mo_free (hO : Ok V L need) {D : Nat} {B : List Hole} {M : MachineState} {g : LHeap} {lv : List Hole}
    {b : Hole} (hM : MO V D B M g lv) (hb : b ∈ B) {regs r1 : Reg → Word} {m1 : MachineState}
    (h2 : regs .x2 = V.sp) (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) :
    ∃ g', MO V D (B.erase b) (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b) ∧
      Frame.Kp lay V.toEnt (lv.erase b) M (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) ∧
      ∀ a, SR V a → (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).getMem a = M.getMem a := by
  obtain ⟨hK, ⟨hA0, hp, hbs, hhi⟩, hF0, -, hcd⟩ := hM
  have hC := hO.fx.ctx
  have hfr := hO.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hC.hae) hA0 hbl h10 h11 h13 hf hpost
    (a := 2684362760#64) (by rw [hC.hae]; rfl) rfl
  rw [h2] at hF4
  have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hC.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hS ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760; omega
  have hp' : (lv.erase b).Perm (B.erase b ++ V.live) := by
    rw [← List.erase_append_left _ hb]; exact hp.erase b
  have hlv : ∀ c ∈ V.live, c ∈ lv.erase b := fun c hc =>
    (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hc)).2 (hp.symm.subset (List.mem_append_right _ hc))
  refine ⟨_, ⟨hC.km _ _ (fun o ho _ => Frame.stepW_sl hC hF4 ho) hK, ⟨hA4, hp', fun c hc => hbs c
    (List.mem_of_mem_erase hc), le_trans (Canon.dealloc_hi hA0.1.2.2.1 hbl hd) hhi⟩,
    FrameW.trans hF0 hF4 fun a h => .inl (h.mono hlv ?_), hS2, by rw [MachineState.code_setMem, hc, hcd]⟩,
    (Frame.Kp.refl lv M).step hC hA0 (fun c hc => List.mem_of_mem_erase hc) hF4,
    fun a ha => hF4 a fun h => sret_nw hO hA4 hlv (sp' := V.sp) (by omega) ha h⟩
  rw [hC.top]; omega

/-- The result ends below `0xc0000000`. -/
theorem sret_lt (hO : Ok V L need) : (V.R0 .x10).toNat + 192 ≤ 0xc0000000 := by
  obtain ⟨g0, hA0, -, -⟩ := hO.fx.ctx.hheap
  rcases (sret_hdr hO).2 with ⟨-, h⟩ | ⟨b, hb, -, h⟩
  · exact h
  · have := Frame.blk_bd hO.fx.ctx hA0 hb; simp only [Hole.stop] at h; omega

/-- **Word `o` of the result** is in its range. -/
theorem sr_of (hO : Ok V L need) {o : Nat} (ho : o < 192) : SR V (V.R0 .x10 + BitVec.ofNat 64 o) := by
  have := sret_lt hO
  rw [SR, toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.Layout.byteSize]; omega

/-- **`LO` through writes that keep the result's words and its blocks.** -/
theorem lo_keep (hO : Ok V L need) {bL : List Hole} {M M' : MachineState} (h : LO V bL M)
    (hs : ∀ a, SR V a → M'.getMem a = M.getMem a) (hb : Multilinear.ExtendClaims.BK M M' bL) : LO V bL M' := by
  obtain ⟨l, hl, hne, hL⟩ := h
  have h0 := hs _ (by simpa using sr_of hO (o := 0) (by decide))
  exact ⟨l, hl, by rw [h0]; exact hne, Multilinear.ExtendClaims.layout_move hL
    (fun o ho _ => hs _ (sr_of hO ho)) hb⟩

/-- **A `Vec` from its header's words and its buffer.** -/
theorem vec_of {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a p : Word} {c : Nat} {xs : List α} {bs : List Hole} (h0 : M.getMem (a + 0#64) = BitVec.ofNat 64 c)
    (h8 : M.getMem (a + 8#64) = p) (h16 : M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length)
    (hB : BufW sz El M p c xs bs) : VecAtH sz El M a xs bs := by
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := hB
  exact ⟨c, p, buf, ebs, h0, h8, h16, hle, hc, hw, hbuf, hl, he, rfl⟩

/-- Every log height is at most `64`. -/
theorem hts_le (rows : List Word) : ∀ x ∈ hts rows, x ≤ 64 := by
  intro x hx
  unfold hts at hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hx
  have hb : b ∈ tableLogFloorsRust := (List.of_mem_zip hab).2
  have : b ≤ 9 := by simp [tableLogFloorsRust] at hb; omega
  have := FH.log_le a
  simp only; omega

theorem getD_le {xs : List Nat} {B : Nat} (h : ∀ x ∈ xs, x ≤ B) (i : Nat) : xs.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? e)

/-- **`LO` from `CW`'s values**: the result's first `0x60` bytes the four vectors' headers at `sp + 0x100` in `Mc`,
then the placements' header, the heights' and the scalars, the layout's blocks kept from `Mc`. -/
theorem lo_intro {Mc M : MachineState} {bh bT bu bl bc bP : List Hole}
    {ps : List (Option PlacementRust)} {pP : Word}
    (hFix : Fix V.sp V.R0 V.m0 V.rows Mc) (hHts : Hts V.sp Mc V.rows 6 bh) (hTl : Tl V.sp Mc bT)
    (hV : Vecs V.sp Mc (vcap (·.flushes.push.length) 6) (vcap (·.flushes.pull.length) 6)
      (vcap (·.countColumns.length) 6) (blk V.rows 6).1 (blk V.rows 6).2.1 (blk V.rows 6).2.2 bu bl bc)
    (s128 : Mc.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows 6).1.length)
    (s140 : Mc.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows 6).2.1.length)
    (s158 : Mc.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows 6).2.2.length)
    (sf0 : Mc.getMem (sl V.sp 0xf0) = BitVec.ofNat 64 ((hts V.rows).getD 5 0))
    (se0 : Mc.getMem (sl V.sp 0xe0) = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2)
    (hps : pls (kapE V.R0 V.m0 V.rows 6) 158 = some ps) (hP : BufW 24 PEl Mc pP (pcap 158) ps bP)
    (hK : Km V.sp V.R0 Mc)
    (hW : Multilinear.ExtendClaims.WK Mc M (sl V.sp 0x100) (V.R0 .x10) 0x60)
    (w60 : M.getMem (V.R0 .x10 + 96#64) = BitVec.ofNat 64 (pcap 158)) (w68 : M.getMem (V.R0 .x10 + 104#64) = pP)
    (w70 : M.getMem (V.R0 .x10 + 112#64) = 158#64) (w78 : M.getMem (V.R0 .x10 + 120#64) = Mc.getMem (sl V.sp 0x20))
    (w80 : M.getMem (V.R0 .x10 + 128#64) = Mc.getMem (sl V.sp 0x68))
    (w88 : M.getMem (V.R0 .x10 + 136#64) = Mc.getMem (sl V.sp 0x40))
    (w90 : M.getMem (V.R0 .x10 + 144#64) = Mc.getMem (sl V.sp 0x10))
    (w98 : M.getMem (V.R0 .x10 + 152#64) = Mc.getMem (sl V.sp 0x38))
    (wa0 : M.getMem (V.R0 .x10 + 160#64) = Mc.getMem (sl V.sp 0x30))
    (wa8 : M.getMem (V.R0 .x10 + 168#64) = Mc.getMem (sl V.sp 0xe0))
    (wb0 : M.getMem (V.R0 .x10 + 176#64) = Mc.getMem (sl V.sp 0xf0))
    (wb8 : M.getMem (V.R0 .x10 + 184#64) = 12#64)
    (hBK : Multilinear.ExtendClaims.BK Mc M (bT ++ bu ++ bl ++ bc ++ bP ++ bh)) :
    LO V (bT ++ bu ++ bl ++ bc ++ bP ++ bh) M := by
  have hG := hFix.1
  obtain ⟨-, hl6, f20, f30, f38, f48, f70⟩ := hFix
  obtain ⟨Lg, hLg, -, -, -, -, hL34⟩ := id hG
  have hlgb : lgb (nbc V.m0 V.R0) ≤ 30 := by simp only [lgb, hLg, Option.getD_some]; omega
  have hpl : ps.length = 158 := pls_length (by rw [kap_length_six]) hps
  have hh6 : (hts V.rows).length = 6 := by simp [hts, hl6, tableLogFloorsRust]
  have hlog := so_log_le (bks (kapE V.R0 V.m0 V.rows 6))
  have hst : (stackRust (kapE V.R0 V.m0 V.rows 6)).2 ≤ 64 := by rw [stk2]; omega
  have hk5 := getD_le (hts_le V.rows) 5
  have hst' : (stackRust (kap (V.R0 .x12).toNat (lgb (nbc V.m0 V.R0)) V.rows 6)).2 ≤ 64 := hst
  obtain ⟨hT, -, t40, -, -, -⟩ := hTl
  obtain ⟨v118, -, -, hBu, v130, hBl, v148, hBc⟩ := hV
  have hwk : ∀ o j, o + j < 0x60 → (o + j) % 8 = 0 →
      M.getMem (V.R0 .x10 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        Mc.getMem (sl V.sp (0x100 + o) + BitVec.ofNat 64 j) := fun o j h1 h2 => by
    rw [addN, hW _ h1 h2]; simp only [sl, addN, Nat.add_assoc]
  have hvec : ∀ {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {xs : List α}
      {bs : List Hole} (o : Nat), o + 24 ≤ 0x60 → o % 8 = 0 →
      (∀ M M' p x eb, El M p x eb → p.toNat + sz < 2 ^ 64 →
        (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) →
        (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → El M' p x eb) → 0 < sz →
      VecAtH sz El Mc (sl V.sp (0x100 + o)) xs bs → Multilinear.ExtendClaims.BK Mc M bs →
      VecAtH sz El M (V.R0 .x10 + BitVec.ofNat 64 o) xs bs := fun o ho h8 hEl hsz h hb =>
    VecAtH.move hEl hsz h (hwk o _ (by simp only [GenF.Layouts.Vec.cap]; omega)
      (by simp only [GenF.Layouts.Vec.cap]; omega))
      (hwk o _ (by simp only [GenF.Layouts.Vec.ptr]; omega) (by simp only [GenF.Layouts.Vec.ptr]; omega))
      (hwk o _ (by simp only [GenF.Layouts.Vec.len]; omega) (by simp only [GenF.Layouts.Vec.len]; omega)) hb
  have bT' := hBK.left.left.left.left.left
  have bu' := hBK.left.left.left.left.right
  have bl' := hBK.left.left.left.right
  have bc' := hBK.left.left.right
  have bP' := hBK.left.right
  have bh' := hBK.right
  have vT := hvec 0 (by decide) (by decide) tEl_keep (by decide) hT bT'
  have vu := hvec 24 (by decide) (by decide) bbEl_keep (by decide)
    (vec_of (by simpa using v118) (by simp only [sl, addN]) (by simp only [sl, addN]; exact s128) hBu) bu'
  have vl := hvec 48 (by decide) (by decide) bbEl_keep (by decide)
    (vec_of (by simpa using v130) (by simp only [sl, addN]) (by simp only [sl, addN]; exact s140) hBl) bl'
  have vc := hvec 72 (by decide) (by decide) bbEl_keep (by decide)
    (vec_of (by simpa using v148) (by simp only [sl, addN]) (by simp only [sl, addN]; exact s158) hBc) bc'
  have vP : VecAtH 24 PEl M (V.R0 .x10 + BitVec.ofNat 64 96) ps bP :=
    vec_of (by simpa using w60) (by rw [addN]; exact w68) (by rw [addN, hpl]; exact w70)
      (bufW_keep pEl_keep hP bP')
  unfold Hts at hHts
  rw [List.take_of_length_le (by omega)] at hHts
  obtain ⟨hbuf, hebs, hle, hc6, hw6, hB6, hl6', he6, rfl⟩ := bufW_keep uEl_keep hHts bh'
  have vH : UsizeVecAtH M (V.R0 .x10 + BitVec.ofNat 64 120) (hts V.rows) (hbuf ++ hebs.flatten) :=
    ⟨6, _, hbuf, hebs, by simpa [f20] using w78, by rw [addN]; exact w80, by rw [addN, hh6]; exact w88.trans t40,
      hle, hc6, hw6, hB6, hl6', fun k h h' => ⟨⟨(he6 k h h').1, (he6 k h h').2.1⟩, (he6 k h h').2.2⟩, rfl⟩
  refine ⟨_, bl_some hG hps, ?_, (V.R0 .x12).isLt, by dsimp only; omega, by dsimp only; omega,
    by simp only [keccak_eq]; omega,
    by simp only [keccak_eq]; decide, by rw [w98, f38]; simp, wa0.trans f30, w90.trans hK.2.2.1, wa8.trans se0,
    by rw [show GenF.Layouts.Layout.keccak + GenF.Layouts.KeccakShape.log_steps = 176 from rfl, wb0, sf0]; rfl,
    by rw [show GenF.Layouts.Layout.keccak + GenF.Layouts.KeccakShape.depth = 184 from rfl, wb8]; rfl,
    bT, bu, bl, bc, bP, _, vT, vu, vl, vc, vP, vH, rfl⟩
  obtain ⟨cap, ptr, -, -, hc, -, -, -, -, hov, -⟩ := vT
  simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hc
  rw [hc, buildLayoutErrTag]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this hov
  omega

end LCW

end Rv64mc.ProofF.Layout.BuildLayout
