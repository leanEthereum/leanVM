/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.LayerBase

  **What a GKR layer's parts keep** (wave B2, parts B10 to B13): the frame words every layer cut reads and no part of
  the layer's front writes (`LW`), the weights, the layouts, the values and the point (`LC`), kept across the layer's
  writes (`LC.keep`): a callee's step, the other frame words below the saves (`FWL`), the sponge (`TaR`) and the
  bytes of the cut's other blocks (`InB`).

  ## Main definitions

  * `lwList`, `LW`, `FWL`, `TaR`, `InB`, `LC`

  ## Main results

  * `Vx.nw_own`: a byte of one of `LC`'s blocks is no write of the layer's
  * `Vx.lw_keep`, `LC.keep`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Gkr0

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The frame words a layer's cuts read that the layer's front never writes. -/
abbrev lwList : List Nat :=
  [0x160, 0x130, 0x128, 0xf8, 0x100, 0x150, 0x108, 0xd0, 0x48, 0x50, 0x58, 0x60, 0x168, 0x170, 0x178, 0x1d0, 0x1d8,
    0xd8, 0x98, 0x90, 0xf0, 0xe8, 0x120, 0xc0, 0x158]

/-- `lwList`'s words and the layouts' and weights' headers (`0x218` to `0x2d8`). -/
def LW (R0 : Reg → Word) (x : Word) : Prop :=
  (∃ c ∈ lwList, (spOf R0).toNat + c ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + c + 8) ∨
    ((spOf R0).toNat + 0x218 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x2d8)

/-- The frame's other words below the saves. -/
def FWL (R0 : Reg → Word) (x : Word) : Prop :=
  (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 ∧ ¬ LW R0 x

/-- The transcript's sponge. -/
def TaS (R0 : Reg → Word) (x : Word) : Prop :=
  (R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize

/-- A byte of one of the blocks `bs`. -/
def InB (bs : List Hole) (x : Word) : Prop := ∃ b ∈ bs, b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size

/-- **What every layer cut keeps**: `LW`'s words (the transcript's address, the logs, `beta`, `ALLOC + 8`, the pull
and count lengths, the constants, the pull and count pointers, `count`, the point's header), the weights (owning `wb`),
the layouts (owning `bL`), the values `vs` at `vp` (capacity `vc`) and the point `pt`. -/
structure LC (env : EnvH) (l : Model.LayoutRust) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
    (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E) (vp : Word) (vc : Nat) (vs pt : List E) :
    Prop where
  ta : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b
  weights : WeightsAt R0 m w wb
  layouts : LayoutsAt l (spOf R0) m bL
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  lens : m.getMem (spOf R0 + 0x108#64) = BitVec.ofNat 64 l.pull.length ∧
    m.getMem (spOf R0 + 0xd0#64) = BitVec.ofNat 64 l.count.length
  consts : GkrConsts R0 m
  ptrs : m.getMem (spOf R0 + 0x98#64) = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧
    m.getMem (spOf R0 + 0x90#64) = blocksPtr R0 m0 GenF.Layouts.Layout.count
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  values : BufLive live vp vs.length vc ∧ EsAt m vp vs
  point : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length (m.getMem (spOf R0 + 0xc0#64)).toNat ∧
    EsAt m (m.getMem (spOf R0 + 0x120#64)) pt

/-- `LC`'s blocks. -/
abbrev lcOwn (R0 : Reg → Word) (m : MachineState) (bL wb : List Hole) (vp : Word) (vc : Nat) : List Hole :=
  bL ++ wb ++ eBuf vp vc ++ eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat

/-- **What a layer's cuts up to its sumcheck keep**: the frame, the callee-saved registers (`res`, `la`, the
allocator, the push pointer and length), `LC`, the layer at `sp + 0x158`, the heap owning `LC`'s blocks and `ex`,
`spent` into the layer. -/
structure Lk (env : EnvH) (l : Model.LayoutRust) (live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (L : Nat) (vs pt : List E) (vp : Word) (vc : Nat) (ex : List Hole) (spent : Nat) : Prop where
  fr : Fr env live0 R0 m0 regs m
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  alloc : regs .x26 = allocW env
  push : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push ∧ regs .x19 = BitVec.ofNat 64 l.push.length
  lc : LC env l R0 m0 live m bL wb w b ct vp vc vs pt
  layer : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 L
  heap : LHeap env l live0 τ0 live m (lcOwn R0 m bL wb vp vc ++ ex) L pt.length spent

/-- The layer's writes: a callee's stack, the other frame words, the sponge, the bytes of `ex`. -/
def LWr (env : EnvH) (R0 : Reg → Word) (ex : List Hole) (x : Word) : Prop :=
  (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ FWL R0 x ∨ TaS R0 x ∨ InB ex x

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **A byte of one of the blocks `own`** is no write of the layer's (`ex` apart from `own`). -/
theorem nw_own {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {own ex : List Hole} (hA : AllocAt env.alloc M g live)
    (hp : live.Perm (own ++ ex ++ live0)) {b : Hole} (hb : b ∈ own) {x : Word} (h1 : b.addr ≤ x.toNat)
    (h2 : x.toNat < b.addr + b.size) : ¬ LWr env R0 ex x := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hbl : b ∈ live := hp.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  have hp' : live.Perm ((own ++ ex) ++ live0) := hp
  rintro (⟨h3, h4⟩ | ⟨h3, -, -⟩ | ⟨h3, h4⟩ | ⟨e, he, h3, h4⟩)
  · omega
  · omega
  · exact off_own hp' hA V.pre.2.1.2.2.1 h3 (by simp only [GenF.Layouts.Sponge.byteSize,
      GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega) b
      (List.mem_append_left _ hb) ⟨h1, h2⟩
  · have hel : e ∈ live := hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))
    have heq : b = e := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbl) (List.mem_append_right _ hel)
      (x := x.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    subst heq
    have hnd := (hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)).of_append_left
    exact List.disjoint_of_nodup_append hnd hb he


/-- **An `LW` word is no write of the layer's.** -/
theorem nw_lw {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {ex : List Hole} (hA : AllocAt env.alloc M g live)
    (hex : ∀ e ∈ ex, e ∈ live) {x : Word} (hx : LW R0 x) : ¬ LWr env R0 ex x := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hxs : (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x2d8 := by
    rcases hx with ⟨c, hc, h1, h2⟩ | ⟨h1, h2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      constructor <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · constructor <;> omega
  rintro (⟨h3, h4⟩ | ⟨-, -, h⟩ | ⟨h3, h4⟩ | ⟨e, he, h3, h4⟩)
  · omega
  · exact h hx
  · have := V.ta_off h3 (by simp only [GenF.Layouts.Sponge.byteSize,
      GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega); omega
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex e he); omega

theorem lw_c {c : Nat} (hc : c ∈ lwList) : LW R0 (spOf R0 + BitVec.ofNat 64 c) := by
  have hc' : c < 0x5d0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      omega
  have e := V.frame_toNat hc'
  exact .inl ⟨c, hc, by omega, by omega⟩

theorem lw_r {c : Nat} (h1 : 0x218 ≤ c) (h2 : c < 0x2d8) : LW R0 (spOf R0 + BitVec.ofNat 64 c) := by
  have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
  exact .inr ⟨by omega, by omega⟩

omit V in
/-- **`es` in a live buffer kept** under a frame missing the buffer's bytes. -/
theorem buf_keep {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {W : Word → Prop}
    (hA : AllocAt env.alloc M g live)
    (hf : FrameW W M M') {a : Word} {cap : Nat} {es : List E} (hB : BufLive live a es.length cap) (hE : EsAt M a es)
    (hn : ∀ b ∈ eBuf a cap, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    EsAt M' a es := by
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · intro j hj; omega
  rcases hB with ⟨-, h0⟩ | ⟨hin, hle, -⟩
  · omega
  have hc0 : cap ≠ 0 := by omega
  have hmem : (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hle' := le_alignSize (16 * cap)
  dsimp only at c1 c2
  exact esAt_keep (by omega) hE fun x h1 h2 => hf x (hn _ hmem x h1 (by dsimp only; omega))

omit V in
theorem lw_lt {c : Nat} (hc : c ∈ lwList) : c < 0x5d0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    omega

/-- **`LC` kept** by a write set missing `LW`'s words (but the layer's) and `LC`'s blocks. -/
theorem lc_keep0 {M M' : MachineState} {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat}
    {vs pt : List E} (h : LC env l R0 m0 live M bL wb w b ct vp vc vs pt) {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g live) {W : Word → Prop} (hf : FrameW W M M')
    (nw : ∀ x, LW R0 x → x.toNat ≠ (spOf R0).toNat + 0x158 → ¬ W x)
    (ko : ∀ c ∈ lcOwn R0 M bL wb vp vc, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size → ¬ W x) :
    LC env l R0 m0 live M' bL wb w b ct vp vc vs pt := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have k : ∀ c ∈ lwList, c ≠ 0x158 →
      M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc hne => hf _ (nw _ (V.lw_c hc) (by rw [V.frame_toNat (lw_lt hc)]; omega))
  have e120 := k 0x120 (by simp) (by decide)
  have ec0 := k 0xc0 (by simp) (by decide)
  have hwgt : WeightsAt R0 M' w wb := by
    obtain ⟨hev, h16, h8⟩ := h.weights
    have k0 := hf _ (nw _ (V.lw_r (c := 0x2c0) (by decide) (by decide)) (by rw [V.frame_toNat (by decide)]; omega))
    have k8 := hf _ (nw _ (V.lw_r (c := 0x2c8) (by decide) (by decide)) (by rw [V.frame_toNat (by decide)]; omega))
    have hd : ∀ d, d < 0x18 → spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2c0 + d) :=
      fun d _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    refine ⟨EVecAtH.keep hev hf ⟨?_, ?_, ?_⟩ fun c hc x h1 h2 => ko c (by simp [lcOwn, hc]) x h1 h2,
      k0.trans h16, by rw [k8]; exact h8⟩
    all_goals
      rw [hd _ (by decide)]
      exact nw _ (V.lw_r (by decide) (by decide)) (by rw [V.frame_toNat (by decide)]; omega)
  have kL : ∀ x : Word, ((spOf R0).toNat + 0x218 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x2c0) ∨
      (∃ c ∈ bL, c.addr ≤ x.toNat ∧ x.toNat < c.addr + c.size) → M'.getMem x = M.getMem x := by
    rintro x (⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩)
    · exact hf x (nw x (.inr ⟨h1, by omega⟩) (by omega))
    · exact hf x (ko c (by simp [lcOwn, hc]) x h1 h2)
  refine ⟨(k 0x160 (by simp) (by decide)).trans h.ta, (k 0x130 (by simp) (by decide)).trans h.lm,
    (k 0x128 (by simp) (by decide)).trans h.lb,
    by rw [k 0xf8 (by simp) (by decide), k 0x100 (by simp) (by decide)]; exact h.beta, hwgt,
    LayoutsAt.keep h.layouts (by omega) kL, (k 0x150 (by simp) (by decide)).trans h.alloc8,
    ⟨(k 0x108 (by simp) (by decide)).trans h.lens.1, (k 0xd0 (by simp) (by decide)).trans h.lens.2⟩,
    ⟨(k 0x48 (by simp) (by decide)).trans h.consts.c48, (k 0x50 (by simp) (by decide)).trans h.consts.c50,
      (k 0x58 (by simp) (by decide)).trans h.consts.c58, (k 0x60 (by simp) (by decide)).trans h.consts.c60,
      (k 0x168 (by simp) (by decide)).trans h.consts.c168, (k 0x170 (by simp) (by decide)).trans h.consts.c170,
      (k 0x178 (by simp) (by decide)).trans h.consts.c178, (k 0x1d0 (by simp) (by decide)).trans h.consts.c1d0,
      (k 0x1d8 (by simp) (by decide)).trans h.consts.c1d8, (k 0xd8 (by simp) (by decide)).trans h.consts.bound⟩,
    ⟨(k 0x98 (by simp) (by decide)).trans h.ptrs.1, (k 0x90 (by simp) (by decide)).trans h.ptrs.2⟩,
    by rw [k 0xf0 (by simp) (by decide), k 0xe8 (by simp) (by decide)]; exact h.count,
    ⟨h.values.1, buf_keep hA hf h.values.1 h.values.2 fun c hc => ko c (by simp [lcOwn, hc])⟩, ?_⟩
  rw [e120, ec0]
  exact ⟨h.point.1, buf_keep hA hf h.point.1 h.point.2 fun c hc => ko c (by simp [lcOwn, hc])⟩

/-- **`LC` kept** across the layer's writes (`LWr`) and the layer's word, its blocks `lcOwn` apart from `ex`. -/
theorem lc_keep {M M' : MachineState} {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat}
    {vs pt : List E} (h : LC env l R0 m0 live M bL wb w b ct vp vc vs pt) {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g live) {ex : List Hole} (hp : live.Perm (lcOwn R0 M bL wb vp vc ++ ex ++ live0))
    {W : Word → Prop} (hf : FrameW W M M') (hW : ∀ x, W x → LWr env R0 ex x ∨ x = spOf R0 + 0x158#64) :
    LC env l R0 m0 live M' bL wb w b ct vp vc vs pt := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e158 := V.frame_toNat (R0 := R0) (c := 0x158) (by decide)
  have hex : ∀ e ∈ ex, e ∈ live := fun e he =>
    hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))
  refine V.lc_keep0 h hA hf (fun x hx hne hw => (hW x hw).elim (V.nw_lw hA hex hx) fun he => hne (by rw [he, e158]))
    fun c hc x h1 h2 hw => (hW x hw).elim (V.nw_own hA hp hc h1 h2) fun he => ?_
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hp.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc)))
  rw [he, e158] at h1 h2; omega

/-- **`LC` kept across a callee's step** at or below the function's `sp`, `LC`'s blocks in use. -/
theorem lc_step {M M' : MachineState} {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat}
    {vs pt : List E} (h : LC env l R0 m0 live M bL wb w b ct vp vc vs pt) {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g live) (ho : ∀ c ∈ lcOwn R0 M bL wb vp vc, c ∈ live) {sp' : Word}
    (hsp : sp'.toNat ≤ (spOf R0).toNat) (hf : FrameW (StepW env live sp') M M') :
    LC env l R0 m0 live M' bL wb w b ct vp vc vs pt := by
  have hs := V.sp_toNat
  have hlim := V.lim
  refine V.lc_keep0 h hA hf (fun x hx _ => notStep_frame (by omega) hsp ?_) fun c hc x h1 h2 =>
    notStep_block hA (ho c hc) h1 h2
  rcases hx with ⟨c, hc, h1, -⟩ | ⟨h1, -⟩ <;> omega

omit V in
/-- **`LC` under a larger live set.** -/
theorem lc_mono {M : MachineState} {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat}
    {vs pt : List E} {live' : List Hole} (h : LC env l R0 m0 live M bL wb w b ct vp vc vs pt)
    (hl : ∀ c ∈ live, c ∈ live') : LC env l R0 m0 live' M bL wb w b ct vp vc vs pt := by
  have mono : ∀ {a n cap}, BufLive live a n cap → BufLive live' a n cap := fun h' => by
    rcases h' with h' | ⟨h1, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨fun c hc => hl c (h1 c hc), h2, h3⟩
  exact { h with values := ⟨mono h.values.1, h.values.2⟩, point := ⟨mono h.point.1, h.point.2⟩ }

/-- **`Fr` across the layer's writes**, `ex` among the cut's blocks `own`. -/
theorem fr_lwr {regs regs' : Reg → Word} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {own ex : List Hole}
    (h : Fr env live0 R0 m0 regs M) (hA : AllocAt env.alloc M g live) (hp : live.Perm (own ++ live0))
    (hex : ∀ e ∈ ex, e ∈ own) {W : Word → Prop} (hf : FrameW W M M') (hW : ∀ x, W x → LWr env R0 ex x)
    (hx2 : regs' .x2 = spOf R0) : Fr env live0 R0 m0 regs' M' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  refine ⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 => hf a fun hw => ?_, ?_⟩
  · rcases hW a ha with ⟨h3, h4⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4⟩ | ⟨e, he, h3, h4⟩
    · exact .inl ⟨h3, by rw [V.x2]; omega⟩
    · exact .inl ⟨by omega, by rw [V.x2]; omega⟩
    · exact .inr (.inr (.inr (.inr ⟨h3, by simp only [GenF.Layouts.Sponge.byteSize,
        GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega⟩)))
    · obtain ⟨d1, d2, d3⟩ := own_byte hp hA (hex e he) h3 h4
      exact .inr (.inr (.inl ⟨d1, d2, d3⟩))
  · rcases hW a hw with ⟨h3, h4⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4⟩ | ⟨e, he, h3, h4⟩
    · omega
    · omega
    · have := V.ta_off h3 (by simp only [GenF.Layouts.Sponge.byteSize,
        GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega); omega
    · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hp.symm.subset (List.mem_append_left _ (hex e he))); omega
  · have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
        (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
    unfold proofAddr
    rw [hf _ fun hw => ?_]
    · exact h.proof
    rcases hW _ hw with ⟨h3, h4⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4⟩ | ⟨e', he, h3, h4⟩
    · exact V.notStep_ta hl (sp' := spOf R0) (by omega) (by rw [e]; omega)
        (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof]; omega)
        (.inl ⟨h3, h4⟩)
    · have := V.ta_off (x := R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) (by rw [e]; omega)
        (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof]; omega)
      omega
    · rw [e] at h4; simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.proof] at h4; omega
    · exact off_own hp hA V.pre.2.1.2.2.1 (by rw [e]; omega)
        (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof]; omega) e'
        (hex e' he) ⟨h3, h4⟩

/-- **The allocator across the layer's writes.** -/
theorem alloc_lwr {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {ex : List Hole}
    (hA : AllocAt env.alloc M g live) (hl : ∀ b ∈ live0, b ∈ live) (hex : ∀ e ∈ ex, e ∈ live)
    {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ x, W x → LWr env R0 ex x) : AllocAt env.alloc M' g live := by
  have hs := V.sp_toNat
  have hlim := V.lim
  refine allocAt_frameW (sp := env.stackLimit) hA hf fun x hx => ?_
  rcases hW x hx with ⟨h3, -⟩ | ⟨h3, -, -⟩ | ⟨h3, h4⟩ | ⟨e, he, h3, h4⟩
  · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) h3
  · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) (by omega)
  · exact V.notStep_ta hl (by omega) h3 (by simp only [GenF.Layouts.Sponge.byteSize,
      GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega)
  · exact notStep_block hA (hex e he) h3 h4

/-- **`Lk` across the layer's writes**, the callee-saved registers kept. -/
theorem lk_keep {bL wb : List Hole} {w : List E} {b ct : E} {L : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {ex : List Hole} {spent : Nat} {regs regs' : Reg → Word} {M M' : MachineState}
    (h : Lk env l live0 R0 m0 τ0 live regs M bL wb w b ct L vs pt vp vc ex spent) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ x, W x → LWr env R0 ex x) (r2 : regs' .x2 = spOf R0)
    (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27) (r26 : regs' .x26 = regs .x26)
    (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    Lk env l live0 R0 m0 τ0 live regs' M' bL wb w b ct L vs pt vp vc ex spent := by
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.heap.budget
  have hp : live.Perm (lcOwn R0 M bL wb vp vc ++ ex ++ live0) := h.heap.perm
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hex : ∀ e ∈ ex, e ∈ live := fun e he =>
    hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))
  have nw : ∀ x, LW R0 x → ¬ W x := fun x hx hw => V.nw_lw hA hex hx (hW x hw)
  have hA' := V.alloc_lwr hA hl hex hf hW
  have e : lcOwn R0 M' bL wb vp vc = lcOwn R0 M bL wb vp vc := by
    unfold lcOwn
    rw [hf _ (nw _ (V.lw_c (c := 0x120) (by simp))), hf _ (nw _ (V.lw_c (c := 0xc0) (by simp)))]
  refine ⟨V.fr_lwr h.fr hA hp (fun e he => List.mem_append_right _ he) hf hW r2, r25.trans h.res, r27.trans h.la,
    r26.trans h.alloc, ⟨r21.trans h.push.1, r19.trans h.push.2⟩, V.lc_keep h.lc hA hp hf fun x hx => .inl (hW x hx),
    (hf _ (nw _ (V.lw_c (c := 0x158) (by simp)))).trans h.layer, ?_⟩
  rw [e]
  exact ⟨hp, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩

/-- A frame word below the saves off `LW`. -/
theorem fwl_c {c : Nat} (h8 : c % 8 = 0) (hc : c ∉ lwList) (hr : c + 8 ≤ 0x218 ∨ 0x2d8 ≤ c)
    (h2 : c + 8 ≤ 0x568) :
    FWL R0 (spOf R0 + BitVec.ofNat 64 c) := by
  have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
  have hall : ∀ x ∈ lwList, x % 8 = 0 := by decide
  refine ⟨by omega, by omega, ?_⟩
  rintro (⟨c', hc', h3, h4⟩ | ⟨h3, h4⟩)
  · have := hall c' hc'
    have e' : c = c' := by omega
    exact hc (e' ▸ hc')
  · omega

/-- **`GInv`'s `Lk`** after labels 686 and 687 (the values' capacity at `sp + 0xb8`, the layer at `sp + 0x158`), and
its transcript. -/
theorem lk_ginv {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {L : Nat} {vs pt : List E}
    {ti : Model.TState} (h : GInv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc L vs pt ti)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    Lk env l live0 R0 m0 τ0 live regs' ((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64)
      (regs .x12)) bL wb w b ct L vs pt (regs .x13) (regs .x10).toNat [] 0 ∧
    TranscriptAtH env ((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64) (regs .x12))
      (R0 .x12) ti bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  have hp : live.Perm (lcOwn R0 m bL wb (regs .x13) (regs .x10).toNat ++ [] ++ live0) := by
    rw [List.append_nil]; exact h.perm
  have hc0 : LC env l R0 m0 live m bL wb w b ct (regs .x13) (regs .x10).toNat vs pt :=
    ⟨h.slots.ta, h.slots.lm, h.slots.lb, h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2,
      h.slots.lens, h.consts, h.ptrs, h.count, ⟨by rw [h.values_len.2]; exact h.values.1, h.values.2⟩, h.point⟩
  have hf : FrameW (fun x => x = spOf R0 + 0xb8#64 ∨ x = spOf R0 + 0x158#64) m
      ((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64) (regs .x12)) :=
    ((FrameW.refl _ m).setMem (.inl rfl)).setMem (.inr rfl)
  have hfw := V.fwl_c (R0 := R0) (c := 0xb8) (by decide) (by decide) (by decide) (by decide)
  have hlc := V.lc_keep hc0 hA hp hf fun x hx => hx.elim (fun e => .inl (.inr (.inl (e ▸ hfw)))) .inr
  have e158 := V.frame_toNat (R0 := R0) (c := 0x158) (by decide)
  have eb8 := V.frame_toNat (R0 := R0) (c := 0xb8) (by decide)
  have hn : ∀ x, x = spOf R0 + 0xb8#64 ∨ x = spOf R0 + 0x158#64 → ¬ StepW env live env.stackLimit x := by
    rintro x (rfl | rfl)
    · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) (by rw [eb8]; omega)
    · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) (by rw [e158]; omega)
  have hA' := allocAt_frameW hA hf hn
  have ne : ∀ c, c < 0x5d0 → c ≠ 0xb8 → c ≠ 0x158 →
      ((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64) (regs .x12)).getMem
        (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 => by
    have ec := V.frame_toNat (R0 := R0) hc
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, e158]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, eb8]; omega))]
  have eo : lcOwn R0 ((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64) (regs .x12)) bL wb
      (regs .x13) (regs .x10).toNat = lcOwn R0 m bL wb (regs .x13) (regs .x10).toNat := by
    unfold lcOwn
    rw [ne 0x120 (by decide) (by decide) (by decide), ne 0xc0 (by decide) (by decide) (by decide)]
  have hh : HeapAt env live0 τ0 live m (lcOwn R0 m bL wb (regs .x13) (regs .x10).toNat ++ []) (gkrTop l) :=
    ⟨hp, ⟨τ, g, hA, ho, hhi⟩, ⟨τ, ⟨g, hA, ho, hhi⟩, by omega⟩⟩
  have hfr1 := V.fr_store (c := 0xb8) (by decide) (regs .x10) h.fr (regs' := regs') r2
  have htr := V.tr_store (c := 0x158) (by decide) (regs .x12) (V.heap_store (c := 0xb8) (by decide) (regs .x10) hh)
    (V.tr_store (c := 0xb8) (by decide) (regs .x10) hh h.transcript h.fr.proof) hfr1.proof
  refine ⟨⟨V.fr_store (c := 0x158) (by decide) (regs .x12) hfr1 r2, r25.trans h.slots.res,
    r27.trans h.slots.la, r26.trans h.slots.alloc.1, ⟨r21.trans h.slots.push.1, r19.trans h.slots.push.2⟩, hlc,
    by rw [MachineState.getMem_setMem_eq]; exact h.layer, ?_⟩, htr⟩
  rw [eo]
  exact ⟨hp, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, by omega⟩⟩

/-- **`Lk` after an allocation** by a callee's step (`AllocNew` of the block `⟨q, alignSize s⟩`): the cut owns the new
block, `alignSize s` spent. -/
theorem lk_alloc {bL wb : List Hole} {w : List E} {b ct : E} {L : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {regs regs' : Reg → Word} {M M' : MachineState}
    (h : Lk env l live0 R0 m0 τ0 live regs M bL wb w b ct L vs pt vp vc [] 0) {g : Rv64mc.Heap.Llff.LHeap} {τ : Nat}
    (hA : AllocAt env.alloc M g live) (hτ : τ + gkrP L pt.length ≤ τ0 + gkrTop l + 0) {sp' : Word}
    (hsp : sp'.toNat ≤ (spOf R0).toNat) (hf : FrameW (StepW env live sp') M M') {s q : Nat}
    {g' : Rv64mc.Heap.Llff.LHeap} (hN : Auto.AllocNew env g live τ s 8 q g' M') (r2 : regs' .x2 = spOf R0)
    (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27) (r26 : regs' .x26 = regs .x26)
    (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    Lk env l live0 R0 m0 τ0 (⟨q, alignSize s⟩ :: live) regs' M' bL wb w b ct L vs pt vp vc [⟨q, alignSize s⟩]
      (alignSize s) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hp : live.Perm (lcOwn R0 M bL wb vp vc ++ live0) := by
    have := h.heap.perm; rwa [List.append_nil] at this
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have ho : ∀ c ∈ lcOwn R0 M bL wb vp vc, c ∈ live := fun c hc => hp.symm.subset (List.mem_append_left _ hc)
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ (notStep_frame (by omega) hsp (by rw [V.frame_toNat hc]; omega))
  have e : lcOwn R0 M' bL wb vp vc = lcOwn R0 M bL wb vp vc := by
    unfold lcOwn; rw [kf 0x120 (by decide), kf 0xc0 (by decide)]
  refine ⟨V.fr_step h.fr hf hl hsp r2, r25.trans h.res, r27.trans h.la, r26.trans h.alloc,
    ⟨r21.trans h.push.1, r19.trans h.push.2⟩,
    lc_mono (V.lc_step h.lc hA ho hsp hf) fun c hc => List.mem_cons_of_mem _ hc,
    (kf 0x158 (by decide)).trans h.layer, ?_, ⟨τ + alignSize s, g', hN.mem, by simp, hN.top⟩,
    ⟨τ + alignSize s, ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩⟩
  rw [e, List.append_assoc, List.singleton_append]
  exact (hp.cons _).trans List.perm_middle.symm

/-- **The transcript across the layer's writes** off the sponge: a callee's stack, the other frame words, the bytes of
`ex` (among the cut's blocks `own`). -/
theorem tr_lk {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {own ex : List Hole} {t' : Model.TState}
    (hA : AllocAt env.alloc M g live) (hp : live.Perm (own ++ live0)) (hex : ∀ e ∈ ex, e ∈ own)
    (htr : TranscriptAtH env M (R0 .x12) t' bs) (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12))
    {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ FWL R0 x ∨ InB ex x) :
    TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · rcases hW x hw with ⟨h3, h4⟩ | ⟨h3, h4, -⟩ | ⟨e, he, h3, h4⟩
    · exact V.notStep_ta hl (sp' := spOf R0) (by omega) h1 h2 (.inl ⟨h3, h4⟩)
    · have := V.ta_off h1 h2; omega
    · exact off_own hp hA V.pre.2.1.2.2.1 h1 h2 e (hex e he) ⟨h3, h4⟩
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have ho := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    have h1' : (proofAddr m0 (R0 .x12)).toNat ≤ x.toNat := by omega
    rcases hW x hw with ⟨h3, h4⟩ | ⟨h3, h4, -⟩ | ⟨e, he, h3, h4⟩
    · omega
    · omega
    · exact off_own hp hA ho h1' (by omega) e (hex e he) ⟨h3, h4⟩
  · have hb0 := V.pre.2.1.1 b hb
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hl b hb0)
    rcases hW x hw with ⟨h3, h4⟩ | ⟨h3, h4, -⟩ | ⟨e, he, h3, h4⟩
    · omega
    · omega
    · exact (own_byte hp hA (hex e he) h3 h4).2.2 b hb0 ⟨by omega, by simp only [Hole.stop]; omega⟩

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
