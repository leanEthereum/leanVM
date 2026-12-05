/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep

  **What part B27's tail needs** (wave B2): `bytecode_point = [bytecode_low, slot_point].concat()` (labels 2403 to
  2414) reads two slices of heap buffers and writes only its result slot at `sp + 0x350` and the slices' records at
  `sp + 0x3c0`; every field of `Bs` but the heap survives, and the heap grows by the result's block.

  ## Main results

  * `bv_lens`: the tree values are three, the bytecode sumcheck's point four long
  * `slice_buf`: a live `Vec<E>` buffer's prefix as `ConcatSliceEC`'s slice
  * `spentTo_twelve`: part 12 of `vbbParts`
  * `Vx.bp_mk`: `Bp` after the call
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrMem
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The tree values are three and the bytecode sumcheck's point four long**; the point is `busDepth` long. -/
theorem bv_lens {B : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (B, tb)) :
    B.mid.tv.length = 3 ∧ B.slot.length = 4 ∧ B.mid.pt.length = busDepth l ∧ busDepth l < 64 := by
  unfold bvRun at h
  obtain ⟨⟨M, sh⟩, t1, h1, h⟩ := bind_some_inv h
  obtain ⟨⟨slot, claim⟩, t2, h2, h⟩ := bind_some_inv h
  obtain ⟨bv, t3, -, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, -⟩ := h
  unfold shareRun at h1
  obtain ⟨M', t4, h4, h1⟩ := bind_some_inv h1
  obtain ⟨sh', t5, -, h1⟩ := bind_some_inv h1
  simp only [StateT.run_pure] at h1
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h1
  unfold finRun at h4
  obtain ⟨⟨w, b, ct, pt, tv⟩, t6, h6, h4⟩ := bind_some_inv h4
  obtain ⟨mem, t7, -, h4⟩ := bind_some_inv h4
  obtain ⟨mf, t8, -, h4⟩ := bind_some_inv h4
  obtain ⟨bf, t9, -, h4⟩ := bind_some_inv h4
  simp only [StateT.run_pure] at h4
  obtain ⟨rfl, -⟩ := h4
  have hs := TableSumcheck.sumcheck_length h2
  simp only [List.length_replicate] at hs
  exact ⟨mem_tvlen h6, hs, mem_ptlen h6⟩

/-- **A live buffer's first elements as a slice** for a callee whose stack lies above the heap: `ConcatSliceEC`'s
`SliceEAt` body, and, when nonempty, apart from a result slot `s` on the stack and inside its block. -/
theorem slice_buf {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {a len : Word}
    {xs : List E} {n cap : Nat} (hB : BufLive live a n cap) (hn : xs.length ≤ n) (hE : EsAt M a xs)
    (hlen : len = BitVec.ofNat 64 xs.length) (hge : 0x10000000 ≤ env.alloc.bottom)
    (hle : env.alloc.top ≤ 0x78000000) {sp s : Word}
    (hs : env.stackLimit.toNat ≤ s.toNat) :
    Contracts.ESliceH env sp a len xs M ∧ (xs = [] ∨ Apart a (eB * xs.length) s vecB ∧
      OffFree env live a (eB * xs.length)) := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.length_eq_zero_iff.1 h0
    subst hx
    exact ⟨⟨hlen, ⟨by simpa using a.isLt, fun k hk => by simp at hk⟩, .inl rfl⟩, .inl rfl⟩
  rcases hB with ⟨-, h0⟩ | ⟨hin, hnc, hal⟩
  · omega
  have hc0 : cap ≠ 0 := by omega
  have hmem : (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hal' := le_alignSize (16 * cap)
  dsimp only at c1 c2
  simp only [eB, GenF.Layouts.E.byteSize, vecB, GenF.Layouts.Vec.byteSize]
  refine ⟨⟨hlen, ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩,
    .inr ⟨hal, inWindow_iff.2 (.inl ⟨by omega, by simp only [GenF.Layouts.E.byteSize]; omega⟩),
      .inl (by simp only [GenF.Layouts.E.byteSize]; omega)⟩⟩,
    .inr ⟨.inl (by omega), .inr (.inr ⟨⟨a.toNat, alignSize (16 * cap)⟩, hin _ hmem,
        Nat.le_refl _, by dsimp only; omega⟩)⟩⟩
  simp only [List.length_map] at hk
  rw [List.getElem_map]
  simpa [GenF.Layouts.E.byteSize] using hE k hk

/-- **Four stores, read back.** -/
theorem set4 {M : MachineState} {a0 a1 a2 a3 v0 v1 v2 v3 : Word} (n01 : a0 ≠ a1) (n02 : a0 ≠ a2) (n03 : a0 ≠ a3)
    (n12 : a1 ≠ a2) (n13 : a1 ≠ a3) (n23 : a2 ≠ a3) :
    ((((M.setMem a0 v0).setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem a0 = v0 ∧
      ((((M.setMem a0 v0).setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem a1 = v1 ∧
      ((((M.setMem a0 v0).setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem a2 = v2 ∧
      ((((M.setMem a0 v0).setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem a3 = v3 := by
  simp only [MachineState.getMem_setMem_ne n03, MachineState.getMem_setMem_ne n02, MachineState.getMem_setMem_ne n01,
    MachineState.getMem_setMem_ne n13, MachineState.getMem_setMem_ne n12, MachineState.getMem_setMem_ne n23,
    MachineState.getMem_setMem_eq, and_self]

/-- **Four stores, elsewhere.** -/
theorem set4_far {M : MachineState} {a0 a1 a2 a3 v0 v1 v2 v3 y : Word} (h0 : y ≠ a0) (h1 : y ≠ a1) (h2 : y ≠ a2)
    (h3 : y ≠ a3) : ((((M.setMem a0 v0).setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem y = M.getMem y := by
  rw [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1,
    MachineState.getMem_setMem_ne h0]

/-- A prefix of `EsAt`. -/
theorem esAt_take {M : MachineState} {a : Word} {xs : List E} (h : EsAt M a xs) (n : Nat) : EsAt M a (xs.take n) :=
  fun k hk => by
    simp only [List.length_take] at hk
    simpa [List.getElem_take] using h k (by omega)

/-- **Part 12 of `vbbParts`**: `bytecode_point`'s buffer. -/
theorem spentTo_twelve (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 12 = spentTo l bc 11 + allocP (GenF.Layouts.E.byteSize * (l.logBytecode + 4)) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **The call's size**: the two slices' lengths, `log_bytecode` and four, from the records at `a`. -/
theorem concat_bytes {M : MachineState} {a : Word} {lb : Nat} (hlb : lb < 2 ^ 64)
    (r8 : M.getMem (a + 8#64) = BitVec.ofNat 64 lb) (r24 : M.getMem (a + 24#64) = 4#64) :
    allocP (eB * ((List.range 2).map fun k => (M.getMem (a + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum) =
      allocP (GenF.Layouts.E.byteSize * (lb + 4)) := by
  have e : (List.range 2).map (fun k => (M.getMem (a + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat) =
      [lb, 4] := by
    show [(M.getMem (a + BitVec.ofNat 64 (sliceB * 0 + sliceLen))).toNat,
      (M.getMem (a + BitVec.ofNat 64 (sliceB * 1 + sliceLen))).toNat] = [lb, 4]
    rw [show a + BitVec.ofNat 64 (sliceB * 0 + sliceLen) = a + 8#64 from rfl,
      show a + BitVec.ofNat 64 (sliceB * 1 + sliceLen) = a + 24#64 from rfl, r8, r24, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlb]
    rfl
  rw [e]
  rfl

/-- **What labels 2403 to 2414 write**: a step's words (the call's stack, the allocator's), the result slot at
`sp + 0x350` and the slices' records at `sp + 0x3c0`. -/
def BpW (env : EnvH) (live : List Hole) (R0 : Reg → Word) (x : Word) : Prop :=
  StepW env live (spOf R0) x ∨ ((spOf R0).toNat + 0x350 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3e0)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

set_option maxHeartbeats 690000 in -- rebuilds `Bp`'s fields across the concatenation's writes
/-- **`Bp` after the concatenation**: `Bs`'s fields kept under `BpW`, the result at `sp + 0x350` owning `bufs`, the
heap grown by part 12. -/
theorem bp_mk {bL wb bp bm bk : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk B tb) {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc m g live) {M1 m1 : MachineState} {g1 g' : Rv64mc.Heap.Llff.LHeap} {τ : Nat}
    {lv' bufs : List Hole} {regs' : Reg → Word}
    (H1 : HeapAt env live0 τ0 live M1 (clOwn bL wb bp bm bk R0 m ++
      eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat) (spentTo l bc 11))
    (hA1 : AllocAt env.alloc M1 g1 live) (hτg : g1.list.hi ≤ τ) (hτ : τ ≤ τ0 + spentTo l bc 11)
    (hF : FrameW (BpW env live R0) m m1) (hA' : AllocAt env.alloc m1 g' lv')
    (hPR : PostRel live [] τ (allocP (GenF.Layouts.E.byteSize * (l.logBytecode + 4))) lv')
    (hlp : lv'.Perm (bufs ++ live))
    (hev : EVecAtH m1 (spOf R0 + 0x350#64) ((B.mid.pt.take l.logBytecode ++ B.slot).map Model.limbs) bufs)
    (hcap : m1.getMem (spOf R0 + 0x350#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (B.mid.pt.take l.logBytecode ++ B.slot).length)
    (r2 : regs' .x2 = spOf R0) (r9 : regs' .x9 = regs .x9) (r18 : regs' .x18 = regs .x18)
    (r19 : regs' .x19 = regs .x19) (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x21)
    (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x23)
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Bp env l t bs live0 R0 m0 τ0 lv' regs' m1 bc bL wb bp bm bk bufs B tb := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  obtain ⟨htv, hsl, -, -⟩ := bv_lens h.model
  have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m ++
      eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat, b ∈ live :=
    fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  have hcl : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live := fun b hb => hown b (List.mem_append_left _ hb)
  have hll : ∀ b ∈ live, b ∈ lv' := fun b hb => hlp.symm.subset (List.mem_append_right _ hb)
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have bl : ∀ {a : Word} {n cap : Nat}, BufLive live a n cap → BufLive lv' a n cap := fun hb => by
    rcases hb with h' | ⟨h1, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨fun c hc => hll c (h1 c hc), h2, h3⟩
  have kf : ∀ c, c < 0x5d0 → c + 8 ≤ 0x350 ∨ 0x3e0 ≤ c →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hw =>
    hF _ fun hx => by
      have e := V.frame_toNat (R0 := R0) hc
      rcases hx with hx | ⟨h1, h2⟩
      · exact notStep_frame (sp := spOf R0) (by omega) (Nat.le_refl _) (by omega) hx
      · omega
  have kb : ∀ b ∈ live, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → m1.getMem y = m.getMem y :=
    fun b hb y h1 h2 => hF y fun hx => by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have hlay := env.layout
      have hst := env.stat_le_stack
      simp only [Hole.stop] at h2
      rcases hx with hx | ⟨h3, h4⟩
      · exact notStep_block hA hb h1 h2 hx
      · omega
  have ag : Agr R0 live (fun c => ¬ (c + 8 ≤ 0x350 ∨ 0x3e0 ≤ c)) m m1 :=
    ⟨fun c hc hw => kf c hc (Classical.not_not.1 hw), kb⟩
  have kh : ∀ c, c + 24 ≤ 0x350 ∨ (0x3e0 ≤ c ∧ c + 24 ≤ 0x5d0) → HK m m1 (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => ag.hk (by omega) ⟨fun hw => hw (by omega), fun hw => hw (by omega), fun hw => hw (by omega)⟩
  have k10 : m1.getMem (spOf R0 + 0x10#64) = m.getMem (spOf R0 + 0x10#64) := kf 0x10 (by decide) (by decide)
  have k18 : m1.getMem (spOf R0 + 0x18#64) = m.getMem (spOf R0 + 0x18#64) := kf 0x18 (by decide) (by decide)
  have k38 : m1.getMem (spOf R0 + 0x38#64) = m.getMem (spOf R0 + 0x38#64) := kf 0x38 (by decide) (by decide)
  have k90 : m1.getMem (spOf R0 + 0x90#64) = m.getMem (spOf R0 + 0x90#64) := kf 0x90 (by decide) (by decide)
  have k98 : m1.getMem (spOf R0 + 0x98#64) = m.getMem (spOf R0 + 0x98#64) := kf 0x98 (by decide) (by decide)
  have kb0 : m1.getMem (spOf R0 + 0xb0#64) = m.getMem (spOf R0 + 0xb0#64) := kf 0xb0 (by decide) (by decide)
  have kb8 : m1.getMem (spOf R0 + 0xb8#64) = m.getMem (spOf R0 + 0xb8#64) := kf 0xb8 (by decide) (by decide)
  have kc0 : m1.getMem (spOf R0 + 0xc0#64) = m.getMem (spOf R0 + 0xc0#64) := kf 0xc0 (by decide) (by decide)
  have kf0 : m1.getMem (spOf R0 + 0xf0#64) = m.getMem (spOf R0 + 0xf0#64) := kf 0xf0 (by decide) (by decide)
  have kf8 : m1.getMem (spOf R0 + 0xf8#64) = m.getMem (spOf R0 + 0xf8#64) := kf 0xf8 (by decide) (by decide)
  have k100 : m1.getMem (spOf R0 + 0x100#64) = m.getMem (spOf R0 + 0x100#64) := kf 0x100 (by decide) (by decide)
  have k108 : m1.getMem (spOf R0 + 0x108#64) = m.getMem (spOf R0 + 0x108#64) := kf 0x108 (by decide) (by decide)
  have k128 : m1.getMem (spOf R0 + 0x128#64) = m.getMem (spOf R0 + 0x128#64) := kf 0x128 (by decide) (by decide)
  have k130 : m1.getMem (spOf R0 + 0x130#64) = m.getMem (spOf R0 + 0x130#64) := kf 0x130 (by decide) (by decide)
  have k140 : m1.getMem (spOf R0 + 0x140#64) = m.getMem (spOf R0 + 0x140#64) := kf 0x140 (by decide) (by decide)
  have k150 : m1.getMem (spOf R0 + 0x150#64) = m.getMem (spOf R0 + 0x150#64) := kf 0x150 (by decide) (by decide)
  have k160 : m1.getMem (spOf R0 + 0x160#64) = m.getMem (spOf R0 + 0x160#64) := kf 0x160 (by decide) (by decide)
  have k1e8 : m1.getMem (spOf R0 + 0x1e8#64) = m.getMem (spOf R0 + 0x1e8#64) := kf 0x1e8 (by decide) (by decide)
  have k1f0 : m1.getMem (spOf R0 + 0x1f0#64) = m.getMem (spOf R0 + 0x1f0#64) := kf 0x1f0 (by decide) (by decide)
  have k1f8 : m1.getMem (spOf R0 + 0x1f8#64) = m.getMem (spOf R0 + 0x1f8#64) := kf 0x1f8 (by decide) (by decide)
  have k2d8 : m1.getMem (spOf R0 + 0x2d8#64) = m.getMem (spOf R0 + 0x2d8#64) := kf 0x2d8 (by decide) (by decide)
  have k2f0 : m1.getMem (spOf R0 + 0x2f0#64) = m.getMem (spOf R0 + 0x2f0#64) := kf 0x2f0 (by decide) (by decide)
  have k308 : m1.getMem (spOf R0 + 0x308#64) = m.getMem (spOf R0 + 0x308#64) := kf 0x308 (by decide) (by decide)
  have k320 : m1.getMem (spOf R0 + 0x320#64) = m.getMem (spOf R0 + 0x320#64) := kf 0x320 (by decide) (by decide)
  have k328 : m1.getMem (spOf R0 + 0x328#64) = m.getMem (spOf R0 + 0x328#64) := kf 0x328 (by decide) (by decide)
  have k330 : m1.getMem (spOf R0 + 0x330#64) = m.getMem (spOf R0 + 0x330#64) := kf 0x330 (by decide) (by decide)
  have k338 : m1.getMem (spOf R0 + 0x338#64) = m.getMem (spOf R0 + 0x338#64) := kf 0x338 (by decide) (by decide)
  have k340 : m1.getMem (spOf R0 + 0x340#64) = m.getMem (spOf R0 + 0x340#64) := kf 0x340 (by decide) (by decide)
  have k348 : m1.getMem (spOf R0 + 0x348#64) = m.getMem (spOf R0 + 0x348#64) := kf 0x348 (by decide) (by decide)
  have hd := h.hd
  obtain ⟨hWt, ⟨hp1, hp2⟩, ⟨hv1, hv2⟩⟩ := h.kept
  obtain ⟨hm1, hm2⟩ := h.memory
  obtain ⟨hc1, hc2, hc3⟩ := h.claims
  obtain ⟨hs1, hs2, hs3⟩ := h.slot_point
  obtain ⟨hLa', hWt'⟩ := V.lw_keep (M := m) (M' := m1)
    (fun x h1 h2 => hF x fun hx => by
      rcases hx with hx | ⟨h3, h4⟩
      · exact notStep_frame (sp := spOf R0) (by omega) (Nat.le_refl _) (by omega) hx
      · omega)
    (fun b hb x h1 h2 => kb b (hcl b (by unfold clOwn; simp only [List.mem_append] at hb ⊢; tauto)) x h1 h2)
    h.layouts hWt
  have hH := HeapAt.callP H1 ⟨g1, hA1, by simp, hτg⟩ hτ hA' hPR hlp
  rw [← spentTo_twelve] at hH
  have eo : bpOwn bL wb bp bm bk bufs R0 m1 = clOwn bL wb bp bm bk R0 m ++
      eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat ++ bufs := by
    unfold bpOwn clOwn vcapOf; rw [k140, kc0, kb8, kb0]
  have hW1 : ∀ x, BpW env live R0 x → StepW env live (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hx with hx | ⟨h1, h2⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  refine ⟨V.fr_keep h.fr hF (fun x hx => (hW1 x hx).imp_right .inl) hl0 (Nat.le_refl _) r2,
    ⟨k160.trans hd.ta, k10.trans hd.res, r21.trans hd.la, ⟨r26.trans hd.alloc.1, k150.trans hd.alloc.2⟩,
      k130.trans hd.lm, k128.trans hd.lb, by rw [kf8, k100]; exact hd.beta⟩,
    ⟨hWt', ⟨evec_keep hp1 (kh 0x2d8 (by decide)) (fun b hb => kb b (hcl b (by unfold clOwn; simp [hb]))),
      k2d8.trans hp2⟩, ?_, ?_⟩,
    ⟨evec_keep hm1 (kh 0x2f0 (by decide)) (fun b hb => kb b (hcl b (by unfold clOwn; simp [hb]))), k2f0.trans hm2⟩,
    ⟨claims_keep hc1 (kh 0x308 (by decide)) (fun b hb => kb b (hcl b (by unfold clOwn; simp [hb]))), k308.trans hc2,
      fun b hb => hll b (hc3 b hb)⟩,
    ⟨by rw [r23, k1e8]; exact h.fin.mf, by rw [k1f0, k1f8]; exact h.fin.bf⟩,
    ⟨by rw [k320, k328]; exact h.share.mi, by rw [k330, k338]; exact h.share.bi,
      by rw [k340, k348]; exact h.share.share⟩,
    ⟨kb0.trans hs1, by rw [kb8]; exact bl hs2, ?_⟩,
    ⟨hev, by have := hcap; simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at this; exact this⟩,
    by rw [r19, r18]; exact h.sc_claim, by rw [r27, r25]; exact h.bv, r9.trans h.slot_len, r20.trans h.tr,
    r24.trans r23.symm, by rw [k18, k38, k98, k108, k90, r22]; exact h.blocks, kf0.trans h.values_len, hLa',
    by rw [eo]; exact hH, V.tr_keep h.transcript h.fr.proof hA hF hW1 hl0 (Nat.le_refl _), h.model, h.pt_mem,
    h.pt_bc, h.mem_len⟩
  · unfold vcapOf; rw [k140, kc0]; exact bl hv1
  · rw [k140]
    exact bufLive_esAt hA hv1 (by omega) hv2 fun b hb => kb b (hcl b (by unfold clOwn vcapOf; simp [hb]))
  · rw [kb8]
    exact bufLive_esAt hA hs2 (by omega) hs3 fun b hb => kb b (hown b (by rw [hs1]; simp [hb]))

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
