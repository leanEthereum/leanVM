/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkKeep

  **What the block loop and the side loop's tail keep** (wave B2, parts B33 to B37): each piece of the loop cuts kept
  by a memory that agrees with the cut's off the frame words the loop writes (`Wk`: the block's scratch from `0x180`
  to `0x200`, the call slots from `0x520`, `known` at `0x100`, `0x108`, the totals' header) and on the blocks in use.
  The weights are kept through where they lie (`RecordAt.wloc`, `LoopAt.sw_loc`): the buffer `Rest` owns on sides `0`
  and `1`, static data on side `2`.

  ## Main definitions

  * `Wk`, `Wb`: the frame words the loops write (`Wb` without `known`)

  ## Main results

  * `esAt_blk`: elements inside a buffer in use, kept
  * `sd_keep`, `recs_keep2`, `forms_keep2`, `loopAt_keep`, `wts_keep`, `loopOwn_congr`: the pieces kept
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR5
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkLoop

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **The frame words the block loop and the side loop's tail write**: the block's scratch, the call slots, `known`,
the totals' header. -/
def Wk (c : Nat) : Prop :=
  (0x180 ≤ c ∧ c < 0x200) ∨ 0x520 ≤ c ∨ c = 0x100 ∨ c = 0x108 ∨ (0x390 ≤ c ∧ c < 0x3a8)

/-- **The frame words the block loop writes**: the block's scratch and the call slots. -/
def Wb (c : Nat) : Prop := (0x180 ≤ c ∧ c < 0x200) ∨ 0x520 ≤ c

instance : DecidablePred Wk := fun _ => by unfold Wk; infer_instance

instance : DecidablePred Wb := fun _ => by unfold Wb; infer_instance

theorem Wb.wk {c : Nat} (h : Wb c) : Wk c := h.elim .inl fun h => .inr (.inl h)

section

variable {R0 : Reg → Word} {lv : List Hole} {wr : Nat → Prop} {m M' : MachineState}

/-- A frame word outside `Wk`, kept. -/
theorem agr_wk (ag : Agr R0 lv wr m M') (hw : ∀ c, wr c → Wk c) {c : Nat} (hc : c < 0x5d0) (hn : ¬ Wk c) :
    M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
  ag.word hc fun h => hn (hw c h)

/-- **Elements inside a buffer in use**, kept by a memory agreeing on its block. -/
theorem esAt_blk {env : EnvH} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g lv) {ptr : Word}
    {es : List E} {cap : Nat} (hin : ∀ b ∈ eBuf ptr cap, b ∈ lv) (hn : es.length ≤ cap) (he : EsAt m ptr es)
    (hb : BKs m M' (eBuf ptr cap)) : EsAt M' ptr es := by
  by_cases hc : cap = 0
  · intro k hk; omega
  have eB : eBuf ptr cap = [⟨ptr.toNat, alignSize (16 * cap)⟩] := by simp [eBuf, vBuf, hc]
  rw [eB] at hin hb
  obtain ⟨-, c2, -⟩ := allocAt_block hA (hin _ (List.mem_singleton_self _))
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hal := le_alignSize (16 * cap)
  simp only at c2
  refine esAt_keep' he (by omega) fun y h1 h2 => hb _ (List.mem_singleton_self _) y h1 ?_
  simp only [Hole.stop]; omega

/-- **The side loop's head words**, kept. -/
theorem sd_keep {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {regs regs' : Reg → Word}
    (h : SideHd env R0 m0 regs m l) (ag : Agr R0 lv wr m M') (hw : ∀ c, wr c → Wk c)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) : SideHd env R0 m0 regs' M' l :=
  ⟨(agr_wk ag hw (c := 0x10) (by decide) (by decide)).trans h.res, ⟨r26.trans h.alloc.1, r27.trans h.alloc.2⟩,
    ⟨(agr_wk ag hw (c := 0x128) (by decide) (by decide)).trans h.tables.1,
      (agr_wk ag hw (c := 0x130) (by decide) (by decide)).trans h.tables.2⟩,
    ⟨(agr_wk ag hw (c := 0x68) (by decide) (by decide)).trans h.alloc_slots.1,
      (agr_wk ag hw (c := 0x150) (by decide) (by decide)).trans h.alloc_slots.2⟩⟩

/-- **The records from `k0` on**, kept by an agreeing memory that keeps their weights. -/
theorem recs_keep2 {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {w : List E} {b : E} {fp0 fp1 : List E}
    {k0 : Nat} {bfs : List (List Hole)} (h : RecordsAt env l R0 m0 m w b fp0 fp1 k0 bfs) (ag : Agr R0 lv wr m M')
    (hw : ∀ c, wr c → Wk c) (hb : ∀ x ∈ bfs.flatten, x ∈ lv)
    (hws : ∀ i, k0 ≤ i → i < 3 → EsAt M' (m.getMem (recA R0 i + 48#64)) (sideArgs l w b fp0 fp1 i).2.2.2.1) :
    RecordsAt env l R0 m0 M' w b fp0 fp1 k0 bfs := by
  obtain ⟨h3, hl, hr⟩ := h
  refine ⟨(agr_wk ag hw (c := 0x3c8) (by decide) (by decide)).trans h3, hl, fun i hi => ?_⟩
  have hk : k0 + i < 3 := by omega
  have nw : ∀ o, o < 80 → ¬ Wk (0x3d0 + 80 * (k0 + i) + o) := fun o ho => by unfold Wk; omega
  have wo : ∀ o, o + 8 ≤ 80 → M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * (k0 + i)) + BitVec.ofNat 64 o) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * (k0 + i)) + BitVec.ofNat 64 o) := fun o ho => by
    rw [ofNat_add2]; exact agr_wk ag hw (by omega) (nw o (by omega))
  obtain ⟨hv, h0, h24, h32, h40, h56, -, hsb, hl01, hl2⟩ := hr i hi
  have hbi : ∀ x ∈ bfs[i], x ∈ lv := fun x hx => hb x (List.mem_flatten.2 ⟨_, List.getElem_mem _, hx⟩)
  refine ⟨evec_keep hv (ag.hk (by omega) ⟨fun h => nw 0 (by omega) (hw _ h), fun h => nw 8 (by omega) (hw _ h),
      fun h => nw 16 (by omega) (hw _ h)⟩) (ag.blk hbi), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hi2 => ?_, fun hi2 => ?_⟩
  · exact (agr_wk ag hw (by omega) (by simpa using nw 0 (by omega))).trans h0
  · exact (wo 24 (by omega)).trans h24
  · exact (wo 32 (by omega)).trans h32
  · exact (wo 40 (by omega)).trans h40
  · exact (wo 56 (by omega)).trans h56
  · rw [wo 48 (by omega)]; exact hws _ (by omega) hk
  · rw [wo 64 (by omega), wo 72 (by omega)]; exact hsb
  · rw [wo 48 (by omega), hl01 hi2]; exact (agr_wk ag hw (c := 0x2c8) (by decide) (by decide)).symm
  · rw [wo 48 (by omega)]; exact hl2 hi2

/-- **The weights through where they lie**: records `0` and `1` (and the loop's weights on sides `0`, `1`) point at
the weights' buffer at `sp + 0x2c8`, which `Rest` owns; side `2`'s weights are static data. -/
theorem wts_keep {l : Model.LayoutRust} {lv' : List Hole} {wb bp bm bk bb : List Hole} {B : Bcv} {fp0 fp1 : List E}
    {i : Nat} {a : Word} (hR : Rest l R0 lv' M' wb bp bm bk bb B) (h01 : i < 2 → a = M'.getMem (spOf R0 + 0x2c8#64))
    {env : EnvH} (h2 : i = 2 → ∀ M, env.Static M → EsAt M a (sideArgs l B.mid.w B.mid.b fp0 fp1 i).2.2.2.1)
    (hst : env.Static M') (hi : i < 3) : EsAt M' a (sideArgs l B.mid.w B.mid.b fp0 fp1 i).2.2.2.1 := by
  rcases (by omega : i < 2 ∨ i = 2) with hi' | rfl
  · have hE := evec_esAt hR.kept.weights.1
    rw [BitVec.add_assoc, show (0x2c0#64 : Word) + 8#64 = 0x2c8#64 from rfl] at hE
    rw [h01 hi']
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact hE
  · exact h2 rfl M' hst

/-- **The forms**, kept by an agreeing memory. -/
theorem forms_keep2 {l : Model.LayoutRust} {lv' : List Hole} {fs : List (List Form)} {caps : List (List Nat)}
    {bfm : List Hole} (h : FormsAt l R0 lv m fs caps bfm) (ag : Agr R0 lv' wr m M') (hw : ∀ c, wr c → Wk c)
    (hb : ∀ x ∈ bfm, x ∈ lv') (hl : caps.length ≤ fs.length)
    (hl2 : ∀ i (hi : i < caps.length) (hi' : i < fs.length), caps[i].length ≤ fs[i].length) :
    FormsAt l R0 lv' M' fs caps bfm := by
  refine ⟨⟨formVecs_keep h.forms.1 (ag.hk (by decide) ⟨fun h => (by decide : ¬ Wk 0x3a8) (hw _ h),
    fun h => (by decide : ¬ Wk 0x3b0) (hw _ h), fun h => (by decide : ¬ Wk 0x3b8) (hw _ h)⟩) (ag.blk hb), hb,
    (agr_wk ag hw (c := 0x3a8) (by decide) (by decide)).trans h.forms.2.2⟩, ?_⟩
  exact B31.b31_capsKeep h.forms.1 h.caps hl hl2
    (by rw [BitVec.add_assoc]; exact agr_wk ag hw (c := 0x3b0) (by decide) (by decide)) (ag.blk hb)

/-- The forms' shape for `forms_keep2`, from both being `n` rows of three. -/
theorem shp_caps {n : Nat} {fs : List (List Form)} {caps : List (List Nat)} (hf : Shp n fs) (hc : Shp n caps) :
    caps.length ≤ fs.length ∧ ∀ i (hi : i < caps.length) (hi' : i < fs.length), caps[i].length ≤ fs[i].length :=
  ⟨by rw [hf.1, hc.1], fun i hi hi' => by rw [hf.2 i hi', hc.2 i hi]⟩

/-- **The block loop's words**, kept by a memory agreeing off `Wb`, with the selectors' buffers among the blocks
agreed on and the loop's weights in the new memory. -/
theorem loopAt_keep {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {k n : Nat} {S : SideVals}
    {sw : List E} {sb : E} {g : Rv64mc.Heap.Llff.LHeap} (h : LoopAt env R0 m0 m l k n S sw sb)
    (hA : AllocAt env.alloc m g lv) (ag : Agr R0 lv wr m M') (hw : ∀ c, wr c → Wb c) (hk : k < 3)
    (hf : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat, x ∈ lv)
    (ht : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat, x ∈ lv)
    (hsw : EsAt M' (m.getMem (spOf R0 + 0x118#64) - 8#64) sw) : LoopAt env R0 m0 M' l k n S sw sb := by
  have hw' : ∀ c, wr c → Wk c := fun c h => (hw c h).wk
  have w : ∀ c, c < 0x5d0 → ¬ Wb c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => ag.word h1 fun h => h2 (hw c h)
  have r0 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) := w _ (by omega) (by unfold Wb; omega)
  have r8 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add2]; exact w _ (by omega) (by unfold Wb; omega)
  obtain ⟨⟨f1, f2⟩, ⟨t1, t2⟩, fc, tc, kn, sbt, ⟨sl1, sl2⟩, ⟨s1, -⟩, ⟨w1, w2, w3, w4, w5, w6⟩, ⟨p1, p2⟩, se⟩ := h
  have e118 := w 0x118 (by decide) (by decide)
  refine ⟨⟨(w 0xe8 (by decide) (by decide)).trans f1, f2.imp_right fun he => ?_⟩,
    ⟨(w 0xc8 (by decide) (by decide)).trans t1, t2.imp_right fun he => ?_⟩, ?_, ?_, ?_, ?_, ⟨fun hk2 => ?_,
      fun hk2 => ?_⟩, ⟨(w 0x120 (by decide) (by decide)).trans s1, ?_⟩, ⟨(w 0x148 (by decide) (by decide)).trans w1,
      (w 0x138 (by decide) (by decide)).trans w2, ?_, (w 0x160 (by decide) (by decide)).trans w4,
      (w 0x168 (by decide) (by decide)).trans w5, (w 0x170 (by decide) (by decide)).trans w6⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [w 0xf8 (by decide) (by decide)]; exact esAt_blk hA hf fc he (ag.blk hf)
  · rw [w 0x178 (by decide) (by decide)]; exact esAt_blk hA ht tc he (ag.blk ht)
  · rw [w 0x4d8 (by decide) (by decide)]; exact fc
  · rw [w 0x4f0 (by decide) (by decide)]; exact tc
  · rw [w 0x108 (by decide) (by decide), w 0x100 (by decide) (by decide)]; exact kn
  · rw [w 0x4c8 (by decide) (by decide), w 0x4d0 (by decide) (by decide)]; exact sbt
  · rw [e118, w 0x2c8 (by decide) (by decide)]; exact sl1 hk2
  · rw [e118]; exact sl2 hk2
  · rw [e118]; exact hsw
  · rw [w 0x158 (by decide) (by decide), w 0x3b0 (by decide) (by decide)]; exact w3
  · rw [w 0xd8 (by decide) (by decide), r8]; exact p1
  · rw [w 0xe0 (by decide) (by decide), r0]; exact p2
  · rw [w 0x110 (by decide) (by decide), w 0x120 (by decide) (by decide)]; exact se

/-- **The block loop's own blocks** depend on memory only through these frame words. -/
theorem loopOwn_congr {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} {k : Nat}
    (h : ∀ c ∈ [0x140, 0xc0, 0xb8, 0xb0, 0xf8, 0x4d8, 0x178, 0x4f0, 0xd0, 0x508, 0x3d0 + 80 * k, 0x3d0 + 80 * k + 8],
      M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) :
    loopOwn bL wb bp bm bk bb bfs bfm bt k R0 M' = loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m := by
  dsimp only [loopOwn]
  rw [sideOwn_congr fun c hc => h c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; omega),
    show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add2, h _ (by simp), h _ (by simp), h 0xf8 (by simp),
    h 0x4d8 (by simp), h 0x178 (by simp), h 0x4f0 (by simp), h 0xd0 (by simp), h 0x508 (by simp)]

/-- **Where records `k0` to `2`'s weights lie**, from `RecordsAt`. -/
theorem recs_wloc {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {w : List E} {b : E} {fp0 fp1 : List E}
    {k0 : Nat} {bfs : List (List Hole)} (h : RecordsAt env l R0 m0 m w b fp0 fp1 k0 bfs) {i : Nat} (hki : k0 ≤ i)
    (hi : i < 3) : (i < 2 → m.getMem (recA R0 i + 48#64) = m.getMem (spOf R0 + 0x2c8#64)) ∧
      (i = 2 → ∀ M, env.Static M → EsAt M (m.getMem (recA R0 i + 48#64)) (sideArgs l w b fp0 fp1 i).2.2.2.1) := by
  have hR := h.2.2 (i - k0) (by rw [h.2.1]; omega)
  rw [show k0 + (i - k0) = i by omega] at hR
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := hR
  exact ⟨h1, fun h => (h2 h).2.2⟩

/-- **The records from `k0` on, kept** by an agreeing memory that keeps `Rest` and the static data. -/
theorem recs_keep3 {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {B : Bcv} {fp0 fp1 : List E}
    {k0 : Nat} {bfs : List (List Hole)} {lv' : List Hole} {wb bp bm bk bb : List Hole}
    (h : RecordsAt env l R0 m0 m B.mid.w B.mid.b fp0 fp1 k0 bfs) (ag : Agr R0 lv wr m M') (hw : ∀ c, wr c → Wk c)
    (hb : ∀ x ∈ bfs.flatten, x ∈ lv) (hR : Rest l R0 lv' M' wb bp bm bk bb B) (hst : env.Static M') :
    RecordsAt env l R0 m0 M' B.mid.w B.mid.b fp0 fp1 k0 bfs :=
  recs_keep2 h ag hw hb fun i hki hi => wts_keep hR (fun h2 => ((recs_wloc h hki hi).1 h2).trans
    (agr_wk ag hw (c := 0x2c8) (by decide) (by decide)).symm) (recs_wloc h hki hi).2 hst hi

/-- `Rest`'s blocks among the block loop's. -/
theorem sideOwn_sub_loopOwn {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} {k : Nat} :
    ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m, x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m := by
  intro x hx
  simp only [loopOwn, List.mem_append]
  exact .inl (.inl (.inl (.inl hx)))

/-- The selectors' and the shifted fingerprints' buffers among the block loop's. -/
theorem loopOwn_bufs {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} {k : Nat} :
    (∀ x ∈ eBuf (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64))
      (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))).toNat, x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m) ∧
    (∀ x ∈ eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat,
      x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m) ∧
    (∀ x ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat,
      x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m) ∧
    (∀ x ∈ eBuf (m.getMem (spOf R0 + 0xd0#64)) (m.getMem (spOf R0 + 0x508#64)).toNat,
      x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [loopOwn, List.mem_append]
  · exact .inl (.inl (.inl (.inr hx)))
  · exact .inl (.inl (.inr hx))
  · exact .inl (.inr hx)
  · exact .inr hx

theorem sideOwn_parts {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} :
    (∀ x ∈ restOwn wb bp bm bk bb R0 m, x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m) ∧
    (∀ x ∈ bL, x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m) ∧
    (∀ x ∈ bfs.flatten, x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m) ∧
    (∀ x ∈ bfm, x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m) ∧
    (∀ x ∈ bt, x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m) := by
  refine ⟨restOwn_sub, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp [sideOwn, bpOwn, clOwn, hx]

end

section

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Link}
  {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {l : Model.LayoutRust}
  {bc : Model.BytecodeRust} {t : Model.TState} {bs bl bbs live0 : List Hole} {τ0 : Nat} {R0 : Reg → Word}
  {m0 : MachineState}

/-- **The layouts, kept** by a memory agreeing off `Wk` and on their blocks. -/
theorem Vx.layouts_keep2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv : List Hole}
    {wr : Nat → Prop} {m M' : MachineState} {bL : List Hole} (h : LayoutsAt l (spOf R0) m bL)
    (ag : Agr R0 lv wr m M') (hw : ∀ c, wr c → Wk c) (hb : ∀ x ∈ bL, x ∈ lv) : LayoutsAt l (spOf R0) M' bL := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  refine h.keep (by omega) fun x hx => ?_
  rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = x.toNat - (spOf R0).toNat := ⟨_, rfl⟩
    have e : x = spOf R0 + BitVec.ofNat 64 c := by
      apply BitVec.eq_of_toNat_eq
      rw [V.frame_toNat (by omega)]; omega
    rw [e]
    exact agr_wk ag hw (by omega) (by unfold Wk; omega)
  · exact ag.2 b (hb b hb') x h1 (by simpa [Hole.stop] using h2)

end

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
