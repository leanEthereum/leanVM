/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinCall

  **Part B24 of `verify_bus_balance`, its first run** (wave B2), labels 2121 to 2138 with the `Err` tail 2197 to
  2201: from `Mem`, the point's length checked against `log_memory` and `log_bytecode` (never short: the point has
  `busDepth l` coordinates, at least both, so the edges to 3538 and 3544 are refuted), the tree values' pointer and
  length spilled, and `memory = next_scalars(2)`: its `Ok` to `N1` at 2139, its `Err` (the stream exhausted) written
  into the slot and to `E78` at 2378.

  ## Main definitions

  * `RgK`: the registers `Mem` keeps
  * `N1`: the cut at label 2139
  * `E78`: the `Err` cut at label 2378 (`EZ` owning the tree values and the point)

  ## Main results

  * `HeapAt.callP`, `spentTo_mono`, `spentTo_five`
  * `Vx.gh_init`, `Vx.n1_mk`, `Vx.e78_mk`
  * `q1`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinBase
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Children

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`HeapAt` after an allocating call**, its new blocks `new` up to order. -/
theorem HeapAt.callP {live own live' new : List Hole} {spent D τ : Nat} {g' : Rv64mc.Heap.Llff.LHeap}
    {M M' : MachineState} (h : HeapAt env live0 τ0 live M own spent) (hpre : HeapPre env.alloc live [] τ M)
    (hτ : τ ≤ τ0 + spent) (hA' : AllocAt env.alloc M' g' live') (hr : PostRel live [] τ D live')
    (hl : live'.Perm (new ++ live)) : HeapAt env live0 τ0 live' M' (own ++ new) (spent + D) := by
  obtain ⟨g, hA, -, hhi⟩ := hpre
  have hg : g'.list.hi ≤ τ + D := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA'.1.1
    have e3 := hA'.1.2.1
    by_cases ht : τ + D ≤ env.alloc.top
    · refine hA'.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · exact hr.2 b hb hbl
    · have := hA'.1.2.2.1.hi_le_top; omega
  have hp : live'.Perm (own ++ new ++ live0) := by
    refine hl.trans ((h.perm.append_left new).trans ?_)
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
  exact ⟨hp, ⟨τ + D, g', hA', by simp, hg⟩, ⟨τ + D, ⟨g', hA', by simp, hg⟩, by omega⟩⟩

/-- **`spentTo`'s prefixes grow.** -/
theorem spentTo_mono (l : Model.LayoutRust) (bc : Model.BytecodeRust) {j k : Nat} (h : j ≤ k) :
    spentTo l bc j ≤ spentTo l bc k := by
  unfold spentTo
  have e : (vbbParts l bc).take j = ((vbbParts l bc).take k).take j := by rw [List.take_take, Nat.min_eq_left h]
  rw [e]
  exact take_sum_le _ _

/-- **Every prefix of `spentTo` within `vbbP`.** -/
theorem spentTo_le (l : Model.LayoutRust) (bc : Model.BytecodeRust) {k : Nat} (h : k ≤ 20) :
    spentTo l bc k ≤ vbbP l bc :=
  (spentTo_mono l bc h).trans (spentTo_twenty l bc)

/-- **`memory`'s charge** is the fifth part. -/
theorem spentTo_five (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 5 = spentTo l bc 4 + collectP 2 := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- `collectCap 2`, `memory`'s capacity. -/
theorem collect_two : collectCap 2 = 4 := by decide

/-- **`next_scalars(2)`'s `none` is the rest's.** -/
theorem rest_ns {w : List E} {b : E} {pt tv : List E} {tm : Model.TState}
    (h : (Model.TM.nextScalars 2).run tm = none) : (vbbRest l bc w b pt tv).run tm = none := by
  dsimp only [vbbRest]
  exact bind_none h

/-- **No panic where `next_scalars(2)` returns `none`**: the point is long enough and no ground challenge waits. -/
theorem tail_ns {w : List E} {b : E} {pt tv : List E} {tm : Model.TState} (h : vbbTail l bc w b (tv, pt) tm)
    (hg : Ground0 tm) (hm : l.logMemory ≤ pt.length) (hb : l.logBytecode ≤ pt.length)
    (hn : (Model.TM.nextScalars 2).run tm = none) : False := by
  dsimp only [vbbTail] at h
  rcases h with h | h | h | ⟨_, _, h, -⟩
  · omega
  · omega
  · exact not_nextScalarsFail hg h
  · rw [hn] at h; cases h

/-- **The registers `Mem` keeps** through parts B24 and B25. -/
structure RgK (regs regsV : Reg → Word) : Prop where
  x18 : regs .x18 = regsV .x18
  x19 : regs .x19 = regsV .x19
  x20 : regs .x20 = regsV .x20
  x21 : regs .x21 = regsV .x21
  x22 : regs .x22 = regsV .x22
  x24 : regs .x24 = regsV .x24
  x25 : regs .x25 = regsV .x25
  x26 : regs .x26 = regsV .x26
  x27 : regs .x27 = regsV .x27

/-- **`N1`, label 2139**: `memory = next_scalars(2)` returned `Ok` into `sp + 0x3c0` (owning `bm`, capacity `4`), its
three header words in `x12`, `x10`, `x11`, at `t1`; `Mem` the ghost. -/
structure N1 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp : List Hole) (w : List E) (b ct : E) (pt tv : List E) (tm : Model.TState)
    (liveV : List Hole) (regsV : Reg → Word) (mV : MachineState) (bm : List Hole) (mem : List E)
    (t1 : Model.TState) : Prop where
  gh : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV m
  fr : Fr env live0 R0 m0 regs m
  rg : RgK regs regsV
  x9 : regs .x9 = R0 .x12
  res : EVecAtH m (spOf R0 + 0x3c0#64) (mem.map Model.limbs) bm ∧ m.getMem (spOf R0 + 0x3c0#64) = 4#64
  words : regs .x12 = m.getMem (spOf R0 + 0x3c0#64) ∧ regs .x10 = m.getMem (spOf R0 + 0x3c8#64) ∧
    regs .x11 = m.getMem (spOf R0 + 0x3d0#64)
  heap : HeapAt env live0 τ0 live m (own24 bL wb bp regsV ++ bm) (spentTo l bc 5)
  transcript : TranscriptAtH env m (R0 .x12) t1 bs
  model : (Model.TM.nextScalars 2).run tm = some (mem, t1)

/-- **`E78`, label 2378**: an `Err` in the slot, the tree values (`sp + 0x140`, capacity `x18`) and the point still
to free. -/
abbrev E78 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop :=
  EZ env l t live0 R0 m0 τ0 live regs m bc bL wb w
    (eBuf (m.getMem (spOf R0 + 0x140#64)) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Gh` after labels 2124 and 2125**, from `Mem`. -/
theorem gh_init {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : Mem env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm) :
    Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm live regs m
      ((m.setMem (spOf R0 + 0xf0#64) (regs .x11)).setMem (spOf R0 + 0x140#64) (regs .x23)) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e0 := V.frame_toNat (R0 := R0) (c := 0xf0) (by decide)
  have e1 := V.frame_toNat (R0 := R0) (c := 0x140) (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  rw [show (0x140#64 : Word) = BitVec.ofNat 64 0x140 from rfl, show (0xf0#64 : Word) = BitVec.ofNat 64 0xf0 from rfl]
  refine ⟨h, fun c hc => ?_, fun x h1 h2 => ?_, fun e he y h1 h2 => ?_, MachineState.getMem_setMem_eq, ?_⟩
  · have hc' : c < 0x5d0 ∧ c ≠ 0xf0 ∧ c ≠ 0x140 := by
      simp only [s24, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [V.fw_ne (by decide) hc'.1 hc'.2.2, V.fw_ne (by decide) hc'.1 hc'.2.1]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _ he))
    rw [V.fw_heap (by decide) _ (by omega), V.fw_heap (by decide) _ (by omega)]
  · rw [V.fw_ne (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq, h.values.1]

/-- **`Gh` at a memory equal on the frame below `sp + 0x2f0` and on `Mem`'s blocks.** -/
theorem gh_eq {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV M M' : MachineState}
    (h : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M)
    (hfr : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x2f0 → M'.getMem y = M.getMem y)
    (hb : ∀ e ∈ own24 bL wb bp regsV, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      M'.getMem y = M.getMem y) :
    Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M' := by
  have hk : ∀ c, c + 8 ≤ 0x2f0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hfr _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)
  refine ⟨h.mem, fun c hc => (hk c ?_).trans (h.ks c hc), fun x h1 h2 => (hfr x (by omega) (by omega)).trans
    (h.kr x h1 h2), fun e he y h1 h2 => (hb e he y h1 h2).trans (h.kb e he y h1 h2),
    (hk 0x140 (by decide)).trans h.v140, (hk 0xf0 (by decide)).trans h.vf0⟩
  simp only [s24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A write of a call writing `ScOut`'s words** (a step's, the slot at `sp + 0x3c0`, the transcript) is one the
parts may make. -/
theorem off24_sc {lv own own' : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g lv) (hp : lv.Perm (own ++ live0)) (ho : ∀ e ∈ own', e ∈ own) {x : Word}
    (hw : MayWriteH env.stackLimit env.alloc lv [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)) x) : Off24 R0 own' x := by
  have hs := V.sp_toNat
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  refine ⟨?_, fun e he hm => V.sc_nb hA hp f3c0 (ho e he) hm.1 hm.2 hw⟩
  by_cases h1 : x.toNat < (spOf R0).toNat
  · exact .inl h1
  by_cases h2 : (spOf R0).toNat + 0x2f0 ≤ x.toNat
  · exact .inr h2
  exact absurd hw (V.sc_nf f3c0 (Nat.le_refl _) (by omega) (by omega) (by omega))

/-- **`N1` after `next_scalars(2)`'s `Ok`.** -/
theorem n1_mk {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {M1 m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap} {τ : Nat} {lv' bufs : List Hole} {mem : List E}
    {t1 : Model.TState} {regs' : Reg → Word}
    (hG : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm live regs m M1)
    (F1 : Fr env live0 R0 m0 regs M1) (H1 : HeapAt env live0 τ0 live M1 (own24 bL wb bp regs) (spentTo l bc 4))
    (hA : AllocAt env.alloc M1 g live) (hτg : g.list.hi ≤ τ) (hτ : τ ≤ τ0 + spentTo l bc 4)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M1 m1)
    (hA' : AllocAt env.alloc m1 g' lv') (hPR : PostRel live [] τ (collectP 2) lv') (hlp : lv'.Perm (bufs ++ live))
    (hev : EVecAtH m1 (spOf R0 + 0x3c0#64) (mem.map Model.limbs) bufs)
    (hcap : m1.getMem (spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 2))
    (htr : TranscriptAtH env m1 (R0 .x12) t1 bs) (hpr : proofAddr m1 (R0 .x12) = proofAddr M1 (R0 .x12))
    (hns : (Model.TM.nextScalars 2).run tm = some (mem, t1)) (r2 : regs' .x2 = spOf R0) (rk : RgK regs' regs)
    (r9 : regs' .x9 = R0 .x12) (w12 : regs' .x12 = m1.getMem (spOf R0 + 0x3c0#64))
    (w10 : regs' .x10 = m1.getMem (spOf R0 + 0x3c8#64)) (w11 : regs' .x11 = m1.getMem (spOf R0 + 0x3d0#64)) :
    N1 env l t bs live0 R0 m0 τ0 lv' regs' m1 bc bL wb bp w b ct pt tv tm live regs m bufs mem t1 := by
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => H1.perm.symm.subset (List.mem_append_right _ hb)
  have hH := HeapAt.callP H1 ⟨g, hA, by simp, hτg⟩ hτ hA' hPR hlp
  rw [← spentTo_five] at hH
  refine ⟨V.gh_keep hG hf fun x hx => V.off24_sc hA H1.perm (fun e he => he) hx,
    V.fr_sc F1 hf hl0 f3c0 (Nat.le_refl _) r2 hpr, rk, r9, ⟨hev, ?_⟩, ⟨w12, w10, w11⟩, hH, htr, hns⟩
  simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero, collect_two] using hcap

/-- **`E78` after `next_scalars(2)`'s `Err`**, its three words copied into the slot (labels 2197 to 2201). -/
theorem e78_mk {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {M1 m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap} {τ : Nat} {lv' : List Hole} {regs' : Reg → Word}
    (hG : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm live regs m M1)
    (F1 : Fr env live0 R0 m0 regs M1) (H1 : HeapAt env live0 τ0 live M1 (own24 bL wb bp regs) (spentTo l bc 4))
    (hA : AllocAt env.alloc M1 g live) (hτg : g.list.hi ≤ τ) (hτ : τ ≤ τ0 + spentTo l bc 4)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M1 m1)
    (hA' : AllocAt env.alloc m1 g' lv') (hPR : PostRel live [] τ (collectP 2) lv') (hlp : lv'.Perm live)
    (hword : m1.getMem (spOf R0 + 0x3c8#64) = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag)
    (hns : (Model.TM.nextScalars 2).run tm = none) (r2 : regs' .x2 = spOf R0)
    (r10 : regs' .x10 = (((m1.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (m1.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (m1.getMem (spOf R0 + 0x3d0#64))).getMem
      (spOf R0 + 0x150#64))
    (r18 : regs' .x18 = regs .x18) (r26 : regs' .x26 = regs .x26) :
    E78 env l t live0 R0 m0 τ0 lv' regs' (((m1.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (m1.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (m1.getMem (spOf R0 + 0x3d0#64))) bc bL wb w := by
  have hs := V.sp_toNat
  have htop := top.isLt
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have b120 : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => H1.perm.symm.subset (List.mem_append_right _ hb)
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  have n16 : R0 .x10 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : R0 .x10 + 8#64 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have hH := HeapAt.callP (new := []) H1 ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (by simpa using hlp)
  have hG1 := V.gh_keep hG hf fun x hx => V.off24_sc hA H1.perm (fun e he => he) hx
  have F2 := V.frE_sc F1.toFrE hf hl0 f3c0 (Nat.le_refl _) r2
  obtain ⟨h4, b4, f4⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _) (by omega) 18446744073709551615#64 hH
  obtain ⟨h5, b5, f5⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega) (by omega) (m1.getMem (spOf R0 + 0x3c8#64)) h4
  obtain ⟨h6, b6, f6⟩ := V.res_set (x := R0 .x10 + 16#64) (by omega) (by omega) (m1.getMem (spOf R0 + 0x3d0#64)) h5
  have F3 := V.frE_res (x := R0 .x10 + 16#64) (by omega) (by omega) (m1.getMem (spOf R0 + 0x3d0#64))
    (V.frE_res (x := R0 .x10 + 8#64) (by omega) (by omega) (m1.getMem (spOf R0 + 0x3c8#64))
      (V.frE_res (Nat.le_refl _) (by omega) 18446744073709551615#64 F2 r2) r2) r2
  generalize hM3 : (((m1.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
    (m1.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (m1.getMem (spOf R0 + 0x3d0#64))) = M3
    at h6 b6 f6 r10 F3
  have kf : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat → M3.getMem y = m1.getMem y :=
    fun y k1 k2 => (f6 y k1 k2).trans ((f5 y k1 k2).trans (f4 y k1 k2))
  have kb : ∀ e ∈ own24 bL wb bp regs, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      M3.getMem y = m1.getMem y := fun e he y k1 k2 =>
    have he' := List.mem_append_left [] he
    (b6 e he' y k1 k2).trans ((b5 e he' y k1 k2).trans (b4 e he' y k1 k2))
  have hG3 := V.gh_eq hG1 (fun y k1 k2 => kf y k1 (by omega)) kb
  obtain ⟨hLa, hWt⟩ := V.gh_lw hG3
  obtain ⟨hpt, -⟩ := Vx.gh_point hG3
  have hsp := spentTo_le l bc (k := 5) (by decide)
  rw [spentTo_five] at hsp
  have hM := hG.mem.model
  obtain ⟨hpl, -⟩ := mem_ptlen hM
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  refine ⟨⟨F3,
    ⟨rest_none hM (rest_ns hns), fun hF => tail_ns (vbb_tail hM hF) (mem_ground0 hM) (by omega) (by omega) hns⟩,
    r26.trans hG.mem.hd.alloc.1, hLa⟩, ?_, ?_, ?_, hWt, ?_⟩
  · rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset : Word) = 0#64 from rfl, BitVec.add_zero, ← hM3,
      MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl, ← hM3,
      MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq, hword]
    decide
  · rw [r10, kf _ (by rw [V.frame_toNat (by decide)]; omega) (by rw [V.frame_toNat (by decide)]; omega),
      hG1.ks 0x150 (by decide)]
    exact hG.mem.hd.alloc.2
  · have hbp := evec_eq hpt
    rw [show spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + 0x2e0#64 by rw [BitVec.add_assoc]; rfl] at hbp
    rw [hG3.v140, ← hbp, r18]
    obtain ⟨τ', hτa, hτ'⟩ := h6.budget
    have hp : (own24 bL wb bp regs ++ []).Perm (bL ++ wb ++ (eBuf (regs .x23) (regs .x18).toNat ++ bp)) := by
      simp only [own24, List.append_nil, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
    exact ⟨h6.perm.trans (List.Perm.append_right _ hp), h6.allocator, ⟨τ', hτa, by omega⟩⟩

end Vx

set_option maxHeartbeats 1050000 in -- one executor run: the `next_scalars` call and its `Err` tail
/-- **Labels 2121 to 2138**, with the `Err` tail 2197 to 2201: from `Mem`, `memory = next_scalars(2)`; to `N1` at
2139, or to `E78` at 2378 on its `Err`. -/
theorem q1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nN : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need) {bL wb bp : List Hole} {w : List E}
    {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : Mem env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm)
    (hk : ∀ live' regs' m' bm mem t1, N1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp w b ct pt tv tm live
      regs m bm mem t1 → Run p i Q ret top rest m0 4278 regs' m')
    (hx : ∀ live' regs' m', E78 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4756 regs' m') :
    Run p i Q ret top rest m0 4242 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hpre := V.pre.2.1
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hG := V.gh_init h
  obtain ⟨hpl, hd64⟩ := mem_ptlen h.model
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  have F1 := V.fr_store (c := 0x140) (by decide) (regs .x23) (V.fr_store (c := 0xf0) (by decide) (regs .x11) h.fr
    h.fr.sp) h.fr.sp
  have H1 := V.heap_store (c := 0x140) (by decide) (regs .x23) (V.heap_store (c := 0xf0) (by decide) (regs .x11) h.heap)
  have T1 := V.tr_store (c := 0x140) (by decide) (regs .x23) (V.heap_store (c := 0xf0) (by decide) (regs .x11) h.heap)
    (V.tr_store (c := 0xf0) (by decide) (regs .x11) h.heap h.transcript h.fr.proof)
    (V.fr_store (c := 0xf0) (by decide) (regs .x11) h.fr h.fr.sp).proof
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := H1.budget
  have hperm := H1.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.tr⟩
  have e130 : top + 18446744073709550432#64 = spOf R0 + 0x130#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e128 : top + 18446744073709550424#64 = spOf R0 + 0x128#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ef0 : top + 18446744073709550368#64 = spOf R0 + 0xf0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e140 : top + 18446744073709550448#64 = spOf R0 + 0x140#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4278, 4756, 7076, 7088] with [hL, hnN] using [hNS tm bs live [] τ]
  all_goals subst hP
  all_goals simp only [e130, e128, ef0, e140, e150, e3c0, e3c8, e3d0] at *
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static F1.frame
  · exact fun b hb => hl0 b (hpre.1 b hb)
  · exact T1
  · rw [F1.proof]; exact hpre.2.1.2.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega)
  · exact hpre.2.1.2.2.2
  · exact hpre.2.2.1.mono hl0
  · rw [F1.proof]; exact hpre.2.2.2.1.mono hl0
  · exact .inr (.inl ⟨.inr (by rw [f3c0]; omega), .inr (by rw [f3c0]; omega)⟩)
  · have hr := hpre.2.1.2.2.1
    rw [hx2] at hr
    rw [F1.proof]
    simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Proof.byteSize, ReadOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | ⟨-, hr | hr⟩ <;> omega
  · intro b hb
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl0 _ (hpre.1 b hb))
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
    refine Or.inl ?_
    rw [e, f3c0]; omega
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x12] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl ?_⟩ hacc
    rcases hS with hr | hF
    · exact stop_room hr hτ (show spentTo l bc 4 + collectP 2 ≤ _ by
        rw [← spentTo_five]; exact spentTo_le l bc (by decide))
    · exact absurd hF (not_nextScalarsFail (mem_ground0 h.model))
  rotate_left 2
  · rw [h.point_len, h.hd.lb, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · rw [h.point_len, h.hd.lm, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hc
    omega
  all_goals
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    rw [show (2#64 : Word).toNat = 2 from rfl] at hPR hpost
    have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)))
        ((m.setMem (spOf R0 + 0xf0#64) (regs .x11)).setMem (spOf R0 + 0x140#64) (regs .x23)) m1 := by
      rw [← V.sp_eq] at hret1_14
      refine FrameW.mono hret1_14 fun a ha => ?_
      rcases ha with h' | (⟨h3, h4⟩ | ⟨h3, h4⟩) | h' | h'
      · exact .inl h'
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at h3 h4
        exact .inr (.inl (.inl ⟨h3, by simp only [GenF.Layouts.ResultVecE.byteSize,
          GenF.Layouts.ResultVecEE.byteSize] at h4 ⊢; omega⟩))
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11] at h3 h4
        exact .inr (.inl (.inr ⟨h3, h4⟩))
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
    rcases hns : StateT.run (Model.TM.nextScalars 2) tm with _ | ⟨⟨mem, t1⟩⟩ <;> rw [hns] at hpost
  rotate_left
  · obtain ⟨-, -, -, -, hcapw, -⟩ := hpost
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero, show collectCap 2 = 4 from rfl] at hcapw
    rw [hcapw] at hc
    exact absurd hc (by decide)
  · obtain ⟨-, ⟨-, htag⟩, -⟩ := hpost
    simp only [GenF.Layouts.ResultVecE.tagOffset, BitVec.add_zero] at htag
    exact absurd (htag.trans (show BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag = 18446744073709551615#64 by
      decide)) (by assumption)
  · obtain ⟨bufs, hlp, -, hev, hcapw, htr, hpr⟩ := hpost
    exact hk lv' _ _ bufs mem t1 (V.n1_mk hG F1 H1 hA hτg hτ hf hA' hPR hlp hev hcapw htr hpr hns
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ⟨Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
        Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..,
        Tactic.rf_get_x27 ..⟩ (Tactic.rf_get_x9 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x10 ..)
      (Tactic.rf_get_x11 ..)) (by rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd)
  · obtain ⟨hlp, -, hword, -⟩ := hpost
    rw [show spOf R0 + 960#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = spOf R0 + 968#64 by
      rw [BitVec.add_assoc]; rfl] at hword
    rw [h.hd.res]
    exact hx lv' _ _ (V.e78_mk hG F1 H1 hA hτg hτ hf hA' hPR hlp hword hns
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x26 ..))
      (by simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance
