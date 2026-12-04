/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Gkr0

  **Part B9 of `verify_bus_balance`** (wave B2), labels 619 to 685: from `Gkr0`, `values = vec![shared, shared,
  count]` (the inlined `allocate_first_fit` of 48 bytes, `halt` on `Err`, ruled out where there is `Room`, and
  `used` raised), the empty `point`, the loop's constants in the frame: to the GKR loop's head `GInv` (label 686).
  The depth-0 exit (645 to 2097) is dead: the layout's bus depth is positive (`VerifyBusBalancePre`). The part is
  cut at label 643 (`Gv`), after `values`' six words, where the run reads the frame again.

  ## Main definitions

  * `KeptW`, `StepF`, `FW`: the frame words the GKR's cuts read; a step's or another frame word's writes
  * `Gv`: the cut at label 643

  ## Main results

  * `esAt3`, `new_step48`, `gkr0_depth`: `values`' words, the new block's bytes, the depth below 64
  * `Vx.kw_keep`, `Vx.kr_keep`, `Vx.own_notF`, `Vx.weights_keep`, `Vx.layouts_keep`: what `StepF`'s writes keep
  * `Vx.gv_of`, `Vx.fw_off`, `Vx.ginv_of`: `Gv` after the allocation, `GInv` after the frame's stores
  * `gkr0_gv`, `gv_ginv`: the two runs; `gkr0_ginv`: part B9
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Weights
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Samples
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`values` written**: three `E`s, six words at `a`. -/
theorem esAt3 {M : MachineState} {a : Word} (x y z : E) :
    EsAt ((((((M.setMem a (Model.limbs x).1).setMem (a + 8#64) (Model.limbs x).2).setMem (a + 16#64)
      (Model.limbs y).1).setMem (a + 24#64) (Model.limbs y).2).setMem (a + 32#64) (Model.limbs z).1).setMem
      (a + 40#64) (Model.limbs z).2) a [x, y, z] := by
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  unfold EAtH
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  interval_cases k <;>
    simp (disch := first | exact Tactic.add_ne_add rfl | exact Tactic.ne_add rfl | exact Tactic.add_ne rfl) only
      [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_zero, BitVec.add_assoc,
        BitVec.reduceAdd, Nat.reduceMul, List.getElem_cons_zero, List.getElem_cons_succ,
        and_self]

/-- **A byte of a new block of 48 bytes is a step's write**: it was free before the allocation. -/
theorem new_step48 {g g' : Rv64mc.Heap.Llff.LHeap} {τ q : Nat} {M : MachineState} {sp : Word}
    (hN : AllocNew env g live τ 48 8 q g' M) (x : Word) (hx : q ≤ x.toNat ∧ x.toNat < q + 48) :
    StepW env live sp x := by
  have hc := hN.mem.1.2.2.1
  have hal : alignSize 48 = 48 := by decide
  have hlo := hN.lo
  have hhi := hN.hi
  rw [hal] at hhi
  refine StepW.free (by omega) (by omega) fun b hb hm => hN.fresh ?_
  have he := hc.eq_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) (x := x.toNat)
    (by simp only [Hole.Mem, Hole.stop, hal]; omega) hm
  exact he ▸ hb

/-- The frame words the GKR's cuts read: the transcript, the logs, `beta`, the lengths, `ALLOC + 8`, the depth,
the count, and the layouts and the weights' header (`0x218` to `0x2d8`). -/
def KeptW (R0 : Reg → Word) (x : Word) : Prop :=
  (∃ c ∈ ([0xd0, 0xe8, 0xf0, 0xf8, 0x100, 0x108, 0x128, 0x130, 0x150, 0x158, 0x160] : List Nat),
    (spOf R0).toNat + c ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + c + 8) ∨
  ((spOf R0).toNat + 0x218 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x2d8)

/-- A write set of steps and of frame words below the saves other than `KeptW`'s. -/
def StepF (env : EnvH) (live : List Hole) (R0 : Reg → Word) (x : Word) : Prop :=
  StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 ∧ ¬ KeptW R0 x)

/-- **`values` built** (label 643): the three `E`s at `x23` in a block of their own. -/
structure Gv (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : GkrSlots env l R0 m0 regs m bL wb w b
  ptrs : regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  count : (m.getMem (spOf R0 + 0xf0#64), m.getMem (spOf R0 + 0xe8#64)) = Model.limbs ct
  vals : BufLive live (regs .x23) 3 3 ∧ EsAt m (regs .x23) [sh, sh, ct]
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ eBuf (regs .x23) 3)
    (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize) + alignSize (3 * GenF.Layouts.E.byteSize))
  transcript : TranscriptAtH env m (R0 .x12) tc bs
  model : (gkr0Run l).run t = some ((w, b, sh, ct), tc)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **A kept frame word** under `StepF`'s writes. -/
theorem kw_keep {W : Word → Prop} {M M' : MachineState} (hf : FrameW W M M') (hW : ∀ x, W x → StepF env live R0 x)
    {c : Nat} (hc : c ∈ ([0xd0, 0xe8, 0xf0, 0xf8, 0x100, 0x108, 0x128, 0x130, 0x150, 0x158, 0x160] : List Nat)) :
    M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hc' : c < 0x5d0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> omega
  have e := V.frame_toNat hc'
  refine hf _ fun hx => ?_
  rcases hW _ hx with h | ⟨-, -, h⟩
  · exact notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _) (by omega) h
  · exact h (.inl ⟨c, hc, by omega, by omega⟩)

/-- **A frame word of the layouts or the weights' header** under `StepF`'s writes. -/
theorem kr_keep {W : Word → Prop} {M M' : MachineState} (hf : FrameW W M M') (hW : ∀ x, W x → StepF env live R0 x)
    {x : Word} (h1 : (spOf R0).toNat + 0x218 ≤ x.toNat) (h2 : x.toNat < (spOf R0).toNat + 0x2d8) :
    M'.getMem x = M.getMem x := by
  have hs := V.sp_toNat
  have hlim := V.lim
  refine hf _ fun hx => ?_
  rcases hW _ hx with h | ⟨-, -, h⟩
  · exact notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _) (by omega) h
  · exact h (.inr ⟨h1, h2⟩)

/-- **A block the cut owns** is not under `StepF`'s writes. -/
theorem own_notF {own : List Hole} {spent : Nat} {M : MachineState} (hh : HeapAt env live0 τ0 live M own spent)
    {b : Hole} (hb : b ∈ own) {x : Word} (h1 : b.addr ≤ x.toNat) (h2 : x.toNat < b.addr + b.size) :
    ¬ StepF env live R0 x := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  have hbl : b ∈ live := hh.perm.symm.subset (List.mem_append_left _ hb)
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rintro (h | ⟨h3, -, -⟩)
  · exact notStep_block hA hbl h1 h2 h
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
    omega

/-- **The weights** under `StepF`'s writes. -/
theorem weights_keep {W : Word → Prop} {M M' : MachineState} (hf : FrameW W M M')
    (hW : ∀ x, W x → StepF env live R0 x) {own : List Hole} {spent : Nat}
    (hh : HeapAt env live0 τ0 live M own spent)
    {w : List E} {wb : List Hole} (hwb : ∀ b ∈ wb, b ∈ own) (h : WeightsAt R0 M w wb) : WeightsAt R0 M' w wb := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨hev, h16, h8⟩ := h
  have e0 : ∀ d, d < 0x18 → (spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d).toNat = (spOf R0).toNat + 0x2c0 + d :=
    fun d hd => by
      have e : spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2c0 + d) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e, V.frame_toNat (by omega)]; omega
  have hn : ∀ d, d < 0x18 → ¬ W (spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d) := fun d hd hx => by
    have e := e0 d hd
    rcases hW _ hx with h | ⟨-, -, h⟩
    · exact notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _) (by omega) h
    · exact h (.inr ⟨by omega, by omega⟩)
  have k0 := V.kr_keep hf hW (x := spOf R0 + 0x2c0#64) (by rw [V.frame_toNat (by decide)]; omega)
    (by rw [V.frame_toNat (by decide)]; omega)
  have k8 := V.kr_keep hf hW (x := spOf R0 + 0x2c8#64) (by rw [V.frame_toNat (by decide)]; omega)
    (by rw [V.frame_toNat (by decide)]; omega)
  exact ⟨EVecAtH.keep hev hf ⟨hn _ (by decide), hn _ (by decide), hn _ (by decide)⟩
    fun b hb x h1 h2 hx => V.own_notF hh (hwb b hb) h1 h2 (hW x hx), k0.trans h16, by rw [k8]; exact h8⟩

/-- **The layouts** under `StepF`'s writes. -/
theorem layouts_keep {W : Word → Prop} {M M' : MachineState} (hf : FrameW W M M')
    (hW : ∀ x, W x → StepF env live R0 x) {own : List Hole} {spent : Nat}
    (hh : HeapAt env live0 τ0 live M own spent)
    {bL : List Hole} (hbl : ∀ b ∈ bL, b ∈ own) (h : LayoutsAt l (spOf R0) M bL) :
    LayoutsAt l (spOf R0) M' bL := by
  have hs := V.sp_toNat
  have hlim := V.lim
  refine LayoutsAt.keep h (by omega) fun x hx => ?_
  rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
  · exact V.kr_keep hf hW h1 (by omega)
  · exact hf x fun hx => V.own_notF hh (hbl b hb) h1 h2 (hW x hx)

/-- **`Gv` after the allocation**: from `Gkr0`, the frame store at `0x120`, the call (`hf14`, its step and its
result slot), `used` raised at `ALLOC` (any `v`), and the new block's six words (`hMW`, `hes`). -/
theorem gv_of {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState}
    (h : Gkr0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc) {g g' : Rv64mc.Heap.Llff.LHeap} {τ q : Nat}
    (hA : AllocAt env.alloc m g live) (hτ : τ ≤ τ0 + (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize)))
    {m1 M : MachineState} {v : Word}
    (hf14 : FrameW (fun a => StepW env live (top + 18446744073709550128#64) a ∨ a = top + 18446744073709551088#64 ∨
        a = top + 18446744073709551088#64 + 8 ∨ a = top + 18446744073709551088#64 + 16)
      (m.setMem (top + 18446744073709550416#64) 8#64) m1)
    (hN : AllocNew env g live τ 48 8 q g' (m1.setMem 2684362760#64 v))
    (hMW : FrameW (fun x => q ≤ x.toNat ∧ x.toNat < q + 48) (m1.setMem 2684362760#64 v) M)
    {qw : Word} (hq : qw.toNat = q) (hes : EsAt M qw [sh, sh, ct])
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r23 : regs' .x23 = qw) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) (r21 : regs' .x21 = regs .x21)
    (r19 : regs' .x19 = regs .x19) (r20 : regs' .x20 = regs .x20) (r24 : regs' .x24 = regs .x24) :
    Gv env l t bs live0 R0 m0 τ0 (⟨q, alignSize 48⟩ :: live) regs' M bL wb w b sh ct tc := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hS : env.alloc.statSize = 48 := by rw [V.hae]; rfl
  have hsp : spOf R0 = top + 18446744073709550128#64 := V.sp_eq
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have e1 : (top + 18446744073709550416#64).toNat = (spOf R0).toNat + 0x120 := by
    rw [toNat_neg (k := 1200) rfl (by omega)]; omega
  have e4 : (top + 18446744073709551088#64).toNat = (spOf R0).toNat + 0x3c0 := by
    rw [toNat_neg (k := 528) rfl (by omega)]; omega
  have e5 : (top + 18446744073709551088#64 + 8).toNat = (spOf R0).toNat + 0x3c8 := by
    exact (toNat_add_ofNat (k := 8) (by omega)).trans (by rw [e4])
  have e6 : (top + 18446744073709551088#64 + 16).toNat = (spOf R0).toNat + 0x3d0 := by
    exact (toNat_add_ofNat (k := 16) (by omega)).trans (by rw [e4])
  have ea : (2684362760#64).toNat = env.alloc.heap := by rw [i1]; rfl
  have nk : ∀ x : Word, ((spOf R0).toNat + 0x120 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x128) ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8) → StepF env live R0 x := by
    intro x hx
    refine .inr ⟨by omega, by omega, ?_⟩
    rintro (⟨c, hc, h1, h2⟩ | ⟨h1, h2⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · omega
  -- the whole run's writes
  have hFt : FrameW (StepF env live R0) m M := by
    refine ((((FrameW.refl _ m).setMem (nk _ (.inl ⟨by omega, by omega⟩))).trans hf14 fun a ha => ?_).setMem
      (.inl (StepW.static (by rw [ea]) (by rw [ea, hS]; omega)))).trans hMW fun a ha => .inl (new_step48 hN a ha)
    rcases ha with ha | rfl | rfl | rfl
    · exact .inl (hsp ▸ ha)
    · exact nk _ (.inr ⟨by omega, by omega⟩)
    · exact nk _ (.inr ⟨by omega, by omega⟩)
    · exact nk _ (.inr ⟨by omega, by omega⟩)
  have hW : ∀ x, StepF env live R0 x → StepF env live R0 x := fun _ h => h
  have hql : (⟨q, alignSize 48⟩ : Hole) ∈ ⟨q, alignSize 48⟩ :: live := List.mem_cons_self ..
  have hal48 : alignSize 48 = 48 := by decide
  have hAM : AllocAt env.alloc M g' (⟨q, alignSize 48⟩ :: live) :=
    allocAt_frameW hN.mem hMW (sp := spOf R0) fun x hx =>
      notStep_block hN.mem hql (by simp only; omega) (by simp only [hal48]; omega)
  have k := fun c hc => V.kw_keep (live := live) hFt hW (c := c) hc
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  refine ⟨V.fr_keep h.fr hFt (fun x hx => hx.elim .inl fun h => .inr (.inl ⟨h.1, h.2.1⟩)) hl (Nat.le_refl _) r2,
    ⟨(k 0x160 (by simp)).trans h.slots.ta, r25.trans h.slots.res, r27.trans h.slots.la,
      (k 0x130 (by simp)).trans h.slots.lm, (k 0x128 (by simp)).trans h.slots.lb, ?_,
      V.weights_keep hFt hW h.heap (fun b hb => List.mem_append_right _ hb) h.slots.weights,
      V.layouts_keep hFt hW h.heap (fun b hb => List.mem_append_left _ hb) h.slots.layouts,
      ⟨r26.trans h.slots.alloc.1, (k 0x150 (by simp)).trans h.slots.alloc.2⟩,
      ⟨r21.trans h.slots.push.1, r19.trans h.slots.push.2⟩,
      ⟨(k 0x108 (by simp)).trans h.slots.lens.1, (k 0xd0 (by simp)).trans h.slots.lens.2⟩⟩,
    ⟨r20.trans h.ptrs.1, r24.trans h.ptrs.2⟩, (k 0x158 (by simp)).trans h.depth, ?_,
    ⟨.inr ⟨fun b hb => ?_, Nat.le_refl _, by rw [r23, hq]; exact hN.al8⟩, by rw [r23]; exact hes⟩, ?_,
    V.tr_keep h.transcript h.fr.proof hA hFt (fun x hx => hx.elim .inl fun h => .inr ⟨h.1, h.2.1⟩) hl
      (Nat.le_refl _), h.model⟩
  · rw [show (0xf8#64 : Word) = BitVec.ofNat 64 0xf8 from rfl, show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl,
      k 0xf8 (by simp), k 0x100 (by simp)]
    exact h.slots.beta
  · rw [show (0xf0#64 : Word) = BitVec.ofNat 64 0xf0 from rfl, show (0xe8#64 : Word) = BitVec.ofNat 64 0xe8 from rfl,
      k 0xf0 (by simp), k 0xe8 (by simp)]
    exact h.count.2
  · have e8 : eBuf (regs' .x23) 3 = [⟨q, alignSize 48⟩] := by simp [eBuf, vBuf, r23, hq]
    rw [e8, List.mem_singleton] at hb
    exact hb ▸ hql
  · obtain ⟨τ', ⟨-, -, -, -⟩, -⟩ := h.heap.budget
    refine ⟨?_, ⟨τ + alignSize 48, g', hAM, by simp, hN.top⟩,
      ⟨τ + alignSize 48, ⟨g', hAM, by simp, hN.top⟩, ?_⟩⟩
    · have e8 : eBuf (regs' .x23) 3 = [⟨q, alignSize 48⟩] := by simp [eBuf, vBuf, r23, hq]
      rw [e8, List.append_assoc, List.singleton_append]
      exact (h.heap.perm.cons _).trans List.perm_middle.symm
    · rw [show 3 * GenF.Layouts.E.byteSize = 48 from rfl]
      omega

end Vx

set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **Labels 619 to 642**: `values` allocated (`halt` on `Err`, ruled out by `Room`) and written, to `Gv`. -/
theorem gkr0_gv (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState}
    (h : Gkr0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc)
    (hk : ∀ live' regs' m', Gv env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc →
      Run p i Q ret top rest m0 1286 regs' m') :
    Run p i Q ret top rest m0 1238 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have ha := hF.site hae (g := g) (lv := live) hτg (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hA' := AllocAtS.intro hA
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.slots.alloc.1.trans hAW⟩
  rv_introT hR
  have e88 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := toNat_neg rfl (by omega)
  have e96 : (top + 18446744073709551096#64).toNat = (top + 18446744073709551088#64).toNat + 8 := by
    rw [toNat_neg (k := 520) rfl (by omega), e88]; omega
  have e104 : (top + 18446744073709551104#64).toNat = (top + 18446744073709551088#64).toNat + 16 := by
    rw [toNat_neg (k := 512) rfl (by omega), e88]; omega
  have hst := V.static h.fr.frame
  rv_symTH hp stop [1264] with [hL] using [ha, hH]
  swap
  · -- `halt`: no `Room`
    intro fr st r' m' h2 hacc
    have hnr := galloc_none_not_room hA.1 hτg ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551096#64) e96 hc)
    refine V.hstop fr st r' m' ⟨h2, .inl (stop_room hnr hτ ?_)⟩ hacc
    have := vbbPSplit l bc
    dsimp only [gkrTop] at this
    have e48 : alignSize ((48#64 : Word).toNat) = alignSize (3 * GenF.Layouts.E.byteSize) := rfl
    rw [e48]
    omega
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551096#64) e96 hc
  have hq := hN.ptr (top + 18446744073709551088#64) rfl
  have hN2 : AllocNew env g live τ 48 8 q g' _ := hN.done (top + 18446744073709551104#64) e104
  have hbot : env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have htop' : env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have hqlo := hN2.lo
  have hqhi := hN2.hi
  have hq8 := hN2.al8
  have hal48 : alignSize 48 = 48 := by decide
  rw [hal48] at hqhi
  have wq : ∀ c, c + 8 ≤ 48 → inWindow (m1.getMem (top + 18446744073709551088#64) + BitVec.ofNat 64 c) 8 = true :=
    fun c hc => by
      rw [inWindow_iff, toNat_add_ofNat (by omega), hq]; exact .inl ⟨by omega, by omega⟩
  have aq : ∀ c, c % 8 = 0 → c + 8 ≤ 48 →
      (m1.getMem (top + 18446744073709551088#64) + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c h8 hc => by
    rw [toNat_add_ofNat (by omega), hq]; omega
  have wq0 : inWindow (m1.getMem (top + 18446744073709551088#64)) 8 = true := by
    have := wq 0 (by decide); rwa [BitVec.add_zero] at this
  have aq0 : (m1.getMem (top + 18446744073709551088#64)).toNat % 8 = 0 := by rw [hq]; exact hq8
  have wq8 := wq 8 (by decide)
  have wq16 := wq 16 (by decide)
  have wq24 := wq 24 (by decide)
  have wq32 := wq 32 (by decide)
  have wq40 := wq 40 (by decide)
  have aq8 := aq 8 (by decide) (by decide)
  have aq16 := aq 16 (by decide) (by decide)
  have aq24 := aq 24 (by decide) (by decide)
  have aq32 := aq 32 (by decide) (by decide)
  have aq40 := aq 40 (by decide) (by decide)
  have hcm : m1.code = m.code := by rw [hret1_17]; simp only [MachineState.code_setMem]
  have hqb : ∀ c, c + 8 ≤ 48 → q ≤ (m1.getMem (top + 18446744073709551088#64) + BitVec.ofNat 64 c).toNat ∧
      (m1.getMem (top + 18446744073709551088#64) + BitVec.ofNat 64 c).toNat < q + 48 := fun c hc => by
    rw [toNat_add_ofNat (by omega), hq]; omega
  have hf14 : FrameW (fun a => StepW env live (top + 18446744073709550128#64) a ∨
      a = top + 18446744073709551088#64 ∨ a = top + 18446744073709551088#64 + 8 ∨
      a = top + 18446744073709551088#64 + 16) _ m1 := hret1_14
  have hx8 : regs .x8 = (Model.limbs sh).1 := congrArg Prod.fst h.shared
  have hx9 : regs .x9 = (Model.limbs sh).2 := congrArg Prod.snd h.shared
  have hx15 : regs .x15 = (Model.limbs ct).1 := congrArg Prod.fst h.count.1
  have hx16 : regs .x16 = (Model.limbs ct).2 := congrArg Prod.snd h.count.1
  clear hret1_14 hret1_16
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [1286] with [hL]
  subst hP
  rw [hx8, hx9, hx15, hx16]
  have q0 : q ≤ (m1.getMem (top + 18446744073709551088#64)).toNat ∧
      (m1.getMem (top + 18446744073709551088#64)).toNat < q + 48 := by rw [hq]; omega
  refine hk _ _ _ (V.gv_of h hA hτ hf14 hN2 (((((((FrameW.refl _ _).setMem q0).setMem (hqb 8 (by decide))).setMem
    (hqb 16 (by decide))).setMem (hqb 24 (by decide))).setMem (hqb 32 (by decide))).setMem (hqb 40 (by decide)))
    hq (esAt3 sh sh ct) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x23 ..)
    (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans hR_2.symm) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)) ?_
  simp only [MachineState.code_setMem]
  exact hcm.trans hcd

/-- **The depth below 64**, from `gkr0Run`'s `require`. -/
theorem gkr0_depth {r : List E × E × E × E} {tc : Model.TState} (h : (gkr0Run l).run t = some (r, tc)) :
    busDepth l < 64 := by
  unfold gkr0Run at h
  obtain ⟨_, tw, h1, -⟩ := bind_some_inv h
  unfold wtsRun at h1
  obtain ⟨⟨⟩, tg, h2, -⟩ := bind_some_inv h1
  unfold grdRun at h2
  obtain ⟨⟨⟩, t', h3, -⟩ := bind_some_inv h2
  by_contra hn
  simp [StateT.run, Model.TM.require, hn] at h3

/-- The frame words below the saves other than `KeptW`'s. -/
def FW (R0 : Reg → Word) (x : Word) : Prop :=
  (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 ∧ ¬ KeptW R0 x

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The words labels 646 to 685 store** are `FW`'s. -/
theorem fw_off {c : Nat}
    (hc : c ∈ ([0xc0, 0x120, 0xd8, 0x60, 0x58, 0x50, 0x48, 0x1d0, 0x90, 0x1d8, 0x98, 0x178, 0x170, 0x168] :
      List Nat)) :
    FW R0 (top + BitVec.ofNat 64 (18446744073709550128 + c)) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have hc' : c < 0x1e0 := by rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  have e : top + BitVec.ofNat 64 (18446744073709550128 + c) = spOf R0 + BitVec.ofNat 64 c := by
    rw [V.sp_eq, BitVec.add_assoc, BitVec.ofNat_add]
  rw [e]
  have e' := V.frame_toNat (c := c) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rintro (⟨d, hd, h1, h2⟩ | ⟨h1, h2⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · omega

/-- **`GInv` at the loop's first head** from `Gv` and the frame's stores (`FW`): the empty `point` (`0x120 = 8`,
`0xc0 = 0`), the constants, the pull and count pointers at `0x98`, `0x90`. -/
theorem ginv_of {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState}
    (h : Gv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc) {M : MachineState} (hf : FrameW (FW R0) m M)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = 0#64) (r9 : regs' .x9 = R0 .x12)
    (r10 : regs' .x10 = 3#64) (r11 : regs' .x11 = 3#64) (r12 : regs' .x12 = BitVec.ofNat 64 (busDepth l))
    (r13 : regs' .x13 = regs .x23) (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19)
    (hc : GkrConsts R0 M) (hc0 : M.getMem (spOf R0 + 0xc0#64) = 0#64)
    (h98 : M.getMem (spOf R0 + 0x98#64) = regs .x20) (h90 : M.getMem (spOf R0 + 0x90#64) = regs .x24) :
    GInv env l t bs live0 R0 m0 τ0 live regs' M bL wb w b sh ct tc (busDepth l) [sh, sh, ct] [] tc := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hW : ∀ x, FW R0 x → StepF env live R0 x := fun _ hx => .inr hx
  have hNS : ∀ x, FW R0 x → ¬ StepW env live (spOf R0) x := fun _ hx =>
    notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _) hx.1
  have k := fun c hc => V.kw_keep (live := live) hf hW (c := c) hc
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.heap.budget
  have hA' := allocAt_frameW hA hf hNS
  have hd0 : 0 < busDepth l := V.pre.2.2.2.2.2.2.2.2.2.1
  -- the values' block
  have hvb : (⟨(regs .x23).toNat, alignSize (16 * 3)⟩ : Hole) ∈ bL ++ wb ++ eBuf (regs .x23) 3 := by
    simp [eBuf, vBuf]
  have hvl := h.heap.perm.symm.subset (List.mem_append_left _ hvb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hvl
  have hal : alignSize (16 * 3) = 48 := by decide
  simp only [hal] at c1 c2
  refine ⟨V.fr_keep h.fr hf (fun x hx => .inr (.inl ⟨hx.1, hx.2.1⟩)) hl (Nat.le_refl _) r2,
    ⟨(k 0x160 (by simp)).trans h.slots.ta, r25.trans h.slots.res, r27.trans h.slots.la,
      (k 0x130 (by simp)).trans h.slots.lm, (k 0x128 (by simp)).trans h.slots.lb, ?_,
      V.weights_keep hf hW h.heap (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)) h.slots.weights,
      V.layouts_keep hf hW h.heap (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) h.slots.layouts,
      ⟨r26.trans h.slots.alloc.1, (k 0x150 (by simp)).trans h.slots.alloc.2⟩,
      ⟨r21.trans h.slots.push.1, r19.trans h.slots.push.2⟩,
      ⟨(k 0x108 (by simp)).trans h.slots.lens.1, (k 0xd0 (by simp)).trans h.slots.lens.2⟩⟩,
    hc, ⟨h98.trans h.ptrs.1, h90.trans h.ptrs.2⟩, r9, ?_, r12, ⟨r11, rfl⟩,
    ⟨by rw [r13, r10]; exact h.vals.1, ?_⟩, by rw [r8]; rfl,
    ⟨.inl ⟨by rw [hc0]; rfl, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, hc0, ?_,
    ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, ?_⟩,
    V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => .inr ⟨hx.1, hx.2.1⟩) hl (Nat.le_refl _),
    h.model, ?_⟩
  · rw [show (0xf8#64 : Word) = BitVec.ofNat 64 0xf8 from rfl, show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl,
      k 0xf8 (by simp), k 0x100 (by simp)]
    exact h.slots.beta
  · rw [show (0xf0#64 : Word) = BitVec.ofNat 64 0xf0 from rfl, show (0xe8#64 : Word) = BitVec.ofNat 64 0xe8 from rfl,
      k 0xf0 (by simp), k 0xe8 (by simp)]
    exact h.count
  · rw [r13]
    refine esAt_keep (by simp only [List.length_cons, List.length_nil]; omega) h.vals.2 fun x h1 h2 => hf x fun hx =>
      V.own_notF h.heap hvb (x := x) h1 ?_ (hW x hx)
    simp only [List.length_cons, List.length_nil] at h2
    simp only [hal]; omega
  · rw [r13, r10, hc0]
    simpa [eBuf, vBuf] using h.heap.perm
  · simp only [List.length_nil]
    dsimp only [gkrTop]
    omega
  · rw [gkrHeads]
    simp only [hd0, ↓reduceDIte]
    exact List.mem_cons_self ..

end Vx

set_option maxHeartbeats 800000 in
/-- **Labels 643 to 685**: the depth tested (its `0` exit dead), the empty `point` and the loop's constants, to
`GInv` at the first head. -/
theorem gv_ginv (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hdat : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data) {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState}
    (h : Gv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc)
    (hk : ∀ regs' m', GInv env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc (busDepth l) [sh, sh, ct] []
      tc →
      Run p i Q ret top rest m0 1372 regs' m') :
    Run p i Q ret top rest m0 1286 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  rw [← hL.d_c8_d6dfd6bc] at hdat
  obtain ⟨hd1a, hd1b⟩ := hw.data_ok _ hdat
  dsimp only at hd1a hd1b
  have hst := V.static h.fr.frame
  have hal := h.transcript.aligned
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  rv_introT hR
  have e158 : top + 18446744073709550472#64 = spOf R0 + 0x158#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hd0 : 0 < busDepth l := V.pre.2.2.2.2.2.2.2.2.2.1
  have hd64 := gkr0_depth h.model
  rv_symTH hp stop [1372, 4194] with [hL]
  all_goals try with_reducible exact hd1a
  swap
  · -- depth `0`: dead
    exfalso
    rw [e158, h.depth] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  rw [e158, e160, h.depth, h.slots.ta]
  have hdv := getMem_data hdat (EnvH.static_setMem_stack (EnvH.static_setMem_stack hst
    (a := top + 18446744073709550320#64) (v := 0#64) (by rw [toNat_neg (k := 1296) rfl (by omega)]; omega))
    (a := top + 18446744073709550416#64) (v := 8#64) (by rw [toNat_neg (k := 1200) rfl (by omega)]; omega))
  rw [hdv]
  have hfw := fun c hc => V.fw_off (c := c) hc
  have ea : ∀ c : Word, spOf R0 + c = top + (18446744073709550128#64 + c) := fun c => by
    rw [V.sp_eq, BitVec.add_assoc]
  refine hk _ _ (V.ginv_of h (((((((((((((((FrameW.refl _ m).setMem (hfw 0xc0 (by simp))).setMem
    (hfw 0x120 (by simp))).setMem (hfw 0xd8 (by simp))).setMem (hfw 0x60 (by simp))).setMem
    (hfw 0x58 (by simp))).setMem (hfw 0x50 (by simp))).setMem (hfw 0x48 (by simp))).setMem
    (hfw 0x1d0 (by simp))).setMem (hfw 0x90 (by simp))).setMem (hfw 0x1d8 (by simp))).setMem
    (hfw 0x98 (by simp))).setMem (hfw 0x178 (by simp))).setMem (hfw 0x170 (by simp))).setMem
    (hfw 0x168 (by simp))) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..)
    (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x19 ..) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_) ?_
  all_goals try rw [ea]
  all_goals try simp (disch := exact Tactic.add_ne_add rfl) only [BitVec.reduceAdd, MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_eq]
  simp only [MachineState.code_setMem]
  exact hcd

/-- **Part B9, labels 619 to 685**: from `Gkr0` to the GKR loop's first head `GInv` (label 686). -/
theorem gkr0_ginv (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    (hdat : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data) {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState}
    (h : Gkr0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc)
    (hk : ∀ live' regs' m', GInv env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc (busDepth l)
      [sh, sh, ct] [] tc → Run p i Q ret top rest m0 1372 regs' m') :
    Run p i Q ret top rest m0 1238 regs m :=
  gkr0_gv V hF hH h fun _ _ _ h1 => gv_ginv V hdat h1 (hk _)

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.gkr0_ginv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gkr0_ginv

end Rv64mc.ProofF.Bus.VerifyBusBalance
