/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Wts

  **Part B8 of `verify_bus_balance`** (wave B2), labels 534 to 618: `shared` and `count`, two inlined
  `next_scalar`s, from `Wts` to `Gkr0`. Each reads the stream's next scalar (an exhausted stream is the `Err` exit
  2078, `ErrG`), stores the cursor past it, tests the ground challenge's tag, and pushes the scalar onto the absorb
  queue. After `beta`'s `sample` no challenge waits and the queue is empty (`wts_ground`: the sample before it left
  none, so `beta` permuted), so the tag tests pass (the panics 2533 and 3497 are dead), the queue holds `0` then `1`
  scalars (the `duplex` calls at 561 and 600 and the bounds stubs 3564 and 3585 are dead). The frame's words are
  stored between the transcript's reads, so the part is cut at labels 555 and 580 (`C555`, `C580`), each run of the
  executor stopping before the loads that follow a store, its memory then generalized.

  ## Main definitions

  * `F8`: what the part keeps of the frame, the heap, the layouts and the weights
  * `C555`, `C580`: the cuts after the first scalar's read and after its push

  ## Main results

  * `wts_dec`, `wts_ground`, `vbb_ns1`, `vbb_ns2`, `gkr0_model`, `vbb_fail`: the Model
  * `Vx.f8_store`, `Vx.f8_ta`: `F8` across a frame store and across writes inside the transcript
  * `wts_c555`, `c555_c580`, `c580_gkr0`: the three runs; `wts_gkr0`: part B8
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Samples
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## The Model -/

/-- **`wtsRun` taken apart**: the grind, the sixteen samples, `beta`. -/
theorem wts_dec {w : List E} {b : E} {tw : Model.TState} (h : (wtsRun l).run t = some ((w, b), tw)) :
    ∃ tg t2, (grdRun l).run t = some ((), tg) ∧ (Model.TM.samples 16).run tg = some (w, t2) ∧
      b = t2.sponge.sample.1 ∧ tw = { t2 with sponge := t2.sponge.sample.2 } := by
  unfold wtsRun at h
  obtain ⟨⟨⟩, tg, h1, h2⟩ := bind_some_inv h
  obtain ⟨ws, t2, h3, h4⟩ := bind_some_inv h2
  obtain ⟨b', t3, h5, h6⟩ := bind_some_inv h4
  rw [TranscriptStep.sample_run] at h5
  simp only [StateT.run_pure, Option.some.injEq, Prod.mk.injEq] at h5 h6
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
  obtain ⟨rfl, rfl⟩ := h5
  exact ⟨tg, t2, h1, h3, rfl, rfl⟩

/-- **After `beta`, no challenge waits and the queue is empty**: the sample before it left none, so `beta`
permuted. -/
theorem wts_ground {w : List E} {b : E} {tw : Model.TState} (h : (wtsRun l).run t = some ((w, b), tw)) :
    tw.sponge.ground = none ∧ tw.sponge.nPending = 0 := by
  obtain ⟨tg, t2, -, h2, -, rfl⟩ := wts_dec h
  obtain ⟨xs, tj, h3, -⟩ := Model.samples_some 15 tg
  have h4 := Model.samples_snoc 15 h3
  rw [h2, Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨-, rfl⟩ := h4
  have g : (tj.sponge.sample.2).ground = none := by
    simp only [Model.SpongeRust.sample]; split <;> simp_all [Model.SpongeRust.duplex]
  have k : ∀ s : Model.SpongeRust, s.ground = none → s.sample.2.ground = none ∧ s.sample.2.nPending = 0 :=
    fun s hs => by simp [Model.SpongeRust.sample, hs, Model.SpongeRust.duplex]
  exact k _ g

/-- **The contract's Model where `shared`'s stream is exhausted.** -/
theorem vbb_ns1 {w : List E} {b : E} {tw : Model.TState} (h : (wtsRun l).run t = some ((w, b), tw))
    (hn : Model.TM.nextScalar.run tw = none) : (Model.verifyBusBalanceRust l bc).run t = none := by
  obtain ⟨tg, t2, h1, h2, rfl, rfl⟩ := wts_dec h
  unfold Model.verifyBusBalanceRust
  exact bind_bind_some h1 (bind_some h2 (bind_some (TranscriptStep.sample_run _) (bind_none (bind_none hn))))

/-- **The contract's Model where `count`'s stream is exhausted.** -/
theorem vbb_ns2 {w : List E} {b sh : E} {tw t1 : Model.TState} (h : (wtsRun l).run t = some ((w, b), tw))
    (h1 : Model.TM.nextScalar.run tw = some (sh, t1)) (hn : Model.TM.nextScalar.run t1 = none) :
    (Model.verifyBusBalanceRust l bc).run t = none := by
  obtain ⟨tg, t2, hg, h2, rfl, rfl⟩ := wts_dec h
  unfold Model.verifyBusBalanceRust
  exact bind_bind_some hg (bind_some h2 (bind_some (TranscriptStep.sample_run _) (bind_none (bind_some h1
    (bind_none hn)))))

/-- **`gkr0Run`** from `wtsRun` and the two scalars. -/
theorem gkr0_model {w : List E} {b sh ct : E} {tw t1 t2 : Model.TState} (h : (wtsRun l).run t = some ((w, b), tw))
    (h1 : Model.TM.nextScalar.run tw = some (sh, t1)) (h2 : Model.TM.nextScalar.run t1 = some (ct, t2)) :
    (gkr0Run l).run t = some ((w, b, sh, ct), t2) := by
  simp only [gkr0Run, StateT.run_bind, h, Option.bind_eq_bind, Option.bind_some, h1, h2]
  rfl

/-- **A panic of the contract, after `wtsRun`**, is one of the two scalars' (or later). -/
theorem vbb_fail {w : List E} {b : E} {tw : Model.TState} (h : (wtsRun l).run t = some ((w, b), tw))
    (hF : VerifyBusBalanceFail l bc t) :
    nextScalarFail tw ∨ ∃ sh t1, Model.TM.nextScalar.run tw = some (sh, t1) ∧
      (nextScalarFail t1 ∨ ∃ ct t3, Model.TM.nextScalar.run t1 = some (ct, t3)) := by
  obtain ⟨tg, t2, h1, h2, rfl, rfl⟩ := wts_dec h
  unfold grdRun at h1
  obtain ⟨⟨⟩, t', hr, hg⟩ := bind_some_inv h1
  have hd : busDepth l < 64 := hF.1
  have e : (Model.TM.require (busDepth l < 64)).run t = some ((), t) := by simp [StateT.run, Model.TM.require, hd]
  rw [e, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  rcases hF.2 with hg0 | ⟨_, tg', hg', w', t2', hs', b', tw', hb', hF⟩
  · exact absurd (grindFail_none hg0) (by unfold busDepth at hg; rw [hg]; simp)
  · unfold busDepth at hg
    rw [hg, Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨-, rfl⟩ := hg'
    rw [show (1 <<< 4 : Nat) = 16 from rfl, h2, Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    rw [TranscriptStep.sample_run, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rcases hF with h0 | ⟨sh, t1, hsh, hF⟩
    · exact .inl h0
    · exact .inr ⟨sh, t1, hsh, hF.elim .inl fun ⟨ct, t3, hct, _⟩ => .inr ⟨ct, t3, hct⟩⟩

/-! ## What the part keeps -/

/-- **What the part keeps** of the frame (`sp + 0x130`, `0x128`, `0x150`, `0x158`), the weights, the layouts and
the heap. -/
structure F8 (env : EnvH) (l : Model.LayoutRust) (live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) :
    Prop where
  fr : Fr env live0 R0 m0 regs m
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  weights : WeightsAt R0 m w wb
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (bL ++ wb) (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize))

/-- The writes of the inlined `next_scalar`s inside the transcript: its sponge's bytes and the cursor. -/
def TaW (R0 : Reg → Word) (x : Word) : Prop :=
  ((R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + 328) ∨ x = R0 .x12 + 336#64

theorem F8.wts {bL wb : List Hole} {w : List E} {b : E} {tw : Model.TState}
    (h : Wts env l t bs live0 R0 m0 τ0 live regs m bL wb w b tw) : F8 env l live0 R0 m0 τ0 live regs m bL wb w :=
  ⟨h.fr, h.lm, h.lb, h.alloc.2, h.depth, h.weights, h.layouts, h.heap⟩

/-- **`C555`, label 555**: `shared` (`v`) read and the cursor stored past it (at `tw` advanced by one), `beta` and
the pull length in the frame (`sp + 0xf8`, `0x100`, `0x108`), the transcript's address in `x13` and at `sp + 0x160`. -/
structure C555 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b : E) (tw : Model.TState) (v : E) : Prop where
  f8 : F8 env l live0 R0 m0 τ0 live regs m bL wb w
  ta : regs .x13 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  alloc : regs .x26 = allocW env
  words : LayoutRegs l R0 m0 regs
  sh : (regs .x8, regs .x9) = Model.limbs v
  x16 : regs .x16 = 2#64
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b
  plen : m.getMem (spOf R0 + 0x108#64) = BitVec.ofNat 64 l.pull.length
  tslot : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  transcript : TranscriptAtH env m (R0 .x12) { tw with streamOffset := tw.streamOffset + 1 } bs
  model : (wtsRun l).run t = some ((w, b), tw)
  elem : tw.proof.stream[tw.streamOffset]? = some v

theorem F8.withRegs {bL wb : List Hole} {w : List E} {regs' : Reg → Word} {M : MachineState}
    (h : F8 env l live0 R0 m0 τ0 live regs M bL wb w) (hx2 : regs' .x2 = spOf R0) :
    F8 env l live0 R0 m0 τ0 live regs' M bL wb w :=
  { h with fr := { h.fr with sp := hx2 } }

/-- **An `Err` at label 2078 from `F8`**: the budget is `vbbP`'s, past the weights'. -/
theorem F8.errG {bL wb : List Hole} {w : List E} {regs' : Reg → Word} {M : MachineState}
    (h : F8 env l live0 R0 m0 τ0 live regs M bL wb w) (hx2 : regs' .x2 = spOf R0) (h25 : regs' .x25 = R0 .x10)
    (h26 : regs' .x26 = allocW env) (h16 : regs' .x16 = 2#64)
    (hm : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t) :
    ErrG env l t live0 R0 m0 τ0 live regs' M bc bL wb w := by
  obtain ⟨τ, hτa, hτ⟩ := h.heap.budget
  have hs := vbbPSplit l bc
  dsimp only [gkrTop] at hs
  exact ⟨⟨⟨hx2, h.fr.frame, h.fr.saved⟩, hm, h26, h.layouts⟩, h25, by rw [h16]; decide, h.alloc8, h.weights,
    ⟨h.heap.perm, h.heap.allocator, ⟨τ, hτa, by omega⟩⟩⟩

/-- **`C580`, label 580**: `shared` (`v`) pushed (at `t1`, one scalar waiting, no challenge), the transcript's
address in `x14`, its proof's reference in `x12`, its cursor in `x11`, the count in `x10`. -/
structure C580 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b : E) (tw : Model.TState) (v : E) (t1 : Model.TState) : Prop where
  f8 : F8 env l live0 R0 m0 τ0 live regs m bL wb w
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  alloc : regs .x26 = allocW env
  push : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push ∧ regs .x19 = BitVec.ofNat 64 l.push.length
  ptrs : regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count
  clen : regs .x22 = BitVec.ofNat 64 l.count.length
  sh : (regs .x8, regs .x9) = Model.limbs v
  ta : regs .x14 = R0 .x12
  x12 : regs .x12 = m.getMem (R0 .x12 + 328#64)
  x11 : regs .x11 = m.getMem (R0 .x12 + 336#64)
  x10 : regs .x10 = 1#64
  x16 : regs .x16 = 2#64
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs b
  plen : m.getMem (spOf R0 + 0x108#64) = BitVec.ofNat 64 l.pull.length
  tslot : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  transcript : TranscriptAtH env m (R0 .x12) t1 bs
  model : (wtsRun l).run t = some ((w, b), tw) ∧ Model.TM.nextScalar.run tw = some (v, t1)
  ground : t1.sponge.ground = none ∧ t1.sponge.nPending = 1

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The proof's words** (`Proof.byteSize` bytes from its reference) are in a window and aligned. -/
theorem proof_win {M : MachineState} (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) {c : Nat}
    (hc : c + 8 ≤ GenF.Layouts.Proof.byteSize) (h8 : c % 8 = 0) :
    inWindow (M.getMem (R0 .x12 + 328#64) + BitVec.ofNat 64 c) 8 = true ∧
      (M.getMem (R0 .x12 + 328#64) + BitVec.ofNat 64 c).toNat % 8 = 0 := by
  have hr := V.pre.2.1.2.1.2.2.1
  have hal := (V.pre.2.1.2.1.1).proof.aligned
  have hw := V.win
  have h3 := hw.stackLimit_ge
  have h5 := hw.top_le
  rw [V.x2] at hr
  have e : M.getMem (R0 .x12 + 328#64) = proofAddr m0 (R0 .x12) := hpa
  rw [e]
  unfold ReadOk at hr
  simp only [GenF.Layouts.Proof.byteSize] at hr hc ⊢
  rcases hr with h | ⟨hw', -⟩
  · omega
  have ha : (BitVec.ofNat 64 ((proofAddr m0 (R0 .x12)).toNat / 8 * 8)).toNat = (proofAddr m0 (R0 .x12)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [inWindow_iff, ha] at hw'
  have et : (proofAddr m0 (R0 .x12) + BitVec.ofNat 64 c).toNat = (proofAddr m0 (R0 .x12)).toNat + c :=
    toNat_add_ofNat (by omega)
  rw [et, inWindow_iff]
  omega

/-- **The proof's words are off the frame**: below the function's `sp` or at or above `top`. -/
theorem proof_off {M : MachineState} (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) {c : Nat}
    (hc : c < GenF.Layouts.Proof.byteSize) :
    (M.getMem (R0 .x12 + 328#64) + BitVec.ofNat 64 c).toNat < (spOf R0).toNat ∨
      (spOf R0).toNat + 0x5d0 ≤ (M.getMem (R0 .x12 + 328#64) + BitVec.ofNat 64 c).toNat := by
  have hr := V.pre.2.1.2.1.2.2.1
  have hal := (V.pre.2.1.2.1.1).proof.aligned
  have hw := V.win
  have h5 := hw.top_le
  have hs := V.sp_toNat
  have hlim := V.lim
  rw [V.x2] at hr
  have e : M.getMem (R0 .x12 + 328#64) = proofAddr m0 (R0 .x12) := hpa
  rw [e]
  unfold ReadOk at hr
  simp only [GenF.Layouts.Proof.byteSize] at hr hc
  rcases hr with h | ⟨hw', hb⟩
  · omega
  have ha : (BitVec.ofNat 64 ((proofAddr m0 (R0 .x12)).toNat / 8 * 8)).toNat = (proofAddr m0 (R0 .x12)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [inWindow_iff, ha] at hw'
  rw [toNat_add_ofNat (by omega)]
  omega

/-- **`F8` across a store into the frame** below the layouts, off its four words. -/
theorem f8_store {bL wb : List Hole} {w : List E} {regs' : Reg → Word} {M : MachineState}
    (h : F8 env l live0 R0 m0 τ0 live regs M bL wb w) {c : Nat}
    (hc : c + 8 ≤ 0x128 ∨ (0x160 ≤ c ∧ c + 8 ≤ 0x218))
    (v : Word)
    (hx2 : regs' .x2 = spOf R0) :
    F8 env l live0 R0 m0 τ0 live regs' (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) bL wb w := by
  have ec := V.frame_toNat (c := c) (by omega)
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hne : ∀ d, d + 8 ≤ c ∨ c + 8 ≤ d → d < 0x5d0 → (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem
      (spOf R0 + BitVec.ofNat 64 d) = M.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd1 hd2 =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat (c := d) hd2, ec]; omega))
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  obtain ⟨hev, h16, h8⟩ := h.weights
  refine ⟨V.fr_store (by omega) v h.fr hx2, (hne 0x130 (by omega) (by decide)).trans h.lm,
    (hne 0x128 (by omega) (by decide)).trans h.lb, (hne 0x150 (by omega) (by decide)).trans h.alloc8,
    (hne 0x158 (by omega) (by decide)).trans h.depth,
    ⟨EVecAtH.keep hev ((FrameW.refl (· = spOf R0 + BitVec.ofNat 64 c) M).setMem rfl) ?_ ?_,
      (hne 0x2c0 (by omega) (by decide)).trans h16, by rw [hne 0x2c8 (by omega) (by decide)]; exact h8⟩,
    V.layouts_store (.inl (by omega)) v h.heap (fun b hb => List.mem_append_left _ hb) h.layouts,
    V.heap_store (by omega) v h.heap⟩
  · have e0 : ∀ d, spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2c0 + d) :=
      fun d => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> rw [e0] <;> intro he <;> have := congrArg BitVec.toNat he <;>
      rw [V.frame_toNat (by decide), ec] at this <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] at this <;> omega
  · intro b hb x h1 h2 he
    subst he
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _
      (List.mem_append_right _ hb)))
    omega

/-- **`F8` across writes inside the transcript** (`TaW`), with the frame's words. -/
theorem f8_ta {bL wb : List Hole} {w : List E} {regs' : Reg → Word} {M M' : MachineState}
    (h : F8 env l live0 R0 m0 τ0 live regs M bL wb w) (hf : FrameW (TaW R0) M M') (hx2 : regs' .x2 = spOf R0) :
    F8 env l live0 R0 m0 τ0 live regs' M' bL wb w ∧
      ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < top.toNat → M'.getMem x = M.getMem x := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hh := h.heap
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hh.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := hh.budget
  have hoT := V.pre.2.1.2.2.1
  have e336 : (R0 .x12 + 336#64).toNat = (R0 .x12).toNat + 336 := toNat_add_ofNat (by omega)
  -- a write is a transcript byte
  have hWt : ∀ x, TaW R0 x → (R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + 360 := fun x hx => by
    rcases hx with ⟨h1, h2⟩ | rfl
    · omega
    · omega
  have hfr : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < top.toNat → M'.getMem x = M.getMem x :=
    fun x h1 h2 => hf x fun hw => by
      obtain ⟨h3, h4⟩ := hWt x hw
      have := V.ta_off h3 (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
      omega
  have hW : ∀ x, TaW R0 x → ¬ StepW env live env.stackLimit x := fun x hx => by
    obtain ⟨h3, h4⟩ := hWt x hx
    exact V.notStep_ta hl (by omega) h3 (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have hA' := allocAt_frameW hA hf hW
  have hown : ∀ x, TaW R0 x → ∀ b ∈ bL ++ wb, ¬ (b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size) :=
    fun x hx => by
    obtain ⟨h3, h4⟩ := hWt x hx
    exact off_own hh.perm hA hoT h3 (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  obtain ⟨hev, h16, h8⟩ := h.weights
  have hfr' : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hfr _ (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
  refine ⟨⟨⟨hx2, h.fr.frame.trans hf fun a ha => ?_, Saved.keep' h.fr.saved (by omega) fun a h1 h2 =>
    hfr a (by omega) (by omega), ?_⟩, (hfr' 0x130 (by decide)).trans h.lm, (hfr' 0x128 (by decide)).trans h.lb,
    (hfr' 0x150 (by decide)).trans h.alloc8, (hfr' 0x158 (by decide)).trans h.depth,
    ⟨EVecAtH.keep hev hf ?_ fun b hb x h1 h2 hw => hown x hw b (List.mem_append_right _ hb) ⟨h1, h2⟩,
      (hfr' 0x2c0 (by decide)).trans h16, by rw [hfr' 0x2c8 (by decide)]; exact h8⟩, ?_,
    ⟨hh.perm, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩⟩, hfr⟩
  · obtain ⟨h3, h4⟩ := hWt a ha
    exact .inr (.inr (.inr (.inr ⟨h3, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)))
  · have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
        (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
    unfold proofAddr
    rw [hf _ fun hw => ?_]
    · exact h.fr.proof
    rcases hw with ⟨h3, h4⟩ | he
    · simp only [e, GenF.Layouts.Transcript.proof] at h3 h4; omega
    · have := congrArg BitVec.toNat he
      simp only [e, e336, GenF.Layouts.Transcript.proof] at this; omega
  · have hoff : ∀ c, c < 0x5d0 → ¬ TaW R0 (spOf R0 + BitVec.ofNat 64 c) := fun c hc hw => by
      obtain ⟨h3, h4⟩ := hWt _ hw
      have := V.ta_off h3 (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
      rw [V.frame_toNat hc] at this; omega
    have e0 : ∀ d, d < 0x18 → spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2c0 + d) :=
      fun d _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    exact ⟨by rw [e0 _ (by decide)]; exact hoff _ (by decide), by rw [e0 _ (by decide)]; exact hoff _ (by decide),
      by rw [e0 _ (by decide)]; exact hoff _ (by decide)⟩
  · refine LayoutsAt.keep h.layouts (by omega) fun x hx => hf x fun hw => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩
    · obtain ⟨h3, h4⟩ := hWt x hw
      have := V.ta_off h3 (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
      omega
    · exact hown x hw c (List.mem_append_left _ hc) ⟨h1, h2⟩

end Vx

set_option maxHeartbeats 800000 in
/-- **Labels 534 to 554**: `shared`'s read, to `C555`; its stream exhausted, to `ErrG`. -/
theorem wts_c555 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E} {b : E} {tw : Model.TState}
    (h : Wts env l t bs live0 R0 m0 τ0 live regs m bL wb w b tw)
    (hk : ∀ regs' m' v, C555 env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b tw v →
      Run p i Q ret top rest m0 1110 regs' m')
    (hE : ∀ regs' m', ErrG env l t live0 R0 m0 τ0 live regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 1068 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨hg0, hn0⟩ := wts_ground h.model
  obtain ⟨g100, a100⟩ := hdr_win V (c := 0x100) hnD hw (by decide) (by decide)
  obtain ⟨g108, a108⟩ := hdr_win V (c := 0x108) hnD hw (by decide) (by decide)
  obtain ⟨gf8, af8⟩ := hdr_win V (c := 0xf8) hnD hw (by decide) (by decide)
  obtain ⟨g160, a160⟩ := hdr_win V (c := 0x160) hnD hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g100 g108 a100 a108 gf8 af8 g160 a160
  have tw' : ∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w328 := tw' 328 (by decide)
  have w336 := tw' 336 (by decide)
  have w00 := V.ta_win (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  obtain ⟨p16, a16⟩ := V.proof_win h.fr.proof (c := 16) (by decide) (by decide)
  obtain ⟨p8, -⟩ := V.proof_win h.fr.proof (c := 8) (by decide) (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1084, 4156] with [hL, hnD]
  all_goals try first
    | with_reducible exact w328 | with_reducible exact w336 | with_reducible exact p16
  all_goals subst hP
  swap
  · -- the stream exhausted: `ErrG`
    have hx := TranscriptStep.nextScalar_exhausted h.transcript hc
    refine hE _ _ (F8.errG (F8.wts h) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x26 ..).trans h.alloc.1) (Tactic.rf_get_x16 ..) ⟨vbb_ns1 h.model hx, fun hF => ?_⟩) hcd
    rcases vbb_fail h.model hF with h0 | ⟨sh, t1, h1, -⟩
    · exact not_nextScalarFail hg0 h0
    · rw [hx] at h1; cases h1
  have e100 : top + 18446744073709550384#64 = spOf R0 + BitVec.ofNat 64 0x100 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e108 : top + 18446744073709550392#64 = spOf R0 + BitVec.ofNat 64 0x108 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  rw [e100, e108]
  have F0 := V.f8_store (F8.wts h) (c := 0x100) (by decide) (regs .x15) h.fr.sp
  have F1 := V.f8_store F0 (c := 0x108) (by decide) (regs .x18) h.fr.sp
  have T1 := V.tr_store (c := 0x108) (by decide) (regs .x18) F0.heap
    (V.tr_store (c := 0x100) (by decide) (regs .x15) h.heap h.transcript h.fr.proof) F0.fr.proof
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have kf : ∀ x : Word, x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x5d0 ≤ x.toNat →
      ((m.setMem (spOf R0 + BitVec.ofNat 64 0x100) (regs .x15)).setMem (spOf R0 + BitVec.ofNat 64 0x108)
        (regs .x18)).getMem x = m.getMem x := fun x hx => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat (by decide)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat (by decide)]; omega))]
  have k100 : ((m.setMem (spOf R0 + BitVec.ofNat 64 0x100) (regs .x15)).setMem (spOf R0 + BitVec.ofNat 64 0x108)
      (regs .x18)).getMem (spOf R0 + BitVec.ofNat 64 0x100) = regs .x15 := by
    have ne : spOf R0 + BitVec.ofNat 64 0x108 ≠ spOf R0 + BitVec.ofNat 64 0x100 :=
      Tactic.ne_of_toNat (by rw [V.frame_toNat (by decide), V.frame_toNat (by decide)]; omega)
    rw [MachineState.getMem_setMem_ne ne.symm, MachineState.getMem_setMem_eq]
  have k108 : ((m.setMem (spOf R0 + BitVec.ofNat 64 0x100) (regs .x15)).setMem (spOf R0 + BitVec.ofNat 64 0x108)
      (regs .x18)).getMem (spOf R0 + BitVec.ofNat 64 0x108) = regs .x18 := MachineState.getMem_setMem_eq
  obtain ⟨v, hv, hE, hp8, hpb, hpt, hv0, hv1⟩ := TranscriptStep.elem h.transcript hc
  have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
  have hbot : env.alloc.bottom = 0x20000000 := by rw [V.hae]; rfl
  have hsl := hw.stackLimit_ge
  have hlt := (List.getElem?_eq_some_iff.1 hv).1
  have hE8 : (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 +
      8#64).toNat = (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64)).toNat + 16 * tw.streamOffset + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
  have k8 := kf (m.getMem (R0 .x12 + 328#64) + 8#64) (V.proof_off h.fr.proof (c := 8) (by decide))
  have kE := kf _ (.inl (by rw [hE]; omega))
  have kE8 := kf _ (.inl (by rw [hE8]; omega))
  have k0 := kf (R0 .x12) (by omega)
  have hc1 : ((m.setMem (spOf R0 + BitVec.ofNat 64 0x100) (regs .x15)).setMem
      (spOf R0 + BitVec.ofNat 64 0x108) (regs .x18)).code = m.code := by simp only [MachineState.code_setMem]
  generalize hM1 : ((m.setMem (spOf R0 + BitVec.ofNat 64 0x100) (regs .x15)).setMem
    (spOf R0 + BitVec.ofNat 64 0x108) (regs .x18)) = M1 at F1 T1 kf k8 kE kE8 k0 k100 k108 hc1 ⊢
  have we : inWindow (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4) 8 :=
    by rw [k8, inWindow_iff, hE]; omega
  have ae : (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4).toNat % 8 = 0 :=
    by rw [k8, hE]; omega
  have we8 : inWindow (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 + 8#64)
    8 := by rw [k8, inWindow_iff, hE8]; omega
  have ae8 : (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 + 8#64).toNat %
    8 = 0 := by rw [k8, hE8]; omega
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [1110, 5066] with [hL, hnD]
  all_goals try first
    | with_reducible exact p8 | with_reducible exact w00 | with_reducible exact we | with_reducible exact we8
    | with_reducible exact w336
  all_goals try first
    | with_reducible exact (hw.after hc1).noCodeAt w336 (by decide)
  all_goals subst hP
  -- a ground challenge waits: dead
  rotate_left
  all_goals try (exfalso; rw [k0] at hc; exact hc ((TranscriptStep.ground_word
    (TranscriptStep.sponge0 h.transcript)).elim (fun h => h.2) fun h => absurd hg0 h.1))
  -- to `C555`
  have ef8 : top + 18446744073709550376#64 = spOf R0 + BitVec.ofNat 64 0xf8 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e160 : top + 18446744073709550480#64 = spOf R0 + BitVec.ofNat 64 0x160 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hso : m.getMem (R0 .x12 + 336#64) = BitVec.ofNat 64 tw.streamOffset := h.transcript.streamOffset
  rw [ef8, e160, hso]
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := F1.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => F1.heap.perm.symm.subset (List.mem_append_right _ hb)
  have T2 := TranscriptStep.nextScalar_cursor T1 (V.bs_apart hA hl) hv
  obtain ⟨F2, kf2⟩ := V.f8_ta F1 ((FrameW.refl (TaW R0) M1).setMem (v := BitVec.ofNat 64 tw.streamOffset + 1#64)
    (.inr rfl)) (regs' := regs) h.fr.sp
  have F3 := V.f8_store (V.f8_store F2 (c := 0xf8) (by decide) (regs .x14) h.fr.sp) (c := 0x160) (by decide)
    (R0 .x12) h.fr.sp
  have T3 := V.tr_store (c := 0x160) (by decide) (R0 .x12) (V.f8_store F2 (c := 0xf8) (by decide) (regs .x14)
    h.fr.sp).heap (V.tr_store (c := 0xf8) (by decide) (regs .x14) F2.heap T2 F2.fr.proof)
    (V.f8_store F2 (c := 0xf8) (by decide) (regs .x14) h.fr.sp).fr.proof
  have nf : ∀ c d : Nat, c < 0x5d0 → d < 0x5d0 → c ≠ d →
      spOf R0 + BitVec.ofNat 64 c ≠ spOf R0 + BitVec.ofNat 64 d := fun c d hc hd hcd =>
    Tactic.ne_of_toNat (by rw [V.frame_toNat hc, V.frame_toNat hd]; omega)
  have k3 : ∀ c, c < 0x5d0 → c ≠ 0xf8 → c ≠ 0x160 →
      (((M1.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 tw.streamOffset + 1#64)).setMem
        (spOf R0 + BitVec.ofNat 64 0xf8) (regs .x14)).setMem (spOf R0 + BitVec.ofNat 64 0x160) (R0 .x12)).getMem
        (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 => by
    rw [MachineState.getMem_setMem_ne (nf _ _ hc (by decide) h2),
      MachineState.getMem_setMem_ne (nf _ _ hc (by decide) h1),
      kf2 _ (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)]
  refine hk _ _ v ⟨F3.withRegs ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm), Tactic.rf_get_x13 ..,
    (Tactic.rf_get_x25 ..).trans h.res, (Tactic.rf_get_x27 ..).trans h.la,
    (Tactic.rf_get_x26 ..).trans h.alloc.1,
    ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
      (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
      (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩,
    ?_, Tactic.rf_get_x16 .., ?_, ?_, MachineState.getMem_setMem_eq, T3, h.model, hv⟩ ?_
  · rw [Tactic.rf_get_x8, Tactic.rf_get_x9, k8, ← hso, kE, kE8, hv0, hv1]
  · rw [MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq,
      show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl, k3 _ (by decide) (by decide) (by decide), k100]
    exact h.beta
  · rw [show (0x108#64 : Word) = BitVec.ofNat 64 0x108 from rfl, k3 _ (by decide) (by decide) (by decide), k108]
    exact h.words.pullLen
  · simp only [MachineState.code_setMem]
    exact hc1.trans hcd

set_option maxHeartbeats 800000 in
/-- **Labels 555 to 579**: `shared`'s push, from `C555` to `C580`. -/
theorem c555_c580 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E} {b v : E} {tw : Model.TState}
    (h : C555 env l t bs live0 R0 m0 τ0 live regs m bL wb w b tw v)
    (hk : ∀ regs' m' t1, C580 env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b tw v t1 →
      Run p i Q ret top rest m0 1160 regs' m') :
    Run p i Q ret top rest m0 1110 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hT := h.transcript
  have hn := hT.nowrap
  have hal := hT.aligned
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  obtain ⟨hg0, hn0⟩ := wts_ground h.model
  have hcnt : m.getMem (R0 .x12 + 320#64) = BitVec.ofNat 64 tw.sponge.nPending := hT.count.1
  have tw' : ∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w320 := tw' 320 (by decide)
  have w328 := tw' 328 (by decide)
  have w336 := tw' 336 (by decide)
  obtain ⟨g160, a160⟩ := hdr_win V (c := 0x160) hnD hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g160 a160
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x13 = R0 .x12 := ⟨h.f8.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1142, 1116, 7128] with [hL, hnD]
  all_goals try first
    | with_reducible exact w320 | with_reducible exact g160
  all_goals subst hP
  all_goals try (exfalso; rw [hcnt, hn0] at hc; revert hc; decide)
  have e160 : top + 18446744073709550480#64 = spOf R0 + BitVec.ofNat 64 0x160 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  rw [e160, h.tslot, hcnt]
  have ws : ∀ c, c + 8 ≤ 360 → inWindow (R0 .x12 + ((BitVec.ofNat 64 tw.sponge.nPending <<< 4) +
      (BitVec.ofNat 64 tw.sponge.nPending <<< 3)) + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    rw [TranscriptStep.slot_addr]; exact tw' _ (by omega)
  have ha8 : ∀ c, c + 8 ≤ 360 → c % 8 = 0 → (R0 .x12 + ((BitVec.ofNat 64 tw.sponge.nPending <<< 4) +
      (BitVec.ofNat 64 tw.sponge.nPending <<< 3)) + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c hc h8 => by
    rw [TranscriptStep.slot_addr, toNat_add_ofNat (by omega)]; omega
  have ws0 := ws 224 (by omega)
  have ws1 := ws 232 (by omega)
  have ws2 := ws 240 (by omega)
  have as0 := ha8 224 (by omega) (by decide)
  have as1 := ha8 232 (by omega) (by decide)
  have as2 := ha8 240 (by omega) (by decide)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [1160] with [hL, hnD]
  all_goals try first
    | with_reducible exact w320 | with_reducible exact w328 | with_reducible exact w336
    | with_reducible exact ws0 | with_reducible exact ws1 | with_reducible exact ws2
  all_goals try first
    | with_reducible exact hw.noCodeAt ws0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt ws1 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt ws2 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w320 (by decide)
  subst hP
  simp only [TranscriptStep.slot_addr]
  have nt : ∀ j k, j < 360 → k < 360 → j ≠ k → R0 .x12 + BitVec.ofNat 64 j ≠ R0 .x12 + BitVec.ofNat 64 k :=
    fun j k hj hk hjk => Proof.Transcript.add_ne_add hn hj hk hjk
  have hn4 : tw.sponge.nPending ≠ 4 := by omega
  have r0 : (m.setMem (R0 .x12 + BitVec.ofNat 64 (24 * tw.sponge.nPending + 224)) (regs .x8)).getMem
      (R0 .x12 + 320#64) = BitVec.ofNat 64 tw.sponge.nPending := by
    rw [MachineState.getMem_setMem_ne (nt 320 _ (by decide) (by omega) (by omega)), hcnt]
  have hx8 : regs .x8 = (Model.limbs v).1 := congrArg Prod.fst h.sh
  have hx9 : regs .x9 = (Model.limbs v).2 := congrArg Prod.snd h.sh
  rw [r0, hx8, hx9]
  have hT2 := TranscriptStep.nextScalar_noDuplex hT hn4
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.f8.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.f8.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨hrun, hT3⟩ := TranscriptStep.nextScalar_push hT2 (V.bs_apart hA hl) h.elem hg0
  rw [TranscriptStep.base_ne hn4] at hrun hT3
  have et : ∀ c, c < 360 → (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have tw0 : ∀ c, c + 8 ≤ 328 → TaW R0 (R0 .x12 + BitVec.ofNat 64 c) := fun c hc =>
    .inl ⟨by rw [et c (by omega)]; omega, by rw [et c (by omega)]; omega⟩
  obtain ⟨F2, kf2⟩ := V.f8_ta h.f8 (((((FrameW.refl (TaW R0) m).setMem
    (tw0 (24 * tw.sponge.nPending + 224) (by omega))).setMem (tw0 (24 * tw.sponge.nPending + 232) (by omega))).setMem
    (tw0 (24 * tw.sponge.nPending + 240) (by omega))).setMem (tw0 320 (by decide))) (regs' := regs) h.f8.fr.sp
  have k3 : ∀ c, c < 0x5d0 → (Proof.Transcript.pushMem m (R0 .x12) tw.sponge.nPending (Model.limbs v).1
      (Model.limbs v).2 1#64).getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => kf2 _ (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; have := V.sp_toNat; omega)
  have n328 := fun s (hs : s < 328) => nt 328 s (by decide) (by omega) (by omega)
  have n336 := fun s (hs : s < 328) => nt 336 s (by decide) (by omega) (by omega)
  refine hk _ _ _ ⟨F2.withRegs ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm), (Tactic.rf_get_x25 ..).trans h.res,
    (Tactic.rf_get_x27 ..).trans h.la, (Tactic.rf_get_x26 ..).trans h.alloc,
    ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen⟩,
    ⟨(Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x24 ..).trans h.words.countPtr⟩,
    (Tactic.rf_get_x22 ..).trans h.words.countLen, by rw [Tactic.rf_get_x8, Tactic.rf_get_x9], Tactic.rf_get_x14 ..,
    ?_, ?_, by rw [Tactic.rf_get_x10, hn0]; rfl, (Tactic.rf_get_x16 ..).trans h.x16, ?_, ?_, ?_, hT3,
    ⟨h.model, hrun⟩,
    ⟨nextScalar_ground0 hrun, by simp [Model.SpongeRust.push, hn0]⟩⟩ ?_
  · rw [Tactic.rf_get_x12]
    simp only [MachineState.getMem_setMem_ne (n328 _ (by decide : 320 < 328)),
      MachineState.getMem_setMem_ne (n328 (24 * tw.sponge.nPending + 240) (by omega)),
      MachineState.getMem_setMem_ne (n328 (24 * tw.sponge.nPending + 232) (by omega)),
      MachineState.getMem_setMem_ne (n328 (24 * tw.sponge.nPending + 224) (by omega))]
  · rw [Tactic.rf_get_x11]
    simp only [MachineState.getMem_setMem_ne (n336 _ (by decide : 320 < 328)),
      MachineState.getMem_setMem_ne (n336 (24 * tw.sponge.nPending + 240) (by omega)),
      MachineState.getMem_setMem_ne (n336 (24 * tw.sponge.nPending + 232) (by omega)),
      MachineState.getMem_setMem_ne (n336 (24 * tw.sponge.nPending + 224) (by omega))]
  · rw [show (0xf8#64 : Word) = BitVec.ofNat 64 0xf8 from rfl, show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl,
      k3 _ (by decide), k3 _ (by decide)]
    exact h.beta
  · rw [show (0x108#64 : Word) = BitVec.ofNat 64 0x108 from rfl, k3 _ (by decide)]
    exact h.plen
  · rw [show (0x160#64 : Word) = BitVec.ofNat 64 0x160 from rfl, k3 _ (by decide)]
    exact h.tslot
  · simp only [MachineState.code_setMem]
    exact hcd

set_option maxHeartbeats 800000 in
/-- **Labels 580 to 618**: `count`'s read and push, from `C580` to `Gkr0`; its stream exhausted, to `ErrG`. -/
theorem c580_gkr0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E} {b v : E} {tw t1 : Model.TState}
    (h : C580 env l t bs live0 R0 m0 τ0 live regs m bL wb w b tw v t1)
    (hk : ∀ regs' m' ct tc, Gkr0 env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b v ct tc →
      Run p i Q ret top rest m0 1238 regs' m')
    (hE : ∀ regs' m', ErrG env l t live0 R0 m0 τ0 live regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 1160 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hT := h.transcript
  have hn := hT.nowrap
  have hal := hT.aligned
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
  have hbot : env.alloc.bottom = 0x20000000 := by rw [V.hae]; rfl
  have hsl := hw.stackLimit_ge
  obtain ⟨hg1, hn1⟩ := h.ground
  have tw' : ∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w336 := tw' 336 (by decide)
  have w00 := V.ta_win (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  obtain ⟨p16, a16⟩ := V.proof_win h.f8.fr.proof (c := 16) (by decide) (by decide)
  obtain ⟨p8, a8⟩ := V.proof_win h.f8.fr.proof (c := 8) (by decide) (by decide)
  obtain ⟨gf0, af0⟩ := hdr_win V (c := 0xf0) hnD hw (by decide) (by decide)
  obtain ⟨ge8, ae8⟩ := hdr_win V (c := 0xe8) hnD hw (by decide) (by decide)
  obtain ⟨gd0, ad0⟩ := hdr_win V (c := 0xd0) hnD hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at gf0 af0 ge8 ae8 gd0 ad0
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x14 = R0 .x12 ∧
      regs .x12 = m.getMem (R0 .x12 + 328#64) ∧ regs .x11 = m.getMem (R0 .x12 + 336#64) ∧ regs .x10 = 1#64 :=
    ⟨h.f8.fr.sp.trans V.sp_eq, h.ta, h.x12, h.x11, h.x10⟩
  have ew : m.getMem (R0 .x12 + 336#64) < m.getMem (m.getMem (R0 .x12 + 328#64) + 16#64) →
      inWindow (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4) 8 = true ∧
      (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4).toNat % 8 = 0 ∧
      inWindow (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 + 8#64) 8 = true ∧
      (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 + 8#64).toNat % 8 = 0 :=
    fun hc => by
    obtain ⟨v, hv, hE, hp8, hpb, hpt, -, -⟩ := TranscriptStep.elem hT hc
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 +
        8#64).toNat = (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64)).toNat + 16 * t1.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [inWindow_iff, hE]; omega
    · rw [hE]; omega
    · rw [inWindow_iff, hE8]; omega
    · rw [hE8]; omega
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1220, 4156, 6994, 1194, 7170] with [hL, hnD]
  all_goals try first
    | with_reducible exact p16 | with_reducible exact p8 | with_reducible exact w00 | with_reducible exact w336
    | with_reducible exact (ew hc).1 | with_reducible exact (ew hc).2.1 | with_reducible exact (ew hc).2.2.1
    | with_reducible exact (ew hc).2.2.2 | with_reducible exact hw.noCodeAt w336 (by decide)
  all_goals subst hP
  all_goals try (exfalso; revert hc; decide)
  rotate_left
  · exfalso
    exact hc ((TranscriptStep.ground_word (TranscriptStep.sponge0 hT)).elim (fun h => h.2) fun h => absurd hg1 h.1)
  · -- the stream exhausted: `ErrG`
    have hx := TranscriptStep.nextScalar_exhausted hT hc
    obtain ⟨g0, -⟩ := wts_ground h.model.1
    refine hE _ _ (F8.errG h.f8 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x26 ..).trans h.alloc) ((Tactic.rf_get_x16 ..).trans h.x16)
      ⟨vbb_ns2 h.model.1 h.model.2 hx, fun hF => ?_⟩) hcd
    rcases vbb_fail h.model.1 hF with h0 | ⟨sh, t3, h1, h2⟩
    · exact not_nextScalarFail g0 h0
    · rw [h.model.2, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases h2 with h2 | ⟨ct, t4, h3⟩
      · exact not_nextScalarFail hg1 h2
      · rw [hx] at h3; cases h3
  -- at 1220: the cursor and the frame's words stored
  obtain ⟨ct, hv, -, -, -, -, hv0, hv1⟩ := TranscriptStep.elem hT hc_1
  have hso : m.getMem (R0 .x12 + 336#64) = BitVec.ofNat 64 t1.streamOffset := hT.streamOffset
  have ef0 : top + 18446744073709550368#64 = spOf R0 + BitVec.ofNat 64 0xf0 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee8 : top + 18446744073709550360#64 = spOf R0 + BitVec.ofNat 64 0xe8 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ed0 : top + 18446744073709550336#64 = spOf R0 + BitVec.ofNat 64 0xd0 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  rw [hv0, hv1, hso, ef0, ee8, ed0]
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.f8.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.f8.heap.perm.symm.subset (List.mem_append_right _ hb)
  have T2 := TranscriptStep.nextScalar_cursor hT (V.bs_apart hA hl) hv
  obtain ⟨F2, kf2⟩ := V.f8_ta h.f8 ((FrameW.refl (TaW R0) m).setMem (v := BitVec.ofNat 64 t1.streamOffset + 1#64)
    (.inr rfl)) (regs' := regs) h.f8.fr.sp
  have F3 := V.f8_store F2 (c := 0xf0) (by decide) (Model.limbs ct).1 h.f8.fr.sp
  have F4 := V.f8_store F3 (c := 0xe8) (by decide) (Model.limbs ct).2 h.f8.fr.sp
  have F5 := V.f8_store F4 (c := 0xd0) (by decide) (regs .x22) h.f8.fr.sp
  have T5 := V.tr_store (c := 0xd0) (by decide) (regs .x22) F4.heap (V.tr_store (c := 0xe8) (by decide)
    (Model.limbs ct).2 F3.heap (V.tr_store (c := 0xf0) (by decide) (Model.limbs ct).1 F2.heap T2 F2.fr.proof)
    F3.fr.proof) F4.fr.proof
  have nf : ∀ c d : Nat, c < 0x5d0 → d < 0x5d0 → c ≠ d →
      spOf R0 + BitVec.ofNat 64 c ≠ spOf R0 + BitVec.ofNat 64 d := fun c d hc hd hcd =>
    Tactic.ne_of_toNat (by rw [V.frame_toNat hc, V.frame_toNat hd]; omega)
  have k3 : ∀ c, c < 0x5d0 → c ≠ 0xf0 → c ≠ 0xe8 → c ≠ 0xd0 →
      ((((m.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 t1.streamOffset + 1#64)).setMem
        (spOf R0 + BitVec.ofNat 64 0xf0) (Model.limbs ct).1).setMem (spOf R0 + BitVec.ofNat 64 0xe8)
        (Model.limbs ct).2).setMem (spOf R0 + BitVec.ofNat 64 0xd0) (regs .x22)).getMem
        (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 h3 => by
    rw [MachineState.getMem_setMem_ne (nf _ _ hc (by decide) h3),
      MachineState.getMem_setMem_ne (nf _ _ hc (by decide) h2),
      MachineState.getMem_setMem_ne (nf _ _ hc (by decide) h1),
      kf2 _ (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)]
  have kf0 : ((((m.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 t1.streamOffset + 1#64)).setMem
        (spOf R0 + BitVec.ofNat 64 0xf0) (Model.limbs ct).1).setMem (spOf R0 + BitVec.ofNat 64 0xe8)
        (Model.limbs ct).2).setMem (spOf R0 + BitVec.ofNat 64 0xd0) (regs .x22)).getMem
        (spOf R0 + BitVec.ofNat 64 0xf0) = (Model.limbs ct).1 := by
    rw [MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have ke8 : ((((m.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 t1.streamOffset + 1#64)).setMem
        (spOf R0 + BitVec.ofNat 64 0xf0) (Model.limbs ct).1).setMem (spOf R0 + BitVec.ofNat 64 0xe8)
        (Model.limbs ct).2).setMem (spOf R0 + BitVec.ofNat 64 0xd0) (regs .x22)).getMem
        (spOf R0 + BitVec.ofNat 64 0xe8) = (Model.limbs ct).2 := by
    rw [MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have kd0 : ((((m.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 t1.streamOffset + 1#64)).setMem
        (spOf R0 + BitVec.ofNat 64 0xf0) (Model.limbs ct).1).setMem (spOf R0 + BitVec.ofNat 64 0xe8)
        (Model.limbs ct).2).setMem (spOf R0 + BitVec.ofNat 64 0xd0) (regs .x22)).getMem
        (spOf R0 + BitVec.ofNat 64 0xd0) = regs .x22 := MachineState.getMem_setMem_eq
  have k160 := k3 0x160 (by decide) (by decide) (by decide) (by decide)
  have e160 : top + 18446744073709550480#64 = spOf R0 + BitVec.ofNat 64 0x160 := by
    rw [V.sp_eq, BitVec.add_assoc]; rfl
  rw [h.tslot, ← e160] at k160
  have hc2 : ((((m.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 t1.streamOffset + 1#64)).setMem
      (spOf R0 + BitVec.ofNat 64 0xf0) (Model.limbs ct).1).setMem (spOf R0 + BitVec.ofNat 64 0xe8)
      (Model.limbs ct).2).setMem (spOf R0 + BitVec.ofNat 64 0xd0) (regs .x22)).code = m.code := by
    simp only [MachineState.code_setMem]
  generalize hM2 : ((((m.setMem (R0 .x12 + 336#64) (BitVec.ofNat 64 t1.streamOffset + 1#64)).setMem
      (spOf R0 + BitVec.ofNat 64 0xf0) (Model.limbs ct).1).setMem (spOf R0 + BitVec.ofNat 64 0xe8)
      (Model.limbs ct).2).setMem (spOf R0 + BitVec.ofNat 64 0xd0) (regs .x22)) = M2 at F5 T5 k3 kf0 ke8 kd0 k160 hc2 ⊢
  obtain ⟨g160, a160⟩ := hdr_win V (c := 0x160) hnD hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g160 a160
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [1222] with [hL, hnD]
  subst hP
  rw [k160]
  have hw2 : WindowsH env top M2 := hw.after hc2
  have w248 : inWindow (R0 .x12 + 248#64) 8 = true := tw' 248 (by decide)
  have w256 : inWindow (R0 .x12 + 256#64) 8 = true := tw' 256 (by decide)
  have w264 : inWindow (R0 .x12 + 264#64) 8 = true := tw' 264 (by decide)
  have w320 : inWindow (R0 .x12 + 320#64) 8 = true := tw' 320 (by decide)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [1238] with [hL, hnD]
  all_goals try first
    | with_reducible exact w248 | with_reducible exact w256 | with_reducible exact w264
    | with_reducible exact w320 | with_reducible exact hw2.noCodeAt w248 (by decide)
  all_goals try first
    | with_reducible exact (hw2.after (by simp only [MachineState.code_setMem])).noCodeAt w256 (by decide)
    | with_reducible exact (hw2.after (by simp only [MachineState.code_setMem])).noCodeAt w264 (by decide)
    | with_reducible exact (hw2.after (by simp only [MachineState.code_setMem])).noCodeAt w320 (by decide)
  subst hP
  -- at 1238: `count` pushed
  have hn4 : t1.sponge.nPending ≠ 4 := by omega
  have hc5 : M2.getMem (R0 .x12 + 320#64) = BitVec.ofNat 64 1 := by rw [T5.count.1]; exact congrArg _ hn1
  rw [hc5]
  have hpm : (((M2.setMem (R0 .x12 + 248#64) (Model.limbs ct).1).setMem (R0 .x12 + 256#64) (Model.limbs ct).2).setMem
      (R0 .x12 + 264#64) 1#64).setMem (R0 .x12 + 320#64) (BitVec.ofNat 64 1 + 1#64) =
      Proof.Transcript.pushMem M2 (R0 .x12) 1 (Model.limbs ct).1 (Model.limbs ct).2 1#64 := rfl
  rw [hpm]
  have T6 := TranscriptStep.nextScalar_noDuplex T5 hn4
  obtain ⟨τ', ⟨g', hA', -, -⟩, -⟩ := F5.heap.budget
  have hl' : ∀ b ∈ live0, b ∈ live := fun b hb => F5.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨hrun, hT7⟩ := TranscriptStep.nextScalar_push T6 (V.bs_apart hA' hl') hv hg1
  rw [TranscriptStep.base_ne hn4] at hrun hT7
  rw [hn1] at hT7
  have et : ∀ c, c < 360 → (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have tw0 : ∀ c, c + 8 ≤ 328 → TaW R0 (R0 .x12 + BitVec.ofNat 64 c) := fun c hc =>
    .inl ⟨by rw [et c (by omega)]; omega, by rw [et c (by omega)]; omega⟩
  obtain ⟨F6, kf6⟩ := V.f8_ta F5 (((((FrameW.refl (TaW R0) M2).setMem (tw0 248 (by decide))).setMem
    (tw0 256 (by decide))).setMem (tw0 264 (by decide))).setMem (tw0 320 (by decide))) (regs' := regs) h.f8.fr.sp
  have k6 : ∀ c, c < 0x5d0 → (Proof.Transcript.pushMem M2 (R0 .x12) 1 (Model.limbs ct).1 (Model.limbs ct).2
      1#64).getMem (spOf R0 + BitVec.ofNat 64 c) = M2.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => kf6 _ (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; have := V.sp_toNat; omega)
  have F7 := F6.withRegs (regs' := Tactic.rf (regs .x0) (regs .x1) (top + 18446744073709550128#64) (regs .x3)
    (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x8) (regs .x9) (R0 .x12 + 24#64) (BitVec.ofNat 64 1 + 1#64)
    (1#64) (R0 .x12) (R0 .x12) (Model.limbs ct).1 (Model.limbs ct).2 (regs .x17) (4#64) (regs .x19) (regs .x20)
    (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29)
    (regs .x30) (regs .x31)) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
  refine hk _ _ ct _ ⟨F7.fr, ⟨?_, (Tactic.rf_get_x25 ..).trans h.res, (Tactic.rf_get_x27 ..).trans h.la, F7.lm,
    F7.lb, ?_, F7.weights, F7.layouts, ⟨(Tactic.rf_get_x26 ..).trans h.alloc, F7.alloc8⟩,
    ⟨(Tactic.rf_get_x21 ..).trans h.push.1, (Tactic.rf_get_x19 ..).trans h.push.2⟩, ?_, ?_⟩,
    ⟨(Tactic.rf_get_x20 ..).trans h.ptrs.1, (Tactic.rf_get_x24 ..).trans h.ptrs.2⟩, F7.depth,
    by rw [Tactic.rf_get_x8, Tactic.rf_get_x9]; exact h.sh, ⟨by rw [Tactic.rf_get_x15, Tactic.rf_get_x16], ?_⟩,
    F7.heap, hT7, gkr0_model h.model.1 h.model.2 hrun⟩ ?_
  · rw [show (0x160#64 : Word) = BitVec.ofNat 64 0x160 from rfl, k6 _ (by decide),
      k3 _ (by decide) (by decide) (by decide) (by decide)]
    exact h.tslot
  · rw [show (0xf8#64 : Word) = BitVec.ofNat 64 0xf8 from rfl, show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl,
      k6 _ (by decide), k6 _ (by decide), k3 _ (by decide) (by decide) (by decide) (by decide),
      k3 _ (by decide) (by decide) (by decide) (by decide)]
    exact h.beta
  · rw [show (0x108#64 : Word) = BitVec.ofNat 64 0x108 from rfl, k6 _ (by decide),
      k3 _ (by decide) (by decide) (by decide) (by decide)]
    exact h.plen
  · rw [show (0xd0#64 : Word) = BitVec.ofNat 64 0xd0 from rfl, k6 _ (by decide), kd0]
    exact h.clen
  · rw [show (0xf0#64 : Word) = BitVec.ofNat 64 0xf0 from rfl, show (0xe8#64 : Word) = BitVec.ofNat 64 0xe8 from rfl,
      k6 _ (by decide), k6 _ (by decide), kf0, ke8]
  · simp only [Proof.Transcript.pushMem, MachineState.code_setMem]
    exact hc2.trans hcd

/-- **Part B8, labels 534 to 618**: from `Wts` to `Gkr0`; a stream exhausted, to `ErrG` at 2078. -/
theorem wts_gkr0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E} {b : E} {tw : Model.TState}
    (h : Wts env l t bs live0 R0 m0 τ0 live regs m bL wb w b tw)
    (hk : ∀ regs' m' sh ct tc, Gkr0 env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc →
      Run p i Q ret top rest m0 1238 regs' m')
    (hE : ∀ regs' m', ErrG env l t live0 R0 m0 τ0 live regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 1068 regs m :=
  wts_c555 V hnD h (fun _ _ v h1 => c555_c580 V hnD h1 fun _ _ _ h2 =>
    c580_gkr0 V hnD h2 (fun _ _ ct tc h3 => hk _ _ v ct tc h3) hE) hE

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.wts_gkr0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wts_gkr0

end Rv64mc.ProofF.Bus.VerifyBusBalance
