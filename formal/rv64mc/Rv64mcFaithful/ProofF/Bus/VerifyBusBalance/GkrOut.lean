/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrOut

  **Part B23 of `verify_bus_balance`** (wave B2), labels 2071 to 2120 with 2379 to 2402, and the `Err` tail 2078 to
  2094: the GKR's exit.

  From `GkrOut` (2071) the code tests the point's capacity against `2^64 - 1` (never equal: the point has
  `busDepth l < 64` coordinates, `gkr_pt_len`, so the edge to 2078 is refuted), copies the point's header to
  `sp + 0x2d8`, and tests the count: to `Mem` at 2121, or, with the transcript checked and the count `0`, writes
  `BusCountZero` into the slot, frees the values and the point (2379 to 2402, no cut: `EZ` carries the state) and
  reaches `ErrG2` at 2083. From `ErrG2` the weights are freed (capacity 16, so 2085's jump is dead) into `ErrFree 0`
  at 188.

  ## Main definitions

  * `EZ`: the `Err` state between 2379 and 2402, owning the blocks still to free.

  ## Main results

  * `mem_model`, `cz_model`: the Model's value at `Mem` and at the count-zero `Err`.
  * `Vx.g1`: 2071 to 2120; `Vx.z1`, `Vx.z2`: 2379 to 2402; `Vx.e1`: `ErrG` to `ErrG2`; `Vx.e2`: `ErrG2` to
    `ErrFree 0`.
  * `Vx.b23`: `GkrOut` to `Mem` or `ErrG2`; `Vx.b23f`: `GkrOut` to `Mem` or `ErrFree 0`.
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrNext
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrOut

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## The Model -/

theorem gkr0_dec {w : List E} {b sh ct : E} {tc : Model.TState}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc)) :
    ∃ tw t1, (wtsRun l).run t = some ((w, b), tw) ∧ Model.TM.nextScalar.run tw = some (sh, t1) ∧
      Model.TM.nextScalar.run t1 = some (ct, tc) := by
  unfold gkr0Run at h0
  obtain ⟨⟨w', b'⟩, tw, hw, h0⟩ := bind_some_inv h0
  obtain ⟨sh', t1, h1, h0⟩ := bind_some_inv h0
  obtain ⟨ct', t3, h2, h0⟩ := bind_some_inv h0
  simp only [StateT.run_pure] at h0
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h0
  exact ⟨tw, t1, hw, h1, h2⟩

theorem gkr_run {tw t1 tc tg : Model.TState} {sh ct : E} {vs pt : List E} {d : Nat}
    (h1 : Model.TM.nextScalar.run tw = some (sh, t1)) (h2 : Model.TM.nextScalar.run t1 = some (ct, tc))
    (hl : (Model.gkrLoopRust d [sh, sh, ct] []).run tc = some ((vs, pt), tg)) :
    (Model.verifyGkrRust d).run tw = some ((ct, pt, vs), tg) := by
  unfold Model.verifyGkrRust
  rw [bind_run h1, bind_run h2, bind_run hl]
  rfl

theorem wc_run (tg : Model.TState) (q : Prop) [Decidable q] :
    (Model.TM.whenChecked (Model.TM.require q)).run tg =
      if tg.checked = true ∧ ¬ q then none else some ((), tg) := by
  have e1 : (Model.TM.checked).run tg = some (tg.checked, tg) := rfl
  have e2 : (Model.TM.require q).run tg = if q then some ((), tg) else none := rfl
  have e3 : (pure () : Model.TM Unit).run tg = some ((), tg) := rfl
  cases hc : tg.checked <;> by_cases hq : q <;> simp [Model.TM.whenChecked, StateT.run_bind, e1, e2, e3, hc, hq]

/-- **`memRun` from the GKR's loop**, `count ≠ 0` where the transcript is checked. -/
theorem mem_model {w : List E} {b sh ct : E} {tc tg : Model.TState} {vs pt : List E}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc))
    (hl : (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some ((vs, pt), tg))
    (hc : tg.checked = true → ct ≠ 0) : (memRun l).run t = some ((w, b, ct, pt, vs), tg) := by
  obtain ⟨tw, t1, hw, h1, h2⟩ := gkr0_dec h0
  unfold memRun
  rw [bind_run hw, bind_run (gkr_run h1 h2 hl)]
  simp only
  rw [StateT.run_bind, wc_run]
  by_cases hq : tg.checked = true ∧ ¬ ct ≠ 0
  · exact absurd (hc hq.1) hq.2
  · simp only [hq, ite_false]; rfl

/-- **A panic of the contract after `gkr0Run`**, or the GKR loop and the count's check succeed. -/
theorem vbb_gkr_fail2 {w : List E} {b sh ct : E} {tc : Model.TState}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc)) (hF : VerifyBusBalanceFail l bc t) :
    gkrLoopFail (busDepth l) [sh, sh, ct] [] tc ∨
      ∃ vp t', (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some (vp, t') ∧
        ∃ u t'', (Model.TM.whenChecked (Model.TM.require (ct ≠ 0))).run t' = some (u, t'') := by
  unfold gkr0Run at h0
  obtain ⟨⟨w', b'⟩, tw, hw, h0⟩ := bind_some_inv h0
  obtain ⟨sh', t1, h1, h0⟩ := bind_some_inv h0
  obtain ⟨ct', t3, h2, h0⟩ := bind_some_inv h0
  simp only [StateT.run_pure] at h0
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h0
  obtain ⟨tg, t2, hg1, hs2, rfl, rfl⟩ := wts_dec hw
  unfold grdRun at hg1
  obtain ⟨⟨⟩, t', hr, hg⟩ := bind_some_inv hg1
  have hd : busDepth l < 64 := hF.1
  have e : (Model.TM.require (busDepth l < 64)).run t = some ((), t) := by simp [StateT.run, Model.TM.require, hd]
  rw [e, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  rcases hF.2 with hg0 | ⟨_, tg', hg', w', t2', hs', b', tw', hb', hF⟩
  · exact absurd (grindFail_none hg0) (by unfold busDepth at hg; rw [hg]; simp)
  · unfold busDepth at hg
    rw [hg, Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨-, rfl⟩ := hg'
    rw [show (1 <<< 4 : Nat) = 16 from rfl, hs2, Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    rw [TranscriptStep.sample_run, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rcases hF with h | ⟨sh2, t1', hsh, hF⟩
    · exact absurd (nextScalarFail_none h) (by rw [h1]; simp)
    rw [h1, Option.some.injEq, Prod.mk.injEq] at hsh
    obtain ⟨rfl, rfl⟩ := hsh
    rcases hF with h | ⟨ct2, t3', hct, hF⟩
    · exact absurd (nextScalarFail_none h) (by rw [h2]; simp)
    rw [h2, Option.some.injEq, Prod.mk.injEq] at hct
    obtain ⟨rfl, rfl⟩ := hct
    rcases hF with h | ⟨vp, t4, hvp, u, t5, hu, -⟩
    · exact .inl h
    · exact .inr ⟨vp, t4, hvp, u, t5, hu⟩

/-- **The count's check failing** (checked, `count = 0`) is the contract's `none`, without a panic. -/
theorem cz_model {w : List E} {b sh ct : E} {tc tg : Model.TState} {vs pt : List E}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc))
    (hl : (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some ((vs, pt), tg))
    (hck : tg.checked = true) (hz : ct = 0) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  have hwc : (Model.TM.whenChecked (Model.TM.require (ct ≠ 0))).run tg = none := by
    rw [wc_run]; simp [hck, hz]
  refine ⟨?_, fun hF => ?_⟩
  · obtain ⟨tw, t1, hw, h1, h2⟩ := gkr0_dec h0
    obtain ⟨tg', t2, hg, hs, rfl, rfl⟩ := wts_dec hw
    unfold Model.verifyBusBalanceRust
    exact bind_bind_some hg (bind_some hs (bind_some (TranscriptStep.sample_run _)
      (bind_some (gkr_run h1 h2 hl) (bind_none hwc))))
  · rcases vbb_gkr_fail2 h0 hF with h | ⟨vp, t', hvp, u, t'', hu⟩
    · exact not_loopFail _ _ _ _ h
    · rw [hl, Option.some.injEq, Prod.mk.injEq] at hvp
      obtain ⟨rfl, rfl⟩ := hvp
      rw [hwc] at hu; cases hu

/-- **The point's length is the depth**, below `64`. -/
theorem gkr_pt_len {w : List E} {b sh ct : E} {tc tg : Model.TState} {vs pt : List E}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc))
    (hl : (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some ((vs, pt), tg)) :
    pt.length = busDepth l ∧ busDepth l < 64 := by
  have := Model.Returns.gkrLoop (busDepth l) [sh, sh, ct] [] tc (vs, pt) tg hl
  simp only [List.length_nil, Nat.add_zero] at this
  exact ⟨this, gkr0_depth h0⟩

/-- **The count nonzero** where its limbs' `or` is. -/
theorem ct_ne {ct : E} {lo hi : Word} (hl : (lo, hi) = Model.limbs ct) (h : ¬ hi ||| lo = 0#64) : ct ≠ 0 := by
  rintro rfl
  have e : Model.limbs (0 : E) = (0#64, 0#64) := rfl
  rw [e, Prod.mk.injEq] at hl
  rw [hl.1, hl.2] at h
  exact h rfl

/-- **The count zero** where its limbs' `or` is. -/
theorem ct_zero {ct : E} {lo hi : Word} (hl : (lo, hi) = Model.limbs ct) (h : hi ||| lo = 0#64) : ct = 0 := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h
  exact limbs_eq (by rw [← hl, h1, h2]; rfl)

/-- The `checked` byte's low bit. -/
theorem ck_bit (c : Bool) : (BitVec.zeroExtend 64 (Spec.Transcript.boolByte c) &&& 1#64 = 0#64) ↔ c = false := by
  cases c <;> decide

/-- **A buffer's blocks in use.** -/
theorem bufLive_mem {a : Word} {n cap : Nat} (h : BufLive live a n cap) : ∀ e ∈ eBuf a cap, e ∈ live := by
  rcases h with ⟨rfl, -⟩ | ⟨h, -⟩
  · simp [vBuf]
  · exact h

/-- **The GKR's `Err` with blocks still to free** (labels 2379 and 2390): `ErrG2`'s fields, the cut owning `own`
too. -/
structure EZ (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) (own : List Hole) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  written : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)
  a0 : regs .x10 = allocW env + 8#64
  weights : WeightsAt R0 m w wb
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ own) (vbbP l bc)

/-- **`EZ` at other registers** with the same stack pointer, `x10` and allocator. -/
theorem EZ.rg {bL wb : List Hole} {w : List E} {own : List Hole}
    (h : EZ env l t live0 R0 m0 τ0 live regs m bc bL wb w own) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0)
    (r10 : regs' .x10 = regs .x10) (r26 : regs' .x26 = regs .x26) :
    EZ env l t live0 R0 m0 τ0 live regs' m bc bL wb w own :=
  ⟨⟨{ h.common.fr with sp := r2 }, h.common.model, r26.trans h.common.alloc, h.common.layouts⟩, h.written, h.word,
    r10.trans h.a0, h.weights, h.heap⟩

/-- **`EZ` with nothing left to free is `ErrG2`.** -/
theorem EZ.toG2 {bL wb : List Hole} {w : List E} (h : EZ env l t live0 R0 m0 τ0 live regs m bc bL wb w []) :
    ErrG2 env l t live0 R0 m0 τ0 live regs m bc bL wb w :=
  ⟨h.common, h.written, h.word, h.a0, h.weights, by simpa only [List.append_nil] using h.heap⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The layouts and the weights kept** by a memory keeping their headers' frame words and their blocks. -/
theorem lw_keep {M M' : MachineState} {bL wb : List Hole} {w : List E}
    (hF : ∀ x : Word, (spOf R0).toNat + 0x218 ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x2d8 →
      M'.getMem x = M.getMem x)
    (hB : ∀ b ∈ bL ++ wb, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → M'.getMem x = M.getMem x)
    (hLa : LayoutsAt l (spOf R0) M bL) (hWt : WeightsAt R0 M w wb) :
    LayoutsAt l (spOf R0) M' bL ∧ WeightsAt R0 M' w wb := by
  have hs := V.sp_toNat
  have htop := top.isLt
  refine ⟨LayoutsAt.keep hLa (by omega) fun x hx => ?_, ?_⟩
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · exact hF x h1 (by omega)
    · exact hB b (List.mem_append_left _ hb) x h1 h2
  · obtain ⟨hev, h16, h8⟩ := hWt
    have hf : FrameW (fun x => M'.getMem x ≠ M.getMem x) M M' := fun a ha => not_not.1 ha
    have hd : ∀ d, d < 0x18 → spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2c0 + d) :=
      fun d _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hn : ∀ d, d < 0x18 → ¬ (M'.getMem (spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d) ≠
        M.getMem (spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d)) := fun d hd' => by
      rw [hd d hd', not_not]
      exact hF _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)
    have k0 := hF (spOf R0 + 0x2c0#64) (by rw [V.frame_toNat (by decide)]; omega)
      (by rw [V.frame_toNat (by decide)]; omega)
    have k8 := hF (spOf R0 + 0x2c8#64) (by rw [V.frame_toNat (by decide)]; omega)
      (by rw [V.frame_toNat (by decide)]; omega)
    exact ⟨EVecAtH.keep hev hf ⟨hn _ (by decide), hn _ (by decide), hn _ (by decide)⟩
      fun b hb x h1 h2 => not_not.2 (hB b (List.mem_append_right _ hb) x h1 h2), k0.trans h16, by rw [k8]; exact h8⟩

/-- **A store into the slot**: the heap kept, and the bytes of the cut's blocks and of the frame. -/
theorem res_set {x : Word} (h1 : (R0 .x10).toNat ≤ x.toNat)
    (h2 : x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) (v : Word) {own : List Hole}
    {spent : Nat} {M : MachineState} (hh : HeapAt env live0 τ0 live M own spent) :
    HeapAt env live0 τ0 live (M.setMem x v) own spent ∧
      (∀ b ∈ own, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size → (M.setMem x v).getMem y = M.getMem y) ∧
      (∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat → (M.setMem x v).getMem y = M.getMem y) := by
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hh.perm.symm.subset (List.mem_append_right _ hb)
  have hs := V.sp_toNat
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  refine ⟨hh.store (V.notStep_res (sp' := spOf R0) hl (by omega) h1 h2), fun b hb y k1 k2 => ?_, fun y k1 k2 => ?_⟩
  · refine MachineState.getMem_setMem_ne fun e => ?_
    subst e
    exact off_own hh.perm hA V.pre.2.1.2.2.2.2.2.2.1 h1 h2 b hb ⟨k1, k2⟩
  · refine MachineState.getMem_setMem_ne fun e => ?_
    subst e
    have := V.res_off h1 h2
    omega

/-- **`FrE` across a store into the slot.** -/
theorem frE_res {x : Word} (h1 : (R0 .x10).toNat ≤ x.toNat)
    (h2 : x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) (v : Word) {regs regs' : Reg → Word}
    {M : MachineState} (h : FrE env live0 R0 m0 regs M) (hx2 : regs' .x2 = spOf R0) :
    FrE env live0 R0 m0 regs' (M.setMem x v) := by
  have hs := V.sp_toNat
  have htop := top.isLt
  refine ⟨hx2, frameW_res h.frame h1 h2, Saved.keep' h.saved (by omega) fun y k1 k2 => ?_⟩
  refine MachineState.getMem_setMem_ne fun e => ?_
  subst e
  have := V.res_off h1 h2
  omega

/-- **Labels 2106 to 2109's stores** (the point's header copied to `sp + 0x2d8`) from `GkrOut`: the frame, the heap,
the layouts, the weights and the transcript kept, the other frame words and the heap's bytes. -/
theorem st3 {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {vs pt : List E}
    {tg : Model.TState} (h : GkrOut env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc vs pt tg)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) :
    let M3 := ((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem (spOf R0 + 0x2e0#64)
      (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)
    Fr env live0 R0 m0 regs' M3 ∧
      HeapAt env live0 τ0 live M3 (bL ++ wb ++ eBuf (regs .x23) (regs .x18).toNat ++
        eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat) (gkrTop l) ∧
      LayoutsAt l (spOf R0) M3 bL ∧ WeightsAt R0 M3 w wb ∧ TranscriptAtH env M3 (R0 .x12) tg bs ∧
      (∀ d, d < 0x5d0 → d ≠ 0x2d8 → d ≠ 0x2e0 → d ≠ 0x2e8 →
        M3.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d)) ∧
      (∀ y : Word, y.toNat < env.alloc.top → M3.getMem y = m.getMem y) := by
  intro M3
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have f1 := V.fr_store (c := 0x2d8) (by decide) (m.getMem (spOf R0 + 0xc0#64)) h.fr h.fr.sp
  have f2 := V.fr_store (c := 0x2e0) (by decide) (m.getMem (spOf R0 + 0x120#64)) f1 h.fr.sp
  have f3 := V.fr_store (c := 0x2e8) (by decide) (regs .x8) f2 r2
  have h1 := V.heap_store (c := 0x2d8) (by decide) (m.getMem (spOf R0 + 0xc0#64)) h.heap
  have h2 := V.heap_store (c := 0x2e0) (by decide) (m.getMem (spOf R0 + 0x120#64)) h1
  have h3 := V.heap_store (c := 0x2e8) (by decide) (regs .x8) h2
  have t1 := V.tr_store (c := 0x2d8) (by decide) (m.getMem (spOf R0 + 0xc0#64)) h.heap h.transcript h.fr.proof
  have t2 := V.tr_store (c := 0x2e0) (by decide) (m.getMem (spOf R0 + 0x120#64)) h1 t1 f1.proof
  have t3 := V.tr_store (c := 0x2e8) (by decide) (regs .x8) h2 t2 f2.proof
  have kh : ∀ y : Word, y.toNat < env.alloc.top → M3.getMem y = m.getMem y := fun y hy => by
    simp only [M3]
    rw [V.fw_heap (c := 0x2e8) (by decide) _ hy, V.fw_heap (c := 0x2e0) (by decide) _ hy,
      V.fw_heap (c := 0x2d8) (by decide) _ hy]
  have kf : ∀ y : Word, (spOf R0).toNat + 0x218 ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x2d8 →
      M3.getMem y = m.getMem y := fun y k1 k2 => by
    have n : ∀ c, 0x2d8 ≤ c → c < 0x5d0 → y ≠ spOf R0 + BitVec.ofNat 64 c := fun c hc hc' e => by
      subst e; rw [V.frame_toNat hc'] at k2; omega
    simp only [M3]
    rw [MachineState.getMem_setMem_ne (n 0x2e8 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (n 0x2e0 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (n 0x2d8 (by decide) (by decide))]
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hB : ∀ c ∈ bL ++ wb, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size → M3.getMem y = m.getMem y :=
    fun c hc y k1 k2 => kh y (by
      obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hc))))
      omega)
  obtain ⟨hLa, hWt⟩ := V.lw_keep kf hB h.slots.layouts h.slots.weights
  refine ⟨f3, h3, hLa, hWt, t3, fun d hd n1 n2 n3 => ?_, kh⟩
  simp only [M3]
  rw [V.fw_ne (by decide) hd n3, V.fw_ne (by decide) hd n2, V.fw_ne (by decide) hd n1]

/-- **`Mem` from `GkrOut`** (label 2121): the point's header copied to `sp + 0x2d8` (labels 2106 to 2109), the
count checked nonzero where the transcript is checked. -/
theorem mem_of {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {vs pt : List E}
    {tg : Model.TState} (h : GkrOut env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc vs pt tg)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r9 : regs' .x9 = R0 .x12) (r11 : regs' .x11 = regs .x11)
    (r12 : regs' .x12 = regs .x8) (r18 : regs' .x18 = regs .x18) (r19 : regs' .x19 = regs .x19)
    (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = m.getMem (spOf R0 + 0xd0#64))
    (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) (hc : tg.checked = true → ct ≠ 0) :
    Mem env l t bs live0 R0 m0 τ0 live regs'
      (((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem (spOf R0 + 0x2e0#64)
        (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)) bc bL wb
      (eBuf (m.getMem (spOf R0 + 0x120#64)) pt.length) w b ct pt vs tg := by
  obtain ⟨f3, h3, hLa, hWt, t3, k, kh⟩ := V.st3 h r2
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨hlen, hd64⟩ := gkr_pt_len h.model.1 h.model.2
  have hcapn : (m.getMem (spOf R0 + 0xc0#64)).toNat = pt.length := by
    rw [h.point_cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h3.budget
  have hp := h3.perm
  have hin : ∀ c ∈ bL ++ wb ++ eBuf (regs .x23) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat, c ∈ live :=
    fun c hc => hp.symm.subset (List.mem_append_left _ hc)
  have kb : ∀ c ∈ live, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size →
      (((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem (spOf R0 + 0x2e0#64)
        (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)).getMem y = m.getMem y :=
    fun c hc y k1 k2 => kh y (by obtain ⟨-, c2, -⟩ := allocAt_block hA hc; omega)
  have hBp : BufLive live (m.getMem (spOf R0 + 0x120#64)) pt.length pt.length := hcapn ▸ h.point.1
  obtain ⟨τ', ⟨g0, hA0, -, -⟩, -⟩ := h.heap.budget
  have hEp := Vx.esAt_kb hA0 h.point.1 h.point.2 (bufLive_mem h.point.1) kb
  have hEv := Vx.esAt_kb hA0 (h.values_len.2 ▸ h.values.1) h.values.2 (bufLive_mem h.values.1) kb
  have e2d8 : ∀ c : Nat, c < 0x18 → spOf R0 + 0x2d8#64 + BitVec.ofNat 64 c = spOf R0 + BitVec.ofNat 64 (0x2d8 + c) :=
    fun c _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have w0 : (((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem (spOf R0 + 0x2e0#64)
      (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)).getMem (spOf R0 + 0x2d8#64) =
      BitVec.ofNat 64 pt.length := by
    rw [V.fw_ne (c := 0x2e8) (d := 0x2d8) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x2e0) (d := 0x2d8) (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq,
      h.point_cap]
  refine ⟨f3, ⟨?_, r25.trans h.slots.res, r27.trans h.slots.la, ⟨r26.trans h.slots.alloc.1, ?_⟩, ?_, ?_, ?_⟩,
    hWt, ⟨⟨pt.length, m.getMem (spOf R0 + 0x120#64), eBuf (m.getMem (spOf R0 + 0x120#64)) pt.length,
      List.replicate pt.length [], ?_, ?_, ?_, evec_body hA hBp hEp⟩, w0⟩, r12.trans h.point_len,
    ⟨r11.trans h.values_len.1, by rw [r23, r18]; exact ⟨bufLive_of h.values.1 fun e he => hin e (by simp [he]), hEv⟩⟩,
    ?_, r9, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hLa, ?_, t3, mem_model h.model.1 h.model.2 hc⟩
  · rw [k 0x160 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.ta
  · rw [k 0x150 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.alloc.2
  · rw [k 0x130 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.lm
  · rw [k 0x128 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.lb
  · rw [k 0xf8 (by decide) (by decide) (by decide) (by decide), k 0x100 (by decide) (by decide) (by decide)
      (by decide)]; exact h.slots.beta
  · rw [show (BitVec.ofNat 64 GenF.Layouts.Vec.cap : Word) = 0#64 from rfl, BitVec.add_zero]; exact w0
  · rw [add_fold (e := 0x2e0#64) rfl, V.fw_ne (c := 0x2e8) (d := 0x2e0) (by decide) (by decide) (by decide),
      MachineState.getMem_setMem_eq]
  · rw [add_fold (e := 0x2e8#64) rfl, MachineState.getMem_setMem_eq, List.length_map, h.point_len]
  · rw [k 0xf0 (by decide) (by decide) (by decide) (by decide), k 0xe8 (by decide) (by decide) (by decide)
      (by decide)]; exact h.count
  · exact r21.trans h.slots.push.1
  · exact r19.trans h.slots.push.2
  · exact r20.trans h.ptrs.1
  · rw [k 0x108 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.lens.1
  · exact r24.trans h.ptrs.2
  · exact r22.trans h.slots.lens.2
  · rw [k 0xd0 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.lens.2
  · rw [k 0x120 (by decide) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x2e8) (d := 0x2e0) (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
  · rw [spentTo_four, r23, r18]
    rw [hcapn] at h3
    exact h3.perm_own (by simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := eBuf (regs .x23) (regs .x18).toNat)
        (l₂ := eBuf (m.getMem (spOf R0 + 0x120#64)) pt.length)).append_left wb).append_left bL)

/-- **`EZ` from `GkrOut`** (label 2379): the point's header copied, the count zero where the transcript is checked,
`BusCountZero` written into the slot (labels 2115 to 2118); the values and the point still to free. -/
theorem ez_of {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {vs pt : List E}
    {tg : Model.TState} (h : GkrOut env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc vs pt tg)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0)
    (r10 : regs' .x10 = (((((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem
      (spOf R0 + 0x2e0#64) (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)).setMem (R0 .x10)
      18446744073709551615#64).setMem (R0 .x10 + 8#64) 11#64).getMem (spOf R0 + 0x150#64))
    (r18 : regs' .x18 = regs .x18) (r23 : regs' .x23 = regs .x23) (r26 : regs' .x26 = regs .x26)
    (hck : tg.checked = true) (hz : ct = 0) :
    let M5 := (((((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem (spOf R0 + 0x2e0#64)
      (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)).setMem (R0 .x10)
      18446744073709551615#64).setMem (R0 .x10 + 8#64) 11#64)
    EZ env l t live0 R0 m0 τ0 live regs' M5 bc bL wb w
      (eBuf (regs' .x23) (regs' .x18).toNat ++
        eBuf (M5.getMem (spOf R0 + 0x2e0#64)) (M5.getMem (spOf R0 + 0x2d8#64)).toNat) := by
  intro M5
  obtain ⟨f3, h3, hLa, hWt, -, k, -⟩ := V.st3 h r2
  have hs := V.sp_toNat
  have htop := top.isLt
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  have b120 : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
  obtain ⟨h4, b4, f4⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _) (by omega) 18446744073709551615#64 h3
  obtain ⟨h5, b5, f5⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega) (by omega) 11#64 h4
  have kf : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat →
      M5.getMem y = (((m.setMem (spOf R0 + 0x2d8#64) (m.getMem (spOf R0 + 0xc0#64))).setMem (spOf R0 + 0x2e0#64)
        (m.getMem (spOf R0 + 0x120#64))).setMem (spOf R0 + 0x2e8#64) (regs .x8)).getMem y :=
    fun y k1 k2 => (f5 y k1 k2).trans (f4 y k1 k2)
  have hown : ∀ c ∈ bL ++ wb, c ∈ bL ++ wb ++ eBuf (regs .x23) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat :=
    fun c hc => List.mem_append_left _ (List.mem_append_left _ hc)
  obtain ⟨hLa', hWt'⟩ := V.lw_keep (M' := M5) (fun y k1 k2 => kf y (by omega) (by omega))
    (fun c hc y k1 k2 => (b5 c (hown c hc) y k1 k2).trans (b4 c (hown c hc) y k1 k2)) hLa hWt
  have p0 : M5.getMem (spOf R0 + 0x2e0#64) = m.getMem (spOf R0 + 0x120#64) := by
    rw [kf _ (by rw [V.frame_toNat (by decide)]; omega) (by rw [V.frame_toNat (by decide)]; omega),
      V.fw_ne (c := 0x2e8) (d := 0x2e0) (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
  have p1 : M5.getMem (spOf R0 + 0x2d8#64) = m.getMem (spOf R0 + 0xc0#64) := by
    rw [kf _ (by rw [V.frame_toNat (by decide)]; omega) (by rw [V.frame_toNat (by decide)]; omega),
      V.fw_ne (c := 0x2e8) (d := 0x2d8) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x2e0) (d := 0x2d8) (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
  have hsp := vbbPSplit l bc
  refine ⟨⟨V.frE_res (by omega) (by omega) 11#64 (V.frE_res (Nat.le_refl _) (by omega) _ f3.toFrE r2) r2,
    cz_model h.model.1 h.model.2 hck hz, r26.trans h.slots.alloc.1, hLa'⟩, ?_, ?_, ?_, hWt', ?_⟩
  · rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset : Word) = 0#64 from rfl, BitVec.add_zero]
    simp only [M5]
    rw [MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl]
    simp only [M5]
    rw [MachineState.getMem_setMem_eq]
    decide
  · rw [r10, kf _ (by rw [V.frame_toNat (by decide)]; omega) (by rw [V.frame_toNat (by decide)]; omega),
      k 0x150 (by decide) (by decide) (by decide) (by decide)]; exact h.slots.alloc.2
  · rw [p0, p1, r23, r18]
    obtain ⟨τ, hpre, hτ⟩ := h5.budget
    exact ⟨by simpa only [List.append_assoc] using h5.perm, h5.allocator, ⟨τ, hpre, by omega⟩⟩

set_option maxHeartbeats 510000 in -- one executor run: the point's capacity test and the header copies
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2071 to 2120**: from `GkrOut`, the point's capacity tested against `2^64 - 1` (never equal: the point
has `depth < 64` coordinates, so the edge to 2078 is refuted), the point's header copied to `sp + 0x2d8`, the count
tested: to `Mem` at 2121, or with the transcript checked and `count = 0`, `BusCountZero` into the slot and `EZ` at
2379. -/
theorem g1 {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {vs pt : List E}
    {tg : Model.TState}
    (h : GkrOut env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc vs pt tg)
    (hk : ∀ regs' m', Mem env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb
      (eBuf (m.getMem (spOf R0 + 0x120#64)) pt.length) w b ct pt vs tg → Run p i Q ret top rest m0 4242 regs' m')
    (hz : ∀ regs' m', EZ env l t live0 R0 m0 τ0 live regs' m' bc bL wb w
      (eBuf (regs' .x23) (regs' .x18).toNat ++
        eBuf (m'.getMem (spOf R0 + 0x2e0#64)) (m'.getMem (spOf R0 + 0x2d8#64)).toNat) →
      Run p i Q ret top rest m0 4758 regs' m') :
    Run p i Q ret top rest m0 4142 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  obtain ⟨hlen, hd64⟩ := gkr_pt_len h.model.1 h.model.2
  obtain ⟨-, -, -, -, htr3, -, -⟩ := V.st3 h (regs' := regs) h.fr.sp
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by omega
  have hwin : inWindow (R0 .x12 + 352#64) 1 = true := by
    have hn := h.transcript.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hn
    have e : (R0 .x12 + 352#64).toNat = (R0 .x12).toNat + 352 := toNat_add_ofNat (by omega)
    have w := V.ta_win (x := R0 .x12 + 352#64) (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega)
    rw [inWindow_iff] at w ⊢
    rw [e] at w ⊢
    omega
  have e2d8 : top + 18446744073709550856#64 = spOf R0 + 0x2d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2e0 : top + 18446744073709550864#64 = spOf R0 + 0x2e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2e8 : top + 18446744073709550872#64 = spOf R0 + 0x2e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec0 : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e120 : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee8 : top + 18446744073709550360#64 = spOf R0 + 0xe8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ef0 : top + 18446744073709550368#64 = spOf R0 + 0xf0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ed0 : top + 18446744073709550336#64 = spOf R0 + 0xd0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 ∧ regs .x25 = R0 .x10 :=
    ⟨h.fr.sp.trans V.sp_eq, h.tr, h.slots.res⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hta : R0 .x12 = ta at hR
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [4242, 4758] with [hL]
  all_goals subst hP hta hsr
  all_goals simp only [e2d8, e2e0, e2e8, ec0, e120, ee8, ef0, e150, ed0] at *
  all_goals try first
    | exact hwin | exact w0 | exact w8
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w0 (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
  · exact hk _ _ (V.mem_of h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x25 ..).trans h.slots.res.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      fun _ => ct_ne h.count hc) (by simp only [MachineState.code_setMem]; exact hcd)
  · have hcf : tg.checked = false := (ck_bit _).1 (by rw [← htr3.checked]; exact hc)
    exact hk _ _ (V.mem_of h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x25 ..).trans h.slots.res.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      fun h1 => by rw [hcf] at h1; cases h1) (by simp only [MachineState.code_setMem]; exact hcd)
  · have hct : tg.checked = true := by
      cases e : tg.checked
      · exact absurd ((ck_bit _).2 e) (by rw [← htr3.checked]; exact hc)
      · rfl
    exact hz _ _ (V.ez_of h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..) hct (ct_zero h.count hc_2))
      (by simp only [MachineState.code_setMem]; exact hcd)
  · exfalso
    rw [h.point_cap] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- **`EZ` across a free** of its block `B` (`deallocate`'s step over the rest, then `used` lowered); the frame's
words kept. -/
theorem ez_free {bL wb : List Hole} {w : List E} {B : Hole} {own : List Hole} {M : MachineState}
    (h : EZ env l t live0 R0 m0 τ0 live regs M bc bL wb w (B :: own))
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') M M1) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx10 : regs' .x10 = allocW env + 8#64) :
    EZ env l t live0 R0 m0 τ0 (live.erase B) regs' (M1.setMem A v) bc bL wb w own ∧
      ∀ c, c < 0x5d0 → (M1.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
        M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hheap := h.heap.perm_own (List.perm_middle (l₁ := bL ++ wb) (a := B) (l₂ := own))
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hp' : (live.erase B).Perm (bL ++ wb ++ own ++ live0) := by
    have e := hheap.perm.erase B
    simpa only [List.cons_append, List.erase_cons_head] using e
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase B) sp') M (M1.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have htop := top.isLt
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → (M1.setMem A v).getMem x = M.getMem x := fun x hx =>
    hfA x (notStep_frame (by omega) hsp hx)
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat →
      x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize → (M1.setMem A v).getMem x = M.getMem x :=
    fun x h1 h2 => hfA x (V.notStep_res hl (by omega) h1 h2)
  obtain ⟨hLa, hWt⟩ := V.lw_keep (M' := M1.setMem A v) (fun x h1 _ => hkeep x (by omega))
    (fun c hc x h1 h2 => hfA x (notStep_block hA'.get (hp'.symm.subset (List.mem_append_left _
      (List.mem_append_left _ hc))) h1 h2)) h.common.layouts h.weights
  refine ⟨⟨⟨V.frE_step h.common.fr hfA hl hsp hx2, h.common.model, hx26, hLa⟩, ?_, ?_, hx10, hWt,
    HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩⟩,
    fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)⟩
  · rw [hres _ (by simp) (by simp)]; exact h.written
  · unfold ErrWordOk
    have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0).toNat =
        (R0 .x10).toNat + GenF.Layouts.ResultBusResult.Err.f0 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.ResultBusResult.Err.f0]; omega)
    rw [hres _ (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.ResultBusResult.Err.f0]; omega)]
    exact h.word

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2379 to 2389**: the GKR's values freed (skipped at capacity `0`), to `EZ` owning the point at 2390. -/
theorem z1 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E}
    (h : EZ env l t live0 R0 m0 τ0 live regs m bc bL wb w (eBuf (regs .x23) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat))
    (hk : ∀ live' regs' m', EZ env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w
      (eBuf (m'.getMem (spOf R0 + 0x2e0#64)) (m'.getMem (spOf R0 + 0x2d8#64)).toNat) →
      Run p i Q ret top rest m0 4780 regs' m') :
    Run p i Q ret top rest m0 4758 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x10 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.a0, hAW]; rfl⟩
  by_cases hz : regs .x18 = 0#64
  · have e0 : eBuf (regs .x23) (regs .x18).toNat = [] := by simp [vBuf, hz]
    rw [e0, List.nil_append] at h
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4780] with [hL]
    all_goals subst hP
    · exact hk _ _ _ (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x10 ..).trans (by rw [h.a0, hAW]; rfl))
        ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)) hcd
    · exact absurd hz (by assumption)
  · have hcap0 : (regs .x18).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (regs .x23) (regs .x18).toNat =
        [⟨(regs .x23).toNat, alignSize (16 * (regs .x18).toNat)⟩] := by simp [vBuf, hcap0]
    rw [eB, List.singleton_append] at h
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
    have hb : (⟨(regs .x23).toNat, alignSize (16 * (regs .x18).toNat)⟩ : Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (regs .x18 <<< 4).toNat = 16 * (regs .x18).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (regs .x18).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4780] with [hL, hnD, hz] using [hgD]
    all_goals subst hP
    · exact absurd (by assumption) hz
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, kf⟩ := V.ez_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        ((Tactic.rf_get_x10 ..).trans (by rw [hAW]))
      rw [← kf 0x2e0 (by decide), ← kf 0x2d8 (by decide)] at hZ
      exact hk _ _ _ hZ (MachineState.code_setMem.trans (hret1_19.trans hcd))

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2390 to 2402**: the GKR's point freed (skipped at capacity `0`), to `ErrG2` at 2083. -/
theorem z2 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E}
    (h : EZ env l t live0 R0 m0 τ0 live regs m bc bL wb w
      (eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat))
    (hk : ∀ live' regs' m', ErrG2 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4166 regs' m') :
    Run p i Q ret top rest m0 4780 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have e2d8 : top + 18446744073709550856#64 = spOf R0 + 0x2d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2e0 : top + 18446744073709550864#64 = spOf R0 + 0x2e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x10 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.a0, hAW]; rfl⟩
  by_cases hz : m.getMem (spOf R0 + 0x2d8#64) = 0#64
  · have e0 : eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat = [] := by simp [vBuf, hz]
    rw [e0] at h
    have hz' : m.getMem (top + 18446744073709550856#64) = 0#64 := by rw [e2d8]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4166] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x10 ..).trans (by rw [h.a0, hAW]; rfl))
        ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)).toG2 hcd
    · exact absurd hz' (by assumption)
  · have hcap0 : (m.getMem (spOf R0 + 0x2d8#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat =
        [⟨(m.getMem (spOf R0 + 0x2e0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0x2d8#64)).toNat)⟩] := by
      simp [vBuf, hcap0]
    rw [eB] at h
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
    have hb : (⟨(m.getMem (spOf R0 + 0x2e0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0x2d8#64)).toNat)⟩ :
        Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0x2d8#64) <<< 4).toNat = 16 * (m.getMem (spOf R0 + 0x2d8#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (spOf R0 + 0x2d8#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550856#64) = 0#64 := by rw [e2d8]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4166] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [e2d8, e2e0] at *
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, -⟩ := V.ez_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        ((Tactic.rf_get_x10 ..).trans (by rw [hAW]))
      exact hk _ _ _ hZ.toG2 (MachineState.code_setMem.trans (hret1_19.trans hcd))

/-- **`ErrG2` from `ErrG`** (labels 2078 to 2082): the `Err` and its two payload words into the slot. -/
theorem g2_of {bL wb : List Hole} {w : List E} (h : ErrG env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r26 : regs' .x26 = regs .x26)
    (r10 : regs' .x10 = (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x16)).setMem
      (R0 .x10 + 16#64) (regs .x15)).getMem (spOf R0 + 0x150#64)) :
    ErrG2 env l t live0 R0 m0 τ0 live regs'
      (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x16)).setMem (R0 .x10 + 16#64)
        (regs .x15)) bc bL wb w := by
  have hs := V.sp_toNat
  have htop := top.isLt
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  have n16 : R0 .x10 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : R0 .x10 + 8#64 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have b120 : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
  obtain ⟨h1, b1, f1⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _) (by omega) 18446744073709551615#64 h.heap
  obtain ⟨h2, b2, f2⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega) (by omega) (regs .x16) h1
  obtain ⟨h3, b3, f3⟩ := V.res_set (x := R0 .x10 + 16#64) (by omega) (by omega) (regs .x15) h2
  obtain ⟨hLa, hWt⟩ := V.lw_keep (fun y k1 k2 => ((f3 y (by omega) (by omega)).trans (f2 y (by omega) (by omega))).trans
    (f1 y (by omega) (by omega))) (fun c hc y k1 k2 => ((b3 c hc y k1 k2).trans (b2 c hc y k1 k2)).trans
      (b1 c hc y k1 k2)) h.common.layouts h.weights
  refine ⟨⟨V.frE_res (by omega) (by omega) _ (V.frE_res (by omega) (by omega) _
    (V.frE_res (Nat.le_refl _) (by omega) _ h.common.fr r2) r2) r2, h.common.model, r26.trans h.common.alloc, hLa⟩,
    ?_, ?_, ?_, hWt, h3⟩
  · rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset : Word) = 0#64 from rfl, BitVec.add_zero,
      MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl,
      MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
    exact h.word
  · have hf := V.frame_toNat (R0 := R0) (c := 0x150) (by decide)
    rw [r10, f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]
    exact h.alloc8

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2078 to 2082**: from `ErrG`, the `Err` written into the slot, to `ErrG2` at 2083. -/
theorem e1 {bL wb : List Hole} {w : List E} (h : ErrG env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ regs' m', ErrG2 env l t live0 R0 m0 τ0 live regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4166 regs' m') :
    Run p i Q ret top rest m0 4156 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w16 := V.res_win (x := R0 .x10 + 16#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by omega
  have hal16 : (R0 .x10 + 16#64).toNat % 8 = 0 := by omega
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x25 = R0 .x10 := ⟨h.common.fr.sp.trans V.sp_eq, h.res⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [4166] with [hL]
  all_goals subst hP hsr
  all_goals simp only [e150] at *
  all_goals try first
    | exact w0 | exact w8 | exact w16 | exact hw.noCodeAt w0 (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
  exact hk _ _ (V.g2_of h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x10 ..)) hcd

omit V in
/-- **The weights' block** from `WeightsAt`: capacity 16, so one block of `alignSize 256` bytes at `sp + 0x2c8`'s
word. -/
theorem wts_blk {M : MachineState} {w : List E} {wb : List Hole} (h : WeightsAt R0 M w wb) :
    wb = [⟨(M.getMem (spOf R0 + 0x2c8#64)).toNat, alignSize (16 * 16)⟩] := by
  obtain ⟨e, -⟩ := pvec_buf h.1 (by decide)
  rw [e, show spOf R0 + 0x2c0#64 + 8#64 = spOf R0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl, h.2.1]
  rfl

/-- **`ErrG2` across the weights' free** is `ErrFree 0`: the layouts' six placement buffers left. -/
theorem g2_free {bL wb : List Hole} {w : List E} {M : MachineState}
    (h : ErrG2 env l t live0 R0 m0 τ0 live regs M bc bL wb w) {B : Hole} (hB : wb = [B])
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') M M1) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) :
    ErrFree env l bc t live0 τ0 R0 m0 (live.erase B) regs' (M1.setMem A v) 0 := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hheap := h.heap.perm_own (own' := B :: bL) (by rw [hB]; exact List.perm_append_comm)
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => by
    have e := hheap.perm.erase B
    simp only [List.cons_append, List.erase_cons_head] at e
    exact e.symm.subset (List.mem_append_right _ hc)
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase B) sp') M (M1.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → (M1.setMem A v).getMem x = M.getMem x := fun x hx =>
    hfA x (notStep_frame (by omega) hsp hx)
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat →
      x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize → (M1.setMem A v).getMem x = M.getMem x :=
    fun x h1 h2 => hfA x (V.notStep_res hl (by omega) h1 h2)
  obtain ⟨hpb, hcaps⟩ := layouts_bufs h.common.layouts
  have hdr : ∀ o ∈ freeOffs, (M1.setMem A v).getMem (spOf R0 + o) = M.getMem (spOf R0 + o) ∧
      (M1.setMem A v).getMem (spOf R0 + o + 8#64) = M.getMem (spOf R0 + o + 8#64) := fun o ho => by
    have := hdr_toNat V ho
    exact ⟨hkeep _ (by omega), hkeep _ (by omega)⟩
  refine ⟨V.frE_step h.common.fr hfA hl hsp hx2, h.common.model, hx26, ?_, ?_, fun o ho => ?_, ?_⟩
  · rw [hres _ (by simp) (by simp)]; exact h.written
  · unfold ErrWordOk
    have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0).toNat =
        (R0 .x10).toNat + GenF.Layouts.ResultBusResult.Err.f0 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.ResultBusResult.Err.f0]; omega)
    rw [hres _ (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.ResultBusResult.Err.f0]; omega)]
    exact h.word
  · rw [(hdr o (List.mem_of_mem_drop ho)).1]; exact hcaps o (List.mem_of_mem_drop ho)
  · rw [List.drop_zero, plBufs_keep hdr]
    exact (HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩).perm_own hpb

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2083 to 2094**: the weights freed (capacity 16, so never skipped), to `ErrFree 0` at 188. -/
theorem e2 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} (h : ErrG2 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 0 →
      Run p i Q ret top rest m0 376 regs' m') :
    Run p i Q ret top rest m0 4166 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have e2c0 : top + 18446744073709550832#64 = spOf R0 + 0x2c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2c8 : top + 18446744073709550840#64 = spOf R0 + 0x2c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hc16 : m.getMem (top + 18446744073709550832#64) = 16#64 := by rw [e2c0]; exact h.weights.2.1
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x10 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.a0, hAW]; rfl⟩
  have hB := wts_blk h.weights
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hb : (⟨(m.getMem (spOf R0 + 0x2c8#64)).toNat, alignSize (16 * 16)⟩ : Hole) ∈ live :=
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by
      rw [hB]; exact List.mem_singleton_self _)))
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [376] with [hL, hnD, hc16] using [hgD]
  all_goals subst hP
  all_goals simp only [e2c0, e2c8] at *
  · have hstk := V.stk
    rw [toNat_neg (k := 1488) rfl (by omega)]; omega
  · exact V.static h.common.fr.frame
  · exact AllocAtS.intro hA
  · rw [h.weights.2.1]; rfl
  · exact hk _ _ _ (V.g2_free h hB hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm))
      (MachineState.code_setMem.trans (hret1_19.trans hcd))
  · exact absurd (by assumption : m.getMem (spOf R0 + 0x2c0#64) = 0#64) (by rw [h.weights.2.1]; decide)

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **Part B23** (labels 2071 to 2120, 2379 to 2402): from `GkrOut`, to `Mem` at 2121, or with the transcript
checked and the count `0`, the values and the point freed, to `ErrG2` at 2083. -/
theorem b23 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {vs pt : List E} {tg : Model.TState}
    (h : GkrOut env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc vs pt tg)
    (hk : ∀ regs' m', Mem env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb
      (eBuf (m.getMem (spOf R0 + 0x120#64)) pt.length) w b ct pt vs tg → Run p i Q ret top rest m0 4242 regs' m')
    (hx : ∀ live' regs' m', ErrG2 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4166 regs' m') :
    Run p i Q ret top rest m0 4142 regs m :=
  V.g1 h hk fun _ _ hz => V.z1 hDe hnD hz fun _ _ _ hz' => V.z2 hDe hnD hz' hx

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **Part B23 to 188**: as `b23`, the `Err` exit carried on through the weights' free to `ErrFree 0`. -/
theorem b23f {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {vs pt : List E} {tg : Model.TState}
    (h : GkrOut env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc vs pt tg)
    (hk : ∀ regs' m', Mem env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb
      (eBuf (m.getMem (spOf R0 + 0x120#64)) pt.length) w b ct pt vs tg → Run p i Q ret top rest m0 4242 regs' m')
    (hx : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 0 →
      Run p i Q ret top rest m0 376 regs' m') :
    Run p i Q ret top rest m0 4142 regs m :=
  V.b23 hDe hnD h hk fun _ _ _ hg => V.e2 hDe hnD hg hx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e2

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b23

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b23f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b23f

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
