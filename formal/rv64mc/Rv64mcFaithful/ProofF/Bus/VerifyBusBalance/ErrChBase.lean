/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrChBase

  **The bytecode checks' `Err` tails** (wave B2, parts B28 and B30): their state `EK` from part B28's `Kb`, across a
  store into the slot and a free, and into `E62` at label 2362 once only the claims' blocks and the four buffers it
  drops are left.

  ## Main definitions

  * `EK`: a tail's state, the blocks `own` left to free past `Cl`'s
  * `SlotErr`: the slot holds an `Err` and its word

  ## Main results

  * `kb_ek`, `EK.rg`, `EK.own`: `EK` from `Kb`, at other registers, over a permutation of its blocks
  * `Vx.ek_res`: `EK` across a store into the slot
  * `Vx.ek_free`: `EK` after one free, the slot kept
  * `Vx.slotErr_keep`: `SlotErr` in a memory keeping the slot
  * `Vx.ek_e62`: `E62` from `EK` with nothing left to free
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartB28
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrOut
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartClaims

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

/-- **`EK`, labels 2516 to 2537 and 3504 to 3537**: the checks failed without a panic, `Bp` at the entry (`liveC`,
`regsC`, `mC`), the frame (but the proof), the memory agreeing with `mC` off `KW` and on `Cl`'s blocks, the heap
owning those and `own` within the contract's budget, `ALLOC` in `x20`. -/
structure EK (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) (liveC : List Hole)
    (regsC : Reg → Word) (mC : MachineState) (own : List Hole) : Prop where
  h : Bp env l t bs live0 R0 m0 τ0 liveC regsC mC bc bL wb bp bm bk bb V tb
  fr : FrE env live0 R0 m0 regs m
  agr : Agr R0 (clOwn bL wb bp bm bk R0 mC) KW mC m
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 mC ++ own) (vbbP l bc)
  model : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t
  x20 : regs .x20 = allocW env

/-- **The slot holds an `Err`** (the niche tag) and its word, a `VerifierError` variant. -/
def SlotErr (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag ∧
    ErrWordOk M (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`EK` at other registers** keeping `x2` and `x20`. -/
theorem EK.rg {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole}
    (G : EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC own) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r20 : regs' .x20 = regs .x20) :
    EK env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb liveC regsC mC own :=
  ⟨G.h, { G.fr with sp := r2 }, G.agr, G.heap, G.model, r20.trans G.x20⟩

/-- **`EK` owning a permutation of its blocks.** -/
theorem EK.own {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own own' : List Hole}
    (G : EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC own) (hp : own.Perm own') :
    EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC own' :=
  ⟨G.h, G.fr, G.agr, G.heap.perm_own (List.Perm.append_left _ hp), G.model, G.x20⟩

/-- **`EK` from `Kb`** owning (up to order) `e` past `Bp`'s blocks, within the contract's budget: `e`, then
`bytecode_point`'s blocks, then the slot point's, left to free. -/
theorem kb_ek {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own e : List Hole} {spent : Nat}
    (G : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC
      (bpOwn bL wb bp bm bk bb R0 mC) own spent) (hown : own.Perm (bpOwn bL wb bp bm bk bb R0 mC ++ e))
    (hs : spent ≤ vbbP l bc)
    (hm : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t)
    (r20 : regs .x20 = allocW env) :
    EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC
      (e ++ (bb ++ eBuf (mC.getMem (spOf R0 + 0xb8#64)) (mC.getMem (spOf R0 + 0xb0#64)).toNat)) :=
  ⟨G.h, G.fr.toFrE, G.agr.mono (fun _ h => h) fun _ hb => List.mem_append_left _ (List.mem_append_left _ hb),
    (G.heap.mono hs).perm_own (hown.trans (List.perm_iff_count.2 fun a => by
      simp only [bpOwn, List.count_append]; omega)), hm, r20⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`SlotErr` in a memory keeping the slot's words.** -/
theorem slotErr_keep {M M' : MachineState} (h : SlotErr R0 M)
    (hk : ∀ y : Word, (R0 .x10).toNat ≤ y.toNat → y.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize →
      M'.getMem y = M.getMem y) : SlotErr R0 M' := by
  have hl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hl hk
  have e : ∀ c, c < 120 → (R0 .x10 + BitVec.ofNat 64 c).toNat = (R0 .x10).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  unfold SlotErr ErrWordOk at *
  simp only [GenF.Layouts.ResultBusResult.tagOffset, GenF.Layouts.ResultBusResult.Err.f0] at *
  rw [hk _ (by rw [e 0 (by decide)]; omega) (by rw [e 0 (by decide)]; omega),
    hk _ (by rw [e 8 (by decide)]; omega) (by rw [e 8 (by decide)]; omega)]
  exact h

/-- **`EK` across a store into the slot.** -/
theorem ek_res {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {M : MachineState}
    (G : EK env l t bs live0 R0 m0 τ0 live regs M bc bL wb bp bm bk bb B tb liveC regsC mC own) {x : Word}
    (h1 : (R0 .x10).toNat ≤ x.toNat) (h2 : x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize)
    (v : Word) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r20 : regs' .x20 = regs .x20) :
    EK env l t bs live0 R0 m0 τ0 live regs' (M.setMem x v) bc bL wb bp bm bk bb B tb liveC regsC mC own := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  obtain ⟨hH, hB, hF⟩ := V.res_set h1 h2 v G.heap
  refine ⟨G.h, V.frE_res h1 h2 v G.fr r2, ⟨fun c hc hw => ?_, fun b hb y k1 k2 => ?_⟩, hH, G.model,
    r20.trans G.x20⟩
  · have e := frame_ofNat hs ht hc
    exact (hF _ (by omega) (by omega)).trans (G.agr.1 c hc hw)
  · simp only [Hole.stop] at k2
    exact (hB b (List.mem_append_left _ hb) y k1 k2).trans (G.agr.2 b hb y k1 k2)

/-- **`EK` after freeing its first block** `b` (an inlined `deallocate`: the call's step, then `used` stored at
`A`), at registers keeping `x2` and `x20`; the slot's words kept. -/
theorem ek_free {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {b : Hole} {own : List Hole} {M : MachineState}
    (G : EK env l t bs live0 R0 m0 τ0 live regs M bc bL wb bp bm bk bb B tb liveC regsC mC (b :: own))
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {l' : HoleList} (hdl : g.list.deallocate b.addr b.size = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase b) sp') M M1) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v) ⟨l', g.used - b.size⟩ (live.erase b))
    (r2 : regs' .x2 = spOf R0) (r20 : regs' .x20 = regs .x20) :
    EK env l t bs live0 R0 m0 τ0 (live.erase b) regs' (M1.setMem A v) bc bL wb bp bm bk bb B tb liveC regsC mC
        own ∧
      ∀ y : Word, (R0 .x10).toNat ≤ y.toNat → y.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize →
        (M1.setMem A v).getMem y = M.getMem y := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hheap := G.heap.perm_own (List.perm_middle (l₁ := clOwn bL wb bp bm bk R0 mC) (a := b) (l₂ := own))
  have hb : b ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hp' : (live.erase b).Perm (clOwn bL wb bp bm bk R0 mC ++ own ++ live0) := by
    have e := hheap.perm.erase b
    simpa only [List.cons_append, List.erase_cons_head] using e
  have hl : ∀ c ∈ live0, c ∈ live.erase b := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  have hfA : FrameW (StepW env (live.erase b) sp') M (M1.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have ht := V.win.top_le
  refine ⟨⟨G.h, V.frE_step G.fr hfA hl hsp r2, ⟨fun c hc hw => ?_, fun c hc y k1 k2 => ?_⟩,
    HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩, G.model,
    r20.trans G.x20⟩, fun y k1 k2 => hfA y (V.notStep_res hl (by omega) k1 k2)⟩
  · have e := frame_ofNat hs ht hc
    exact (hfA _ (notStep_frame (by omega) hsp (by omega))).trans (G.agr.1 c hc hw)
  · simp only [Hole.stop] at k2
    exact (hfA _ (notStep_block hA'.get (hp'.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc)))
      k1 k2)).trans (G.agr.2 c hc y k1 (by simpa only [Hole.stop] using k2))

/-- **`E62` from `EK` with nothing left to free**: the `Err` and its word in the slot, `ALLOC + 8` in `x8`, the
tree values' capacity at the entry in `x18`, `ALLOC` in `x26`; the weights `w` the entry's. -/
theorem ek_e62 {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {M : MachineState}
    (G : EK env l t bs live0 R0 m0 τ0 live regs M bc bL wb bp bm bk bb B tb liveC regsC mC [])
    (hw : SlotErr R0 M) (r8 : regs .x8 = allocW env + 8#64) (r18 : regs .x18 = mC.getMem (spOf R0 + 0xc0#64))
    (r26 : regs .x26 = allocW env) :
    E62 env l t live0 R0 m0 τ0 live regs M bc bL wb B.mid.w := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  have h := G.h
  have nK : ∀ c, (c < 0x3c0 ∨ 0x3d8 ≤ c) → ¬ KW c := fun c hc hw' => by unfold KW at hw'; omega
  have w : ∀ c, c < 0x3c0 → M.getMem (spOf R0 + BitVec.ofNat 64 c) = mC.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => G.agr.word (by omega) (nK c (.inl hc))
  have hcl : ∀ b ∈ clOwn bL wb bp bm bk R0 mC, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size →
      M.getMem y = mC.getMem y := fun b hb y k1 k2 => G.agr.2 b hb y k1 (by simpa only [Hole.stop] using k2)
  have mem : ∀ {bs : List Hole} {b : Hole}, b ∈ bs → (∀ b ∈ bs, b ∈ clOwn bL wb bp bm bk R0 mC) →
      b ∈ clOwn bL wb bp bm bk R0 mC := fun hb hs' => hs' _ hb
  obtain ⟨hLa, hWt⟩ := V.lw_keep (M := mC) (M' := M) (fun x h1 h2 => by
      have e : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) :=
        BitVec.eq_of_toNat_eq (by rw [frame_ofNat hs ht (by omega)]; omega)
      rw [e]; exact w _ (by omega))
    (fun b hb => hcl b (by simp only [clOwn, List.mem_append] at hb ⊢; tauto)) h.layouts h.kept.weights
  have hC := claims_keep h.claims.1 (G.agr.hk (c := 0x308) (by decide) (by unfold KW; omega))
    fun b hb y k1 k2 => hcl b (by simp only [clOwn, List.mem_append]; tauto) y k1 (by simpa only [Hole.stop] using k2)
  obtain ⟨hperm, hlen⟩ := claims_claimsB hC
  obtain ⟨cM, pM, eM0, eM8, -, -, hcM, rfl, -⟩ := evec_point h.memory.1
  obtain ⟨cP, pP, eP0, eP8, -, -, hcP, rfl, -⟩ := evec_point h.kept.point.1
  have a2f8 : spOf R0 + 0x2f0#64 + 8#64 = spOf R0 + 0x2f8#64 := by rw [BitVec.add_assoc]; rfl
  have a2e0 : spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + 0x2e0#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2f8] at eM8
  rw [a2e0] at eP8
  have kM : eBuf (M.getMem (spOf R0 + 0x2f8#64)) (M.getMem (spOf R0 + 0x2f0#64)).toNat = eBuf pM cM := by
    rw [w 0x2f8 (by decide), w 0x2f0 (by decide), eM8, eM0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcM]
  have kP : eBuf (M.getMem (spOf R0 + 0x2e0#64)) (M.getMem (spOf R0 + 0x2d8#64)).toNat = eBuf pP cP := by
    rw [w 0x2e0 (by decide), w 0x2d8 (by decide), eP8, eP0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcP]
  have kV : eBuf (M.getMem (spOf R0 + 0x140#64)) (regs .x18).toNat =
      eBuf (mC.getMem (spOf R0 + 0x140#64)) (vcapOf R0 mC) := by
    rw [r18, w 0x140 (by decide)]
  refine ⟨⟨G.fr, G.model, r26, hLa⟩, hw.1, hw.2, r8, hWt, hlen,
    G.heap.perm_own ?_⟩
  rw [kM, kP, kV]
  refine List.Perm.trans ?_ (List.Perm.append_left _ (List.Perm.append_right _ hperm.symm))
  exact List.perm_iff_count.2 fun a => by simp only [clOwn, List.count_append, List.count_nil]; omega

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.ek_e62' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.ek_e62

end Rv64mc.ProofF.Bus.VerifyBusBalance
