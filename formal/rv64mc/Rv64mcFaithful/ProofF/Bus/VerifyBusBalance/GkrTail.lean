/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrTail

  **Part B22 of `verify_bus_balance`, a GKR layer's tail** (wave B2), labels 1946 to 2019: the old values freed,
  `point = [y, x].concat()`, the old point, `y` and `x` freed, the children's loop entered (`GkrFree` and `GkrNext`
  do the rest).

  ## Main definitions

  * `LCw`: `LC` without the point (the tail replaces it)
  * `TF`, `TS`: what the tail keeps between its frees
  * `T1`, `T2`, `T3`, `TU`, `TC`: the tail's states at labels 1960, 1973, 1991, 2000 to 2034 and the children's loop

  ## Main results

  * `heads_next`: the Model's next head, or the loop's value
  * `Vx.ts_free`, `Vx.ts_store`, `Vx.ts_call`: `TS` across a free, a frame store and `concat`
  * `Vx.f1` to `Vx.f4a`: labels 1946 to 2019
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Vals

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

theorem bind_run {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t t' : Model.TState} {a : α}
    (h : x.run t = some (a, t')) : (x >>= f).run t = (f a).run t' := by
  simp [StateT.run_bind, h]

/-- **After a head's step**: the next head where the layer stays positive, else the loop's value. -/
theorem heads_next : ∀ (d : Nat) (v p : List E) (t : Model.TState) {Ly : Nat} {vs pt v' p' : List E}
    {ti t' : Model.TState}, (Ly, vs, pt, ti) ∈ gkrHeads d v p t →
    (Model.gkrStepRust Ly vs pt).run ti = some ((v', p'), t') →
    (0 < Ly - layerStep Ly → (Ly - layerStep Ly, v', p', t') ∈ gkrHeads d v p t) ∧
      (Ly - layerStep Ly = 0 → (Model.gkrLoopRust d v p).run t = some ((v', p'), t')) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v p t Ly vs pt v' p' ti t' h hs
    rw [gkrHeads] at h
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceDIte] at h
      rcases List.mem_cons.1 h with he | h
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine ⟨fun hp => ?_, fun h0 => ?_⟩
        · rw [gkrHeads]
          simp only [hd, ↓reduceDIte, hs]
          refine List.mem_cons_of_mem _ ?_
          rw [gkrHeads]
          simp only [layerStep] at hp
          simp only [hp, ↓reduceDIte]
          exact List.mem_cons_self ..
        · rw [Model.gkrLoopRust]
          simp only [hd, ↓reduceDIte]
          rw [bind_run hs, Model.gkrLoopRust]
          simp only [layerStep] at h0
          simp only [h0, Nat.lt_irrefl, ↓reduceDIte]
          rfl
      · rcases hs0 : (Model.gkrStepRust d v p).run t with _ | ⟨⟨v1, p1⟩, t1⟩ <;> simp only [hs0] at h
        · exact absurd h List.not_mem_nil
        obtain ⟨h1, h2⟩ := ih _ (by split <;> omega) v1 p1 t1 h hs
        refine ⟨fun hp => ?_, fun h0 => ?_⟩
        · rw [gkrHeads]
          simp only [hd, ↓reduceDIte, hs0]
          exact List.mem_cons_of_mem _ (h1 hp)
        · rw [Model.gkrLoopRust]
          simp only [hd, ↓reduceDIte]
          rw [bind_run hs0]; exact h2 h0
    · simp only [hd, ↓reduceDIte, List.not_mem_nil] at h

theorem ys_ylen {Ly : Nat} {vs pt : List E} {ti : Model.TState} {c cl : E} {xs ys : List E} {ch : List (List E)}
    {ty : Model.TState} (h : (ysRun Ly vs pt).run ti = some ((c, xs, cl, ch, ys), ty)) : ys.length = layerStep Ly := by
  unfold ysRun at h
  obtain ⟨_, t3, -, h⟩ := bind_some_inv h
  obtain ⟨_, t4, -, h⟩ := bind_some_inv h
  obtain ⟨_, t5, -, h⟩ := bind_some_inv h
  obtain ⟨y', t6, hy, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨⟨-, -, -, -, rfl⟩, -⟩ := h
  exact Model.Returns.samples _ _ _ _ hy

/-- **`gkrP` unfolded once**: the layer's, then the next layer's with the longer point. -/
theorem gkrP_step {Ly : Nat} (n : Nat) (h : 0 < Ly) :
    gkrP Ly n = layerP Ly n + gkrP (Ly - layerStep Ly) (n + layerStep Ly) := by
  rw [gkrP]
  simp only [h, ↓reduceDIte, layerStep]

/-! ## What the tail keeps -/

/-- **`LC` without the point**: the frame words, the weights, the layouts, the values `vs` at `vp` (capacity `vc`). -/
structure LCw (env : EnvH) (l : Model.LayoutRust) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
    (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E) (vp : Word) (vc : Nat) (vs : List E) :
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

/-- `LCw`'s frame words: `lwList` but the point's header and the layer. -/
abbrev lwwList : List Nat :=
  [0x160, 0x130, 0x128, 0xf8, 0x100, 0x150, 0x108, 0xd0, 0x48, 0x50, 0x58, 0x60, 0x168, 0x170, 0x178, 0x1d0, 0x1d8,
    0xd8, 0x98, 0x90, 0xf0, 0xe8]

/-- **What the tail keeps**: the frame, the callee-saved `res`, `la`, the allocator and the push pointer, `LCw`, the
heap owning `LCw`'s blocks and `own`, within layer `Lc`'s budget with a point of `plen` raised by `spent`; the
transcript at `tt`. -/
structure TF (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (vp : Word) (vc : Nat) (vs : List E) (own : List Hole) (Lc plen spent : Nat) (tt : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  alloc : regs .x26 = allocW env
  push : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push
  lc : LCw env l R0 m0 live m bL wb w b ct vp vc vs
  heap : LHeap env l live0 τ0 live m (bL ++ wb ++ eBuf vp vc ++ own) Lc plen spent
  transcript : TranscriptAtH env m (R0 .x12) tt bs


/-- The children's, then the equalities' blocks. -/
def tOwn4 (M : MachineState) (sp : Word) (plen : Nat) : List Hole :=
  chOwn M sp ++ vBuf GenF.Layouts.OptionE.byteSize (M.getMem (sp + 0x40#64)) plen

/-- `x`'s block, then `tOwn4`. -/
def tOwn3 (M : MachineState) (sp : Word) (plen : Nat) : List Hole :=
  eBuf (M.getMem (sp + 0xe0#64)) plen ++ tOwn4 M sp plen

/-- `y`'s block (at `yp`, `st` of them), then `tOwn3`. -/
def tOwn2 (M : MachineState) (sp yp : Word) (plen st : Nat) : List Hole := eBuf yp st ++ tOwn3 M sp plen

/-- The old point's block, then `tOwn2`. -/
def tOwn1 (M : MachineState) (sp yp : Word) (plen st : Nat) : List Hole :=
  eBuf (M.getMem (sp + 0x120#64)) (M.getMem (sp + 0xc0#64)).toNat ++ tOwn2 M sp yp plen st

/-- **The tail's blocks at `Vals`**, in the order it frees them: the old values, the old point, `y`, `x`, the
children's buffers and their `Vec`, the equalities. -/
def tailOwn (M : MachineState) (sp yp : Word) (plen st : Nat) : List Hole :=
  eBuf (M.getMem (sp + 0xb0#64)) (M.getMem (sp + 0xb8#64)).toNat ++ tOwn1 M sp yp plen st

/-- The frame words of `Vals`' memory the tail reads before label 1987. -/
abbrev tS1 : List Nat :=
  [0x40, 0x70, 0x80, 0x88, 0xa8, 0xb0, 0xb8, 0xc8, 0xe0, 0x148, 0x158, 0x1e8, 0x1f0, 0x1f8, 0x120, 0xc0]

/-- **The tail's state**: `TF` owning `own` and `nb`, the frame words at offsets `S` and the bytes of the blocks `own`
those of `mV` (the memory at `Vals`), the bytes of the blocks `nb` those of `mN` (the memory after `concat`). -/
structure TS (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (vp : Word) (vc : Nat) (vs : List E) (own nb : List Hole) (Lc plen spent : Nat) (tt : Model.TState)
    (mV mN : MachineState) (S : List Nat) : Prop where
  tf : TF env l bs live0 R0 m0 τ0 live regs m bL wb w b ct vp vc vs (own ++ nb) Lc plen spent tt
  ks : ∀ c ∈ S, m.getMem (spOf R0 + BitVec.ofNat 64 c) = mV.getMem (spOf R0 + BitVec.ofNat 64 c)
  kb : ∀ e ∈ own, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → m.getMem y = mV.getMem y
  kn : ∀ e ∈ nb, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → m.getMem y = mN.getMem y

/-- **The tail's state at `Vals`.** -/
theorem ts_vals {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} (h : Vals env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (S : List Nat) :
    TS env l bs live0 R0 m0 τ0 live regs m bL wb w b ct (regs .x10) (regs .x18).toNat vs'
      (tailOwn m (spOf R0) (regs .x9) pt.length (layerStep Ly)) [] Ly pt.length (layerSpent Ly pt.length 12) ty m m
      S := by
  have hv : vs'.length = 3 := by rw [mapM_len _ _ h.model.2.2]; exact h.children.2.2.2.1
  obtain ⟨hp, hal, hbud⟩ := h.heap
  refine ⟨⟨h.fr, h.slots.res, h.slots.la, h.slots.alloc.1, h.slots.push.1,
    ⟨h.slots.ta, h.slots.lm, h.slots.lb, h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2,
      h.slots.lens, h.slots.consts, h.slots.ptrs, h.slots.count, ⟨by rw [hv]; exact h.vals.2.1, h.vals.2.2⟩⟩,
    ⟨hp.trans (List.perm_iff_count.2 fun a => ?_), hal, hbud⟩, h.transcript⟩, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ he => absurd he List.not_mem_nil⟩
  simp only [lOwn, tailOwn, tOwn1, tOwn2, tOwn3, tOwn4, chOwn, List.count_append, List.append_nil]
  omega

/-- The frame words of `Vals`' memory the tail reads after label 1987. -/
abbrev tS2 : List Nat := [0x40, 0x70, 0x80, 0x88, 0xa8, 0xb0, 0xb8, 0xc8, 0xe0, 0x148, 0x158, 0x1e8, 0x1f0, 0x1f8]

/-- **`T1`, label 1960**: the old values freed; the new values `vs` at `vp` (capacity `vq`, in `x18`), their pointer
at `sp + 0x140`, the count `3` in `x22`; `y` at `yp` (in `x9`), the old point in `x8`, `x` in `x12`, the push length
in `x24`. -/
structure T1 (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (Ly plen : Nat) (vp vq yp : Word) (vs : List E) (tt : Model.TState) (mV : MachineState) : Prop where
  ts : TS env l bs live0 R0 m0 τ0 live regs m bL wb w b ct vp vq.toNat vs (tOwn1 mV (spOf R0) yp plen (layerStep Ly))
    [] Ly plen (layerSpent Ly plen 12) tt mV mV tS1
  r : regs .x22 = 3#64 ∧ regs .x18 = vq ∧ regs .x9 = yp ∧ regs .x8 = mV.getMem (spOf R0 + 0x120#64) ∧
    regs .x12 = mV.getMem (spOf R0 + 0xe0#64) ∧ regs .x24 = BitVec.ofNat 64 l.push.length ∧
    m.getMem (spOf R0 + 0x140#64) = vp

/-- **`T2`, label 1973**: `point = [y, x].concat()` returned into `sp + 0x520` (`ys ++ xs`, owning `new`, its
capacity its length), the layer's twelfth part spent; the registers as at `T1`. -/
structure T2 (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (Ly plen : Nat) (vp vq yp : Word) (vs ys xs : List E) (new : List Hole) (tt : Model.TState) (mV : MachineState) :
    Prop where
  ts : TS env l bs live0 R0 m0 τ0 live regs m bL wb w b ct vp vq.toNat vs (tOwn1 mV (spOf R0) yp plen (layerStep Ly))
    new Ly plen (layerSpent Ly plen 13) tt mV m tS1
  pt : EVecAtH m (spOf R0 + 0x520#64) ((ys ++ xs).map Model.limbs) new ∧
    m.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (ys ++ xs).length
  r : regs .x22 = 3#64 ∧ regs .x18 = vq ∧ regs .x9 = yp ∧ regs .x8 = mV.getMem (spOf R0 + 0x120#64) ∧
    regs .x24 = BitVec.ofNat 64 l.push.length ∧ m.getMem (spOf R0 + 0x140#64) = vp

/-- **`T3`, label 1991**: the old point freed, the new point's header (`mN`'s at `sp + 0x520`) at `sp + 0xc0` (its
capacity), `sp + 0x120` (its pointer) and `x23` (its length); the push length in `x19`, `ALLOC + 8` in `x20`. -/
structure T3 (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (Ly plen : Nat) (vp vq yp : Word) (vs ys xs : List E) (new : List Hole) (tt : Model.TState)
    (mV mN : MachineState) : Prop where
  ts : TS env l bs live0 R0 m0 τ0 live regs m bL wb w b ct vp vq.toNat vs (tOwn2 mV (spOf R0) yp plen (layerStep Ly))
    new Ly plen (layerSpent Ly plen 13) tt mV mN tS2
  pt : EVecAtH mN (spOf R0 + 0x520#64) ((ys ++ xs).map Model.limbs) new ∧
    mN.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (ys ++ xs).length
  hdr : m.getMem (spOf R0 + 0xc0#64) = mN.getMem (spOf R0 + 0x520#64) ∧
    m.getMem (spOf R0 + 0x120#64) = mN.getMem (spOf R0 + 0x528#64) ∧ regs .x23 = mN.getMem (spOf R0 + 0x530#64)
  r : regs .x22 = 3#64 ∧ regs .x18 = vq ∧ regs .x9 = yp ∧ regs .x19 = BitVec.ofNat 64 l.push.length ∧
    regs .x20 = allocW env + 8#64 ∧ m.getMem (spOf R0 + 0x140#64) = vp

/-- **`TU`, labels 2000 to 2034**: `TS` owning `own` (what is left to free) and the new point's `new`; the new point
(`mN`'s at `sp + 0x520`) and its header as at `T3`; the count `3` in `x22`, the values' capacity `vq` in `x18`
(pointer `vp` at `sp + 0x140`), the push length in `x19`. -/
structure TU (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (Ly plen : Nat) (vp vq : Word) (vs ys xs : List E) (own new : List Hole) (tt : Model.TState)
    (mV mN : MachineState) : Prop where
  ts : TS env l bs live0 R0 m0 τ0 live regs m bL wb w b ct vp vq.toNat vs own new Ly plen (layerSpent Ly plen 13) tt
    mV mN tS2
  pt : EVecAtH mN (spOf R0 + 0x520#64) ((ys ++ xs).map Model.limbs) new ∧
    mN.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (ys ++ xs).length
  hdr : m.getMem (spOf R0 + 0xc0#64) = mN.getMem (spOf R0 + 0x520#64) ∧
    m.getMem (spOf R0 + 0x120#64) = mN.getMem (spOf R0 + 0x528#64) ∧ regs .x23 = mN.getMem (spOf R0 + 0x530#64)
  r : regs .x22 = 3#64 ∧ regs .x18 = vq ∧ regs .x19 = BitVec.ofNat 64 l.push.length ∧
    m.getMem (spOf R0 + 0x140#64) = vp

/-- The buffers of the children `j` to `2` at `P` (`childBufs`' from `j`). -/
def cbs (M : MachineState) (P : Word) (j : Nat) : List Hole :=
  (List.range' j (3 - j)).flatMap fun k =>
    eBuf (M.getMem (P + BitVec.ofNat 64 (24 * k + 8))) (M.getMem (P + BitVec.ofNat 64 (24 * k))).toNat

/-- The children's `Vec`, then the equalities' blocks. -/
def tOwn5 (M : MachineState) (sp : Word) (plen : Nat) : List Hole :=
  vBuf GenF.Layouts.Vec.byteSize (M.getMem (sp + 0x148#64)) (M.getMem (sp + 0x70#64)).toNat ++
    vBuf GenF.Layouts.OptionE.byteSize (M.getMem (sp + 0x40#64)) plen

theorem tOwn4_eq (M : MachineState) (sp : Word) (plen : Nat) :
    tOwn4 M sp plen = cbs M (M.getMem (sp + 0x148#64)) 0 ++ tOwn5 M sp plen := by
  simp only [tOwn4, chOwn, childBufs, cbs, tOwn5, List.range_eq_range', List.append_assoc]

theorem cbs_succ (M : MachineState) (P : Word) {j : Nat} (hj : j < 3) :
    cbs M P j = eBuf (M.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (M.getMem (P + BitVec.ofNat 64 (24 * j))).toNat ++
      cbs M P (j + 1) := by
  simp only [cbs]
  rw [show 3 - j = (3 - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem cbs_three (M : MachineState) (P : Word) : cbs M P 3 = [] := rfl

/-- **`TC j k`, labels 2022 (`k = j`) and 2020 (`k + 1 = j`)**: the children's loop, the buffers of children `j`
to `2` left; the transcript in `x9`, the count pointer in `x24`, the cursor `x8` at child `k`'s pointer, its end in
`x20`. -/
structure TC (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (Ly plen : Nat) (vp vq : Word) (vs ys xs : List E) (j k : Nat) (new : List Hole) (tt : Model.TState)
    (mV mN : MachineState) : Prop where
  tu : TU env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly plen vp vq vs ys xs
    (cbs mV (mV.getMem (spOf R0 + 0x148#64)) j ++ tOwn5 mV (spOf R0) plen) new tt mV mN
  r : regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ regs .x9 = R0 .x12 ∧
    regs .x8 = mV.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * k + 8) ∧
    regs .x20 = mV.getMem (spOf R0 + 0x148#64) + 80#64

theorem cur_sub (P : Word) {j : Nat} (hj : j < 3) :
    P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64 = P + BitVec.ofNat 64 (24 * j) := by
  rw [BitVec.add_assoc]; interval_cases j <;> rfl

theorem cur_next (P : Word) {j : Nat} (hj : j < 3) :
    P + BitVec.ofNat 64 (24 * j + 8) + 24#64 = P + BitVec.ofNat 64 (24 * (j + 1) + 8) := by
  rw [BitVec.add_assoc]; interval_cases j <;> rfl

theorem cur_end (P : Word) {j : Nat} (hj : j < 3) :
    P + BitVec.ofNat 64 (24 * (j + 1) + 8) = P + 80#64 ↔ j + 1 = 3 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj P).1 h)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    rw [show 24 * (j + 1) + 8 = 80 by omega]

theorem lww_lw {c : Nat} (hc : c ∈ lwwList) : c ∈ lwList := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  omega

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`LCw` kept** by a write set missing its frame words, the headers and its blocks. -/
theorem lcw_keep {M M' : MachineState} {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat}
    {vs : List E} (h : LCw env l R0 m0 live M bL wb w b ct vp vc vs) {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g live) {live' : List Hole} (hl : ∀ c ∈ eBuf vp vc, c ∈ live') {W : Word → Prop}
    (hf : FrameW W M M')
    (nw : ∀ c ∈ lwwList, ¬ W (spOf R0 + BitVec.ofNat 64 c))
    (nh : ∀ x : Word, (spOf R0).toNat + 0x218 ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x2d8 → ¬ W x)
    (ko : ∀ c ∈ bL ++ wb ++ eBuf vp vc, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size → ¬ W x) :
    LCw env l R0 m0 live' M' bL wb w b ct vp vc vs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have k : ∀ c ∈ lwwList, M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ (nw c hc)
  have hwgt : WeightsAt R0 M' w wb := by
    obtain ⟨hev, h16, h8⟩ := h.weights
    have k0 := hf _ (nh (spOf R0 + 0x2c0#64) (by rw [V.frame_toNat (c := 0x2c0) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x2c0) (by decide)]; omega))
    have k8 := hf _ (nh (spOf R0 + 0x2c8#64) (by rw [V.frame_toNat (c := 0x2c8) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x2c8) (by decide)]; omega))
    have hd : ∀ d, d < 0x18 → spOf R0 + 0x2c0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2c0 + d) :=
      fun d _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    refine ⟨EVecAtH.keep hev hf ⟨?_, ?_, ?_⟩ fun c hc x h1 h2 => ko c (by simp [hc]) x h1 h2,
      k0.trans h16, by rw [k8]; exact h8⟩
    all_goals
      rw [hd _ (by decide)]
      exact nh _ (by rw [V.frame_toNat (by decide)]; simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
        GenF.Layouts.Vec.len] at *; omega) (by rw [V.frame_toNat (by decide)]; simp only [GenF.Layouts.Vec.cap,
        GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] at *; omega)
  have kL : ∀ x : Word, ((spOf R0).toNat + 0x218 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x2c0) ∨
      (∃ c ∈ bL, c.addr ≤ x.toNat ∧ x.toNat < c.addr + c.size) → M'.getMem x = M.getMem x := by
    rintro x (⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩)
    · exact hf x (nh x h1 (by omega))
    · exact hf x (ko c (by simp [hc]) x h1 h2)
  have mono : ∀ {n}, BufLive live vp n vc → BufLive live' vp n vc := fun h' => by
    rcases h' with h' | ⟨-, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨hl, h2, h3⟩
  exact ⟨(k 0x160 (by simp)).trans h.ta, (k 0x130 (by simp)).trans h.lm, (k 0x128 (by simp)).trans h.lb,
    by rw [k 0xf8 (by simp), k 0x100 (by simp)]; exact h.beta, hwgt,
    LayoutsAt.keep h.layouts (by omega) kL, (k 0x150 (by simp)).trans h.alloc8,
    ⟨(k 0x108 (by simp)).trans h.lens.1, (k 0xd0 (by simp)).trans h.lens.2⟩,
    ⟨(k 0x48 (by simp)).trans h.consts.c48, (k 0x50 (by simp)).trans h.consts.c50,
      (k 0x58 (by simp)).trans h.consts.c58, (k 0x60 (by simp)).trans h.consts.c60,
      (k 0x168 (by simp)).trans h.consts.c168, (k 0x170 (by simp)).trans h.consts.c170,
      (k 0x178 (by simp)).trans h.consts.c178, (k 0x1d0 (by simp)).trans h.consts.c1d0,
      (k 0x1d8 (by simp)).trans h.consts.c1d8, (k 0xd8 (by simp)).trans h.consts.bound⟩,
    ⟨(k 0x98 (by simp)).trans h.ptrs.1, (k 0x90 (by simp)).trans h.ptrs.2⟩,
    by rw [k 0xf0 (by simp), k 0xe8 (by simp)]; exact h.count,
    ⟨mono h.values.1, buf_keep hA hf h.values.1 h.values.2 fun c hc => ko c (by simp [hc])⟩⟩

/-- **`TF` across a free** of its block `B` (`deallocate`'s step over the live set without it, the `used` store
merged), the other blocks' bytes and the frame kept. -/
theorem tf_free {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat} {vs : List E} {B : Hole}
    {own : List Hole} {Lc plen spent : Nat} {tt : Model.TState} {M M' : MachineState} {regs' : Reg → Word}
    (h : TF env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs (B :: own) Lc plen spent tt)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Lc plen ≤ τ0 + gkrTop l + spent) {l' : HoleList}
    (hdl : g.list.deallocate B.addr B.size = some l') {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (StepW env (live.erase B) sp') M M')
    (hA' : AllocAt env.alloc M' ⟨l', g.used - B.size⟩ (live.erase B))
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) :
    TF env l bs live0 R0 m0 τ0 (live.erase B) regs' M' bL wb w b ct vp vc vs own Lc plen spent tt ∧
      (∀ c ∈ live.erase B, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size → M'.getMem y = M.getMem y) ∧
      ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hp := h.heap.perm
  have hpb : B ∈ live := hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have hp1 : live.Perm (B :: (bL ++ wb ++ eBuf vp vc ++ own ++ live0)) :=
    hp.trans (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons]; omega)
  have hp2 : (live.erase B).Perm (bL ++ wb ++ eBuf vp vc ++ own ++ live0) := by
    have := hp1.erase B; simpa using this
  have hin : ∀ c ∈ bL ++ wb ++ eBuf vp vc ++ own ++ live0, c ∈ live.erase B := fun c hc => hp2.symm.subset hc
  have hl' : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => hin c (List.mem_append_right _ hc)
  have nb : ∀ c ∈ live.erase B, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size →
      M'.getMem y = M.getMem y := fun c hc y h3 h4 => hf y (notStep_block hA' hc h3 h4)
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ (notStep_frame (by omega) hsp (by rw [V.frame_toNat hc]; omega))
  have ho : ∀ c ∈ bL ++ wb ++ eBuf vp vc, c ∈ live.erase B := fun c hc =>
    hin c (List.mem_append_left _ (List.mem_append_left _ hc))
  have hlc := V.lcw_keep h.lc hA (live' := live.erase B) (fun c hc => ho c (List.mem_append_right _ hc)) hf
    (fun c hc => notStep_frame (by omega) hsp (by rw [V.frame_toNat (lw_lt (lww_lw hc))]; omega))
    (fun x h1 _ => notStep_frame (by omega) hsp (by omega)) fun c hc x h1 h2 => notStep_block hA' (ho c hc) h1 h2
  refine ⟨⟨V.fr_step h.fr hf hl' hsp r2, r25.trans h.res, r27.trans h.la, r26.trans h.alloc, r21.trans h.push, hlc,
    ⟨hp2, ⟨τ, ⟨l', g.used - B.size⟩, hA', by simp, (free_hi hA.1 hpb hdl).trans hτg⟩,
      ⟨τ, ⟨⟨l', g.used - B.size⟩, hA', by simp, (free_hi hA.1 hpb hdl).trans hτg⟩, hτ⟩⟩, ?_⟩, nb, kf⟩
  -- the transcript: its blocks are the entry's, still in use
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine h.transcript.keep hf (fun x h1 h2 hw => V.notStep_ta hl' (by omega) h1 h2 hw) (fun x h1 h2 hw => ?_)
    (fun c hc x h1 h2 hw => ?_)
  · have hal := h.transcript.proof.aligned
    rw [h.fr.proof] at h1 h2 hal
    have ho' := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho' hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    exact notStep_off hA' (sp := top) hs2 ho' hl' (by omega) (by omega) (by omega) hw
  · have hbl := hl' c (V.pre.2.1.1 c hc)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA' hbl
    rcases hw with ⟨h5, h6⟩ | hw | hw | ⟨-, -, hp'⟩
    · omega
    · exact hw
    · omega
    · exact hp' ⟨c, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **`TS` across a free** of its block `B`. -/
theorem ts_free {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat} {vs : List E} {B : Hole}
    {own nb : List Hole} {Lc plen spent : Nat} {tt : Model.TState} {mV mN : MachineState} {S : List Nat}
    {M M' : MachineState} {regs' : Reg → Word}
    (h : TS env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs (B :: own) nb Lc plen spent tt mV mN S)
    (hS : ∀ c ∈ S, c < 0x5d0)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Lc plen ≤ τ0 + gkrTop l + spent) {l' : HoleList}
    (hdl : g.list.deallocate B.addr B.size = some l') {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (StepW env (live.erase B) sp') M M')
    (hA' : AllocAt env.alloc M' ⟨l', g.used - B.size⟩ (live.erase B))
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) :
    TS env l bs live0 R0 m0 τ0 (live.erase B) regs' M' bL wb w b ct vp vc vs own nb Lc plen spent tt mV mN S ∧
      ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  obtain ⟨hT, nb', kf⟩ := V.tf_free h.tf hA hτg hτ hdl hsp hf hA' r2 r25 r27 r26 r21
  have hp := hT.heap.perm
  refine ⟨⟨hT, fun c hc => (kf c (hS c hc)).trans (h.ks c hc), fun e he y h1 h2 => ?_, fun e he y h1 h2 => ?_⟩,
    kf⟩
  · have he' : e ∈ live.erase B := hp.symm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ he)))
    rw [nb' e he' y h1 h2]
    exact h.kb e (List.mem_cons_of_mem _ he) y h1 h2
  · have he' : e ∈ live.erase B := hp.symm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ he)))
    rw [nb' e he' y h1 h2]
    exact h.kn e he y h1 h2

omit V in
/-- **`TS` with fewer frame words.** -/
theorem TS.sub {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat} {vs : List E}
    {own nb : List Hole} {Lc plen spent : Nat} {tt : Model.TState} {mV mN : MachineState} {S S' : List Nat}
    {M : MachineState}
    (h : TS env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs own nb Lc plen spent tt mV mN S)
    (hS : ∀ c ∈ S', c ∈ S) :
    TS env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs own nb Lc plen spent tt mV mN S' :=
  ⟨h.tf, fun c hc => h.ks c (hS c hc), h.kb, h.kn⟩

omit V in
/-- **`TS` with other registers** but the stack pointer, `res`, `la`, the allocator and the push pointer. -/
theorem TS.rg {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat} {vs : List E}
    {own nb : List Hole} {Lc plen spent : Nat} {tt : Model.TState} {mV mN : MachineState} {S : List Nat}
    {M : MachineState} {regs' : Reg → Word}
    (h : TS env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs own nb Lc plen spent tt mV mN S)
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) :
    TS env l bs live0 R0 m0 τ0 live regs' M bL wb w b ct vp vc vs own nb Lc plen spent tt mV mN S :=
  ⟨⟨⟨r2, h.tf.fr.frame, h.tf.fr.saved, h.tf.fr.proof⟩, r25.trans h.tf.res, r27.trans h.tf.la, r26.trans h.tf.alloc,
    r21.trans h.tf.push, h.tf.lc, h.tf.heap, h.tf.transcript⟩, h.ks, h.kb, h.kn⟩

omit V in
/-- **`TU` with other registers** but those `TS.rg` and `TU` name. -/
theorem TU.rg {bL wb : List Hole} {w : List E} {b ct : E} {Ly plen : Nat} {vp vq : Word} {vs ys xs : List E}
    {own new : List Hole} {tt : Model.TState} {mV mN : MachineState} {M : MachineState} {regs' : Reg → Word}
    (h : TU env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly plen vp vq vs ys xs own new tt mV mN)
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r18 : regs' .x18 = regs .x18) (r19 : regs' .x19 = regs .x19) (r23 : regs' .x23 = regs .x23) :
    TU env l bs live0 R0 m0 τ0 live regs' M bL wb w b ct Ly plen vp vq vs ys xs own new tt mV mN :=
  ⟨TS.rg h.ts r2 r25 r27 r26 r21, h.pt, ⟨h.hdr.1, h.hdr.2.1, r23.trans h.hdr.2.2⟩,
    ⟨r22.trans h.r.1, r18.trans h.r.2.1, r19.trans h.r.2.2.1, h.r.2.2.2⟩⟩

/-- **`TS` across a store into the frame** off `LCw`'s words, the headers and `S`. -/
theorem ts_store {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat} {vs : List E}
    {own nb : List Hole} {Lc plen spent : Nat} {tt : Model.TState} {mV mN : MachineState} {S : List Nat}
    {M : MachineState} {regs' : Reg → Word} {c : Nat} (hc : c + 8 ≤ 0x568) (h8 : c % 8 = 0) (hcw : c ∉ lwwList)
    (hch : c + 8 ≤ 0x218 ∨ 0x2d8 ≤ c) (hcS : c ∉ S) (hS : ∀ c ∈ S, c < 0x5d0 ∧ c % 8 = 0) (v : Word)
    (h : TS env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs own nb Lc plen spent tt mV mN S)
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) :
    TS env l bs live0 R0 m0 τ0 live regs' (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) bL wb w b ct vp vc vs own nb Lc
      plen spent tt mV mN S := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.tf.heap.budget
  have hp := h.tf.heap.perm
  have hblk : ∀ e ∈ live, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      y ≠ spOf R0 + BitVec.ofNat 64 c := fun e he y h1 h2 hy => by
    obtain ⟨c1, c2, -⟩ := allocAt_block hA he
    subst hy; omega
  have hf : FrameW (· = spOf R0 + BitVec.ofNat 64 c) M (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) :=
    (FrameW.refl _ M).setMem rfl
  have hall : ∀ x ∈ lwwList, x % 8 = 0 := by decide
  have hlc := V.lcw_keep h.tf.lc hA (live' := live) (fun e he => hp.symm.subset (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ he)))) hf
    (fun c' hc' hx => by
      have e' := V.frame_toNat (R0 := R0) (c := c') (lw_lt (lww_lw hc'))
      have h8' := hall c' hc'
      have : c' = c := by
        have := congrArg BitVec.toNat hx; rw [e, e'] at this; omega
      exact hcw (this ▸ hc'))
    (fun x h1 h2 hx => by subst hx; omega)
    fun e he y h1 h2 => hblk e (hp.symm.subset (List.mem_append_left _ (List.mem_append_left _ he))) y h1 h2
  have hA' := allocAt_store hA (x := spOf R0 + BitVec.ofNat 64 c) (v := v)
    (notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _)
    (by omega))
  have hh : HeapAt env live0 τ0 live M (bL ++ wb ++ eBuf vp vc ++ (own ++ nb)) τ :=
    ⟨hp, ⟨τ, g, hA, ho, hhi⟩, ⟨τ, ⟨g, hA, ho, hhi⟩, by omega⟩⟩
  have hfr := V.fr_store hc v h.tf.fr (regs' := regs') r2
  refine ⟨⟨hfr, r25.trans h.tf.res, r27.trans h.tf.la, r26.trans h.tf.alloc, r21.trans h.tf.push, hlc,
    ⟨hp, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩, V.tr_store hc v hh h.tf.transcript h.tf.fr.proof⟩,
    fun c' hc' => ?_, fun e he y h1 h2 => ?_, fun e he y h1 h2 => ?_⟩
  · have e' := V.frame_toNat (R0 := R0) (c := c') (hS c' hc').1
    have h8' := (hS c' hc').2
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [e', e]; intro hx; exact hcS ((show c' = c by omega) ▸ hc')))]
    exact h.ks c' hc'
  · rw [MachineState.getMem_setMem_ne (hblk e (hp.symm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ he)))) y h1 h2)]
    exact h.kb e he y h1 h2
  · rw [MachineState.getMem_setMem_ne (hblk e (hp.symm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ he)))) y h1 h2)]
    exact h.kn e he y h1 h2

omit V in
/-- **`es` in a buffer kept** where the bytes of its blocks, among `own`, are. -/
theorem esAt_kb {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {a : Word}
    {es : List E} {cap : Nat} {own : List Hole} (hB : BufLive live a es.length cap) (hE : EsAt M a es)
    (hs : ∀ e ∈ eBuf a cap, e ∈ own)
    (hk : ∀ e ∈ own, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y) :
    EsAt M' a es := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rcases hB with ⟨-, h0⟩ | ⟨hin, hle, -⟩
  · intro j hj; omega
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · intro j hj; omega
  have hc0 : cap ≠ 0 := by omega
  have hmem : (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hle' := le_alignSize (16 * cap)
  dsimp only at c1 c2
  exact esAt_keep (by omega) hE fun x h1 h2 => hk _ (hs _ hmem) x h1 (by dsimp only; omega)

omit V in
/-- **A `Vec<E>` header's body** over a live buffer holding `es`: `VecAtH`'s conjuncts after the three words. -/
theorem evec_body {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {a : Word}
    {es : List E} {cap : Nat} (hB : BufLive live a es.length cap) (hE : EsAt M a es) :
    (es.map Model.limbs).length ≤ cap ∧ cap < 2 ^ 64 ∧ a.toNat + GenF.Layouts.E.byteSize * cap < 2 ^ 64 ∧
      BufH a (GenF.Layouts.E.byteSize * cap) (eBuf a cap) ∧
      (List.replicate es.length ([] : List Hole)).length = (es.map Model.limbs).length ∧
      (∀ k (h : k < (es.map Model.limbs).length) (h' : k < (List.replicate es.length ([] : List Hole)).length),
        EAtH M (a + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) (es.map Model.limbs)[k] ∧
          (List.replicate es.length ([] : List Hole))[k] = []) ∧
      eBuf a cap = eBuf a cap ++ (List.replicate es.length ([] : List Hole)).flatten := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have ha := a.isLt
  have hb : es.length ≤ cap ∧ cap < 2 ^ 64 ∧ a.toNat + 16 * cap < 2 ^ 64 ∧ BufH a (16 * cap) (eBuf a cap) := by
    rcases hB with ⟨rfl, h0⟩ | ⟨hin, hle, -⟩
    · exact ⟨by omega, by omega, by omega, .inl ⟨by omega, by simp [vBuf]⟩⟩
    rcases Nat.eq_zero_or_pos cap with hc | hc
    · subst hc; exact ⟨by omega, by omega, by omega, .inl ⟨by omega, by simp [vBuf]⟩⟩
    have hc0 : cap ≠ 0 := by omega
    have hmem : (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap := by simp [eBuf, vBuf, hc0]
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
    have hle' := le_alignSize (16 * cap)
    dsimp only at c1 c2
    exact ⟨hle, by omega, by omega, .inr ⟨by omega, ⟨a.toNat, alignSize (16 * cap)⟩, by simp [vBuf, hc0], rfl, rfl⟩⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨by simpa using b1, b2, by simpa [GenF.Layouts.E.byteSize] using b3,
    by simpa [GenF.Layouts.E.byteSize] using b4,
    by simp, fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
  simp only [List.length_map] at hk
  rw [List.getElem_map]
  simpa [GenF.Layouts.E.byteSize] using hE k hk

omit V in
theorem bufLive_of {live' : List Hole} {a : Word} {n cap : Nat} (h : BufLive live a n cap)
    (hl : ∀ e ∈ eBuf a cap, e ∈ live') : BufLive live' a n cap := by
  rcases h with h | ⟨-, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨hl, h2, h3⟩

/-- **`TS` across a callee's step** writing below `sp` and the frame's `[0x520, 0x538)` (the `concat` slot), the live
set grown by its new blocks `new` (owned last), the top within `spent'`. -/
theorem ts_call {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word} {vc : Nat} {vs : List E}
    {own : List Hole} {Lc plen spent : Nat} {tt : Model.TState} {mV mN : MachineState} {S : List Nat}
    {M M' : MachineState} {regs' : Reg → Word}
    (h : TS env l bs live0 R0 m0 τ0 live regs M bL wb w b ct vp vc vs own [] Lc plen spent tt mV mN S)
    (hS : ∀ c ∈ S, c < 0x5d0 ∧ c + 8 ≤ 0x520) {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x520 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x538))
    {τ D : Nat} (hpre : HeapPre env.alloc live [] τ M) (hτ : τ + gkrP Lc plen ≤ τ0 + gkrTop l + spent)
    {live' new : List Hole} (hp' : live'.Perm (new ++ live)) {g' : Rv64mc.Heap.Llff.LHeap}
    (hA' : AllocAt env.alloc M' g' live') (hPR : PostRel live [] τ D live')
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) :
    TS env l bs live0 R0 m0 τ0 live' regs' M' bL wb w b ct vp vc vs own new Lc plen (spent + D) tt mV M' S ∧
      (∀ c, c < 0x5d0 → c + 8 ≤ 0x520 ∨ 0x538 ≤ c →
        M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c)) ∧
      ∀ e ∈ live, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨g, hA, -, -⟩ := id hpre
  have hp := h.tf.heap.perm
  have hLH := lheap_call (new := new) hp hpre hτ hA' hPR hp'
  have hl0 : ∀ c ∈ live0, c ∈ live := fun c hc => hp.symm.subset (List.mem_append_right _ hc)
  have hsub : ∀ c ∈ live, c ∈ live' := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  have kf : ∀ c, c < 0x5d0 → c + 8 ≤ 0x520 ∨ 0x538 ≤ c →
      M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hr => by
    have e := V.frame_toNat (R0 := R0) hc
    refine hf _ fun hw => (hW _ hw).elim (notStep_frame (by omega) (Nat.le_refl _) (by omega)) fun ⟨h1, h2⟩ => ?_
    rw [e] at h1 h2; omega
  have nb : ∀ e ∈ live, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y :=
    fun e he y h1 h2 => hf y fun hw => (hW y hw).elim (notStep_block hA he h1 h2) fun ⟨h3, h4⟩ => by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA he; omega
  have hlc := V.lcw_keep h.tf.lc hA (live' := live') (fun c hc => hsub c (hp.symm.subset (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hc))))) hf
    (fun c hc hw => by
      have hc' := lw_lt (lww_lw hc)
      have e := V.frame_toNat (R0 := R0) hc'
      have : c < 0x1e0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
      exact (hW _ hw).elim (notStep_frame (by omega) (Nat.le_refl _) (by omega)) fun ⟨h1, h2⟩ => by
        rw [e] at h1 h2; omega)
    (fun x h1 h2 hw => (hW _ hw).elim (notStep_frame (by omega) (Nat.le_refl _) (by omega)) fun ⟨h3, h4⟩ => by
      omega)
    fun c hc x h1 h2 hw => (hW _ hw).elim (notStep_block hA (hp.symm.subset (List.mem_append_left _
      (List.mem_append_left _ hc))) h1 h2) fun ⟨h3, h4⟩ => by
        obtain ⟨c1, c2, -⟩ := allocAt_block hA (hp.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc)))
        omega
  refine ⟨⟨⟨V.fr_keep h.tf.fr hf (fun x hx => (hW x hx).imp id fun ⟨h1, h2⟩ => .inl ⟨by omega, by omega⟩) hl0
    (Nat.le_refl _) r2, r25.trans h.tf.res, r27.trans h.tf.la, r26.trans h.tf.alloc, r21.trans h.tf.push, hlc,
    by simpa only [List.append_assoc, List.nil_append, List.append_nil] using hLH,
    V.tr_keep h.tf.transcript h.tf.fr.proof hA hf (fun x hx => (hW x hx).imp id fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩)
      hl0 (Nat.le_refl _)⟩,
    fun c hc => (kf c (hS c hc).1 (.inl (hS c hc).2)).trans (h.ks c hc), fun e he y h1 h2 => ?_,
    fun _ _ _ _ _ => rfl⟩, kf, nb⟩
  rw [nb e (hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simpa using he)))) y h1 h2]
  exact h.kb e he y h1 h2

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 1946 to 1959**: the new values' pointer spilled, the old values freed (skipped at capacity `0`), to
`T1` at 1960. -/
theorem f1 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} (h : Vals env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (hk : ∀ live' regs' m', T1 env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regs .x10)
      (regs .x18) (regs .x9) vs' ty m → Run p i Q ret top rest m0 3920 regs' m') :
    Run p i Q ret top rest m0 3892 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hts := ts_vals h tS1
  have e140 : top + 18446744073709550448#64 = spOf R0 + 0x140#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb0 : top + 18446744073709550304#64 = spOf R0 + 0xb0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x13 = 3#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.vals.1, h.slots.alloc.1.trans hAW⟩
  have hS : ∀ c ∈ tS1, c < 0x5d0 ∧ c % 8 = 0 := by decide
  by_cases hz : m.getMem (spOf R0 + 0xb8#64) = 0#64
  · have hz' : m.getMem (top + 18446744073709550312#64) = 0#64 := by rw [eb8]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [3920] with [hL, hz']
    all_goals subst hP
    all_goals simp only [e140, eb8, eb0, e150, ee0] at *
    · have e0 : tailOwn m (spOf R0) (regs .x9) pt.length (layerStep Ly) =
          tOwn1 m (spOf R0) (regs .x9) pt.length (layerStep Ly) := by simp [tailOwn, vBuf, hz]
      refine hk _ _ _ ⟨V.ts_store (c := 0x140) (by decide) (by decide) (by decide) (by decide) (by decide) hS _
        (e0 ▸ hts) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
        ((Tactic.rf_get_x26 ..).trans (h.slots.alloc.1.trans hAW).symm) (Tactic.rf_get_x21 ..),
        ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x18 .., Tactic.rf_get_x9 .., (Tactic.rf_get_x8 ..).trans h.held.1,
          (Tactic.rf_get_x12 ..).trans h.held.2.1, (Tactic.rf_get_x24 ..).trans h.slots.push.2,
          MachineState.getMem_setMem_eq⟩⟩ ?_
      simp only [MachineState.code_setMem]; exact hcd
    · exact absurd hz' hc
  · have hcap0 : (m.getMem (spOf R0 + 0xb8#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat =
        [⟨(m.getMem (spOf R0 + 0xb0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xb8#64)).toNat)⟩] := by
      simp [vBuf, hcap0]
    have hts1 := V.ts_store (c := 0x140) (by decide) (by decide) (by decide) (by decide) (by decide) hS (regs .x10)
      hts (regs' := regs) h.fr.sp rfl rfl rfl rfl
    rw [tailOwn, eB, List.singleton_append] at hts1
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts1.tf.heap.budget
    have hb : (⟨(m.getMem (spOf R0 + 0xb0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xb8#64)).toNat)⟩ :
        Hole) ∈ live := hts1.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0xb8#64) <<< 4).toNat = 16 * (m.getMem (spOf R0 + 0xb8#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have hlay := env.layout
      have hao := env.alloc_ok.2.2.1
      have := le_alignSize (16 * (m.getMem (spOf R0 + 0xb8#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550312#64) = 0#64 := by rw [eb8]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [3920] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [e140, eb8, eb0, e150, ee0] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd hc hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static hts1.tf.fr.frame
    · exact AllocAtS.intro hA
    · rw [h.slots.alloc.2, hAW, i1]; rfl
    · rw [hsh]
    · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      obtain ⟨hts2, kf⟩ := V.ts_free hts1 (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get (regs' := Tactic.rf (r1 .x0) (r1 .x1) (top + 18446744073709550128#64) (r1 .x3) (r1 .x4) (r1 .x5)
          (r1 .x6) (r1 .x7) (regs .x8) (regs .x9) (MachineState.getMem m1 2684362760#64 - r1 .x11)
          (r1 .x11) (MachineState.getMem m1 (spOf R0 + 224#64)) (r1 .x13) (r1 .x14) (r1 .x15) (r1 .x16)
          (r1 .x17) (regs .x18) (regs .x19) (regs .x20) (regs .x21) (3#64) (regs .x23) (regs .x24)
          (regs .x25) (2684362760#64) (regs .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
        ((Tactic.rf_get_x26 ..).trans hR_3.symm) (Tactic.rf_get_x21 ..)
      have he0 : MachineState.getMem m1 (spOf R0 + 224#64) = m.getMem (spOf R0 + 0xe0#64) := by
        rw [hret1_14 _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat (c := 224) (by decide)]; omega))]
        exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          rw [V.frame_toNat (c := 224) (by decide), V.frame_toNat (c := 320) (by decide)]; omega))
      refine hk _ _ _ ⟨hts2, ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x18 .., Tactic.rf_get_x9 ..,
        (Tactic.rf_get_x8 ..).trans h.held.1, (Tactic.rf_get_x12 ..).trans he0,
        (Tactic.rf_get_x24 ..).trans h.slots.push.2, (kf 0x140 (by decide)).trans MachineState.getMem_setMem_eq⟩⟩ ?_
      simp only [MachineState.code_setMem]; rw [hret1_19]; simp only [MachineState.code_setMem]; exact hcd

set_option maxRecDepth 4000 in
set_option maxHeartbeats 980000 in -- one executor run: the two headers and the concatenation call
set_option rv_sym.heap true in
/-- **Labels 1960 to 1972**: `y` and `x` as two `Vec` headers at `sp + 0x3c0`, `point = [y, x].concat()` into
`sp + 0x520`, to `T2` at 1973. -/
theorem f2a {nC : Nat} (hCV : ConcatVecEC env p L.sliceVecE_AsConcatE_Concat.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : T1 env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) (regsV .x9) vs'
      ty mV)
    (hk : ∀ live' regs' m' new, T2 env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) (regsV .x9) vs' ys xs new ty mV → Run p i Q ret top rest m0 3946 regs' m') :
    Run p i Q ret top rest m0 3920 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hstk := V.stk
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have h3 := V.win.stackLimit_ge
  have hS : ∀ c ∈ tS1, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d8 : top + 18446744073709551112#64 = spOf R0 + 0x3d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e0 : top + 18446744073709551120#64 = spOf R0 + 0x3e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e8 : top + 18446744073709551128#64 = spOf R0 + 0x3e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ea8 : top + 18446744073709550296#64 = spOf R0 + 0xa8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e88 : top + 18446744073709550264#64 = spOf R0 + 0x88#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have r0 := h.ts.tf.fr.sp
  have hts6 := V.ts_store (c := 1000) (by decide) (by decide) (by decide) (by decide) (by decide) hS
    (m.getMem (spOf R0 + 136#64)) (V.ts_store (c := 992) (by decide) (by decide) (by decide) (by decide) (by decide) hS
    (regs .x12) (V.ts_store (c := 984) (by decide) (by decide) (by decide) (by decide) (by decide) hS
    (m.getMem (spOf R0 + 168#64)) (V.ts_store (c := 976) (by decide) (by decide) (by decide) (by decide) (by decide) hS
    (m.getMem (spOf R0 + 504#64)) (V.ts_store (c := 968) (by decide) (by decide) (by decide) (by decide) (by decide) hS
    (regs .x9) (V.ts_store (c := 960) (by decide) (by decide) (by decide) (by decide) (by decide) hS
    (m.getMem (spOf R0 + 504#64)) h.ts (regs' := regs) r0 rfl rfl rfl rfl) r0 rfl rfl rfl rfl) r0 rfl rfl rfl rfl)
    r0 rfl rfl rfl rfl) r0 rfl rfl rfl rfl) r0 rfl rfl rfl rfl
  obtain ⟨τ, hpre, hτ⟩ := hts6.tf.heap.budget
  obtain ⟨g6, hA6, -, -⟩ := id hpre
  obtain ⟨τV, ⟨gV, hAV, -, -⟩, -⟩ := hV.heap.budget
  have ylen := ys_ylen hV.model.2.1
  have xlen := ys_xs hV.model.2.1
  have hp6 := hts6.tf.heap.perm
  have hown : ∀ e ∈ tOwn1 mV (spOf R0) (regsV .x9) pt.length (layerStep Ly), e ∈ live := fun e he =>
    hp6.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have hyo : ∀ e ∈ eBuf (regsV .x9) (layerStep Ly), e ∈ tOwn1 mV (spOf R0) (regsV .x9) pt.length (layerStep Ly) :=
    fun e he => by unfold tOwn1 tOwn2; exact List.mem_append_right _ (List.mem_append_left _ he)
  have hxo : ∀ e ∈ eBuf (mV.getMem (spOf R0 + 0xe0#64)) pt.length,
      e ∈ tOwn1 mV (spOf R0) (regsV .x9) pt.length (layerStep Ly) :=
    fun e he => by
      unfold tOwn1 tOwn2 tOwn3; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he))
  have hByV : BufLive liveV (regsV .x9) ys.length (layerStep Ly) := by rw [ylen]; exact hV.y.2.1
  have hBxV : BufLive liveV (mV.getMem (spOf R0 + 0xe0#64)) xs.length pt.length := by rw [xlen]; exact hV.x.2.1
  have hBy : BufLive live (regsV .x9) ys.length (layerStep Ly) := bufLive_of hByV fun e he => hown e (hyo e he)
  have hBx : BufLive live (mV.getMem (spOf R0 + 0xe0#64)) xs.length pt.length :=
    bufLive_of hBxV fun e he => hown e (hxo e he)
  have hEy := esAt_kb hAV hByV hV.y.2.2 hyo hts6.kb
  have hEx := esAt_kb hAV hBxV hV.x.2.2 hxo hts6.kb
  have FY : m.getMem (spOf R0 + 504#64) = BitVec.ofNat 64 (layerStep Ly) := (h.ts.ks 0x1f8 (by simp)).trans hV.y.1
  have FA : m.getMem (spOf R0 + 168#64) = BitVec.ofNat 64 pt.length := (h.ts.ks 0xa8 (by simp)).trans hV.x.1
  have F88 : m.getMem (spOf R0 + 136#64) = BitVec.ofNat 64 pt.length :=
    (h.ts.ks 0x88 (by simp)).trans hV.slots.eqs.2.1
  have hx9 : regs .x9 = regsV .x9 := h.r.2.2.1
  have hx12 : regs .x12 = mV.getMem (spOf R0 + 0xe0#64) := h.r.2.2.2.2.1
  have hR : regs .x2 = top + 18446744073709550128#64 := r0.trans V.sp_eq
  have hyt := Vx.buf_top hA6 hBy
  have hxt := Vx.buf_top hA6 hBx
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3946] with [hL, hnC] using [hCV (ys.map Model.limbs) (xs.map Model.limbs)
    (eBuf (regsV .x9) (layerStep Ly)) (eBuf (mV.getMem (spOf R0 + 0xe0#64)) pt.length) live [] τ]
  all_goals subst hP
  all_goals simp only [e3c0, e3c8, e3d0, e3d8, e3e0, e3e8, e1f8, ea8, e88, e520] at *
  · exact V.static hts6.tf.fr.frame
  · exact ⟨layerStep Ly, regsV .x9, eBuf (regsV .x9) (layerStep Ly), List.replicate ys.length [], FY, hx9,
      by rw [FY, List.length_map, ylen], evec_body hA6 hBy hEy⟩
  · exact ⟨pt.length, mV.getMem (spOf R0 + 0xe0#64), eBuf (mV.getMem (spOf R0 + 0xe0#64)) pt.length,
      List.replicate xs.length [], FA, hx12, by rw [F88, List.length_map, xlen], evec_body hA6 hBx hEx⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hown e (hyo e he)
    · exact hown e (hxo e he)
  · right
    rw [V.frame_toNat (c := 960) (by decide), toNat_neg (k := 1488) rfl (by omega)]
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    exact ⟨inWindow_iff.2 (.inr ⟨by rw [BitVec.toNat_ofNat]; omega, by rw [BitVec.toNat_ofNat]; omega⟩),
      .inr (by omega)⟩
  · right; left
    rw [V.frame_toNat (c := 960) (by decide)]
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    exact ⟨.inr (by omega), .inr (by omega)⟩
  · right; left
    rw [V.frame_toNat (c := 1312) (by decide)]
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    exact ⟨.inr (by omega), .inr (by omega)⟩
  · obtain ⟨g6', hA6', ho6, hhi6⟩ := id hpre
    exact ⟨g6', hA6', by simp, hhi6⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    simp only [concatBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.Vec.len,
      GenF.Layouts.Vec.byteSize] at hS
    have a1 : spOf R0 + 960#64 + 16#64 = spOf R0 + 976#64 := by rw [BitVec.add_assoc]; rfl
    have a2 : spOf R0 + 960#64 + BitVec.ofNat 64 (24 + 16) = spOf R0 + 1000#64 := by rw [BitVec.add_assoc]; rfl
    rw [a1, a2, V.fw_ne (c := 1000) (d := 976) (by decide) (by decide) (by decide),
      V.fw_ne (c := 992) (d := 976) (by decide) (by decide) (by decide),
      V.fw_ne (c := 984) (d := 976) (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq, FY, F88] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hS)⟩ hacc
    have h13 := spent_le (heads_layer hV.model.1).1 pt.length 13
    rw [spent_succ _ _ 12 (by decide)] at h13
    have hst2 := (step_lt Ly).2.2.1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
      rcases hxt with h0 | h0 <;> omega)]
    simpa [layerParts] using h13
  · obtain ⟨g', lv', hA', hPR, ⟨bufs, hperm, -, hEV⟩, hcap⟩ := hret1_16
    have a1 : spOf R0 + 960#64 + 16#64 = spOf R0 + 976#64 := by rw [BitVec.add_assoc]; rfl
    have a2 : spOf R0 + 960#64 + BitVec.ofNat 64 (24 + 16) = spOf R0 + 1000#64 := by rw [BitVec.add_assoc]; rfl
    have hst2 := (step_lt Ly).2.2.1
    simp only [concatBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.Vec.len,
      GenF.Layouts.Vec.byteSize] at hPR
    rw [a1, a2, V.fw_ne (c := 1000) (d := 976) (by decide) (by decide) (by decide),
      V.fw_ne (c := 992) (d := 976) (by decide) (by decide) (by decide),
      V.fw_ne (c := 984) (d := 976) (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq, FY, F88, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by rcases hxt with h0 | h0 <;> omega)] at hPR
    have hW' : ∀ x, HeapW env live [] (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧
        a.toNat < (regs .x10).toNat + vecB) (updReg (Tactic.rf (regs .x0) L.s52.hi (top + 18446744073709550128#64)
          (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x8) (regs .x9) (spOf R0 + 1312#64)
          (spOf R0 + 960#64) (regs .x12) (regs .x13) (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x18)
          (regs .x19) (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27)
          (regs .x28) (regs .x29) (regs .x30) (regs .x31)) Reg.x1 (L.base + 7892#64))
        ((((((m.setMem (spOf R0 + 960#64) (m.getMem (spOf R0 + 504#64))).setMem (spOf R0 + 968#64)
          (regs .x9)).setMem (spOf R0 + 976#64) (m.getMem (spOf R0 + 504#64))).setMem
          (spOf R0 + 984#64) (m.getMem (spOf R0 + 168#64))).setMem (spOf R0 + 992#64) (regs .x12)).setMem
          (spOf R0 + 1000#64) (m.getMem (spOf R0 + 136#64))) x →
        StepW env live (spOf R0) x ∨
          ((spOf R0).toNat + 0x520 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x538) := fun x hw => by
      simp only [HeapW, MayWriteH, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
      rcases hw with hw | hw | hw | hw
      · rw [← V.sp_eq] at hw; exact .inl (.inl hw)
      · rw [V.frame_toNat (c := 1312) (by decide)] at hw
        simp only [vecB, GenF.Layouts.Vec.byteSize] at hw
        exact .inr ⟨by omega, by omega⟩
      · exact .inl (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inr hw)))
    obtain ⟨hts2, kf, -⟩ := V.ts_call hts6 (by decide) hret1_14 hW' hpre hτ hperm hA' hPR
      (regs' := Tactic.rf (r1 .x0) (r1 .x1) (top + 18446744073709550128#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (regs .x8) (regs .x9) (r1 .x10) (r1 .x11) (r1 .x12) (r1 .x13)
        (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) (regs .x18) (regs .x19) (regs .x20)
        (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27)
        (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..)
    have e13 : layerSpent Ly pt.length 12 + allocP (GenF.Layouts.E.byteSize * (layerStep Ly + pt.length)) =
        layerSpent Ly pt.length 13 := by
      rw [spent_succ _ _ 12 (by decide)]; simp [layerParts]
    rw [e13] at hts2
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hEV hcap
    have h140 : m1.getMem (spOf R0 + 0x140#64) = regsV .x10 := by
      rw [kf 0x140 (by decide) (.inl (by decide)), V.fw_ne (c := 1000) (d := 320) (by decide) (by decide) (by decide),
        V.fw_ne (c := 992) (d := 320) (by decide) (by decide) (by decide),
        V.fw_ne (c := 984) (d := 320) (by decide) (by decide) (by decide),
        V.fw_ne (c := 976) (d := 320) (by decide) (by decide) (by decide),
        V.fw_ne (c := 968) (d := 320) (by decide) (by decide) (by decide),
        V.fw_ne (c := 960) (d := 320) (by decide) (by decide) (by decide)]
      exact h.r.2.2.2.2.2.2
    refine hk _ _ _ bufs ⟨hts2, ⟨by simpa only [List.map_append] using hEV, ?_⟩,
      ⟨(Tactic.rf_get_x22 ..).trans h.r.1, (Tactic.rf_get_x18 ..).trans h.r.2.1,
        (Tactic.rf_get_x9 ..).trans h.r.2.2.1, (Tactic.rf_get_x8 ..).trans h.r.2.2.2.1,
        (Tactic.rf_get_x24 ..).trans h.r.2.2.2.2.2.1, h140⟩⟩ ?_
    · simpa [GenF.Layouts.Vec.cap] using hcap
    · rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 1973 to 1990**: the old point freed (skipped at capacity `0`), the new point's header copied to
`sp + 0xc0`, `sp + 0x120` and `x23`, to `T3` at 1991. -/
theorem f2b {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : T2 env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) (regsV .x9) vs'
      ys xs new ty mV)
    (hk : ∀ live' regs' m', T3 env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) (regsV .x9) vs' ys xs new ty mV m → Run p i Q ret top rest m0 3982 regs' m') :
    Run p i Q ret top rest m0 3946 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hS : ∀ c ∈ tS2, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have hts := TS.sub h.ts (S' := tS2) (by decide)
  have ec0 : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e120 : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.ts.tf.fr.sp.trans V.sp_eq, h.ts.tf.alloc.trans hAW⟩
  have kc0 : m.getMem (spOf R0 + 0xc0#64) = mV.getMem (spOf R0 + 0xc0#64) := h.ts.ks 0xc0 (by simp)
  have r9 := h.r.2.2.1
  have r8 := h.r.2.2.2.1
  by_cases hz : m.getMem (spOf R0 + 0xc0#64) = 0#64
  · have hzV : mV.getMem (spOf R0 + 0xc0#64) = 0#64 := kc0 ▸ hz
    have e0 : tOwn1 mV (spOf R0) (regsV .x9) pt.length (layerStep Ly) =
        tOwn2 mV (spOf R0) (regsV .x9) pt.length (layerStep Ly) := by simp [tOwn1, vBuf, hzV]
    rw [e0] at hts
    have h1 := V.ts_store (c := 0xc0) (by decide) (by decide) (by decide) (by decide) (by decide) hS
      (m.getMem (spOf R0 + 0x520#64)) hts (regs' := regs) h.ts.tf.fr.sp rfl rfl rfl rfl
    have hz' : m.getMem (top + 18446744073709550320#64) = 0#64 := by rw [ec0]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [3982] with [hL, hz']
    all_goals subst hP
    all_goals simp only [ec0, e120, e150, e520, e528, e530] at *
    · refine hk _ _ _ ⟨V.ts_store (c := 0x120) (by decide) (by decide) (by decide) (by decide) (by decide) hS _ h1
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
        ((Tactic.rf_get_x26 ..).trans (h.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..), h.pt,
        ⟨(V.fw_ne (c := 0x120) (d := 0xc0) (by decide) (by decide) (by decide) _).trans
          MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, Tactic.rf_get_x23 ..⟩,
        ⟨(Tactic.rf_get_x22 ..).trans h.r.1, (Tactic.rf_get_x18 ..).trans h.r.2.1, (Tactic.rf_get_x9 ..).trans r9,
          (Tactic.rf_get_x19 ..).trans h.r.2.2.2.2.1, (Tactic.rf_get_x20 ..).trans h.ts.tf.lc.alloc8,
          ((V.fw_ne (c := 0x120) (d := 0x140) (by decide) (by decide) (by decide) _).trans
            (V.fw_ne (c := 0xc0) (d := 0x140) (by decide) (by decide) (by decide) _)).trans h.r.2.2.2.2.2⟩⟩ ?_
      simp only [MachineState.code_setMem]; exact hcd
    · exact absurd hz' hc
  · have hzV : ¬ mV.getMem (spOf R0 + 0xc0#64) = 0#64 := kc0 ▸ hz
    have hcap0 : (mV.getMem (spOf R0 + 0xc0#64)).toNat ≠ 0 := fun e => hzV (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (mV.getMem (spOf R0 + 0x120#64)) (mV.getMem (spOf R0 + 0xc0#64)).toNat =
        [⟨(mV.getMem (spOf R0 + 0x120#64)).toNat, alignSize (16 * (mV.getMem (spOf R0 + 0xc0#64)).toNat)⟩] := by
      simp [vBuf, hcap0]
    rw [tOwn1, eB, List.singleton_append] at hts
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts.tf.heap.budget
    have hb : (⟨(mV.getMem (spOf R0 + 0x120#64)).toNat, alignSize (16 * (mV.getMem (spOf R0 + 0xc0#64)).toNat)⟩ :
        Hole) ∈ live := hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_cons_self ..))))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0xc0#64) <<< 4).toNat = 16 * (mV.getMem (spOf R0 + 0xc0#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have hlay := env.layout
      have hao := env.alloc_ok.2.2.1
      have := le_alignSize (16 * (mV.getMem (spOf R0 + 0xc0#64)).toNat)
      dsimp only at c1 c2
      rw [kc0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550320#64) = 0#64 := by rw [ec0]; exact hz
    have hR' : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧
        regs .x8 = mV.getMem (spOf R0 + 0x120#64) := ⟨hR.1, hR.2, r8⟩
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR'
    rv_symTH hp stop [3982] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [ec0, e120, e150, e520, e528, e530] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd hc hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static hts.tf.fr.frame
    · exact AllocAtS.intro hA
    · rw [h.ts.tf.lc.alloc8, hAW, i1]; rfl
    · rw [hsh]
    · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      obtain ⟨hts2, kf⟩ := V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get (regs' := regs) h.ts.tf.fr.sp rfl rfl rfl rfl
      have km1 : ∀ c, c < 0x5d0 → MachineState.getMem m1 (spOf R0 + BitVec.ofNat 64 c) =
          m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
        hret1_14 _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega))
      have h1 := V.ts_store (c := 0xc0) (by decide) (by decide) (by decide) (by decide) (by decide) hS
        (MachineState.getMem m1 (spOf R0 + 1312#64)) hts2 (regs' := regs) h.ts.tf.fr.sp rfl rfl rfl rfl
      refine hk _ _ _ ⟨V.ts_store (c := 0x120) (by decide) (by decide) (by decide) (by decide) (by decide) hS _ h1
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
        ((Tactic.rf_get_x26 ..).trans (h.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..), h.pt,
        ⟨((V.fw_ne (c := 0x120) (d := 0xc0) (by decide) (by decide) (by decide) _).trans
          MachineState.getMem_setMem_eq).trans (km1 0x520 (by decide)),
          MachineState.getMem_setMem_eq.trans (kf 0x528 (by decide)), (Tactic.rf_get_x23 ..).trans
          (km1 0x530 (by decide))⟩,
        ⟨(Tactic.rf_get_x22 ..).trans h.r.1, (Tactic.rf_get_x18 ..).trans h.r.2.1, (Tactic.rf_get_x9 ..).trans r9,
          (Tactic.rf_get_x19 ..).trans h.r.2.2.2.2.1, (Tactic.rf_get_x20 ..).trans h.ts.tf.lc.alloc8,
          (((V.fw_ne (c := 0x120) (d := 0x140) (by decide) (by decide) (by decide) _).trans
            (V.fw_ne (c := 0xc0) (d := 0x140) (by decide) (by decide) (by decide) _)).trans
            (kf 0x140 (by decide))).trans h.r.2.2.2.2.2⟩⟩ ?_
      simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 1991 to 1999**: `y` freed, to `TU` at 2000. -/
theorem f3a {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : T3 env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) (regsV .x9) vs'
      ys xs new ty mV mN)
    (hk : ∀ live' regs' m', TU env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) vs' ys xs (tOwn3 mV (spOf R0) pt.length) new ty mV mN ∧ regs' .x20 = allocW env + 8#64 →
      Run p i Q ret top rest m0 4000 regs' m') :
    Run p i Q ret top rest m0 3982 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hS : ∀ c ∈ tS2, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have hst := step_lt Ly
  have hs0 : layerStep Ly ≠ 0 := by omega
  have e1f0 : top + 18446744073709550624#64 = spOf R0 + 0x1f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k1f0 : m.getMem (spOf R0 + 0x1f0#64) = BitVec.ofNat 64 (16 * layerStep Ly) :=
    (h.ts.ks 0x1f0 (by decide)).trans hV.held.2.2.2
  have hts := h.ts
  have eB : eBuf (regsV .x9) (layerStep Ly) = [⟨(regsV .x9).toNat, alignSize (16 * layerStep Ly)⟩] := by
    simp [vBuf, hs0]
  rw [tOwn2, eB, List.singleton_append] at hts
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts.tf.heap.budget
  have hb : (⟨(regsV .x9).toNat, alignSize (16 * layerStep Ly)⟩ : Hole) ∈ live :=
    hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_cons_self ..))))
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x9 = regsV .x9 ∧
      regs .x20 = 0xa0002008#64 + 8#64 :=
    ⟨h.ts.tf.fr.sp.trans V.sp_eq, h.ts.tf.alloc.trans hAW, h.r.2.2.1, h.r.2.2.2.2.1.trans (by rw [hAW])⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4000] with [hL, hnD] using [hgD]
  all_goals subst hP
  all_goals simp only [e1f0] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  · have hstk := V.stk
    rw [toNat_neg (k := 1488) rfl (by omega)]; omega
  · exact V.static hts.tf.fr.frame
  · exact AllocAtS.intro hA
  · rw [k1f0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
      (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
      (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
    have kf := (V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
      hret1_18.get (regs' := regs) h.ts.tf.fr.sp rfl rfl rfl rfl).2
    refine hk _ _ _ ⟨⟨(V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
      hret1_18.get ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
        ((Tactic.rf_get_x26 ..).trans (h.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..)).1, h.pt,
      ⟨(kf 0xc0 (by decide)).trans h.hdr.1, (kf 0x120 (by decide)).trans h.hdr.2.1,
        (Tactic.rf_get_x23 ..).trans h.hdr.2.2⟩,
      ⟨(Tactic.rf_get_x22 ..).trans h.r.1, (Tactic.rf_get_x18 ..).trans h.r.2.1,
        (Tactic.rf_get_x19 ..).trans h.r.2.2.2.1, (kf 0x140 (by decide)).trans h.r.2.2.2.2.2⟩⟩,
      (Tactic.rf_get_x20 ..).trans (by rw [hAW])⟩ ?_
    simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2000 to 2011**: the count pointer loaded, `x` freed (skipped at capacity `0`), to `TU` at 2012. -/
theorem f3b {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TU env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs
      (tOwn3 mV (spOf R0) pt.length) new ty mV mN) (h20 : regs .x20 = allocW env + 8#64)
    (hk : ∀ live' regs' m', TU env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) vs' ys xs (tOwn4 mV (spOf R0) pt.length) new ty mV mN ∧
      regs' .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count → Run p i Q ret top rest m0 4024 regs' m') :
    Run p i Q ret top rest m0 4000 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hS : ∀ c ∈ tS2, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have e90 : top + 18446744073709550272#64 = spOf R0 + 0x90#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ea8 : top + 18446744073709550296#64 = spOf R0 + 0xa8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ka8 : m.getMem (spOf R0 + 0xa8#64) = BitVec.ofNat 64 pt.length := (h.ts.ks 0xa8 (by decide)).trans hV.x.1
  have ke0 : m.getMem (spOf R0 + 0xe0#64) = mV.getMem (spOf R0 + 0xe0#64) := h.ts.ks 0xe0 (by decide)
  have k90 := h.ts.tf.lc.ptrs.2
  have hts := h.ts
  rw [tOwn3] at hts
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧
      regs .x20 = 0xa0002008#64 + 8#64 :=
    ⟨h.ts.tf.fr.sp.trans V.sp_eq, h.ts.tf.alloc.trans hAW, h20.trans (by rw [hAW])⟩
  by_cases hz : pt.length = 0
  · have e0 : eBuf (mV.getMem (spOf R0 + 0xe0#64)) pt.length = [] := by simp [vBuf, hz]
    rw [e0, List.nil_append] at hts
    have hz' : m.getMem (top + 18446744073709550296#64) = 0#64 := by rw [ea8, ka8, hz]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4024] with [hL, hz']
    all_goals subst hP
    all_goals simp only [e90, ea8, ee0] at *
    · refine hk _ _ _ ⟨⟨TS.rg hts ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x27 ..) ((Tactic.rf_get_x26 ..).trans (h.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..),
        h.pt, ⟨h.hdr.1, h.hdr.2.1, (Tactic.rf_get_x23 ..).trans h.hdr.2.2⟩,
        ⟨(Tactic.rf_get_x22 ..).trans h.r.1, (Tactic.rf_get_x18 ..).trans h.r.2.1,
          (Tactic.rf_get_x19 ..).trans h.r.2.2.1, h.r.2.2.2⟩⟩, (Tactic.rf_get_x24 ..).trans k90⟩ hcd
    · exact absurd hz' hc
  · have hb : (⟨(mV.getMem (spOf R0 + 0xe0#64)).toNat, alignSize (16 * pt.length)⟩ : Hole) ∈ live := by
      have eB : eBuf (mV.getMem (spOf R0 + 0xe0#64)) pt.length =
          [⟨(mV.getMem (spOf R0 + 0xe0#64)).toNat, alignSize (16 * pt.length)⟩] := by simp [vBuf, hz]
      rw [eB] at hts
      exact hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_cons_self ..))))
    have eB : eBuf (mV.getMem (spOf R0 + 0xe0#64)) pt.length =
        [⟨(mV.getMem (spOf R0 + 0xe0#64)).toNat, alignSize (16 * pt.length)⟩] := by simp [vBuf, hz]
    rw [eB, List.singleton_append] at hts
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts.tf.heap.budget
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hlt : 16 * pt.length < 2 ^ 64 := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have hlay := env.layout
      have hao := env.alloc_ok.2.2.1
      have := le_alignSize (16 * pt.length)
      dsimp only at c1 c2
      omega
    have hsh : (m.getMem (spOf R0 + 0xa8#64) <<< 4).toNat = 16 * pt.length := by
      rw [ka8, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550296#64) = 0#64 := by
      rw [ea8, ka8]; intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact hz this
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4024] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [e90, ea8, ee0] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd hc hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static hts.tf.fr.frame
    · exact AllocAtS.intro hA
    · rw [ke0]
    · rw [hsh]
    · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      have kf := (V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get (regs' := regs) h.ts.tf.fr.sp rfl rfl rfl rfl).2
      refine hk _ _ _ ⟨⟨(V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
          ((Tactic.rf_get_x26 ..).trans (h.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..)).1, h.pt,
        ⟨(kf 0xc0 (by decide)).trans h.hdr.1, (kf 0x120 (by decide)).trans h.hdr.2.1,
          (Tactic.rf_get_x23 ..).trans h.hdr.2.2⟩,
        ⟨(Tactic.rf_get_x22 ..).trans h.r.1, (Tactic.rf_get_x18 ..).trans h.r.2.1,
          (Tactic.rf_get_x19 ..).trans h.r.2.2.1, (kf 0x140 (by decide)).trans h.r.2.2.2⟩⟩,
        (Tactic.rf_get_x24 ..).trans k90⟩ ?_
      simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

set_option maxRecDepth 4000 in
/-- **Labels 2012 to 2019**: the transcript loaded, the children's loop entered (three children), to `TC 0` at
2022. -/
theorem f4a {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TU env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs
      (tOwn4 mV (spOf R0) pt.length) new ty mV mN) (h24 : regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count)
    (hk : ∀ regs', TC env l bs live0 R0 m0 τ0 live regs' m bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) vs' ys xs 0 0 new ty mV mN → Run p i Q ret top rest m0 4044 regs' m) :
    Run p i Q ret top rest m0 4024 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1e8 : top + 18446744073709550616#64 = spOf R0 + 0x1e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have kc8 : m.getMem (top + 18446744073709550328#64) = 3#64 := by
    rw [ec8]; exact (h.ts.ks 0xc8 (by decide)).trans hV.children.1
  have k1e8 : m.getMem (top + 18446744073709550616#64) = 72#64 := by
    rw [e1e8]; exact (h.ts.ks 0x1e8 (by decide)).trans hV.held.2.2.1
  have k148 : m.getMem (top + 18446744073709550456#64) = mV.getMem (spOf R0 + 0x148#64) := by
    rw [e148]; exact h.ts.ks 0x148 (by decide)
  have k160 : m.getMem (top + 18446744073709550480#64) = R0 .x12 := by rw [e160]; exact h.ts.tf.lc.ta
  have hR : regs .x2 = top + 18446744073709550128#64 := h.ts.tf.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4044, 4068] with [hL, kc8, k1e8, k148, k160]
  all_goals subst hP
  · exact absurd (kc8.symm.trans hc) (by decide)
  · rw [tOwn4_eq] at h
    exact hk _ ⟨TU.rg h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x23 ..), (Tactic.rf_get_x24 ..).trans h24,
      (Tactic.rf_get_x9 ..).trans k160, (Tactic.rf_get_x8 ..).trans (by rw [k148]),
      (Tactic.rf_get_x20 ..).trans (by rw [k148, k1e8, BitVec.add_assoc]; rfl)⟩ hcd

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
