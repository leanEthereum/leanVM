/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop

  **Labels 2360 to 2365 of `verify_bus_balance`** (wave B2): from `E60` (an `Err` in the slot, the claims' `Vec` at
  `sp + 0x308` still owned), the claims dropped (`drop_glue::<Vec<ColumnClaim>>`, its contract
  `DropVecColumnClaimC` taken as a hypothesis), the allocator's `ALLOC + 8` reloaded into `x10` and the tree values'
  capacity into `x18`, to `E66` at 2366.

  ## Main definitions

  * `E60`: the cut at label 2360, which 2318 (`next_scalar`'s `Err`) and 2357 to 2359 (the sumcheck's) reach
  * `E62`: the cut at label 2362, which 3527 and 3537 reach too

  ## Main results

  * `E60.to62`: `E60` after its two loads
  * `Vx.e62_drop`: `E62`'s facts across the drop, as `E66`
  * `Vx.z60`: labels 2360 and 2361; `Vx.z62`: labels 2362 to 2365
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinRead
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkTail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`E60`, label 2360**: an `Err` in the slot (`EZ`'s facts but `x10`), `ALLOC + 8` at `sp + 0x150`, the claims'
`Vec` at `sp + 0x308` (its length within its capacity) to drop, then `E66`'s blocks, the tree values' capacity at
`sp + 0xc0`. -/
structure E60 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  written : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  weights : WeightsAt R0 m w wb
  len : Drop.VecVecForm.hlen m (spOf R0 + 0x308#64).toNat ≤ Drop.VecVecForm.hcap m (spOf R0 + 0x308#64).toNat
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat ++
    (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x140#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat))) (vbbP l bc)

/-- **`E62`, label 2362**: `E60` with `ALLOC + 8` in `x8` and the tree values' capacity in `x18`, which 2361 loads
and 3527 and 3537 (the later `Err` exits that jump here) set. -/
structure E62 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  written : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)
  x8 : regs .x8 = allocW env + 8#64
  weights : WeightsAt R0 m w wb
  len : Drop.VecVecForm.hlen m (spOf R0 + 0x308#64).toNat ≤ Drop.VecVecForm.hcap m (spOf R0 + 0x308#64).toNat
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat ++
    (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x140#64)) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat))) (vbbP l bc)

/-- **`E62` from `E60`** (labels 2360 and 2361): `x8` and `x18` loaded. -/
theorem E60.to62 {bL wb : List Hole} {w : List E} (h : E60 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r26 : regs' .x26 = regs .x26)
    (r8 : regs' .x8 = m.getMem (spOf R0 + 0x150#64)) (r18 : regs' .x18 = m.getMem (spOf R0 + 0xc0#64)) :
    E62 env l t live0 R0 m0 τ0 live regs' m bc bL wb w :=
  ⟨⟨{ h.common.fr with sp := r2 }, h.common.model, r26.trans h.common.alloc, h.common.layouts⟩, h.written, h.word,
    r8.trans h.alloc8, h.weights, h.len, by rw [r18]; exact h.heap⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`E62` across the claims' drop** (the drop's frame over the rest, its `DropPost`): `E66`, with `x10`, `x18`,
`x26` as 2366 reads them. -/
theorem e62_drop {bL wb : List Hole} {w : List E} (h : E62 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {rr regs' : Reg → Word} {m1 : MachineState} {g' : Rv64mc.Heap.Llff.LHeap}
    {live' : List Hole} (hrr : rr .x2 = spOf R0)
    (hf : ∀ a, ¬ HeapW env live (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat) (fun _ _ _ => False) rr m a →
      m1.getMem a = m.getMem a)
    (hA1 : AllocAt env.alloc m1 g' live')
    (hrel : PostRel live (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat) τ 0 live')
    (hD : Drop.VecVecForm.DropPost live (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat) live')
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx10 : regs' .x10 = allocW env + 8#64)
    (hx18 : regs' .x18 = regs .x18) :
    E66 env l t live0 R0 m0 τ0 live' regs' m1 bc bL wb w := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hfS : FrameW (StepW env live' (spOf R0)) m m1 := hrr ▸ okDropW hD hf
  have hp' : live'.Perm (bL ++ wb ++ (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x140#64)) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat) ++ live0) := by
    rw [hD.1]
    have hq := h.heap.perm.diff_right (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat)
    rw [← okDiff_app (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat) (bL ++ wb ++ _ ++ live0)]
    refine hq.trans (List.Perm.diff_right _ (List.perm_iff_count.2 fun a => ?_))
    simp only [List.count_append]
    omega
  have hl : ∀ c ∈ live0, c ∈ live' := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → m1.getMem x = m.getMem x := fun x hx =>
    hfS x (notStep_frame (by omega) (Nat.le_refl _) hx)
  have kf : ∀ c, c < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat →
      x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize → m1.getMem x = m.getMem x :=
    fun x h1 h2 => hfS x (V.notStep_res hl (by omega) h1 h2)
  obtain ⟨hLa, hWt⟩ := V.lw_keep (M' := m1) (fun x h1 _ => hkeep x (by omega))
    (fun c hc x h1 h2 => hfS x (notStep_block hA1 (hp'.symm.subset (List.mem_append_left _
      (List.mem_append_left _ hc))) h1 h2)) h.common.layouts h.weights
  have hg : g'.list.hi ≤ τ := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA1.1.1
    have e3 := hA1.1.2.1
    by_cases ht : τ ≤ env.alloc.top
    · refine hA1.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · have := hrel.2 b hb hbl; omega
    · have := hA1.1.2.2.1.hi_le_top; omega
  refine ⟨⟨V.frE_step h.common.fr hfS hl (Nat.le_refl _) hx2, h.common.model, hx26, hLa⟩, ?_, ?_, hx10, hWt,
    ⟨?_, ⟨τ, g', hA1, by simp, hg⟩, ⟨τ, ⟨g', hA1, by simp, hg⟩, hτ⟩⟩⟩
  · rw [hres _ (by simp) (by simp)]; exact h.written
  · unfold ErrWordOk
    have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0).toNat =
        (R0 .x10).toNat + GenF.Layouts.ResultBusResult.Err.f0 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.ResultBusResult.Err.f0]; omega)
    rw [hres _ (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.ResultBusResult.Err.f0]; omega)]
    exact h.word
  · rw [kf 0x2f8 (by decide), kf 0x2f0 (by decide), kf 0x140 (by decide), kf 0x2e0 (by decide),
      kf 0x2d8 (by decide), hx18]
    exact hp'

set_option rv_sym.heap true in
/-- **Labels 2360 and 2361**: `x8` and `x18` loaded, from `E60` to `E62` at 2362. -/
theorem z60 {bL wb : List Hole} {w : List E} (h : E60 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ regs', E62 env l t live0 R0 m0 τ0 live regs' m bc bL wb w → Run p i Q ret top rest m0 4724 regs' m) :
    Run p i Q ret top rest m0 4720 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec0 : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have g150 := hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)
  have gc0 := hdr_win V (nD := 0) (c := 0xc0) V.need hw (by decide) (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 := h.common.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4724] with [hL]
  all_goals subst hP
  all_goals simp only [e150, ec0] at *
  all_goals try first
    | with_reducible exact g150.1
    | with_reducible exact gc0.1
  exact hk _ (h.to62 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x8 ..)
    (Tactic.rf_get_x18 ..)) hcd

open Rv64mc.ProofF.Drop.Bus (DropVecColumnClaimC) in
set_option rv_sym.heap true in
/-- **Labels 2362 to 2365**: the claims dropped, `ALLOC + 8` into `x10`, from `E62` to `E66` at 2366. -/
theorem z62 {nC : Nat} (hDC : DropVecColumnClaimC env p L.dropGlueVecColumnClaim.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb : List Hole} {w : List E} (h : E62 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ live' regs' m', E66 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4732 regs' m') :
    Run p i Q ret top rest m0 4724 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hstk := V.stk
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hae := V.hae
  have hst := V.static h.common.fr.frame
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have e308 : top + 18446744073709550904#64 = spOf R0 + 0x308#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t308 := V.frame_toNat (R0 := R0) (c := 0x308) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x8 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.x8, hAW]; rfl⟩
  have hnd := h.heap.perm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hBl : ∀ b ∈ Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb)))
  have hBn : (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat).Nodup :=
    hnd.sublist ((List.sublist_append_left _ _).trans ((List.sublist_append_right _ _).trans
      (List.sublist_append_left _ _)))
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4732] with [hL, hnC]
    using [hDC live (Drop.Bus.claimsB m (top + 18446744073709550904#64).toNat) τ]
  all_goals subst hP
  all_goals simp only [e308] at *
  all_goals try first
    | (with_reducible apply Or.inl; rw [t308, hspc]; simp only [GenF.Layouts.Vec.byteSize]; omega)
    | with_reducible exact h.len
    | with_reducible exact fun b hb => hb
    | with_reducible exact ⟨g, hA, hBl, hτg⟩
  · exact hBn
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine hk _ _ _ (V.e62_drop h hA hτg hτ ?_ hret1_14 hA1 hrel hD ?_ ?_ ?_ ?_) (hret1_17.trans hcd)
  · rw [show ∀ (f : Reg → Word) (v : Word), updReg f Reg.x1 v Reg.x2 = f Reg.x2 from fun _ _ => rfl,
      Tactic.rf_get_x2, V.sp_eq]
  · rw [Tactic.rf_get_x2, V.sp_eq]
  · rw [Tactic.rf_get_x26, hAW]
  · rw [Tactic.rf_get_x10, hAW]; rfl
  · exact Tactic.rf_get_x18 ..

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.z62' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.z62

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.z60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.z60
