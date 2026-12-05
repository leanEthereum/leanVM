/-
  Rv64mcFaithful.ProofF.Walk.P5A

  **P5's first segment** (labels 432 to 549, 537 to 549 on the run): from `C4`, the grind's verdict (its `Err` at
  433 dead: the bits are `0`), `ALLOC` saved at `0xe8`, `sample` (541) and `powers(xi, n_constraints + 3)` (549)
  into `sp + 0x2f8`, to `S550`.

  ## Main definitions

  * `S550`

  ## Main results

  * `seg5S`
-/

import Rv64mcFaithful.ProofF.Walk.P5Model
import Rv64mcFaithful.ProofF.Walk.P5Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 550**: `powers` returned; `C4`'s `Hd` and the run past step 3, the grind, `xi` sampled, its powers at
`sp + 0x2f8` owning `bX`, `ALLOC` at `0xe8`, the heap past `powers`' entry. -/
structure S550 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  hd : Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k
  model : Cut.RunB V.bc V.pi V.pf v
  grind : (Model.TM.grindCheck (Cut.bitsOf v.l)).run v.t4 = some ((), v.tg)
  grindF : ¬ grindFail (Cut.bitsOf v.l) v.t4
  sample : Model.TM.sample.run v.tg = some (v.xi, v.tx)
  nC : r .x22 = BitVec.ofNat 64 (nConstraintsOf v.l) ∧ nConstraintsOf v.l = 2
  alloc : r .x25 = Cut.allocW V.env ∧ M.getMem (V.sp + 232#64) = Cut.allocW V.env
  halves : Cut.HalvesBuf (r .x21) (r .x8) k.bH
  x9 : r .x9 = V.sp + 248#64
  xi : EVecAtH M (V.sp + 760#64) ((Cut.xiPowers v.l v.xi).map Model.limbs) k.bX
  transcript : Cut.Tr V.env V.pbs V.R0 M v.tx
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toB ++ k.bX) 7 (alignSize 48)

set_option rv_sym.heap true in
/-- **Labels 432 to 549**: the grind's verdict, `sample`, `powers`, to `S550`. -/
theorem seg5S (hO : Ok V L need)
    (hK : ∀ v k lv r M, S550 V v k lv r M → At V 1100 r M) (v : Cut.V) (k : Cut.Bk) (lv : List Hole)
    (r : Reg → Word) (M : MachineState)
    (hC : V.on Cut.C4 lv r M v k) : At V 864 r M := by
  obtain ⟨hd, hrun, hgF, ⟨h22, h24⟩, h25, hhv, hheap, hres⟩ := hC
  have hfr := hd.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nS, hsc, hnS⟩ := hO.callees.sample
  obtain ⟨nP, hpc, hnP⟩ := hO.callees.powers
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hn2 : nConstraintsOf v.l = 2 := Cut.nConstraints_built hrun.a.built
  have hb0 : Cut.bitsOf v.l = 0 := Cut.bitsOf_built hrun.a.built
  rw [hb0, Cut.grind_zero] at hres
  obtain ⟨h10, htr⟩ := hres
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htA : TranscriptAtH V.env M (V.sp + 248#64) v.t4 V.pbs := etA ▸ htr.at_
  obtain ⟨τ, hτ, hbud⟩ := hheap.budget
  have hτ0 := hτ
  obtain ⟨g, hA, hown0, hgτ⟩ := hτ0
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hst : V.env.Static M := hfr.static
  have hly := V.env.layout
  have hsl := V.env.stat_le_stack
  have e232 := hO.sl_toNat (o := 232) (by decide)
  have e760 := hO.sl_toNat (o := 760) (by decide)
  have e5 : (BitVec.ofNat 64 (nConstraintsOf v.l + 3)).toNat = nConstraintsOf v.l + 3 := by rw [hn2]; rfl
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h22 (And.intro h24 h25)))
  rv_introT hR
  rv_symTH hp stop [1100] with [hL, hnS, hnP] using [hsc v.t4.sponge, hpc lv [] τ]
  all_goals try (exact absurd rfl hc)
  · have hsp0 : Spec.Transcript.SpongeAt M (V.sp + 248#64) v.t4.sponge := by simpa using htA.sponge
    exact hsp0.keep (by rw [e248]; simp only [Layouts.Sponge.byteSize]; omega) fun x hx =>
      MachineState.getMem_setMem_ne fun he => by
        subst he; obtain ⟨h1, h2⟩ := hx; omega
  · rw [e760]; exact .inl ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  · refine ⟨g, alloc_stk5 (V := V) hA (W := fun a => a = V.sp + 232#64 ∨ StackW V.env V.sp (fun a =>
      (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Sponge.byteSize) a)
      (fun a ha => by rw [hret1_14 a (fun h => ha (.inr h)), MachineState.getMem_setMem_ne (fun he => ha (.inl he))])
      (fun a ha => ?_), hown0, hgτ⟩
    rcases ha with rfl | (ha | ha)
    · omega
    · exact ha.1
    · omega
  · intro fr st r' m' hs hacc
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x13, e5] at hs
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hs.2 ?_⟩ hacc
    -- Budget note: `powers`' `HeapStop` (no `Room` for `powersP (n_constraints + 3)` above `τ`) goes to `¬ Room`
    -- for `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 6` (`RunB.walkCosts_get6`).
    have h6 := hrun.walkCosts_get6
    have hb := Cut.budget_call hbud hheap.charged (Cut.walkCosts_lt_length h6)
    rw [Cut.walkCosts_getElem h6] at hb
    unfold Room at hR ⊢
    omega
  · obtain ⟨g', lv', hA', hPR, bufs, ⟨hperm, hnew⟩, hvec⟩ := hret2_16
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      e5, List.diff_nil] at hPR hvec hperm hnew
    have hf2 : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp
        (fun a => (V.sp + 760#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 760#64).toNat + GenF.Layouts.Vec.byteSize))
        m1 m2 := hret2_14
    have hlv' : ∀ b ∈ lv, b ∈ lv' := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
    have hW0 : FrameW (WS V lv (Out5 V)) M m2 :=
      ws5_mw (ws5_stk (ws5_set (FrameW.refl _ M) (Out5.of (lo := 232) (hi := 240) (by omega) (by omega)
        (by omega)) _) hret1_14 (le_refl _) (fun a ha => Out5.of (lo := 248) (hi := 576) (by omega)
        (by simp only [GenF.Layouts.Sponge.byteSize] at ha; omega) (by omega)))
        hf2 (le_refl _) (fun a ha => Out5.of (lo := 760) (hi := 784) (by omega)
          (by simp only [GenF.Layouts.Vec.byteSize] at ha; omega) (by omega)) fun b hb => hb
    have hcd : m2.code = M.code := hret2_17.trans (hret1_19.trans MachineState.code_setMem)
    have hlive := heapAt_sub hheap
    have htr1 : Cut.Tr V.env V.pbs V.R0 m1 { v.t4 with sponge := v.t4.sponge.sample.2 } :=
      hO.tr_sponge5 htr (W := fun a => a = V.sp + 232#64 ∨ StackW V.env V.sp (fun a =>
        (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Sponge.byteSize) a)
        (fun a ha => by rw [hret1_14 a (fun h => ha (.inr h)), MachineState.getMem_setMem_ne (fun he => ha (.inl he))])
        (fun a ha => by
          rcases ha with rfl | (ha | ha)
          · omega
          · omega
          · simp only [GenF.Layouts.Sponge.byteSize] at ha; omega) hret1_18
    have htr2 := hO.tr_ws (fun a ha => by simp only [GenF.Layouts.Vec.byteSize] at ha; omega)
      (fun a ha => by simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Transcript.byteSize] at ha ⊢; omega)
      htr1 hf2 hlive
    refine hK { v with tg := v.t4, xi := v.t4.sponge.sample.1, tx := { v.t4 with sponge := v.t4.sponge.sample.2 } }
      { k with bX := bufs } lv' _ m2 ⟨hO.hd_ws5 { hd with } hheap (fun b hb => hb) hW0 (Tactic.rf_get_x2 ..) hret2_15
          hcd
        ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩, { hrun with a := { hrun.a with } },
        by rw [hb0]; rfl, hgF, rfl,
        ⟨(Tactic.rf_get_x22 ..), hn2⟩, ⟨Tactic.rf_get_x25 .., ?_⟩, ?_, Tactic.rf_get_x9 .., ?_, htr2,
        heapAt_call hheap hτ hbud hA' hPR hperm (fun b hb => (hnew b hb).resolve_right List.not_mem_nil)
          (Cut.spentTo_succ hrun.walkCosts_get6)⟩
    · rw [hf2 (V.sp + 232#64) (hO.mw_frame (by omega) fun h => by simp only [GenF.Layouts.Vec.byteSize] at h; omega),
        hret1_14 (V.sp + 232#64) (fun h => by simp only [StackW, GenF.Layouts.Sponge.byteSize] at h; omega),
        MachineState.getMem_setMem_eq]
    · rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv
    · simpa only [Cut.xiPowers, List.map_map, Function.comp_def, Model.limbs_ofLimbsW, List.map_id'] using hvec

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.seg5S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg5S

end Rv64mc.ProofF.Walk
