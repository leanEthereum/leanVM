/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrTail

  **A GKR layer's `Err` from label 2355** (wave B2, parts B27 and B30): the sumcheck's `Err` (`ErrL 2355`) loads
  `ALLOC + 8` and joins the layer's shared tail at 2622, which keeps the error word in `x9` and frees the equalities
  (24-byte `Option<E>`s), the point and the values (one inlined `deallocate` each, skipped at capacity `0`), then
  jumps to `ErrG` at 2078.

  ## Main definitions

  * `EL`: the tail's state, the blocks `own` left to free

  ## Main results

  * `Vx.el_free`: `EL` after one free
  * `Vx.t1`, `Vx.t2`, `Vx.t3`: the three frees, the last into `ErrG`
  * `e2355`: from `ErrL 2355` to `ErrG`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

/-- **`EL`, labels 2623, 2637 and 2649**: a GKR layer's `Err`, its blocks `own` left to free; `ALLOC + 8` in `x8`
and at `sp + 0x150`, the error word (a `VerifierError` variant) in `x9` and `x16`. -/
structure EL (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) (own : List Hole) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  res : regs .x25 = R0 .x10
  x8 : regs .x8 = allocW env + 8#64
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  word : (regs .x9).toNat < errVariants
  x16 : regs .x16 = regs .x9
  weights : WeightsAt R0 m w wb
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ own) (vbbP l bc)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`EL` at other registers** keeping the ones it names. -/
theorem EL.rg {bL wb : List Hole} {w : List E} {own : List Hole}
    (h : EL env l t live0 R0 m0 τ0 live regs m bc bL wb w own) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0)
    (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9) (r16 : regs' .x16 = regs .x16)
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) :
    EL env l t live0 R0 m0 τ0 live regs' m bc bL wb w own :=
  ⟨⟨{ h.common.fr with sp := r2 }, h.common.model, r26.trans h.common.alloc, h.common.layouts⟩, r25.trans h.res,
    r8.trans h.x8, h.alloc8, by rw [r9]; exact h.word, by rw [r16, r9]; exact h.x16, h.weights, h.heap⟩

/-- **`EL` with nothing left to free is `ErrG`.** -/
theorem EL.toG {bL wb : List Hole} {w : List E} (h : EL env l t live0 R0 m0 τ0 live regs m bc bL wb w []) :
    ErrG env l t live0 R0 m0 τ0 live regs m bc bL wb w :=
  ⟨h.common, h.res, by rw [h.x16]; exact h.word, h.alloc8, h.weights, by simpa using h.heap⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`EL` after freeing its first block** `B` (an inlined `deallocate`: the call's step, then `used` stored at
`A`), at registers keeping the ones it names; every frame word kept. -/
theorem el_free {bL wb : List Hole} {w : List E} {B : Hole} {own : List Hole} {M : MachineState}
    (h : EL env l t live0 R0 m0 τ0 live regs M bc bL wb w (B :: own))
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') M M1) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx8 : regs' .x8 = regs .x8)
    (hx9 : regs' .x9 = regs .x9) (hx16 : regs' .x16 = regs .x9) (hx25 : regs' .x25 = regs .x25) :
    EL env l t live0 R0 m0 τ0 (live.erase B) regs' (M1.setMem A v) bc bL wb w own ∧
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
  obtain ⟨hLa, hWt⟩ := V.lw_keep (M' := M1.setMem A v) (fun x h1 _ => hkeep x (by omega))
    (fun c hc x h1 h2 => hfA x (notStep_block hA'.get (hp'.symm.subset (List.mem_append_left _
      (List.mem_append_left _ hc))) h1 h2)) h.common.layouts h.weights
  refine ⟨⟨⟨V.frE_step h.common.fr hfA hl hsp hx2, h.common.model, hx26, hLa⟩, hx25.trans h.res, hx8.trans h.x8,
    (hkeep _ (by rw [V.frame_toNat (by decide)]; omega)).trans h.alloc8, by rw [hx9]; exact h.word,
    hx16.trans hx9.symm, hWt,
    HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩⟩,
    fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)⟩

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2623 to 2636**: the equalities freed (skipped at capacity `0`), to 2637. -/
theorem t1 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E}
    (h : EL env l t live0 R0 m0 τ0 live regs m bc bL wb w
      (vBuf GenF.Layouts.OptionE.byteSize (regs .x18) (m.getMem (spOf R0 + 0x80#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat))
    (hk : ∀ live' regs' m', EL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w
      (eBuf (m'.getMem (spOf R0 + 0x120#64)) (m'.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m'.getMem (spOf R0 + 0xb0#64)) (m'.getMem (spOf R0 + 0xb8#64)).toNat) →
      Run p i Q ret top rest m0 5274 regs' m') :
    Run p i Q ret top rest m0 5246 regs m := by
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
  have ec : top + 18446744073709550256#64 = spOf R0 + 0x80#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x8 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.x8, hAW]; rfl⟩
  by_cases hz : m.getMem (spOf R0 + 0x80#64) = 0#64
  · have e0 : vBuf GenF.Layouts.OptionE.byteSize (regs .x18) (m.getMem (spOf R0 + 0x80#64)).toNat = [] := by
      simp [vBuf, hz]
    rw [e0, List.nil_append] at h
    have hz' : m.getMem (top + 18446744073709550256#64) = 0#64 := by rw [ec]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5274] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x8 ..).trans (by rw [h.x8, hAW]; rfl)) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)) hcd
    · exact absurd hz' (by assumption)
  · have hcap0 : (m.getMem (spOf R0 + 0x80#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : vBuf GenF.Layouts.OptionE.byteSize (regs .x18) (m.getMem (spOf R0 + 0x80#64)).toNat =
        [⟨(regs .x18).toNat, alignSize (24 * (m.getMem (spOf R0 + 0x80#64)).toNat)⟩] := by
      simp [vBuf, hcap0, GenF.Layouts.OptionE.byteSize]
    rw [eB, List.append_assoc, List.singleton_append] at h
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
    have hb : (⟨(regs .x18).toNat, alignSize (24 * (m.getMem (spOf R0 + 0x80#64)).toNat)⟩ : Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0x80#64) <<< 4 + m.getMem (spOf R0 + 0x80#64) <<< 3).toNat =
        24 * (m.getMem (spOf R0 + 0x80#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (24 * (m.getMem (spOf R0 + 0x80#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
    have hz' : ¬ m.getMem (top + 18446744073709550256#64) = 0#64 := by rw [ec]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5274] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [ec] at *
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, kf⟩ := V.el_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        ((Tactic.rf_get_x8 ..).trans (by rw [h.x8, hAW])) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x25 ..)
      rw [← kf 0x120 (by decide), ← kf 0xc0 (by decide), ← kf 0xb0 (by decide), ← kf 0xb8 (by decide)] at hZ
      exact hk _ _ _ hZ (MachineState.code_setMem.trans (hret1_19.trans hcd))

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2637 to 2648**: the point freed (skipped at capacity `0`), to 2649. -/
theorem t2 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E}
    (h : EL env l t live0 R0 m0 τ0 live regs m bc bL wb w
      (eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat))
    (hk : ∀ live' regs' m', EL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w
      (eBuf (m'.getMem (spOf R0 + 0xb0#64)) (m'.getMem (spOf R0 + 0xb8#64)).toNat) →
      Run p i Q ret top rest m0 5298 regs' m') :
    Run p i Q ret top rest m0 5274 regs m := by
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
  have ec : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ep : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x8 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.x8, hAW]; rfl⟩
  by_cases hz : m.getMem (spOf R0 + 0xc0#64) = 0#64
  · have e0 : eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat = [] := by
      simp [vBuf, hz]
    rw [e0, List.nil_append] at h
    have hz' : m.getMem (top + 18446744073709550320#64) = 0#64 := by rw [ec]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5298] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x8 ..).trans (by rw [h.x8, hAW]; rfl)) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)) hcd
    · exact absurd hz' (by assumption)
  · have hcap0 : (m.getMem (spOf R0 + 0xc0#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat =
        [⟨(m.getMem (spOf R0 + 0x120#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xc0#64)).toNat)⟩] := by
      simp [vBuf, hcap0]
    rw [eB, List.singleton_append] at h
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
    have hb : (⟨(m.getMem (spOf R0 + 0x120#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xc0#64)).toNat)⟩ :
        Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0xc0#64) <<< 4).toNat = 16 * (m.getMem (spOf R0 + 0xc0#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (spOf R0 + 0xc0#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550320#64) = 0#64 := by rw [ec]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5298] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [ec, ep] at *
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, kf⟩ := V.el_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        ((Tactic.rf_get_x8 ..).trans (by rw [h.x8, hAW])) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x25 ..)
      rw [← kf 0xb0 (by decide), ← kf 0xb8 (by decide)] at hZ
      exact hk _ _ _ hZ (MachineState.code_setMem.trans (hret1_19.trans hcd))

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2649 to 2662**: the values freed (skipped at capacity `0`), to `ErrG` at 2078. -/
theorem t3 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E}
    (h : EL env l t live0 R0 m0 τ0 live regs m bc bL wb w
      (eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat))
    (hk : ∀ live' regs' m', ErrG env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 5298 regs m := by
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
  have ec : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ep : top + 18446744073709550304#64 = spOf R0 + 0xb0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x8 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.x8, hAW]; rfl⟩
  by_cases hz : m.getMem (spOf R0 + 0xb8#64) = 0#64
  · have e0 : eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat = [] := by
      simp [vBuf, hz]
    rw [e0] at h
    have hz' : m.getMem (top + 18446744073709550312#64) = 0#64 := by rw [ec]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4156] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x8 ..).trans (by rw [h.x8, hAW]; rfl)) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)).toG hcd
    · exact absurd hz' (by assumption)
  · have hcap0 : (m.getMem (spOf R0 + 0xb8#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat =
        [⟨(m.getMem (spOf R0 + 0xb0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xb8#64)).toNat)⟩] := by
      simp [vBuf, hcap0]
    rw [eB] at h
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
    have hb : (⟨(m.getMem (spOf R0 + 0xb0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xb8#64)).toNat)⟩ :
        Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0xb8#64) <<< 4).toNat = 16 * (m.getMem (spOf R0 + 0xb8#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (spOf R0 + 0xb8#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550312#64) = 0#64 := by rw [ec]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4156] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [ec, ep] at *
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, -⟩ := V.el_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        ((Tactic.rf_get_x8 ..).trans (by rw [h.x8, hAW])) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x25 ..)
      exact hk _ _ _ hZ.toG (MachineState.code_setMem.trans (hret1_19.trans hcd))

set_option maxRecDepth 4000 in
/-- **Labels 2355, 2356 and 2622**: `ALLOC + 8` loaded, the jump to the layer's shared tail, the error word kept in
`x9`; from `ErrL 2355` to `EL` at 2623. -/
theorem t0 {bL wb : List Hole} {w : List E} (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2355 bL wb w)
    (hk : ∀ live' regs' m', EL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w
      (vBuf GenF.Layouts.OptionE.byteSize (regs' .x18) (m'.getMem (spOf R0 + 0x80#64)).toNat ++
        eBuf (m'.getMem (spOf R0 + 0x120#64)) (m'.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m'.getMem (spOf R0 + 0xb0#64)) (m'.getMem (spOf R0 + 0xb8#64)).toNat) →
      Run p i Q ret top rest m0 5246 regs' m') :
    Run p i Q ret top rest m0 4710 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hR : regs .x2 = top + 18446744073709550128#64 := h.common.fr.sp.trans V.sp_eq
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5246] with [hL]
  all_goals subst hP
  all_goals simp only [e150] at *
  · exact (hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)).1
  · exact (hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)).2
  have hx : layerErrRest 2355 regs m (spOf R0) =
      vBuf GenF.Layouts.OptionE.byteSize (regs .x18) (m.getMem (spOf R0 + 0x80#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat := rfl
  have hh := h.heap
  rw [hx] at hh
  exact hk _ _ _ ⟨⟨{ h.common.fr with sp := (Tactic.rf_get_x2 ..).trans V.sp_eq.symm }, h.common.model,
    (Tactic.rf_get_x26 ..).trans h.common.alloc, h.common.layouts⟩, (Tactic.rf_get_x25 ..).trans h.res,
    (Tactic.rf_get_x8 ..).trans h.alloc8, h.alloc8, by rw [Tactic.rf_get_x9]; exact h.word.1 rfl,
    by rw [Tactic.rf_get_x16, Tactic.rf_get_x9], h.weights, hh⟩ hcd

/-- **`EL` across a store into the frame at `sp + 0x88`** (labels 2615 and 2618). -/
theorem el_store {bL wb own : List Hole} {w : List E} {M : MachineState}
    (h : EL env l t live0 R0 m0 τ0 live regs M bc bL wb w own) (v : Word) :
    EL env l t live0 R0 m0 τ0 live regs (M.setMem (spOf R0 + 0x88#64) v) bc bL wb w own := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have e88 := V.frame_toNat (R0 := R0) (c := 0x88) (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hLa := V.layouts_store (c := 0x88) (Or.inl (by decide)) v h.heap
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) h.common.layouts
  obtain ⟨-, hWt⟩ := V.lw_keep (M := M) (M' := M.setMem (spOf R0 + 0x88#64) v)
    (fun x h1 _ => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e88]; omega)))
    (fun b hb x h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _
        (List.mem_append_left _ hb)))
      rw [e88]; omega))) h.common.layouts h.weights
  exact ⟨⟨V.frE_store (c := 0x88) (by decide) v h.common.fr h.common.fr.sp, h.common.model, h.common.alloc, hLa⟩,
    h.res, h.x8, (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [e88, V.frame_toNat (by decide)]; omega))).trans h.alloc8, h.word, h.x16, hWt,
    V.heap_store (c := 0x88) (by decide) v h.heap⟩

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2603 to 2622**: the first child freed (skipped at capacity `0`), the error word reloaded from
`sp + 0x148`, the equalities' pointer from `sp + 0x40`; from `ErrL 2603` to `EL` at 2623. -/
theorem t0' {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2603 bL wb w)
    (hk : ∀ live' regs' m', EL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w
      (vBuf GenF.Layouts.OptionE.byteSize (regs' .x18) (m'.getMem (spOf R0 + 0x80#64)).toNat ++
        eBuf (m'.getMem (spOf R0 + 0x120#64)) (m'.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m'.getMem (spOf R0 + 0xb0#64)) (m'.getMem (spOf R0 + 0xb8#64)).toNat) →
      Run p i Q ret top rest m0 5246 regs' m') :
    Run p i Q ret top rest m0 5206 regs m := by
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
  have ea8 : top + 18446744073709550296#64 = spOf R0 + 0xa8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e88 : top + 18446744073709550264#64 = spOf R0 + 0x88#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e40 : top + 18446744073709550192#64 = spOf R0 + 0x40#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have g150 := hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)
  have g148 := hdr_win V (nD := 0) (c := 0x148) V.need hw (by decide) (by decide)
  have g88 := hdr_win V (nD := 0) (c := 0x88) V.need hw (by decide) (by decide)
  have g40 := hdr_win V (nD := 0) (c := 0x40) V.need hw (by decide) (by decide)
  have ga8 := hdr_win V (nD := 0) (c := 0xa8) V.need hw (by decide) (by decide)
  -- `EL` at the registers the tail names
  obtain ⟨rE, hrE⟩ : ∃ rE : Reg → Word, rE = Function.update (Function.update (Function.update regs .x8
      (allocW env + 8#64)) .x9 (m.getMem (spOf R0 + 0x148#64))) .x16 (m.getMem (spOf R0 + 0x148#64)) := ⟨_, rfl⟩
  have hE : EL env l t live0 R0 m0 τ0 live rE m bc bL wb w (layerErrRest 2603 regs m (spOf R0)) := by
    subst hrE
    exact ⟨⟨{ h.common.fr with sp := by simpa [Function.update] using h.common.fr.sp }, h.common.model,
      by simpa [Function.update] using h.common.alloc, h.common.layouts⟩, by simpa [Function.update] using h.res,
      by simp [Function.update], h.alloc8, by simpa [Function.update] using h.word.2 rfl,
      by simp [Function.update], h.weights, h.heap⟩
  have rE2 : rE .x2 = regs .x2 := by rw [hrE]; simp [Function.update]
  have rE8 : rE .x8 = allocW env + 8#64 := by rw [hrE]; simp [Function.update]
  have rE9 : rE .x9 = m.getMem (spOf R0 + 0x148#64) := by rw [hrE]; simp [Function.update]
  have rE16 : rE .x16 = m.getMem (spOf R0 + 0x148#64) := by rw [hrE]; simp [Function.update]
  have rE25 : rE .x25 = regs .x25 := by rw [hrE]; simp [Function.update]
  have rE26 : rE .x26 = regs .x26 := by rw [hrE]; simp [Function.update]
  have ne : ∀ a b : Nat, a < 0x5d0 → b < 0x5d0 → a ≠ b →
      spOf R0 + BitVec.ofNat 64 a ≠ spOf R0 + BitVec.ofNat 64 b :=
    fun a b ha hb hab => Tactic.ne_of_toNat (by rw [V.frame_toNat ha, V.frame_toNat hb]; omega)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧
      regs .x14 = m.getMem (spOf R0 + 0xe0#64) :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, h.x14 (.inl rfl)⟩
  by_cases hz : m.getMem (spOf R0 + 0xa8#64) = 0#64
  · have hz' : m.getMem (top + 18446744073709550296#64) = 0#64 := by rw [ea8]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5246] with [hL, hz']
    all_goals subst hP
    all_goals simp only [ea8, e88, e148, e150, e40] at *
    · have e0 : layerErrRest 2603 regs m (spOf R0) =
          vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0x80#64)).toNat ++
            eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
            eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat := by
        show eBuf (m.getMem (spOf R0 + 0xe0#64)) (m.getMem (spOf R0 + 0xa8#64)).toNat ++ _ = _
        rw [show eBuf (m.getMem (spOf R0 + 0xe0#64)) (m.getMem (spOf R0 + 0xa8#64)).toNat = [] by
          simp [vBuf, hz], List.nil_append]
      rw [e0] at hE
      refine hk live _ _ ?_ hcd
      rw [MachineState.getMem_setMem_ne (ne 0x80 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0x120 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0xc0 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0xb0 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0xb8 0x88 (by decide) (by decide) (by decide))]
      exact (V.el_store hE (regs .x9)).rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x8 ..).trans (h.alloc8.trans rE8.symm)) ((Tactic.rf_get_x9 ..).trans rE9.symm)
        ((Tactic.rf_get_x16 ..).trans rE16.symm) ((Tactic.rf_get_x25 ..).trans rE25.symm)
        ((Tactic.rf_get_x26 ..).trans ((h.common.alloc.trans hAW).symm.trans rE26.symm))
    · exact absurd hz' (by assumption)
  · have hcap0 : (m.getMem (spOf R0 + 0xa8#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have e1 : layerErrRest 2603 regs m (spOf R0) =
        ⟨(m.getMem (spOf R0 + 0xe0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xa8#64)).toNat)⟩ ::
          (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0x80#64)).toNat ++
            eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
            eBuf (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat) := by
      show eBuf (m.getMem (spOf R0 + 0xe0#64)) (m.getMem (spOf R0 + 0xa8#64)).toNat ++ _ = _
      rw [show eBuf (m.getMem (spOf R0 + 0xe0#64)) (m.getMem (spOf R0 + 0xa8#64)).toNat =
        [⟨(m.getMem (spOf R0 + 0xe0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xa8#64)).toNat)⟩] by
          simp [vBuf, hcap0], List.singleton_append]
    rw [e1] at hE
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hE.heap.budget
    have hb : (⟨(m.getMem (spOf R0 + 0xe0#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0xa8#64)).toNat)⟩ :
        Hole) ∈ live :=
      hE.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0xa8#64) <<< 4).toNat = 16 * (m.getMem (spOf R0 + 0xa8#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (spOf R0 + 0xa8#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550296#64) = 0#64 := by rw [ea8]; exact hz
    have h150 : m.getMem (top + 18446744073709550464#64) = 0xa0002010#64 := by
      rw [e150, h.alloc8, hAW]; rfl
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [5246] with [hL, hnD, hz', h150] using [hgD]
    all_goals subst hP
    all_goals simp only [ea8, e88, e148, e150, e40] at *
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, kf⟩ := V.el_free hE hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        (rE2.trans h.common.fr.sp) (rE26.trans h.common.alloc) rfl rfl (rE16.trans rE9.symm) rfl
      have hlim := V.lim
      have hs := V.sp_toNat
      have hx18 : MachineState.getMem m1 (spOf R0 + 0x40#64) = m.getMem (spOf R0 + 0x40#64) :=
        hret1_14 _ (notStep_frame (sp := spOf R0) (by omega) (by rw [V.sp_eq])
          (by rw [V.frame_toNat (by decide)]; omega))
      have hS := V.el_store hZ (regs .x9)
      rw [← kf 0x80 (by decide), ← kf 0x120 (by decide), ← kf 0xc0 (by decide), ← kf 0xb0 (by decide),
        ← kf 0xb8 (by decide), ← hx18] at hS
      refine hk (live.erase ⟨(m.getMem (spOf R0 + 0xe0#64)).toNat,
        alignSize (16 * (m.getMem (spOf R0 + 0xa8#64)).toNat)⟩) _ _ ?_
        (MachineState.code_setMem.trans (MachineState.code_setMem.trans (hret1_19.trans hcd)))
      rw [MachineState.getMem_setMem_ne (ne 0x80 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0x120 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0xc0 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0xb0 0x88 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (ne 0xb8 0x88 (by decide) (by decide) (by decide))]
      exact hS.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x8 ..).trans (h.alloc8.trans rE8.symm))
        ((Tactic.rf_get_x9 ..).trans ((kf 0x148 (by decide)).trans rE9.symm))
        ((Tactic.rf_get_x16 ..).trans ((kf 0x148 (by decide)).trans rE16.symm))
        ((Tactic.rf_get_x25 ..).trans rE25.symm)
        ((Tactic.rf_get_x26 ..).trans ((h.common.alloc.trans hAW).symm.trans rE26.symm))

end Vx

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **The sumcheck's `Err` of a GKR layer run to `ErrG`** (labels 2355, 2356 and 2622 to 2662): from `ErrL 2355` to
`ErrG` at 2078. -/
theorem e2355 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2355 bL wb w)
    (hk : ∀ live' regs' m', ErrG env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 4710 regs m :=
  V.t0 h fun _ _ _ h1 => V.t1 hDe hnD h1 fun _ _ _ h2 => V.t2 hDe hnD h2 fun _ _ _ h3 => V.t3 hDe hnD h3 hk

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **A GKR layer's `Err` after its child runs, run to `ErrG`** (labels 2603 to 2662): from `ErrL 2603` to `ErrG`
at 2078. -/
theorem e2603 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2603 bL wb w)
    (hk : ∀ live' regs' m', ErrG env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 5206 regs m :=
  V.t0' hDe hnD h fun _ _ _ h1 => V.t1 hDe hnD h1 fun _ _ _ h2 => V.t2 hDe hnD h2 fun _ _ _ h3 =>
    V.t3 hDe hnD h3 hk

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e2355' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e2355

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e2603' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e2603
