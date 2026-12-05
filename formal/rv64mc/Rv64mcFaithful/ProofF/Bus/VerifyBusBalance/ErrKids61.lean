/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrKids61

  **A GKR layer's `Err` after its products' layer** (wave B2, part B30): from `ErrL 2461` (the products' layer
  failed), the products' buffer freed (skipped at capacity `0`), the error word `0xa` stored at `sp + 0x148`, the
  children's buffers freed in a loop (one inlined `deallocate` each, skipped at capacity `0`), then as from
  `ErrL 2482`: the children's `Vec` freed, to `ErrL 2603`, to `ErrG`.

  ## Main results

  * `Vx.kl_bound`: the children's records end below `2 ^ 64`
  * `Vx.p61`: labels 2461 to 2472, 2510 to 2515 and 2560 to 2572, to `KL 0`
  * `Vx.k61b`, `Vx.k61c`, `Vx.k61`: the loop from 2573 (body, latch, loop)
  * `e2461`: from `ErrL 2461` to `ErrG`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrKids

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

/-- **`layerErrRest` at 2461**: the products' buffer, the children's buffers, their `Vec`, the first child's
tail. -/
theorem lr2461 (r : Reg → Word) (M : MachineState) (sp : Word) :
    layerErrRest 2461 r M sp = eBuf (r .x18) (r .x9).toNat ++ childBufs M (M.getMem (sp + 0x148#64)) (r .x22).toNat ++
      vBuf GenF.Layouts.Vec.byteSize (M.getMem (sp + 0x148#64)) (M.getMem (sp + 0x70#64)).toNat ++
      layerErrRest 2603 (fun _ => 0#64) M sp := rfl

/-- The end cursor at label 2571, after the last of `x` records. -/
theorem kend61 (P x : Word) :
    P + 8#64 + ((x <<< 4) + (x <<< 3)) = P + BitVec.ofNat 64 (24 * x.toNat + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
  omega

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`KL 0` from its parts**, at `x14` set to the first child's buffer. -/
theorem kl_mk {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {n : Nat}
    (hc : ErrCommon env l t live0 R0 m0 regs m bc bL) (hres : regs .x25 = R0 .x10)
    (h8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64) (hw : WeightsAt R0 m w wb)
    (fk : ∀ c ∈ kList, m.getMem (spOf R0 + BitVec.ofNat 64 c) = mR.getMem (spOf R0 + BitVec.ofNat 64 c))
    (rk : ∀ d, d < 24 * n → m.getMem (P + BitVec.ofNat 64 d) = mR.getMem (P + BitVec.ofNat 64 d))
    (kids : n ≤ (mR.getMem (spOf R0 + 0x70#64)).toNat)
    (hh : HeapAt env live0 τ0 live m (bL ++ wb ++ ownK R0 mR P 0 n) (vbbP l bc)) :
    KL env l t live0 R0 m0 τ0 live (Function.update regs .x14 (m.getMem (spOf R0 + 0xe0#64))) m bc bL wb w mR P
      0 n :=
  ⟨⟨{ hc.fr with sp := by simpa [Function.update] using hc.fr.sp }, hc.model,
    by simpa [Function.update] using hc.alloc, hc.layouts⟩, by simpa [Function.update] using hres, h8,
    by simp [Function.update], hw, fk, rk, kids, hh⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The children's records end below `2 ^ 64`**, inside their `Vec`. -/
theorem kl_bound {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat}
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n) (hn : 0 < n) : 24 * n + 8 < 2 ^ 64 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have htop := top.isLt
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  obtain ⟨v1, v2, -⟩ := allocAt_block hA (h.vec hn)
  have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)
  have hk := h.kids
  simp only [GenF.Layouts.Vec.byteSize] at hal v2
  dsimp only at v1 v2
  omega

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2461 to 2472, 2510 to 2515 and 2560 to 2572**: the products' buffer freed (skipped at capacity `0`),
the error word `0xa` stored at `sp + 0x148`, the cursor at the first child's pointer and the end after the last
record; to 2575 with `KL 0` or, without children, to 2588. -/
theorem p61 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2461 bL wb w)
    (hk1 : ∀ live' regs' m', 0 < (regs .x22).toNat → KL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w m
      (m.getMem (spOf R0 + 0x148#64)) 0 (regs .x22).toNat →
      regs' .x18 = m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * 0 + 8) →
      regs' .x19 = m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (regs .x22).toNat + 8) →
      regs' .x20 = allocW env + 8#64 → regs' .x8 = m.getMem (spOf R0 + 0x148#64) →
      m'.getMem (spOf R0 + 0x148#64) = 10#64 → Run p i Q ret top rest m0 5150 regs' m')
    (hk2 : ∀ live' regs' m', (regs .x22).toNat = 0 → KL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w m
      (m.getMem (spOf R0 + 0x148#64)) 0 (regs .x22).toNat → regs' .x8 = m.getMem (spOf R0 + 0x148#64) →
      m'.getMem (spOf R0 + 0x148#64) = 10#64 → Run p i Q ret top rest m0 5176 regs' m') :
    Run p i Q ret top rest m0 4922 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e158 : top + 18446744073709550472#64 = spOf R0 + 0x158#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ge0 := hdr_win V (nD := 0) (c := 0xe0) V.need hw (by decide) (by decide)
  have g148 := hdr_win V (nD := 0) (c := 0x148) V.need hw (by decide) (by decide)
  have g150 := hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)
  have g158 := hdr_win V (nD := 0) (c := 0x158) V.need hw (by decide) (by decide)
  have hkid : (regs .x22).toNat ≤ (m.getMem (spOf R0 + 0x70#64)).toNat := h.kids.2 rfl
  have hl : layerErrRest 2461 regs m (spOf R0) = eBuf (regs .x18) (regs .x9).toNat ++
      ownK R0 m (m.getMem (spOf R0 + 0x148#64)) 0 (regs .x22).toNat := by
    rw [lr2461, ownK, childFrom_zero]; simp only [List.append_assoc]
  have hh := h.heap
  rw [hl] at hh
  have h150 : m.getMem (top + 18446744073709550464#64) = 0xa0002010#64 := by rw [e150, h.alloc8, hAW]; rfl
  have u14 : ∀ v : Word, Function.update regs .x14 v .x14 = v := fun v => by simp
  have u25 : ∀ v : Word, Function.update regs .x14 v .x25 = regs .x25 := fun v => by simp [Function.update]
  have u26 : ∀ v : Word, Function.update regs .x14 v .x26 = regs .x26 := fun v => by simp [Function.update]
  by_cases hz : regs .x9 = 0#64
  · have hK := kl_mk h.common h.res h.alloc8 h.weights (fun _ _ => rfl) (fun _ _ => rfl) hkid (by
      have e := hh
      rwa [hz, show eBuf (regs .x18) (0#64).toNat = [] from rfl, List.nil_append] at e)
    have hKS := V.kl_store hK 10#64
    have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = 0#64 :=
      ⟨h.common.fr.sp.trans V.sp_eq, hz⟩
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [5150, 5176] with [hL, h150]
    all_goals subst hP
    all_goals simp only [ee0, e148, e150, e158] at *
    all_goals first
      | exact hk2 _ _ _ (by
          have hc : regs .x22 = 0#64 := by assumption
          rw [hc]; rfl)
          (hKS.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x14 ..).trans (u14 _).symm)
            ((Tactic.rf_get_x25 ..).trans (u25 _).symm) ((Tactic.rf_get_x26 ..).trans (u26 _).symm))
          (Tactic.rf_get_x8 ..) (MachineState.getMem_setMem_eq ..) hcd
      | exact hk1 _ _ _ (by
          have hc : ¬ regs .x22 = 0#64 := by assumption
          exact Nat.pos_of_ne_zero fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
          (hKS.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x14 ..).trans (u14 _).symm)
            ((Tactic.rf_get_x25 ..).trans (u25 _).symm) ((Tactic.rf_get_x26 ..).trans (u26 _).symm))
          (Tactic.rf_get_x18 ..) ((Tactic.rf_get_x19 ..).trans (kend61 _ _)) ((Tactic.rf_get_x20 ..).trans h.alloc8)
          (Tactic.rf_get_x8 ..) (MachineState.getMem_setMem_eq ..) hcd
  · have hcap0 : (regs .x9).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    set P := m.getMem (spOf R0 + 0x148#64) with hPdef
    set B : Hole := ⟨(regs .x18).toNat, alignSize (16 * (regs .x9).toNat)⟩ with hBdef
    have hh1 : HeapAt env live0 τ0 live m (bL ++ wb ++ (B :: ownK R0 m P 0 (regs .x22).toNat)) (vbbP l bc) := by
      have e := hh
      simpa only [vBuf, hcap0, ↓reduceIte, List.singleton_append] using e
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hh1.budget
    have hb : B ∈ live :=
      hh1.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (regs .x9 <<< 4).toNat = 16 * (regs .x9).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (regs .x9).toNat)
      simp only [hBdef] at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
      ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW⟩
    have h26 : (0xa0002008#64 : Word) = regs .x26 := (h.common.alloc.trans hAW).symm
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [5150, 5176] with [hL, hnD, hz, h150] using [hgD]
    all_goals subst hP
    all_goals simp only [ee0, e148, e150, e158] at *
    all_goals try first
      | exact absurd (by assumption) hz
      | (have hstk := V.stk; rw [toNat_neg (k := 1488) rfl (by omega)]; omega)
      | exact V.static h.common.fr.frame
      | exact AllocAtS.intro hA
      | rw [hsh]
    all_goals
      obtain ⟨⟨hc', hres', h8', hw', hh'⟩, kc⟩ := V.ec_free h.common h.res h.alloc8 h.weights hh1 hA hτg hτ hd
        hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18 (regs' := regs) h.common.fr.sp h.common.alloc rfl
      have hfA := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      have rk : ∀ d, d < 24 * (regs .x22).toNat →
          (MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 - r1 .x11)).getMem
            (P + BitVec.ofNat 64 d) = m.getMem (P + BitVec.ofNat 64 d) := by
        intro d hd
        have hn : 0 < (regs .x22).toNat := by omega
        have hvb' : (⟨P.toNat, alignSize (GenF.Layouts.Vec.byteSize * (m.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
            Hole) ∈ live.erase B := by
          refine hh'.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
          unfold ownK
          simp only [vBuf, show (m.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega, ↓reduceIte]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
        obtain ⟨v1, v2, -⟩ := allocAt_block hret1_18.get hvb'
        have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (m.getMem (spOf R0 + 0x70#64)).toNat)
        simp only [GenF.Layouts.Vec.byteSize] at hal v2
        dsimp only at v1 v2
        have ad : (P + BitVec.ofNat 64 d).toNat = P.toNat + d := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hfA _ (notStep_block hret1_18.get hvb' (by dsimp only; omega)
          (by dsimp only; simp only [GenF.Layouts.Vec.byteSize]; omega))
      have hKS := V.kl_store (kl_mk hc' hres' h8' hw' (fun c hc => kc c (by
        simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at hc; omega)) rk hkid hh') 10#64
      have he148 : MachineState.getMem m1 (spOf R0 + 0x148#64) = P :=
        hret1_14 _ (notStep_frame (sp := spOf R0) (by omega) (by rw [V.sp_eq])
          (by rw [V.frame_toNat (by decide)]; omega))
      have he0 : MachineState.getMem m1 (spOf R0 + 0xe0#64) = m.getMem (spOf R0 + 0xe0#64) :=
        hret1_14 _ (notStep_frame (sp := spOf R0) (by omega) (by rw [V.sp_eq])
          (by rw [V.frame_toNat (by decide)]; omega))
      first
        | exact hk2 _ _ _ (by
            have hc : regs .x22 = 0#64 := by assumption
            rw [hc]; rfl)
            (hKS.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
              ((Tactic.rf_get_x14 ..).trans (he0.trans ((kc 0xe0 (by decide)).symm.trans (u14 _).symm)))
              ((Tactic.rf_get_x25 ..).trans (u25 _).symm) ((Tactic.rf_get_x26 ..).trans (h26.trans (u26 _).symm)))
            ((Tactic.rf_get_x8 ..).trans he148) (MachineState.getMem_setMem_eq ..)
            (MachineState.code_setMem.trans (MachineState.code_setMem.trans (hret1_19.trans hcd)))
        | exact hk1 _ _ _ (by
            have hc : ¬ regs .x22 = 0#64 := by assumption
            exact Nat.pos_of_ne_zero fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
            (hKS.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
              ((Tactic.rf_get_x14 ..).trans (he0.trans ((kc 0xe0 (by decide)).symm.trans (u14 _).symm)))
              ((Tactic.rf_get_x25 ..).trans (u25 _).symm) ((Tactic.rf_get_x26 ..).trans (h26.trans (u26 _).symm)))
            ((Tactic.rf_get_x18 ..).trans (congrArg (· + BitVec.ofNat 64 (24 * 0 + 8)) he148))
            ((Tactic.rf_get_x19 ..).trans
              ((congrArg (fun x => x + 8#64 + ((regs .x22 <<< 4) + (regs .x22 <<< 3))) he148).trans (kend61 _ _)))
            ((Tactic.rf_get_x20 ..).trans h.alloc8)
            ((Tactic.rf_get_x8 ..).trans he148) (MachineState.getMem_setMem_eq ..)
            (MachineState.code_setMem.trans (MachineState.code_setMem.trans (hret1_19.trans hcd)))

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **The loop from 2573, its body** (labels 2575 to 2587): child `j`'s buffer freed (skipped at capacity `0`), to
2573 with `KL (j + 1)`. -/
theorem k61b {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} (hj : j < n)
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n)
    (hr : regs .x18 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x20 = allocW env + 8#64)
    (hk : ∀ live' regs' m', KL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w mR P (j + 1) n →
      regs' .x8 = regs .x8 ∧ regs' .x18 = regs .x18 ∧ regs' .x19 = regs .x19 ∧ regs' .x20 = regs .x20 ∧
      m'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) → Run p i Q ret top rest m0 5146 regs' m') :
    Run p i Q ret top rest m0 5150 regs m := by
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
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ge0 := hdr_win V (nD := 0) (c := 0xe0) V.need hw (by decide) (by decide)
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hVBl := h.vec (by omega)
  obtain ⟨v1, v2, v3⟩ := allocAt_block hA hVBl
  have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)
  have hkn := h.kids
  simp only [GenF.Layouts.Vec.byteSize] at hal v2
  dsimp only at v1 v2 v3
  have ad : ∀ d, d < 24 * n → (P + BitVec.ofNat 64 d).toNat = P.toNat + d := fun d hd => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have kcap : m.getMem (P + BitVec.ofNat 64 (24 * j)) = mR.getMem (P + BitVec.ofNat 64 (24 * j)) :=
    h.rk _ (by omega)
  have kptr : m.getMem (P + BitVec.ofNat 64 (24 * j + 8)) = mR.getMem (P + BitVec.ofNat 64 (24 * j + 8)) :=
    h.rk _ (by omega)
  have eC : (P + BitVec.ofNat 64 (24 * j)).toNat = P.toNat + 24 * j := ad _ (by omega)
  have eP : (P + BitVec.ofNat 64 (24 * j + 8)).toNat = P.toNat + 24 * j + 8 := ad _ (by omega)
  have wC : inWindow (P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64) 8 = true := by
    rw [kcur_sub]; exact hw.heap (by omega) (by rw [eC]; omega)
  have aC : (P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [kcur_sub, eC]; omega
  have wP : inWindow (P + BitVec.ofNat 64 (24 * j + 8)) 8 = true := hw.heap (by omega) (by rw [eP]; omega)
  have aP : (P + BitVec.ofNat 64 (24 * j + 8)).toNat % 8 = 0 := by rw [eP]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧
      regs .x18 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x20 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, hr.1, by rw [hr.2, hAW]; rfl⟩
  have h26 : (0xa0002008#64 : Word) = regs .x26 := (h.common.alloc.trans hAW).symm
  have h20 : (0xa0002010#64 : Word) = regs .x20 := by rw [hr.2, hAW]; rfl
  by_cases hz : mR.getMem (P + BitVec.ofNat 64 (24 * j)) = 0#64
  · have e0 : eBuf (mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
        [] := by simp [vBuf, hz]
    have h' : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P (j + 1) n := by
      refine ⟨h.common, h.res, h.alloc8, h.x14, h.weights, h.fk, h.rk, h.kids, ?_⟩
      have e := h.heap
      rwa [ownK, childFrom_succ mR P hj, e0, List.nil_append] at e
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [5146] with [hL]
    all_goals subst hP
    all_goals simp only [kcur_sub, kcap, kptr] at *
    all_goals first
      | exact absurd hz (by assumption)
      | exact hk _ _ _ (h'.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..)
          (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans h26))
          ⟨Tactic.rf_get_x8 .., (Tactic.rf_get_x18 ..).trans hr.1.symm, Tactic.rf_get_x19 ..,
            (Tactic.rf_get_x20 ..).trans h20, rfl⟩ hcd
  · have hcap0 : (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := fun e =>
      hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
        [⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
          alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩] := by simp [vBuf, hcap0]
    have hb : (⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
        alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩ : Hole) ∈ live := by
      refine h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [ownK, childFrom_succ mR P hj, eB]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (mR.getMem (P + BitVec.ofNat 64 (24 * j)) <<< 4).toNat =
        16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [5146] with [hL, hnD] using [hgD]
    all_goals subst hP
    all_goals simp only [kcur_sub, kcap, kptr, ee0] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    all_goals try first
      | exact absurd (by assumption) hz
      | (have hstk := V.stk; rw [toNat_neg (k := 1488) rfl (by omega)]; omega)
      | exact V.static h.common.fr.frame
      | exact AllocAtS.intro hA
      | (show alignSize (mR.getMem (P + BitVec.ofNat 64 (24 * j)) <<< 4).toNat = _; rw [hsh])
    obtain ⟨hK, kc⟩ := V.kl_free h hj eB hA hτg hτ hd hret1_14 (Nat.le_refl _) hAW.symm hret1_18
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x14 ..)
    refine hk _ _ _ hK ⟨Tactic.rf_get_x8 .., (Tactic.rf_get_x18 ..).trans hr.1.symm, Tactic.rf_get_x19 ..,
      (Tactic.rf_get_x20 ..).trans h20, kc 0x148 (by decide)⟩ ?_
    simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

set_option maxRecDepth 4000 in
/-- **The loop from 2573, its latch** (labels 2573, 2574): the cursor moved to child `j + 1`, back to 2575 or, after
the last child, to 2588. -/
theorem k61c {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} (hj : j < n)
    (hn : 24 * n + 8 < 2 ^ 64) (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P (j + 1) n)
    (hr : regs .x18 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x19 = P + BitVec.ofNat 64 (24 * n + 8))
    (hk1 : ∀ regs', j + 1 < n → KL env l t live0 R0 m0 τ0 live regs' m bc bL wb w mR P (j + 1) n →
      regs' .x18 = P + BitVec.ofNat 64 (24 * (j + 1) + 8) → regs' .x19 = regs .x19 → regs' .x8 = regs .x8 →
      regs' .x20 = regs .x20 → Run p i Q ret top rest m0 5150 regs' m)
    (hk2 : ∀ regs', KL env l t live0 R0 m0 τ0 live regs' m bc bL wb w mR P n n → regs' .x8 = regs .x8 →
      Run p i Q ret top rest m0 5176 regs' m) :
    Run p i Q ret top rest m0 5146 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x18 = P + BitVec.ofNat 64 (24 * j + 8) ∧
      regs .x19 = P + BitVec.ofNat 64 (24 * n + 8) := ⟨h.common.fr.sp.trans V.sp_eq, hr.1, hr.2⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [5150, 5176] with [hL]
  all_goals subst hP
  all_goals simp only [kcur_next, kcur_end P hn hj] at *
  all_goals first
    | exact hk1 _ (by omega) (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)) (Tactic.rf_get_x18 ..) ((Tactic.rf_get_x19 ..).trans hr.2.symm)
        (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) hcd
    | exact hk2 _ (by
        obtain rfl := (by assumption : j + 1 = n)
        exact h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x25 ..)
          (Tactic.rf_get_x26 ..)) (Tactic.rf_get_x8 ..) hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **The loop from 2573** (labels 2573 to 2587): every child's buffer from `j` on freed, to 2588 with `KL n`. -/
theorem k61 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} (hj : j < n)
    (hn : 24 * n + 8 < 2 ^ 64) (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n)
    (hr : regs .x18 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x19 = P + BitVec.ofNat 64 (24 * n + 8) ∧
      regs .x20 = allocW env + 8#64)
    (hk : ∀ live' regs' m', KL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w mR P n n →
      regs' .x8 = regs .x8 → m'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) →
      Run p i Q ret top rest m0 5176 regs' m') :
    Run p i Q ret top rest m0 5150 regs m := by
  suffices H : ∀ k j, n - j = k → j < n → ∀ live regs' m',
      KL env l t live0 R0 m0 τ0 live regs' m' bc bL wb w mR P j n →
      regs' .x18 = P + BitVec.ofNat 64 (24 * j + 8) → regs' .x19 = regs .x19 → regs' .x8 = regs .x8 →
      regs' .x20 = regs .x20 → m'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) →
      Run p i Q ret top rest m0 5150 regs' m' from
    H _ j rfl hj _ _ _ h hr.1 rfl rfl rfl rfl
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hkj hj live regs' m' hc r18 r19 r8 r20 r148
    exact V.k61b hDe hnD hj hc ⟨r18, r20.trans hr.2.2⟩ fun live'' regs'' m'' h' ⟨e8, e18, e19, e20, e148⟩ =>
      V.k61c hj hn h' ⟨e18.trans r18, e19.trans (r19.trans hr.2.1)⟩
        (fun regs3 hlt h3 s18 s19 s8 s20 => ih (j + 1) (by omega) hlt _ _ _ h3 s18 (s19.trans (e19.trans r19))
          (s8.trans (e8.trans r8)) (s20.trans (e20.trans r20)) (e148.trans r148))
        (fun regs3 h3 s8 => hk _ _ _ h3 (s8.trans (e8.trans r8)) (e148.trans r148))

end Vx

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **A GKR layer's `Err` after its products' layer, run to `ErrG`** (labels 2461 to 2472, 2510 to 2515 and 2560
to 2662): from `ErrL 2461` to `ErrG` at 2078. -/
theorem e2461 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2461 bL wb w)
    (hk : ∀ live' regs' m', ErrG env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 4922 regs m := by
  have hw : (10#64 : Word).toNat < errVariants := by decide
  refine V.p61 hDe hnD h (fun _ _ _ hpos hK r18 r19 r20 r8 r148 => V.k61 hDe hnD hpos (V.kl_bound hK hpos) hK
    ⟨r18, r19, r20⟩ fun _ _ _ hK2 s8 s148 => V.v88 hDe hnD hK2 (s8.trans r8) (by rw [s148, r148]; exact hw)
      fun _ _ _ hE => e2603 V hDe hnD hE hk) fun _ _ _ hz hK r8 r148 => ?_
  rw [hz] at hK
  exact V.v88 hDe hnD hK r8 (by rw [r148]; exact hw) fun _ _ _ hE => e2603 V hDe hnD hE hk

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e2461' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e2461
