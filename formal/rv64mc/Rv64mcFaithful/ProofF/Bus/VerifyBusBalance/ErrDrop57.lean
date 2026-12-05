/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop57

  **Labels 2357 to 2359 of `verify_bus_balance`** (wave B2): from `E57` (the sumcheck's `Err`, its three words in
  `x10`, `x11`, `x9`), the `Err` written into the slot; to `E60` at 2360. The slot lies outside the frame and the
  blocks in use, so the claims' blocks (`claimsB`, read from their headers) stay as they were.

  ## Main definitions

  * `E57`: the cut at label 2357

  ## Main results

  * `claimsB_congr`: the claims' blocks under a memory that reads alike at their header and in their blocks
  * `Vx.e60_of`: `E57`'s facts after the three stores, as `E60`
  * `Vx.z57`: labels 2357 to 2359
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop
import Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Sub

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (Ag AgH hcap hptr hlen vecB_congr agH_elem)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The claims' blocks** under a memory reading alike at their header and in their blocks. -/
theorem claimsB_congr {M m : MachineState} {a : Nat} (hh : AgH M m a) (hag : Ag M m (Drop.Bus.claimsB m a))
    (hok : hlen m a ≤ hcap m a) : Drop.Bus.claimsB M a = Drop.Bus.claimsB m a := by
  unfold Drop.Bus.claimsB
  refine vecB_congr hh fun j hj => ?_
  obtain ⟨h0, h8, -⟩ := agH_elem hag hok (by decide) hj
  simp only [GenF.Layouts.ColumnClaim.point, Nat.add_zero, hcap, hptr] at h0 h8 ⊢
  rw [h0, h8]

/-- **`E57`, label 2357**: the sumcheck's `Err`, its tag in `x10`, its discriminant in `x11` (`ErrWordOk`'s bound),
the slot in `x25`; `E60`'s other facts. -/
structure E57 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  res : regs .x25 = R0 .x10
  tag : regs .x10 = BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : (regs .x11).toNat < errVariants
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  weights : WeightsAt R0 m w wb
  len : Drop.VecVecForm.hlen m (spOf R0 + 0x308#64).toNat ≤ Drop.VecVecForm.hcap m (spOf R0 + 0x308#64).toNat
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat ++
    (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x140#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat))) (vbbP l bc)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`E60` from `E57`** (labels 2357 to 2359): the `Err` and its two payload words into the slot. -/
theorem e60_of {bL wb : List Hole} {w : List E} (h : E57 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r26 : regs' .x26 = regs .x26) :
    E60 env l t live0 R0 m0 τ0 live regs'
      (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x11)).setMem (R0 .x10 + 16#64)
        (regs .x9)) bc bL wb w := by
  have hs := V.sp_toNat
  have htop := top.isLt
  have hsl := V.slot_lt
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  have n16 : R0 .x10 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : R0 .x10 + 8#64 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have b120 : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  obtain ⟨h1, b1, f1⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _) (by omega) 18446744073709551615#64 h.heap
  obtain ⟨h2, b2, f2⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega) (by omega) (regs .x11) h1
  obtain ⟨h3, b3, f3⟩ := V.res_set (x := R0 .x10 + 16#64) (by omega) (by omega) (regs .x9) h2
  have kf : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat →
      (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x11)).setMem (R0 .x10 + 16#64)
        (regs .x9)).getMem y = m.getMem y := fun y k1 k2 =>
    ((f3 y k1 k2).trans (f2 y k1 k2)).trans (f1 y k1 k2)
  have kfc : ∀ c, c < 0x5d0 →
      (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x11)).setMem (R0 .x10 + 16#64)
        (regs .x9)).getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    kf _ (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
  have kb : ∀ b ∈ bL ++ wb ++ (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat ++
      (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x140#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat)), ∀ y : Word,
      b.addr ≤ y.toNat → y.toNat < b.addr + b.size →
      (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x11)).setMem (R0 .x10 + 16#64)
        (regs .x9)).getMem y = m.getMem y := fun b hb y k1 k2 =>
    ((b3 b hb y k1 k2).trans (b2 b hb y k1 k2)).trans (b1 b hb y k1 k2)
  have t308 := V.frame_toNat (R0 := R0) (c := 0x308) (by decide)
  have hmw : ∀ c, c < 0x5d0 → ∀ x : Nat, x = (spOf R0).toNat + c →
      memNat (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x11)).setMem
        (R0 .x10 + 16#64) (regs .x9)) x = memNat m x := fun c hc x hx => by
    rw [memNat_word (a := spOf R0 + BitVec.ofNat 64 c) (by rw [V.frame_toNat hc, hx]),
      memNat_word (a := spOf R0 + BitVec.ofNat 64 c) (by rw [V.frame_toNat hc, hx]), kfc c hc]
  have hAgH : AgH (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) (regs .x11)).setMem
      (R0 .x10 + 16#64) (regs .x9)) m (spOf R0 + 0x308#64).toNat :=
    ⟨hmw 0x308 (by decide) _ t308, hmw 0x310 (by decide) _ (by rw [t308]), hmw 0x318 (by decide) _ (by rw [t308])⟩
  have hcl : Drop.Bus.claimsB (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (regs .x11)).setMem (R0 .x10 + 16#64) (regs .x9)) (spOf R0 + 0x308#64).toNat =
      Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat := by
    refine claimsB_congr hAgH (fun b hb y k1 k2 => ?_) h.len
    have hb' : b ∈ bL ++ wb ++ (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat ++
        (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
          eBuf (m.getMem (spOf R0 + 0x140#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
          eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat)) :=
      List.mem_append_right _ (List.mem_append_left _ hb)
    obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _ hb'))
    have k2' : y < b.addr + b.size := k2
    have ey : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    unfold memNat
    rw [kb b hb' _ (by rw [ey]; exact k1) (by rw [ey]; exact k2')]
  have hlen' : Drop.VecVecForm.hlen (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (regs .x11)).setMem (R0 .x10 + 16#64) (regs .x9)) (spOf R0 + 0x308#64).toNat =
      Drop.VecVecForm.hlen m (spOf R0 + 0x308#64).toNat := hAgH.2.2
  have hcap' : Drop.VecVecForm.hcap (((m.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (regs .x11)).setMem (R0 .x10 + 16#64) (regs .x9)) (spOf R0 + 0x308#64).toNat =
      Drop.VecVecForm.hcap m (spOf R0 + 0x308#64).toNat := hAgH.1
  obtain ⟨hLa, hWt⟩ := V.lw_keep (fun y k1 k2 => kf y (by omega) (by omega))
    (fun c hc y k1 k2 => kb c (List.mem_append_left _ hc) y k1 k2) h.common.layouts h.weights
  refine ⟨⟨V.frE_res (by omega) (by omega) _ (V.frE_res (by omega) (by omega) _
    (V.frE_res (Nat.le_refl _) (by omega) _ h.common.fr r2) r2) r2, h.common.model, r26.trans h.common.alloc, hLa⟩,
    ?_, ?_, ?_, hWt, by rw [hlen', hcap']; exact h.len, ?_⟩
  · rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset : Word) = 0#64 from rfl, BitVec.add_zero,
      MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl,
      MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
    exact h.word
  · rw [kfc 0x150 (by decide)]; exact h.alloc8
  · rw [hcl, kfc 0x2f8 (by decide), kfc 0x2f0 (by decide), kfc 0x140 (by decide), kfc 0xc0 (by decide),
      kfc 0x2e0 (by decide), kfc 0x2d8 (by decide)]
    exact h3

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2357 to 2359**: from `E57`, the `Err` written into the slot, to `E60` at 2360. -/
theorem z57 {bL wb : List Hole} {w : List E} (h : E57 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ regs' m', E60 env l t live0 R0 m0 τ0 live regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4720 regs' m') :
    Run p i Q ret top rest m0 4714 regs m := by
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
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x25 = R0 .x10 ∧
      regs .x10 = 18446744073709551615#64 := ⟨h.common.fr.sp.trans V.sp_eq, h.res, h.tag⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [4720] with [hL]
  all_goals subst hP hsr
  all_goals try first
    | exact w0 | exact w8 | exact w16 | exact hw.noCodeAt w0 (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
  exact hk _ _ (V.e60_of h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x26 ..)) hcd

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.z57' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.z57
