/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrChTail

  **Labels 3511 to 3537 of `verify_bus_balance`** (wave B2, part B28): the bytecode checks' shared `Err` tail, the
  `Err` in the slot. `bytecode_point` freed (skipped at capacity `0`), then the slot point, to `E62` at 2362.

  ## Main results

  * `Vx.ec_bp`: labels 3511 to 3522
  * `Vx.ec_sl`: labels 3523 to 3537
  * `Vx.ec_tail`: labels 3511 to 3537
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrChBase

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The slot point's blocks at the entry. -/
abbrev slB (R0 : Reg → Word) (mC : MachineState) : List Hole :=
  eBuf (mC.getMem (spOf R0 + 0xb8#64)) (mC.getMem (spOf R0 + 0xb0#64)).toNat

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 3511 to 3522**: `bytecode_point` freed (skipped at capacity `0`), `ALLOC` into `x26`, to 3523. -/
theorem ec_bp {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState}
    (h : EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC (bb ++ slB R0 mC))
    (hw : SlotErr R0 m) (r2 : regs .x2 = spOf R0)
    (hk : ∀ live' regs' m', EK env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC
      (slB R0 mC) → SlotErr R0 m' → regs' .x26 = allocW env → Run p i Q ret top rest m0 7046 regs' m') :
    Run p i Q ret top rest m0 7022 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hwn : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have nK : ∀ c, c < 0x3c0 → ¬ KW c := fun c hc hw' => by unfold KW at hw'; omega
  have w : ∀ c, c < 0x3c0 → m.getMem (spOf R0 + BitVec.ofNat 64 c) = mC.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => h.agr.word (by omega) (nK c hc)
  obtain ⟨cB, pB, eB0, eB8, -, -, hc64, hbb, -⟩ := evec_point h.h.bpoint.1
  have a358 : spOf R0 + 0x350#64 + 8#64 = spOf R0 + 0x358#64 := by rw [BitVec.add_assoc]; rfl
  rw [a358] at eB8
  have e350 : top + 18446744073709550976#64 = spOf R0 + 0x350#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e358 : top + 18446744073709550984#64 = spOf R0 + 0x358#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k350 : m.getMem (spOf R0 + 0x350#64) = BitVec.ofNat 64 cB := (w 0x350 (by decide)).trans eB0
  have k358 : m.getMem (spOf R0 + 0x358#64) = pB := (w 0x358 (by decide)).trans eB8
  have k150 : m.getMem (top + 18446744073709550464#64) = allocW env + 8#64 := by
    rw [e150, w 0x150 (by decide)]; exact h.h.hd.alloc.2
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x20 = 0xa0002008#64 :=
    ⟨r2.trans V.sp_eq, h.x20.trans hAW⟩
  by_cases hz : cB = 0
  · subst hz
    have e0 : bb = [] := by rw [hbb]; simp [eBuf, vBuf]
    have G := h.own (own' := slB R0 mC) (by rw [e0]; exact List.Perm.refl _)
    have hz' : m.getMem (top + 18446744073709550976#64) = 0#64 := by rw [e350, k350]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [7046] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (G.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x20 ..).trans hR_2.symm))
        hw ((Tactic.rf_get_x26 ..).trans hAW.symm) hcd
    · exact absurd hz' (by assumption)
  · have eB : bb = [⟨pB.toNat, alignSize (16 * cB)⟩] := by rw [hbb]; simp [eBuf, vBuf, hz]
    have G := h.own (own' := ⟨pB.toNat, alignSize (16 * cB)⟩ :: slB R0 mC)
      (by rw [eB]; exact List.Perm.refl _)
    have hb : (⟨pB.toNat, alignSize (16 * cB)⟩ : Hole) ∈ live :=
      G.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0x350#64) <<< 4).toNat = 16 * cB := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * cB)
      dsimp only at c1 c2
      rw [k350, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550976#64) = 0#64 := by
      rw [e350, k350]; intro e; apply hz
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at this
      exact this
    have hx11 : m.getMem (top + 18446744073709550984#64) = pB := by rw [e358, k358]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [7046] with [hL, hnDe, k150, hx11] using [hgD]
    all_goals subst hP
    all_goals simp only [e350] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static G.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨G', hsl⟩ := V.ek_free G hA hτg hτ hd hret1_14 (Nat.le_refl _) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x20 ..).trans hR_2.symm)
      exact hk _ _ _ G' (V.slotErr_keep hw hsl) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        (MachineState.code_setMem.trans (hret1_19.trans hcd))

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 3523 to 3537**: the tree values' capacity into `x18`, `ALLOC + 8` into `x8`, the slot point freed, to
`E62` at 2362. -/
theorem ec_sl {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState}
    (h : EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC (slB R0 mC))
    (hw : SlotErr R0 m) (r26 : regs .x26 = allocW env)
    (hk : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb B.mid.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 7046 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hwn : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have nK : ∀ c, c < 0x3c0 → ¬ KW c := fun c hc hw' => by unfold KW at hw'; omega
  have w : ∀ c, c < 0x3c0 → m.getMem (spOf R0 + BitVec.ofNat 64 c) = mC.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => h.agr.word (by omega) (nK c hc)
  have hsl := h.h.slot_point
  have e0b0 : top + 18446744073709550304#64 = spOf R0 + 0xb0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e0b8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e0c0 : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k0b0 : m.getMem (spOf R0 + 0xb0#64) = 4#64 := (w 0xb0 (by decide)).trans hsl.1
  have k150 : m.getMem (top + 18446744073709550464#64) = allocW env + 8#64 := by
    rw [e150, w 0x150 (by decide)]; exact h.h.hd.alloc.2
  have hx11 : m.getMem (top + 18446744073709550312#64) = mC.getMem (spOf R0 + 0xb8#64) := by
    rw [e0b8, w 0xb8 (by decide)]
  have eB : slB R0 mC = [⟨(mC.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩] := by
    simp only [slB, eBuf, vBuf, hsl.1]; rfl
  have G := h.own (own' := [⟨(mC.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩])
    (by rw [eB])
  have hb : (⟨(mC.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩ : Hole) ∈ live :=
    G.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hsh : (m.getMem (spOf R0 + 0xb0#64) <<< 4).toNat = 16 * 4 := by rw [k0b0]; rfl
  have hz' : ¬ m.getMem (top + 18446744073709550304#64) = 0#64 := by rw [e0b0, k0b0]; decide
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.fr.sp.trans V.sp_eq, r26.trans hAW⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [4724] with [hL, hnDe, k150, hx11] using [hgD]
  all_goals subst hP
  all_goals simp only [e0b0, e0c0] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  · have hstk := V.stk
    rw [toNat_neg (k := 1488) rfl (by omega)]; omega
  · exact V.static G.fr.frame
  · exact AllocAtS.intro hA
  · rw [hsh]
  · obtain ⟨G', hsl'⟩ := V.ek_free G hA hτg hτ hd hret1_14 (Nat.le_refl _) hAW.symm hret1_18
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x20 ..)
    exact hk _ _ _ (V.ek_e62 G' (V.slotErr_keep hw hsl') ((Tactic.rf_get_x8 ..).trans k150)
      ((Tactic.rf_get_x18 ..).trans (w 0xc0 (by decide)))
      ((Tactic.rf_get_x26 ..).trans hAW.symm)) (MachineState.code_setMem.trans (hret1_19.trans hcd))
  · exact absurd ‹m.getMem (spOf R0 + 176#64) = 0#64› hz'

/-- **Labels 3511 to 3537**: `bytecode_point` and the slot point freed, to `E62` at 2362. -/
theorem ec_tail {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState}
    (h : EK env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC (bb ++ slB R0 mC))
    (hw : SlotErr R0 m)
    (hk : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb B.mid.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 7022 regs m :=
  V.ec_bp hDe hnDe h hw h.fr.sp fun _ _ _ G hw' r26 => V.ec_sl hDe hnDe G hw' r26 hk

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.ec_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.ec_tail

end Rv64mc.ProofF.Bus.VerifyBusBalance
