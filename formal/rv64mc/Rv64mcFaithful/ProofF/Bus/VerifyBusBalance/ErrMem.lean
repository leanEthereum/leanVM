/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrMem

  **Part B27 of `verify_bus_balance`, its head** (wave B2), labels 2366 to 2378: from `E66` (an `Err` in the slot,
  `memory` at `sp + 0x2f0` to free), `memory` freed (skipped at capacity `0`), to `E78`; and from `E78` the tree
  values' pointer reloaded (2378) into B23's `Vx.z1`, `Vx.z2`, to `ErrG2` at 2083.

  ## Main results

  * `Vx.z66`: 2366 to 2377
  * `Vx.z78`: 2378 to 2402, through `Vx.z1` and `Vx.z2`
  * `b24g`: part B24 with its `Err` exits run to `ErrG2`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinNext

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2366 to 2377**: `memory` freed (skipped at capacity `0`), from `E66` to `E78` at 2378. -/
theorem z66 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} (h : E66 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ live' regs' m', E78 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4756 regs' m') :
    Run p i Q ret top rest m0 4732 regs m := by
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
  have e2f0 : top + 18446744073709550880#64 = spOf R0 + 0x2f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2f8 : top + 18446744073709550888#64 = spOf R0 + 0x2f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x10 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, by rw [h.a0, hAW]; rfl⟩
  dsimp only [E66] at h
  by_cases hz : m.getMem (spOf R0 + 0x2f0#64) = 0#64
  · have e0 : eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat = [] := by simp [vBuf, hz]
    rw [e0, List.nil_append] at h
    have hz' : m.getMem (top + 18446744073709550880#64) = 0#64 := by rw [e2f0]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4756] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        ((Tactic.rf_get_x10 ..).trans (by rw [h.a0, hAW]; rfl))
        ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)) hcd
    · exact absurd hz' (by assumption)
  · have hcap0 : (m.getMem (spOf R0 + 0x2f0#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat =
        [⟨(m.getMem (spOf R0 + 0x2f8#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0x2f0#64)).toNat)⟩] := by
      simp [vBuf, hcap0]
    rw [eB, List.append_assoc, List.singleton_append] at h
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
    have hb : (⟨(m.getMem (spOf R0 + 0x2f8#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + 0x2f0#64)).toNat)⟩ :
        Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 0x2f0#64) <<< 4).toNat = 16 * (m.getMem (spOf R0 + 0x2f0#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (spOf R0 + 0x2f0#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hz' : ¬ m.getMem (top + 18446744073709550880#64) = 0#64 := by rw [e2f0]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4756] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [e2f0, e2f8] at *
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static h.common.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · obtain ⟨hZ, kf⟩ := V.ez_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
        ((Tactic.rf_get_x10 ..).trans (by rw [hAW]))
      rw [← kf 0x140 (by decide), ← kf 0x2e0 (by decide), ← kf 0x2d8 (by decide)] at hZ
      exact hk _ _ _ hZ (MachineState.code_setMem.trans (hret1_19.trans hcd))

set_option linter.unusedTactic false in
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
/-- **Labels 2378 to 2402**: the tree values' pointer reloaded, then B23's frees (`Vx.z1`, `Vx.z2`); from `E78` to
`ErrG2` at 2083. -/
theorem z78 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} (h : E78 env l t live0 R0 m0 τ0 live regs m bc bL wb w)
    (hk : ∀ live' regs' m', ErrG2 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4166 regs' m') :
    Run p i Q ret top rest m0 4756 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g140, a140⟩ := hdr_win V (c := 0x140) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g140 a140
  have e140 : top + 18446744073709550448#64 = spOf R0 + 0x140#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 := h.common.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4758] with [hL]
  all_goals subst hP
  all_goals try with_reducible exact g140
  all_goals try with_reducible exact a140
  simp only [e140]
  exact V.z1 hDe hnD (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x26 ..)) (fun _ _ _ hz => V.z2 hDe hnD hz hk) hcd

end Vx

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **Part B24 with its `Err` exits run to `ErrG2`** (labels 2121 to 2208 and 2366 to 2402): from `Mem`, to `Fin` at
2208 or `ErrG2` at 2083. -/
theorem b24g (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nN nD nS nF : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nF) (hnF : 0x5d0 + nF ≤ need) {bL wb bp : List Hole} {w : List E}
    {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : Mem env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm)
    (hk : ∀ live' regs' m' bm mem v bf tf, Fin env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm
      ⟨w, b, ct, pt, tv, mem, v, bf⟩ tf → Run p i Q ret top rest m0 4416 regs' m')
    (hx : ∀ live' regs' m', ErrG2 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4166 regs' m') :
    Run p i Q ret top rest m0 4242 regs m :=
  b24 V hNS hnN hD hnD hS hnS h hk (fun _ _ _ h66 => V.z66 hDe hnF h66 fun _ _ _ h78 => V.z78 hDe hnF h78 hx)
    fun _ _ _ h78 => V.z78 hDe hnF h78 hx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b24g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b24g
