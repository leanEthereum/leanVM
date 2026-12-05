/-
  Rv64mcFaithful.ProofF.Walk.P7Tail

  **The tables' loop's step to the next table** (labels 632 to 638): table `t` done (`T632`), its claims' count
  stored at `0x338`, the index raised; to `C6` at `t + 1`, or past the last table to `CT` (`seg632`).

  ## Main definitions

  * `T632`

  ## Main results

  * `seg632`
  * `T632.next`
-/

import Rv64mcFaithful.ProofF.Walk.P7Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 632**: table `t` done, its claims in the buffer (pointer at `0x330`, capacity at `0x328` the one after
table `t`, the length word stale), their count in `s8`, the index at `0xc0`, `s5` table `t`'s row. -/
structure T632 (V : Ent) (v : Cut.V) (k : Cut.Bk) (t : Nat) (lv : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  fix : Fix7 V v k r M
  ht : t < 6
  idx : M.getMem (Cut.sl V.R0 0xc0) = BitVec.ofNat 64 t ∧
    r .x21 = M.getMem (Cut.sl V.R0 0x318) + BitVec.ofNat 64 (48 * t)
  claims : Cut.ClaimBuf M (M.getMem (Cut.sl V.R0 0x330)) (Cut.capT v.bus (v.evs.take (t + 1)))
      (v.bus.claims ++ Model.tableClaimsRust (v.evs.take (t + 1))) k.bC ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (Cut.capT v.bus (v.evs.take (t + 1)))
  len : r .x24 = BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1)))
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC) 8 (Cut.ocTables v.bus v.evs (t + 1) 0)

/-- **The state after the claims' count's store** at `0x338`: `Fix7`, the claims as a `Vec` at `0x328`, the heap. -/
theorem T632.next (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : T632 V v k t lv r M) {r' : Reg → Word} (h2 : r' .x2 = V.sp) :
    Fix7 V v k r' (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))) ∧
      ColumnClaimsAtH (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1)))))
        (Cut.sl V.R0 0x328) (v.bus.claims ++ Model.tableClaimsRust (v.evs.take (t + 1))) k.bC ∧
      (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))).getMem
        (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (Cut.capT v.bus (v.evs.take (t + 1))) ∧
      (∀ o, o < 0x620 → o ≠ 0x338 → (M.setMem (V.sp + 824#64)
        (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))).getMem (V.sp + BitVec.ofNat 64 o) =
          M.getMem (V.sp + BitVec.ofNat 64 o)) ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv
        (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))) (k.toM ++ k.bC) 8
        (Cut.ocTables v.bus v.evs (t + 1) 0) := by
  have hfrn := hO.frn
  have e338 := hO.sl_toNat (o := 0x338) (by decide)
  have hO7 : O7 V.sp (V.sp + 824#64) := by unfold O7; rw [e338]; omega
  have hfw : FrameW (WS V lv (O7 V.sp)) M
      (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))) :=
    (FrameW.refl _ M).setMem (.inr (.inl hO7))
  have hst := hS.fix.md.fr.static
  have hcd := hS.fix.md.fr.code
  have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lv := fun b hb => hS.heap.perm.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ hb)
  have hk : ∀ o, o < 0x620 → o ≠ 0x338 → (M.setMem (V.sp + 824#64)
      (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))).getMem (V.sp + BitVec.ofNat 64 o) =
        M.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho hne =>
    MachineState.getMem_setMem_ne (hO.sl_ne ho (by decide) hne)
  have hF := hO.fix7_keep hS.fix hS.heap (fun b hb => List.mem_append_left _ hb) hfw hlvp h2
    (V.env.static_frameW hst ((FrameW.refl _ M).setMem rfl) fun a ha => by
      subst ha; have := V.env.layout; have := V.env.alloc_ok; unfold AllocEnv.Ok at this; rw [e338]; omega)
    (by simp only [MachineState.code_setMem])
  have hfw0 : FrameW (· = V.sp + 824#64) M
      (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))) :=
    (FrameW.refl _ M).setMem rfl
  have hH := heapAt_stk hS.heap hfw0 fun a ha => by subst ha; rw [e338]; omega
  have hB : BK M (M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take (t + 1))))) k.bC :=
    bk_stk (own := k.toM ++ k.bC) hS.heap hfw0 (fun a ha => by subst ha; rw [e338]; omega) |>.right
  have hlen := Cut.claims_length7 v (by rw [hS.fix.model.evsLen]) (t + 1)
  refine ⟨hF, ?_, ?_, hk, hH⟩
  · refine (hS.claims.1.keep7 hB).to_vec7 ?_ ?_ ?_
    · rw [hO.sl_eq, hk _ (by decide) (by decide)]; exact (hO.sl_eq _) ▸ hS.claims.2
    · rw [hO.sl_eq, BitVec.add_assoc, show (808#64 : Word) + 8#64 = BitVec.ofNat 64 0x330 from rfl,
        hk _ (by decide) (by decide), ← hO.sl_eq]
    · rw [hO.sl_eq, BitVec.add_assoc, show (808#64 : Word) + 16#64 = 824#64 from rfl, hlen,
        MachineState.getMem_setMem_eq]
  · rw [hO.sl_eq, hk _ (by decide) (by decide)]; exact (hO.sl_eq _) ▸ hS.claims.2

set_option rv_sym.heap true in
/-- **Labels 632 to 638**: the claims' count stored, the index raised, to `C6` at `t + 1` or to `CT`. -/
theorem seg632 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : T632 V v k t lv r M) (h6 : t + 1 < 6 → K6 V v (t + 1)) (hT : t + 1 = 6 → KT V v) :
    At V 1264 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hc0 := hS.idx.1
  have hb0 := hS.fix.md.slot
  rw [hO.sl_eq] at hc0 hb0
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro hS.idx.2 hS.len)
  rv_introT hR
  rv_symTH hp stop [1278, 1418]
  · have e : t + 1 = 6 := by have := hS.ht; rw [hc0] at hc; bv_omega
    obtain ⟨hF, hcl, hcap, -, hH⟩ := hS.next hO (r' := Tactic.rf (r Reg.x0) (r Reg.x1) V.sp (r Reg.x3) (r Reg.x4)
      (r Reg.x5) (r Reg.x6) (r Reg.x7) (r Reg.x8) (r Reg.x9) (6#64) (r Reg.x11) (r Reg.x12) (r Reg.x13) (r Reg.x14)
      (r Reg.x15) (M.getMem (V.sp + 192#64) + 1#64) (r Reg.x17) (r Reg.x18) (r Reg.x19) (r Reg.x20)
      (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 48#64) (r Reg.x22) (M.getMem (V.sp + 176#64))
      (BitVec.ofNat 64 (Cut.lenT v.bus (List.take (t + 1) v.evs))) (r Reg.x25) (r Reg.x26) (r Reg.x27) (r Reg.x28)
      (r Reg.x29) (r Reg.x30) (r Reg.x31)) rfl
    have ee : v.evs.take (t + 1) = v.evs := List.take_of_length_le (by rw [hS.fix.model.evsLen]; omega)
    generalize M.setMem (V.sp + 824#64) (BitVec.ofNat 64 (Cut.lenT v.bus (List.take (t + 1) v.evs))) = M1
      at hF hcl hcap hH ⊢
    rw [ee] at hcl hcap
    rw [show Cut.ocTables v.bus v.evs (t + 1) 0 = Cut.ocTables v.bus v.evs v.evs.length 0 by
      rw [hS.fix.model.evsLen, e]] at hH
    exact hT e k lv _ _ ⟨hF.md, hF.root, hF.model, hF.ood, ⟨hcl, hcap⟩, (Tactic.rf_get_x23 ..).trans hb0, hF.transcript,
      hH⟩
  · have e : t + 1 < 6 := by have := hS.ht; rw [hc0] at hc; bv_omega
    obtain ⟨hF, hcl, hcap, hk, hH⟩ := hS.next hO (r' := Tactic.rf (r Reg.x0) (r Reg.x1) V.sp (r Reg.x3) (r Reg.x4)
      (r Reg.x5) (r Reg.x6) (r Reg.x7) (r Reg.x8) (r Reg.x9) (6#64) (r Reg.x11) (r Reg.x12) (r Reg.x13) (r Reg.x14)
      (r Reg.x15) (M.getMem (V.sp + 192#64) + 1#64) (r Reg.x17) (r Reg.x18) (r Reg.x19) (r Reg.x20)
      (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 48#64) (r Reg.x22) (M.getMem (V.sp + 176#64))
      (BitVec.ofNat 64 (Cut.lenT v.bus (List.take (t + 1) v.evs))) (r Reg.x25) (r Reg.x26) (r Reg.x27) (r Reg.x28)
      (r Reg.x29) (r Reg.x30) (r Reg.x31)) rfl
    refine h6 e k lv _ _ ⟨hF.md, hF.root, hF.model, ⟨e, (Tactic.rf_get_x16 ..).trans (by rw [hc0]; bv_omega), ?_⟩,
      (Tactic.rf_get_x23 ..).trans hb0, hF.bases, hF.ood, ⟨hcl, hcap⟩, hF.transcript, hH⟩
    refine (Tactic.rf_get_x21 ..).trans ?_
    rw [hO.sl_eq, hk _ (by decide) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.T632.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.T632.next

/-- info: 'Rv64mc.ProofF.Walk.seg632' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg632
