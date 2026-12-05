/-
  Rv64mcFaithful.ProofF.Walk.PL1079A

  **`E1079`'s drops** (labels 1079 to 1084): the claims at `sp + 0x328` (`drop_glue::<Vec<ColumnClaim>>`, 1081) and
  the evaluations at `sp + 0x310` (`drop_glue::<Vec<(Vec<E>, Vec<E>)>>`, 1084), to label 1085.

  ## Main results

  * `pl1079`, `pl1082`
-/

import Rv64mcFaithful.ProofF.Walk.PL1079S

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1082 to 1084**: the evaluations dropped, to label 1085. -/
theorem pl1082 (hO : Ok V L need) (hK : plK1085 V) : plK1082 V := by
  intro k w lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hfin := h.fin
  rw [hO.sl_eq] at hv
  have ea : (V.sp + 784#64).toNat = V.sp.toNat + 784 := hO.sl_toNat (o := 784) (by decide)
  obtain ⟨hnd, hsub⟩ := pe_sub
    (rest := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ (k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5)) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) (List.Perm.refl k.bE)
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nE, hDE, hnE⟩ := hO.callees.dropEvs
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDE w.evs k.bE lv k.bE τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 784#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecPairs.VecPairsDropPre Drop.Claim.HdrAtN
      rw [h10, h2']
      refine ⟨⟨hv, ⟨?_, .inl ⟨?_, ?_⟩⟩, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [ea] <;> omega
  clear hDE
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2170] with [hL, hnE] using [hDrop]
  · intro fr st r' m' hs hacc
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hs.2 ?_⟩ hacc
    -- Budget note: the drop's `HeapStop` at peak `0` goes to `¬ Room` for `walkP` above the entry's `τ`, by
    -- `Cut.budget_own` with nothing allocated
    have hb := Cut.budget_own (a := 0) hbu (by have := hh.charged; omega)
    unfold Room at hR ⊢
    omega
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine Exists.elim (plS_drop (bs := k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5) (F' := plF1085 V k w) hO h hh
    (pe_perm fun a => by simp only [List.count_append]; omega) (List.Perm.refl _) hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    (fun M' hk hb => plF1085_move hO hrest hk hb) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..)) fun lv' hS' => hK k w _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1079 to 1081**: from `E1079`, the claims dropped, to label 1082. -/
theorem pl1079 (hO : Ok V L need) (hK : plK1082 V) : KE1079 V := by
  intro k lv r M hE
  obtain ⟨w, cs, h⟩ := plS_e1079 hE
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hcl, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hfin := h.fin
  rw [hO.sl_eq] at hcl
  have ea : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (o := 808) (by decide)
  obtain ⟨hB, hlen⟩ := pe_claimsB hcl
  obtain ⟨hnd, hsub⟩ := pe_sub
    (rest := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ (k.bE ++ k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5)) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nC, hDC, hnC⟩ := hO.callees.dropCC
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDC lv (Drop.Bus.claimsB M (V.sp + 808#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 808#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.Bus.DropVecColumnClaimPre Drop.Bus.HdrAtN
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, hlen, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [ea] <;> omega
  clear hDC
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2164] with [hL, hnC] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine Exists.elim (plS_drop (bs := k.bE ++ k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5) (F' := plF1082 V k w) hO h hh
    (List.Perm.refl _) hB hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    (fun M' hk hb => plF1082_move hO hrest hk hb) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..)) fun lv' hS' => hK k w _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pl1082' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1082

/-- info: 'Rv64mc.ProofF.Walk.pl1079' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1079

end Rv64mc.ProofF.Walk
