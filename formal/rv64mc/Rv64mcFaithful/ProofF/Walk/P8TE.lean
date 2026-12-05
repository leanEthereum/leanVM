/-
  Rv64mcFaithful.ProofF.Walk.P8TE

  **P8's `committed(0)` `None` exit** (labels 811 to 822): `Err` code `0x1c` into the result's slot, `s2 = 1` (the
  OOD point still held), the late ladder's registers reloaded from the frame, to `E1079`.

  ## Main results

  * `late_of8`: `Late` from `Fix8` and the claims, at a memory agreeing below the entry's top
  * `seg8E`
-/

import Rv64mcFaithful.ProofF.Walk.P8TA
import Rv64mcFaithful.ProofF.Walk.P2Err

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move evec_move formVecs_move)
open Rv64mc.ProofF.Layout (addN InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Late` from `Fix8`** and the claims at `0x328`, at a memory agreeing with `M` below the entry's top (the
frame and every block in the heap), with `ErrFin` there. -/
theorem late_of8 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    {lv : List Hole} {j oc : Nat} {cs : List LeanVM.Protocol.Verifier.ColumnClaim} (hF : Fix8 V v k r M)
    (hcl : ColumnClaimsAtH M (Cut.sl V.R0 0x328) cs k.bC)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC) j oc)
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M')
    (kk : ∀ y : Word, y.toNat < V.top.toNat → M'.getMem y = M.getMem y) :
    Cut.Late V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' k := by
  obtain ⟨-, -, hal, hpt, hann, hrows, -, hhv, hbus, hxi, ⟨hevs, -⟩, hlay, -⟩ := hF.md
  have hfrn := hO.frn
  have ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => by
    rw [hO.sl_eq]; exact kk _ (by rw [hO.sl_toNat ho]; omega)
  have wk : ∀ o n, o + n < 0x620 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := fun o n h o' h1 _ => by
    rw [addN]; exact ks _ (by omega)
  have bsub : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC) → BK M M' bs :=
    fun bs hs y hy => kk y (heapAt_lt_top hO hH hs y hy)
  obtain ⟨b2, b3, b4, b5, h2, h3, h4, h5, he⟩ := hbus
  refine ⟨hfin, ⟨(ks 0xe8 (by decide)).trans hal.1, (ks 0xf0 (by decide)).trans hal.2⟩, ?_,
    by rw [ks 0x50 (by decide), ks 0x48 (by decide)]; exact hann, by rw [ks 0x88 (by decide)]; exact hrows.2.1,
    by rw [ks 0x58 (by decide), ks 0xa8 (by decide)]; exact hhv,
    ⟨v.l, layout_move hlay (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨v.bus, b2, b3, b4, b5, evec_move h2 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      evec_move h3 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      formVecs_move h4 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      evec_move h5 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]), he⟩,
    ⟨_, evec_move hxi (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨v.evs, rows_move6 hevs (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨cs, claims_keep8 hcl (ks 0x328 (by decide)) ?_ ?_ (bsub _ fun b hb => by simp [hb])⟩⟩
  · rw [ks 0x40 (by decide), ks 0x2e8 (by decide), ks 0x60 (by decide), ks 0x2b8 (by decide),
      ks 0x68 (by decide), ks 0x300 (by decide)]
    exact hpt
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide)

set_option rv_sym.heap true in
/-- **Labels 811 to 822**: `committed(0)`'s `None`, `Err` code `0x1c` into the slot, to `E1079` with the OOD point
held (`s2 = 1`). -/
theorem seg8E (hO : Ok V L need) (hE : KE1079 V) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S811 V v k lv r M) (h25 : r .x25 = Cut.allocW V.env) : At V 1622 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro hS.slotReg h25)
  rv_introT hR
  rv_symTH hp stop [2158]
  have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) =>
    hO.err2 hfr hS.heap h2' 18446744073709551615#64 28#64
  have kk : ∀ y : Word, y.toNat < V.top.toNat → ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) 28#64).getMem y = M.getMem y := fun y hy => hO.out_keep2 _ _ hy
  have ks : ∀ o, o < 0x620 → ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) 28#64).getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o ho => kk _ (by rw [hO.sl_toNat ho]; omega)
  obtain ⟨hmd, -, hood⟩ := hS.fix
  obtain ⟨o1, -, o3, -, o5, -, -⟩ := hood
  have hal := hmd.alloc
  rw [hO.sl_eq, hO.sl_eq] at hal
  refine hE k _ _ _ ⟨late_of8 hO hS.fix hS.claims hS.heap ⟨(H _ ?_).1, (H r rfl).2.2.trans rfl,
      hS.model.errFin_m08 hS.none⟩ kk, ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩,
    .inl ⟨rfl, v.ood.1.length, ?_, by omega, ?_⟩,
    8, _, (H r rfl).2.1⟩
  · exact (Tactic.rf_get_x2 ..).trans h2.symm
  · rw [Tactic.rf_get_x20, hal.2]
  · rw [Tactic.rf_get_x21, hO.sl_eq, ks 0x58 (by decide)]
  · rw [Tactic.rf_get_x24, hO.sl_eq, ks 0x88 (by decide)]
  · rw [Tactic.rf_get_x26, hO.sl_eq, ks 0x50 (by decide)]
  · rw [Tactic.rf_get_x27, hO.sl_eq, ks 0x48 (by decide)]
  · rw [Tactic.rf_get_x8, hO.sl_eq]
  · rw [hO.sl_eq, ks 0xa0 (by decide), ← hO.sl_eq]; exact o1
  · rw [hO.sl_eq, ks 0x98 (by decide), ← hO.sl_eq]; exact o5

/-- info: 'Rv64mc.ProofF.Walk.late_of8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_of8

/-- info: 'Rv64mc.ProofF.Walk.seg8E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8E

end Rv64mc.ProofF.Walk
