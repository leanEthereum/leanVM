/-
  Rv64mcFaithful.ProofF.Walk.P9E

  **P9's `verify_keccak` `Err` exit** (labels 863 to 867, 1003 to 1009): the callee's `Err` read from the slot at
  `sp + 0x418` and forwarded into the result's slot, `s2 = 1` (the OOD point still held), `s0 = sp + 0x2c8`, to
  `E1068` with the public point held.

  ## Main results

  * `late_of9`: `Late` from `Fix8` and the claims, at a cut holding them among its blocks
  * `seg9E`
-/

import Rv64mcFaithful.ProofF.Walk.P9Common
import Rv64mcFaithful.ProofF.Walk.P8TE

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move evec_move formVecs_move)
open Rv64mc.ProofF.Layout (addN InBlocks)
open Rv64mc.ProofF.Keccak.VerifyKeccak (not_vkFail)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Late` from `Fix8`** and the claims at `0x328`, at a memory agreeing with `M` below the entry's top, with
`ErrFin` there, the cut's blocks including `k.toM` and the claims'. -/
theorem late_of9 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    {lv own : List Hole} {j oc : Nat} {cs : List LeanVM.Protocol.Verifier.ColumnClaim} (hF : Fix8 V v k r M)
    (hcl : ColumnClaimsAtH M (Cut.sl V.R0 0x328) cs k.bC)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hown : ∀ b ∈ k.toM ++ k.bC, b ∈ own)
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
    fun bs hs y hy => kk y (heapAt_lt_top hO hH (fun b hb => hown b (hs b hb)) y hy)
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
/-- **Labels 863 to 867, 1003 to 1009**: `verify_keccak`'s `Err` forwarded into the slot, to `E1068` with the OOD
point held (`s2 = 1`). -/
theorem seg9E (hO : Ok V L need) (hE : KE1068 V) {v : Cut.V} {k : Cut.Bk} {pv : List E × List E}
    {lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S863 V v k pv lv r M)
    (hn : (Model.verifyKeccakRust v.l.keccak pv.1 (Cut.out9 pv.2)).run v.t6 = none) : At V 1726 r M := by
  have hres := hS.result
  rw [hn] at hres
  obtain ⟨h1048, hheap⟩ := hres
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  obtain ⟨h2, -, h25, h20, h26, h27, h24, h21⟩ := hS.regs
  have hslot : M.getMem (V.sp + 176#64) = V.R0 .x10 := by rw [← hO.sl_eq]; exact hS.fix.md.slot
  simp only [GenF.Layouts.ResultKeccakOpenings.Err.tag] at h1048
  -- the slot's address as loaded at 1003, with the facts its stores need
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have h10 := hO.fx.pre.2.2.1
  rw [hO.fx.r0sp] at h10
  unfold OnCallerStack at h10
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  rw [← hslot] at e0 ht hb h10
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [2136] with [h1048]
  simp only [hslot]
  have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) => hO.err3 hfr hheap h2' 18446744073709551615#64
    (M.getMem (V.sp + 1056#64)) (M.getMem (V.sp + 1064#64))
  have kk : ∀ y : Word, y.toNat < V.top.toNat → (((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) (M.getMem (V.sp + 1056#64))).setMem (V.R0 .x10 + 16#64)
      (M.getMem (V.sp + 1064#64))).getMem y = M.getMem y := fun y hy => hO.out_keep3 _ _ _ hy
  have ks : ∀ o, o < 0x620 → (((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) (M.getMem (V.sp + 1056#64))).setMem (V.R0 .x10 + 16#64)
      (M.getMem (V.sp + 1064#64))).getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o ho => kk _ (by rw [hO.sl_eq, hO.sl_toNat ho]; omega)
  obtain ⟨-, -, o3, -, o5, -, -⟩ := hS.fix.ood
  have o1 := hS.fix.ood.1
  obtain ⟨hpe, hp340, hpc0⟩ := hS.point
  unfold EVecAtH at hpe
  obtain ⟨cap, ptr, hc0, hc8, -, hpw, hbuf⟩ := pvec_buf hpe
  have e340 : M.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 cap := by
    rw [← hc0]; simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
  have e348 : M.getMem (Cut.sl V.R0 0x348) = ptr := by
    rw [← hc8, Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have hnf := Cut.not_keccakFail9 (t := v.t6) hS.model.c.evsLen hS.row.1 hS.row.2 (not_vkFail hS.model.depth9)
  have hc60 : cap < 2 ^ 60 := by simp only [GenF.Layouts.E.byteSize] at hpw; omega
  refine hE k _ _ _ ⟨late_of9 hO hS.fix hS.claims.1 hheap (fun b hb => List.mem_append_left _ hb)
      ⟨(H _ ?_).1, (H r rfl).2.2.trans rfl,
        hS.model.errFin_k9 hnf (Cut.keccakPhase_none9 hS.row.1 hS.row.2 hn)⟩ kk,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inl ⟨rfl, v.ood.1.length, ?_, by omega, ?_⟩, ⟨cap, ?_, hc60, ?_⟩,
    9, _, (H r rfl).2.1⟩
  · exact (Tactic.rf_get_x2 ..).trans h2.symm
  · rw [Tactic.rf_get_x20, h20]
  · rw [Tactic.rf_get_x25, h25]
  · rw [Tactic.rf_get_x21, h21, ks 0x58 (by decide)]
  · rw [Tactic.rf_get_x24, h24, ks 0x88 (by decide)]
  · rw [Tactic.rf_get_x26, h26, ks 0x50 (by decide)]
  · rw [Tactic.rf_get_x27, h27, ks 0x48 (by decide)]
  · rw [Tactic.rf_get_x8, hO.sl_eq]
  · rw [ks 0xa0 (by decide)]; exact o1
  · rw [ks 0x98 (by decide)]; exact o5
  · rw [ks 0x340 (by decide)]; exact e340
  · rw [ks 0xc0 (by decide), hpc0, e348]; exact hbuf
  all_goals exact absurd h1048 hc_1

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.late_of9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_of9

/-- info: 'Rv64mc.ProofF.Walk.seg9E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg9E

end Rv64mc.ProofF.Walk
