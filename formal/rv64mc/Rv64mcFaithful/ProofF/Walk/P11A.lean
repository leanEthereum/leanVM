/-
  Rv64mcFaithful.ProofF.Walk.P11A

  **From `C10` to `S1274` or `S1146`** (labels 998 to 1002, 1138 to 1145, 1271 to 1273): the opening's result tested;
  its `Err` stored at the slot's offset 8 with the code offset `0x10` (`p998N`); after its `Ok`, `finish`'s two
  offset tests, their failures the code offset `8` with the code `8` or `9`, their passing `S1146` (`p998S`).

  ## Main results

  * `p998N`, `p998S`
-/

import Rv64mcFaithful.ProofF.Walk.P11Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail vsoRun)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 998 to 1002**: the opening's `Err`, its word stored at the slot's offset 8, to `S1274` with the code
offset `0x10`. -/
theorem p998N (hO : Ok V L need) (hE : k1274 V) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C10 lv r M v k)
    (hn : vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) = none) : At V 1996 r M := by
  have hres := hC.result
  rw [hn] at hres
  obtain ⟨h10, hnf⟩ := hres
  have hmodel := hC.model.errVso11 hC.extF hn hnf
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hC.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hslot : M.getMem (V.sp + 176#64) = V.R0 .x10 := by rw [← hO.sl_eq]; exact hC.md.slot
  have h10' : r .x10 ≠ 18446744073709551615#64 := h10
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hw10 := hO.fx.pre.2.2.1
  rw [hO.fx.r0sp] at hw10
  unfold OnCallerStack at hw10
  obtain ⟨e8, ht, hb⟩ := hO.out_toNat (o := 8) (by decide)
  rw [← hslot] at e8 ht hb hw10
  unfold At Layout.Frame.At
  have hR : r .x2 = V.sp ∧ r .x9 = 18446744073709551615#64 := ⟨h2, hC.pos.2.2⟩
  rv_introT hR
  rv_symTH hp stop [2548] with [hslot, h10']
  all_goals try first | exact absurd hc h10' | exact absurd hc_1 h10'
  rw [hslot]
  obtain ⟨c, e19, -, hc, hK⟩ := hC.slices
  exact hE v k lv _ _ ⟨⟨M, r, hC.md, hC.point, hC.claims, hC.stk.1,
      fun y hy => hO.out_keep11 (o := 8) (by decide) _ hy⟩,
    hO.fr_out hfr ((Tactic.rf_get_x2 ..).trans h2.symm) (o := 8) (by decide) _, hmodel,
    ⟨c, (Tactic.rf_get_x19 ..).trans e19, hc, by rw [Tactic.rf_get_x22]; exact hK⟩, .inr (Tactic.rf_get_x10 ..),
    12, _, hO.heapAt_out hC.heap (o := 8) (by decide) _⟩

set_option rv_sym.heap true in
/-- **Labels 998, 1138 to 1145, 1271 to 1273**: after the opening's `Ok`, `finish`'s two offset tests; a failure to
`S1274` with the code offset `8` (the code `8` or `9`), both passing to `S1146`. -/
theorem p998S (hO : Ok V L need) (hE : k1274 V) (hS : k1146 V) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hC : V.on Cut.C10 lv r M v k) {t9 : Model.TState}
    (hs : vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) = some ((), t9)) : At V 1996 r M := by
  have hres := hC.result
  rw [hs] at hres
  obtain ⟨h10, htr⟩ := hres
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hC.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have h10' : r .x10 = 18446744073709551615#64 := h10
  have hfe := Cut.finish_eq11 htr.at_
  have eA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 0xf8
  simp only [eA, proofAddr, GenF.Layouts.Transcript.proof, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    Nat.reduceAdd] at hfe
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hA : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    have := htr.proof; unfold proofAddr at this; rwa [eA, BitVec.add_assoc] at this
  have hq13 := hO.fx.pre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  have eo : ∀ {o : Nat}, o ≤ 48 → (V.R0 .x13 + BitVec.ofNat 64 o).toNat = (V.R0 .x13).toNat + o := fun ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold At Layout.Frame.At
  have hR : r .x2 = V.sp ∧ r .x9 = 18446744073709551615#64 ∧ r .x10 = 18446744073709551615#64 :=
    ⟨h2, hC.pos.2.2, h10'⟩
  rv_introT hR
  rv_symTH hp stop [2548, 2292]
  all_goals have fr' := fun (r' : Reg → Word) (e : r' .x2 = V.sp) =>
    ({ hfr with sp := e.trans hO.sp_eq.symm } : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M)
  all_goals obtain ⟨c, e19, -, hc', hK⟩ := hC.slices
  · have hf : Model.TM.finish.run t9 = none := by rw [hfe]; simp only [hc, ↓reduceIte]
    exact hE v k lv _ M ⟨⟨M, r, hC.md, hC.point, hC.claims, hC.stk.1, fun _ _ => rfl⟩, fr' _ (Tactic.rf_get_x2 ..),
      hC.model.errFin11 hC.extF hs hf, ⟨c, (Tactic.rf_get_x19 ..).trans e19, hc', by rw [Tactic.rf_get_x22]; exact hK⟩,
      .inl (Tactic.rf_get_x10 ..), 12, _, hC.heap⟩
  · have hf : Model.TM.finish.run t9 = none := by rw [hfe]; simp only [hc, hc_2, ↓reduceIte]
    exact hE v k lv _ M ⟨⟨M, r, hC.md, hC.point, hC.claims, hC.stk.1, fun _ _ => rfl⟩, fr' _ (Tactic.rf_get_x2 ..),
      hC.model.errFin11 hC.extF hs hf, ⟨c, (Tactic.rf_get_x19 ..).trans e19, hc', by rw [Tactic.rf_get_x22]; exact hK⟩,
      .inl (Tactic.rf_get_x10 ..), 12, _, hC.heap⟩
  · have hf : Model.TM.finish.run t9 = some ((), t9) := by rw [hfe]; simp only [hc, hc_2, ↓reduceIte]
    exact hS v k lv _ M ⟨{ hC.md with fr := fr' _ (Tactic.rf_get_x2 ..) }, hC.model, hC.extF, ⟨t9, t9, hs, hf⟩,
      hC.point, hC.claims, ⟨c, (Tactic.rf_get_x19 ..).trans e19, hc', by rw [Tactic.rf_get_x22]; exact hK⟩,
      hC.stk.1, ⟨(Tactic.rf_get_x23 ..).trans hC.pos.1, (Tactic.rf_get_x24 ..).trans hC.pos.2.1⟩, 12, _, hC.heap⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.p998N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p998N

/-- info: 'Rv64mc.ProofF.Walk.p998S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p998S

end Rv64mc.ProofF.Walk
