/-
  Rv64mcFaithful.ProofF.Walk.PL1079S

  **The stages of `E1079`'s path** (labels 1079 to 1137): the values `walk` drops on the way (`PlV`: the bus result's
  rest, the evaluations, `xi`'s powers), the values each stage still holds (`plF1082` to `plF1121`, each kept by a step
  keeping the frame and its blocks), the stages' heads (`plK1082` to `plK1132`), and `E1079` as the first stage with
  the claims (`plS_e1079`).

  ## Main definitions

  * `PlV`, `plF1121`, `plF1118`, `plF1107`, `plF1096`, `plF1085`, `plF1082`
  * `plK1082`, `plK1085`, `plK1096`, `plK1107`, `plK1118`, `plK1121`, `plK1132`

  ## Main results

  * `plF1121_move`, `plF1118_move`, `plF1107_move`, `plF1096_move`, `plF1085_move`, `plF1082_move`
  * `plS_e1079`
-/

import Rv64mcFaithful.ProofF.Walk.PLCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move formVecs_move)
open Rv64mc.ProofF.Bus.TableSumcheck (RowsAtH)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The values `E1079`'s path drops** besides the claims: the bus result's rest (`bytecode_point`, `point`, the
forms, `totals`) and their blocks, the evaluations, `xi`'s powers. -/
structure PlV where
  b2 : List Hole
  b3 : List Hole
  b4 : List Hole
  b5 : List Hole
  evs : List (List E × List E)
  xs : List (Word × Word)
  xs2 : List (Word × Word)
  xs3 : List (Word × Word)
  fs : List (List Form)
  xs5 : List (Word × Word)

/-- Label 1121: `totals` left. -/
def plF1121 (V : Ent) (w : PlV) (m : MachineState) : Prop := EVecAtH m (Cut.sl V.R0 0x2e0) w.xs5 w.b5

/-- Label 1118: the forms and `totals` left. -/
def plF1118 (V : Ent) (w : PlV) (m : MachineState) : Prop :=
  FormVecsAtH m (Cut.sl V.R0 0x2c8) w.fs w.b4 ∧ plF1121 V w m

/-- Label 1107: the bus point, the forms and `totals` left. -/
def plF1107 (V : Ent) (w : PlV) (m : MachineState) : Prop :=
  EVecAtH m (Cut.sl V.R0 0x2b0) w.xs3 w.b3 ∧ plF1118 V w m

/-- Label 1096: the bus result's rest left. -/
def plF1096 (V : Ent) (w : PlV) (m : MachineState) : Prop :=
  EVecAtH m (Cut.sl V.R0 0x298) w.xs2 w.b2 ∧ plF1107 V w m

/-- Label 1085: `xi`'s powers and the bus result's rest left. -/
def plF1085 (V : Ent) (k : Cut.Bk) (w : PlV) (m : MachineState) : Prop :=
  EVecAtH m (Cut.sl V.R0 0x2f8) w.xs k.bX ∧ plF1096 V w m

/-- Label 1082: the evaluations, `xi`'s powers and the bus result's rest left. -/
def plF1082 (V : Ent) (k : Cut.Bk) (w : PlV) (m : MachineState) : Prop :=
  RowsAtH m (Cut.sl V.R0 0x310) w.evs k.bE ∧ plF1085 V k w m

/-- Label 1082, after the claims' drop. -/
def plK1082 (V : Ent) : Prop :=
  ∀ k w, From V (fun lv r M => PlS V k (k.bE ++ k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5) (plF1082 V k w) lv r M) 2164

/-- Label 1085, after the evaluations' drop. -/
def plK1085 (V : Ent) : Prop :=
  ∀ k w, From V (fun lv r M => PlS V k (k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5) (plF1085 V k w) lv r M) 2170

/-- Label 1096, after `xi`'s powers' free. -/
def plK1096 (V : Ent) : Prop :=
  ∀ k w, From V (fun lv r M => PlS V k (w.b2 ++ w.b3 ++ w.b4 ++ w.b5) (plF1096 V w) lv r M) 2192

/-- Label 1107, after `bytecode_point`'s free. -/
def plK1107 (V : Ent) : Prop :=
  ∀ k w, From V (fun lv r M => PlS V k (w.b3 ++ w.b4 ++ w.b5) (plF1107 V w) lv r M) 2214

/-- Label 1118, after the bus point's free. -/
def plK1118 (V : Ent) : Prop :=
  ∀ k w, From V (fun lv r M => PlS V k (w.b4 ++ w.b5) (plF1118 V w) lv r M) 2236

/-- Label 1121, after the forms' drop. -/
def plK1121 (V : Ent) : Prop :=
  ∀ k w, From V (fun lv r M => PlS V k w.b5 (plF1121 V w) lv r M) 2242

/-- Label 1132, every value dropped. -/
def plK1132 (V : Ent) : Prop :=
  ∀ k, From V (fun lv r M => PlS V k [] (fun _ => True) lv r M) 2264

section Move

variable {M M' : MachineState} {k : Cut.Bk} {w : PlV}

theorem plF1121_move (hO : Ok V L need) (h : plF1121 V w M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hb : BK M M' w.b5) : plF1121 V w M' :=
  evec_move h (pe_wk hO hk (by decide)) hb

theorem plF1118_move (hO : Ok V L need) (h : plF1118 V w M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hb : BK M M' (w.b4 ++ w.b5)) :
    plF1118 V w M' :=
  ⟨formVecs_move h.1 (pe_wk hO hk (by decide)) hb.left, plF1121_move hO h.2 hk hb.right⟩

theorem plF1107_move (hO : Ok V L need) (h : plF1107 V w M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hb : BK M M' (w.b3 ++ w.b4 ++ w.b5)) :
    plF1107 V w M' :=
  ⟨evec_move h.1 (pe_wk hO hk (by decide)) (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
    plF1118_move hO h.2 hk (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)⟩

theorem plF1096_move (hO : Ok V L need) (h : plF1096 V w M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y)
    (hb : BK M M' (w.b2 ++ w.b3 ++ w.b4 ++ w.b5)) : plF1096 V w M' :=
  ⟨evec_move h.1 (pe_wk hO hk (by decide)) (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
    plF1107_move hO h.2 hk (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)⟩

theorem plF1085_move (hO : Ok V L need) (h : plF1085 V k w M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y)
    (hb : BK M M' (k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5)) : plF1085 V k w M' :=
  ⟨evec_move h.1 (pe_wk hO hk (by decide)) (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
    plF1096_move hO h.2 hk (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)⟩

theorem plF1082_move (hO : Ok V L need) (h : plF1082 V k w M)
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y)
    (hb : BK M M' (k.bE ++ k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5)) : plF1082 V k w M' :=
  ⟨rows_move6 h.1 (pe_wk hO hk (by decide)) (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
    plF1085_move hO h.2 hk (pl_bk hb fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)⟩

end Move

/-- **`E1079` is the first stage**, holding the claims at `0x328` besides `plF1082`'s values. -/
theorem plS_e1079 {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hE : Cut.E1079 V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ lv r M k) :
    ∃ w cs, PlS V k (k.bE ++ k.bX ++ w.b2 ++ w.b3 ++ w.b4 ++ w.b5 ++ k.bC)
      (fun m => ColumnClaimsAtH m (Cut.sl V.R0 0x328) cs k.bC ∧ plF1082 V k w m) lv r M := by
  obtain ⟨⟨hfin, -, hpt, hann, hrows, hhv, hlay, ⟨bus, b2, b3, b4, b5, h2, h3, h4, h5, he⟩, ⟨xs, hxi⟩,
    ⟨evs, hevs⟩, ⟨cs, hcl⟩⟩, hrg, hood, j, oc, hh⟩ := hE
  refine ⟨⟨b2, b3, b4, b5, evs, xs, _, _, _, _⟩, cs, hfin, hrg, hpt, hann, hrows, hhv, hlay, hood,
    ⟨hcl, hevs, hxi, h2, h3, h4, h5⟩, j, oc, heapAt_perm6 hh (pe_perm fun a => ?_)⟩
  simp only [Cut.Bk.toM, Cut.Bk.toB, he, List.count_append]
  omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.plF1121_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plF1121_move

/-- info: 'Rv64mc.ProofF.Walk.plF1118_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plF1118_move

/-- info: 'Rv64mc.ProofF.Walk.plF1107_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plF1107_move

/-- info: 'Rv64mc.ProofF.Walk.plF1096_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plF1096_move

/-- info: 'Rv64mc.ProofF.Walk.plF1085_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plF1085_move

/-- info: 'Rv64mc.ProofF.Walk.plF1082_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plF1082_move

/-- info: 'Rv64mc.ProofF.Walk.plS_e1079' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plS_e1079

end Rv64mc.ProofF.Walk
