/-
  Rv64mcFaithful.ProofF.Walk.P9OkCommon

  **What P9's `Ok` path shares between its segments** (labels 863 to 907, 1265 to 1270): the claims before the
  Keccak output's (`cs9`, `len9`), their capacity's bound (`cap9`), the push's charge (`charge9_room`,
  `charge9_full`), and the states between the segments, at the Model's values past step 6 (`RunK`): `B9` (what every
  state from label 882 on carries), `S886` (room for the output claim's push), `S1265` (the claims full) and `S902`
  (before `ring_switch`).

  ## Main definitions

  * `cs9`, `len9`, `B9`, `Out9`, `S886`, `S1265`, `S902`

  ## Main results

  * `RunP.cs9_length`, `cap9`, `claims_eq9`, `charge9_room`, `charge9_full`, `Fix8.k9`
-/

import Rv64mcFaithful.ProofF.Walk.P9Common
import Rv64mcFaithful.ProofF.Walk.P8CCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile

variable {V : Ent}

/-- The claims before the Keccak output's: the bus's, the tables' and the two public claims. -/
abbrev cs9 (v : Cut.V) : List LeanVM.Protocol.Verifier.ColumnClaim :=
  v.bus.claims ++ Model.tableClaimsRust v.evs ++ v.pcs

/-- Their count. -/
abbrev len9 (v : Cut.V) : Nat := Cut.lenT v.bus v.evs + 2

/-- The claims before the Keccak output's number `len9`. -/
theorem _root_.Rv64mc.ProofF.Walk.Cut.RunP.cs9_length {v : Cut.V} (h : Cut.RunP V.bc V.pi V.pf v) :
    (cs9 v).length = len9 v := by
  have e := h.cs8c_length (n := 2) (le_refl _)
  rwa [cs8c, List.take_of_length_le (by rw [h.pcs_length8])] at e

/-- **The claims' capacity is small**: `capTo` of their count, or one past it, below `2 ^ 60`. -/
theorem cap9 {v : Cut.V} (h : Cut.RunP V.bc V.pi V.pf v) {M : MachineState} {a : Word} {bs : List Hole}
    (hc : ColumnClaimsAtH M a (cs9 v) bs) {m : Nat} (hm : m ≤ len9 v + 1) :
    capTo (Cut.capT v.bus v.evs) m < 2 ^ 60 := by
  have hc' : ColumnClaimsAtH M a (cs8c v 2) bs := by
    rwa [cs8c, List.take_of_length_le (by rw [h.pcs_length8])]
  exact cap8c h (le_refl _) hc' hm

/-- **The claims past step 6** are those before it and the Keccak output's. -/
theorem claims_eq9 (v : Cut.V) : v.claims = cs9 v ++ Cut.kClaims v.ko := rfl

/-- **A push with room** charges nothing: the public phase's charge past the third push is its charge past two. -/
theorem charge9_room {v : Cut.V} (h : Cut.RunP V.bc V.pi V.pf v)
    (hlt : len9 v < capTo (Cut.capT v.bus v.evs) (len9 v)) :
    Cut.ocPub v.bus v.evs v.m0p.variableCount 2 3 = Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2 := by
  have ep := Cut.ocPub_push (bus := v.bus) (evs := v.evs) v.m0p.variableCount 2 2 h.c.g.b.lenT_le_capT
  rw [Cut.pushesB_one] at ep
  simp only [hlt, ↓reduceIte] at ep
  exact ep

/-- **A push onto the full claims**: the grow's buffer is the public phase's third push, within `walk`'s own
buffers. -/
theorem charge9_full {v : Cut.V} (h : Cut.RunP V.bc V.pi V.pf v)
    (hfull : capTo (Cut.capT v.bus v.evs) (len9 v) = len9 v) :
    Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2 + alignSize (48 * max (2 * len9 v) 4) =
      Cut.ocPub v.bus v.evs v.m0p.variableCount 2 3 ∧
    Cut.ocPub v.bus v.evs v.m0p.variableCount 2 3 ≤ walkOwnP V.bc V.pi V.pf := by
  have ep := Cut.ocPub_push (bus := v.bus) (evs := v.evs) v.m0p.variableCount 2 2 h.c.g.b.lenT_le_capT
  rw [Cut.pushesB_one, show Cut.lenT v.bus v.evs + 2 = len9 v from rfl, hfull] at ep
  simp only [Nat.lt_irrefl, ↓reduceIte, GenF.Layouts.ColumnClaim.byteSize] at ep
  exact ⟨ep.symm, h.c.ocPub_le8 h.m0 (by omega) (by omega)⟩

/-- `Fix8` does not read step 6's values. -/
theorem Fix8.k9 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (o : Model.KeccakOpenings) (kS kE : Nat) (t : Model.TState) : Fix8 V (v.k9 o kS kE t) k r M :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩

/-- **What every state of P9's `Ok` path carries from label 882 on**, at the Model's values past step 6: `C8x`'s
frame, the public point, the openings' point `inputs.1` copied to `sp + 0x400` owning `bp`, the slices `inputs.2`
(`s3` their capacity, `s6` their pointer, `a3` their length) owning `k.bK`, the stream's positions (`s7`, `s8`),
`s9` to `s11`, the transcript after `verify_keccak`. -/
structure B9 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bp : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunK V.bc V.pi V.pf v
  point : Cut.PubPt V.R0 M v k.bP
  inputs1 : EVecAtH M (V.sp + 1024#64) (v.ko.inputs.1.map Model.limbs) bp
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧
    EListAtH M (r .x22) (v.ko.inputs.2.map Model.limbs) ∧ BufH (r .x22) (16 * c) k.bK ∧
    (∀ b ∈ k.bK, b.addr % 8 = 0) ∧ r .x13 = BitVec.ofNat 64 v.ko.inputs.2.length
  pos : r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE
  rg : r .x2 = V.sp ∧ r .x25 = Cut.allocW V.env ∧ r .x26 = M.getMem (Cut.sl V.R0 0x50) ∧
    r .x27 = M.getMem (Cut.sl V.R0 0x48)
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t7

/-- **The Keccak output** `pw` (`outputs = Some`): its point's `Vec` in the slot at `sp + 0x448` owning `bo`, `s4`
its capacity, its pointer and length copied to `sp + 0x3f0`, `sp + 0x3f8`, `s1`, `s2` its value's limbs. -/
structure Out9 (V : Ent) (v : Cut.V) (pw : List E × E) (bo : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  some : v.ko.outputs = some pw
  vec : EVecAtH M (V.sp + 1096#64) (pw.1.map Model.limbs) bo
  copy : r .x20 = M.getMem (V.sp + 1096#64) ∧ M.getMem (V.sp + 1008#64) = M.getMem (V.sp + 1104#64) ∧
    M.getMem (V.sp + 1016#64) = M.getMem (V.sp + 1112#64)
  value : (r .x9, r .x18) = Model.limbs pw.2

/-- **Label 886**: room in the claims for the output claim, at `capTo` of the count past the push; `s0` the count;
the push charged (none). -/
structure S886 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bp : List Hole) (pw : List E × E) (bo bQ lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop extends B9 V v k bp r M where
  out : Out9 V v pw bo r M
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (cs9 v) bQ ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v + 1)) ∧
    len9 v < capTo (Cut.capT v.bus v.evs) (len9 v + 1)
  count : r .x8 = BitVec.ofNat 64 (len9 v)
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ bQ ++ k.bP ++ k.bK ++ bp ++ bo) 9
    (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 3)

/-- **Label 1265**: the claims full, their count their capacity; `s0` the count. -/
structure S1265 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bp : List Hole) (pw : List E × E) (bo bQ lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop extends B9 V v k bp r M where
  out : Out9 V v pw bo r M
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (cs9 v) bQ ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (len9 v) ∧ capTo (Cut.capT v.bus v.evs) (len9 v) = len9 v
  count : r .x8 = BitVec.ofNat 64 (len9 v)
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ bQ ++ k.bP ++ k.bK ++ bp ++ bo) 9
    (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)

/-- **Label 902**: the claims past step 6 (`claims` of `V`, `k.bC` their blocks) at `capTo` of their count, before
`ring_switch`. -/
structure S902 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bp lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop
    extends B9 V v k bp r M where
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC ∧
    M.getMem (Cut.sl V.R0 0x328) =
      BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (Cut.lenT v.bus v.evs + 2 + (Cut.kClaims v.ko).length))
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bp) 9
    (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.cs9_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.RunP.cs9_length

/-- info: 'Rv64mc.ProofF.Walk.cap9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cap9

/-- info: 'Rv64mc.ProofF.Walk.claims_eq9' depends on axioms: [propext] -/
#guard_msgs in #print axioms claims_eq9

/-- info: 'Rv64mc.ProofF.Walk.charge9_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms charge9_room

/-- info: 'Rv64mc.ProofF.Walk.charge9_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms charge9_full

/-- info: 'Rv64mc.ProofF.Walk.Fix8.k9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fix8.k9

end Rv64mc.ProofF.Walk
