/-
  Rv64mcFaithful.ProofF.Walk.P8CCommon

  **What the public claims' loop's segments share** (labels 756 to 810): the claims before public claim `n`
  (`cs8c`, `len8c`), their capacity's bound (`cap8c`), a `Vec<E>`'s elements as a slice (`elist8c`), and the states
  between the segments: `B8c` (claim `n`'s point and value), `T8c` (label 783, before the capacity's test), `S784c`
  (room for the push), `S807c` (the claims full).

  ## Main definitions

  * `len8c`, `cs8c`, `Z8c`, `B8c`, `T8c`, `S784c`, `S807c`

  ## Main results

  * `tableClaimsCap_le8c`, `capTo_le8c`, `RunP.cs8c_length`, `cap8c`, `elist8c`, `T8c.s784`, `T8c.s807`
-/

import Rv64mcFaithful.ProofF.Walk.P8TB
import Rv64mcFaithful.ProofF.Walk.P7Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile

variable {V : Ent}

/-- The claims' count before public claim `n`: the tables' and the first `n` public claims'. -/
abbrev len8c (v : Cut.V) (n : Nat) : Nat := Cut.lenT v.bus v.evs + n

/-- The claims before public claim `n`. -/
abbrev cs8c (v : Cut.V) (n : Nat) : List LeanVM.Protocol.Verifier.ColumnClaim :=
  v.bus.claims ++ Model.tableClaimsRust v.evs ++ v.pcs.take n

/-- **The frame slots a claim's segment writes**, from `sp`: the clone's copy, the clone and the evaluation's result
(`0x378` to `0x3c0`). -/
def Z8c (sp a : Word) : Prop := sp.toNat + 0x378 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x3c0

/-- **`tableClaimsCap` bounded** by its start, twice the final length, or `4`. -/
theorem tableClaimsCap_le8c : ∀ (evs : List (List E × List E)) (cap len : Nat),
    tableClaimsCap evs cap len ≤ max cap (max (2 * (len + (evs.map fun e => e.2.length).sum)) 4)
  | [], cap, len => by simp only [tableClaimsCap]; omega
  | (pt, vs) :: rest, cap, len => by
    simp only [tableClaimsCap, List.map_cons, List.sum_cons]
    have := tableClaimsCap_le8c rest
      (if len + vs.length ≤ cap then cap else max (max (2 * cap) (len + vs.length)) 4) (len + vs.length)
    by_cases h : len + vs.length ≤ cap
    · simp only [h, ↓reduceIte] at this ⊢; omega
    · simp only [h, ↓reduceIte] at this ⊢; omega

/-- **`capTo` bounded** by its start, twice the length, or `4`. -/
theorem capTo_le8c (c m : Nat) : capTo c m ≤ max c (max (2 * m) 4) := by
  by_cases h : m ≤ c
  · rw [capTo_le_eq h]; omega
  · have := capTo_le (c := c) (n := m) (by omega); omega

/-- The claims before public claim `n` number `len8c`. -/
theorem _root_.Rv64mc.ProofF.Walk.Cut.RunP.cs8c_length {v : Cut.V} (h : Cut.RunP V.bc V.pi V.pf v) {n : Nat}
    (hn : n ≤ 2) : (cs8c v n).length = len8c v n := by
  have e := Cut.claims_length7 v (by rw [h.c.evsLen]) v.evs.length
  rw [List.take_length] at e
  rw [List.length_append, e, List.length_take, h.pcs_length8]
  simp only [len8c]; omega

/-- **The claims' capacity is small**: `capTo` of the count, or one past it, below `2 ^ 60`, from the claims'
buffer at the count. -/
theorem cap8c {v : Cut.V} (h : Cut.RunP V.bc V.pi V.pf v) {n : Nat} (hn : n ≤ 2) {M : MachineState} {a : Word}
    {bs : List Hole} (hc : ColumnClaimsAtH M a (cs8c v n) bs) {m : Nat} (hm : m ≤ len8c v n + 1) :
    capTo (Cut.capT v.bus v.evs) m < 2 ^ 60 := by
  unfold ColumnClaimsAtH VecAtH at hc
  obtain ⟨c, ptr, -, -, -, -, -, hle, hlt, hpl, -⟩ := hc
  rw [h.cs8c_length hn] at hle
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl
  have h1 := capTo_le8c (Cut.capT v.bus v.evs) m
  have h2 := tableClaimsCap_le8c v.evs 4 v.bus.claims.length
  unfold Cut.capT at h1 ⊢
  unfold len8c Cut.lenT at hle hm
  omega

/-- **A `Vec<E>`'s elements as a slice** at its pointer. -/
theorem elist8c {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs) :
    EListAtH M (M.getMem (a + 8#64)) es := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, hw, -, hel, he, -⟩ := h
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  unfold EListAtH
  simp only [GenF.Layouts.E.byteSize] at hw ⊢
  exact ⟨by omega, fun k hk => (he k hk (by omega)).1⟩

/-- **What claim `n`'s state carries from label 783 on**: `C8`'s frame, model, point and zip, the clone at
`sp + 0x378` owning `b`, `s1` the column `n`, `s3`, `s2` the value's limbs, `s0` the claims' count. -/
structure B8c (V : Ent) (v : Cut.V) (k : Cut.Bk) (n : Nat) (b : Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  fix : Fix8 V v k r M
  model : Cut.RunP V.bc V.pi V.pf v
  idx : n < 2
  slotReg : r .x23 = V.R0 .x10
  point : Cut.PubPt V.R0 M v k.bP ∧ r .x20 = M.getMem (Cut.sl V.R0 0x348) ∧
    r .x26 = BitVec.ofNat 64 v.m0p.variableCount ∧ (r .x24, r .x27) = Model.limbs v.pc ∧
    r .x21 = M.getMem (Cut.sl V.R0 0x58)
  zip : M.getMem (Cut.sl V.R0 0x418) = BitVec.ofNat 64 (n + 1) ∧ M.getMem (Cut.sl V.R0 0x420) = 2#64 ∧
    M.getMem (Cut.sl V.R0 0x428) = 0#64 ∧ M.getMem (Cut.sl V.R0 0x430) = 1#64 ∧
    M.getMem (Cut.sl V.R0 0x438) = BitVec.ofNat 64 (n + 1) ∧ M.getMem (Cut.sl V.R0 0x440) = 2#64 ∧
    M.getMem (Cut.sl V.R0 0x448) = Cut.pw V.pi 0 ∧ M.getMem (Cut.sl V.R0 0x450) = Cut.pw V.pi 2 ∧
    M.getMem (Cut.sl V.R0 0x458) = Cut.pw V.pi 1 ∧ M.getMem (Cut.sl V.R0 0x460) = Cut.pw V.pi 3
  clone : EVecAtH M (Cut.sl V.R0 0x378) ((Cut.pubPoint v.m0p.variableCount v.pc).map Model.limbs) [b]
  rg : r .x9 = BitVec.ofNat 64 n ∧ (r .x19, r .x18) = Model.limbs (Cut.pubV8 V.pi v.pc n) ∧
    r .x8 = BitVec.ofNat 64 (len8c v n)
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t6

/-- **Label 783**: claim `n`'s state before the capacity's test, the claims (`bQ` their blocks) at `capTo` of their
count, the clone charged. -/
structure T8c (V : Ent) (v : Cut.V) (k : Cut.Bk) (n : Nat) (bQ : List Hole) (b : Hole) (lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop extends B8c V v k n b r M where
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (cs8c v n) bQ ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v n))
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ bQ ++ k.bP ++ [b]) 8
    (Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n)

/-- **Label 784**: claim `n`'s state with room in the claims, at `capTo` of the count past the push; the clone and
the push (a grow or none) charged. -/
structure S784c (V : Ent) (v : Cut.V) (k : Cut.Bk) (n : Nat) (bQ : List Hole) (b : Hole) (lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop extends B8c V v k n b r M where
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (cs8c v n) bQ ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v n + 1)) ∧
    len8c v n < capTo (Cut.capT v.bus v.evs) (len8c v n + 1)
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ bQ ++ k.bP ++ [b]) 8
    (Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) (n + 1))

/-- **Label 807**: claim `n`'s state with the claims full, their count their capacity; the clone charged. -/
structure S807c (V : Ent) (v : Cut.V) (k : Cut.Bk) (n : Nat) (bQ : List Hole) (b : Hole) (lv : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop extends B8c V v k n b r M where
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (cs8c v n) bQ ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (len8c v n) ∧
    capTo (Cut.capT v.bus v.evs) (len8c v n) = len8c v n
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ bQ ++ k.bP ++ [b]) 8
    (Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) n)

/-- **Room in the claims** (label 783 to 784): the count below `capTo`, so `capTo` past the push is the same and the
push charges nothing. -/
theorem T8c.s784 {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (h : T8c V v k n bQ b lv r M)
    (hc : ¬ BitVec.ofNat 64 (len8c v n) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v n))) :
    S784c V v k n bQ b lv r M := by
  have hm := h.model
  have hb := cap8c hm (by have := h.idx; omega) h.claims.1 (m := len8c v n) (by omega)
  have hle := le_capTo (Cut.capT v.bus v.evs) (len8c v n)
  have hlt : len8c v n < capTo (Cut.capT v.bus v.evs) (len8c v n) := by
    rcases Nat.lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (by rw [← h']) hc
  obtain ⟨e1, -⟩ := capTo_room GenF.Layouts.ColumnClaim.byteSize hlt
  have ep := Cut.ocPub_push (bus := v.bus) (evs := v.evs) v.m0p.variableCount (n + 1) n hm.c.g.b.lenT_le_capT
  rw [Cut.pushesB_one] at ep
  simp only [hlt, ↓reduceIte] at ep
  refine ⟨h.toB8c, ⟨h.claims.1, by rw [e1]; exact h.claims.2, by rw [e1]; exact hlt⟩, ?_⟩
  rw [ep, Nat.add_zero]; exact h.heap

/-- **The claims full** (label 783 to 807): the count `capTo`. -/
theorem T8c.s807 {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (h : T8c V v k n bQ b lv r M)
    (hc : BitVec.ofNat 64 (len8c v n) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v n))) :
    S807c V v k n bQ b lv r M := by
  have hb := cap8c h.model (by have := h.idx; omega) h.claims.1 (m := len8c v n) (by omega)
  have hle := le_capTo (Cut.capT v.bus v.evs) (len8c v n)
  have e : capTo (Cut.capT v.bus v.evs) (len8c v n) = len8c v n := by
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  exact ⟨h.toB8c, ⟨h.claims.1, by rw [← e]; exact h.claims.2, e⟩, h.heap⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.tableClaimsCap_le8c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tableClaimsCap_le8c

/-- info: 'Rv64mc.ProofF.Walk.capTo_le8c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capTo_le8c

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.cs8c_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cut.RunP.cs8c_length

/-- info: 'Rv64mc.ProofF.Walk.cap8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cap8c

/-- info: 'Rv64mc.ProofF.Walk.elist8c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms elist8c

/-- info: 'Rv64mc.ProofF.Walk.T8c.s784' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms T8c.s784

/-- info: 'Rv64mc.ProofF.Walk.T8c.s807' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms T8c.s807

end Rv64mc.ProofF.Walk
