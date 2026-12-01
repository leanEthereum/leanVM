module

public import X86.Pilot.TWPCPre2
public import X86.Pilot.NC6TWPPre

/-!
# `write_pairs`' task semantics from `pair_values` (`X`)

`X`: the task's stack (`New_call_6`'s 12528 bytes); its inputs, `eq` and every chunk's call's objects (`c0 m i`);
its requirement, `eq` not wrapping and as long as the chunks, each chunk's call's `Req`, the inputs apart from the
registry; chunk `i`'s values, `F128::mul_unreduced` of `pair_values`' values (`V`) at the canonical call `c0 m i`
over a memory holding its rows (`dSel`, any: `V_good`), by `eq[i]`; chunk `i`'s rows as `c0 m i` writes them.
`val_eq`: the values over any memory holding the rows.
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PairValuesModel
open X86.Pilot.TWP (nC rowA rowN len)
open X86.Pilot.NC6TWP (rL)

@[expose] public section

theorem rL_le (m : MachineData) (i : Nat) : rL m i ≤ 3200 := by unfold rL; omega

theorem c0_rowsN (m : MachineData) (i : Nat) : rowsN (c0 m i) = rL m i := by
  unfold rowsN
  rw [c0_r9, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (rL_le m i) (by decide))

theorem c0_rowsP (m : MachineData) (i : Nat) : rowsP (c0 m i) = rowA m i := rfl

variable [AllocModel] [XHostV]

/-- The task's inputs: `eq`, every chunk's call's objects. -/
def roF (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .r9) (16 * (TWP.eqN m).toNat) p ∨ ∃ i < nC m, InObjs (c0 m i) p

/-- The task's requirement. -/
def reqF (m : MachineData) : Prop :=
  NoWrap (reg m .r9) (16 * (TWP.eqN m).toNat) ∧ nC m ≤ (TWP.eqN m).toNat ∧ (∀ i < nC m, Req (c0 m i)) ∧
    ∀ p, roF m p → ¬InRange base size p

open Classical in
/-- A memory holding chunk `i`'s rows as the call `c0 m i` writes them, if there is one. -/
noncomputable def dSel (m : MachineData) (i : Nat) : DataMem :=
  if h : ∃ d, Good (c0 m i) d then h.choose else m.dmem

omit [AllocModel] in
theorem dSel_good {m : MachineData} {i : Nat} (h : ∃ d, Good (c0 m i) d) : Good (c0 m i) (dSel m i) := by
  unfold dSel
  split
  · exact Classical.choose_spec ‹_›
  · exact absurd h ‹_›

/-- Chunk `i`'s word `j`: word `j % 4` of value `j / 4` times `eq[i]`. -/
noncomputable def valF (m : MachineData) (i j : Nat) : BitVec 64 :=
  mulW (V (c0 m i) (dSel m i) (j / 4) 0) (V (c0 m i) (dSel m i) (j / 4) 1)
    (word m.dmem (reg m .r9 + BitVec.ofNat 64 (16 * i))) (word m.dmem (reg m .r9 + BitVec.ofNat 64 (16 * i + 8)))
    (j % 4)

/-- Chunk `i`'s rows. -/
def rowsF (m : MachineData) (i : Nat) (d : DataMem) : Prop := Req (c0 m i) → RowsOk (c0 m i) d

omit [AllocModel] in
theorem rowsF_loc (m : MachineData) (i : Nat) (d d' : DataMem)
    (hd : ∀ p, InRange (rowA m i) (rowN m i (i + 1)) p → d'.get? p = d.get? p) (hr : rowsF m i d) :
    rowsF m i d' := fun hR =>
  rows_loc hR (by rw [c0_rowsN]; exact rL_le m i)
    (fun p hp => hd p (by rw [NC6TWP.rL_rowN, ← c0_rowsN]; exact hp)) (hr hR)

/-- **`write_pairs`' task semantics**: `pair_values` at each chunk's call. -/
noncomputable def X : TWP.Ix where
  S := 12528
  ro := roF
  req := reqF
  val := valF
  rows := rowsF
  loc := rowsF_loc

/-- **Chunk `i`'s values** over any memory holding its rows. -/
theorem val_eq {m : MachineData} {i : Nat} (hR : Req (c0 m i)) {d : DataMem} (hg : Good (c0 m i) d) (j : Nat) :
    X.val m i j = mulW (V (c0 m i) d (j / 4) 0) (V (c0 m i) d (j / 4) 1)
      (word m.dmem (reg m .r9 + BitVec.ofNat 64 (16 * i))) (word m.dmem (reg m .r9 + BitVec.ofNat 64 (16 * i + 8)))
      (j % 4) := by
  show valF m i j = _
  unfold valF
  rw [V_good hR (dSel_good ⟨d, hg⟩) hg, V_good hR (dSel_good ⟨d, hg⟩) hg]

end

end X86.Pilot.TWPC
