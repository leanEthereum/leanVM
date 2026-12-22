module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Out

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir

@[expose] public section

/-- The target's first `j` terms. -/
def accOf (s : TState) (layout : LayoutW) (target : EW) (cs : Array ColumnClaimW) (value : EW)
    (j : Nat) : EW :=
  dotL ((scalesOf s layout cs).toList.take j) ((valsOf layout target cs value).take j)

/-- The spills kept throughout target accumulation. -/
def fwA (m0 : MachineData) (layout : LayoutW) (cs : Array ColumnClaimW) : List (Nat × UInt64) :=
  fwL m0 ++ [(72, UInt64.ofBitVec (off (scA m0) (8 + 24 * cntOf layout cs))),
    (88, UInt64.ofBitVec (off (scA m0) 8)), (96, (cntOf layout cs).toUInt64),
    (104, UInt64.ofBitVec (clA m0))]

/-- The batched target. -/
def claimOf (s : TState) (layout : LayoutW) (target : EW) (cs : Array ColumnClaimW) (value : EW) :
    EW :=
  accOf s layout target cs value (cntOf layout cs)

/-- The final target addition and the ladder call are next. -/
structure AtB43 [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 st : MachineData) : Prop where
  ok : Ok m0 st 8
  out : Outs a s layout cs m0 st.dmem
  fw : FW st.dmem m0 (fwA m0 layout cs)
  r12 : reg st .r12 = (accOf s layout target cs value (1 + placedOf layout cs cs.size)).c0.toBitVec
  rbp : reg st .rbp = (accOf s layout target cs value (1 + placedOf layout cs cs.size)).c1.toBitVec
  rbx : reg st .rbx = (accOf s layout target cs value (1 + placedOf layout cs cs.size)).c2.toBitVec
  product : NativeRustcVm.EWAt st.dmem (off (fb m0) 368)
    (claimOf s layout target cs value + accOf s layout target cs value (1 + placedOf layout cs cs.size))
  r14 : reg st .r14 = oA m0
  r15 : reg st .r15 = layA m0

end

public section

theorem length_scalesOf (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW) :
    (scalesOf s layout cs).toList.length = cntOf layout cs := by
  rw [Array.length_toList, size_scalesOf]

/-- **The last term** completes the batched target. -/
theorem claim_eq (s : TState) (layout : LayoutW) (target : EW) (cs : Array ColumnClaimW)
    (value : EW) :
    ∃ hj : 1 + placedOf layout cs cs.size < (scalesOf s layout cs).toList.length,
      claimOf s layout target cs value = accOf s layout target cs value
        (1 + placedOf layout cs cs.size) +
          (scalesOf s layout cs).toList[1 + placedOf layout cs cs.size] * value := by
  have hl : 1 + placedOf layout cs cs.size < (scalesOf s layout cs).toList.length := by
    rw [length_scalesOf]; unfold cntOf; omega
  have hr : 1 + placedOf layout cs cs.size < (valsOf layout target cs value).length := by
    rw [length_valsOf]; omega
  refine ⟨hl, ?_⟩
  unfold claimOf accOf
  rw [show cntOf layout cs = 1 + placedOf layout cs cs.size + 1 by unfold cntOf; omega,
    dotL_take_succ hl hr]
  have hv : (valsOf layout target cs value)[1 + placedOf layout cs cs.size]? = some value := by
    have hl' : ((cs.toList.filterMap (·.onStack layout)).map (·.value)).length =
        placedOf layout cs cs.size := by
      simp [placedOf, List.take_of_length_le]
    rw [Nat.add_comm, valsOf, List.getElem?_cons_succ, List.getElem?_append_right (by omega), hl',
      Nat.sub_self]
    rfl
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hv
  rw [he]

/-- The batched target is `dot` of the scales and the stack claims' values. -/
theorem claimOf_eq (s : TState) (layout : LayoutW) (target : EW) (point coefficients : Array EW)
    (cs : Array ColumnClaimW) (z : Array EW) (value : EW) :
    dot (powers (sq s).1 (stackClaims layout target point coefficients cs z value).size)
      ((stackClaims layout target point coefficients cs z value).map (·.value)) =
        claimOf s layout target cs value := by
  rw [dot_eq, vals_stackClaims, size_stackClaims]
  unfold claimOf accOf
  rw [List.take_of_length_le (by rw [length_scalesOf]),
    List.take_of_length_le (by rw [length_valsOf])]

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
