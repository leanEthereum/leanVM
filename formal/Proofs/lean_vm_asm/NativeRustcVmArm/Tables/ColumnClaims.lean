module

public import NativeRustcVmArm.Tables.ColumnClaims.Steps
public import NativeRustcVmArm.Tables.ColumnClaims.Iter
public import NativeRustcVmArm.Tables.ColumnClaims.Blocks

/-!
# `table_column_claims` meets its contract

The six unrolled scans append the claims of the nonvirtual columns in table and column order. Empty tables bypass the scan; a failed push takes the shared epilogue directly with X0 zero. On success the claims are exactly `cs ++ tableColumnClaims ev`.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.TableColumnClaims
open NativeRustcVm.Tables
open NativeRustcVm.Layout (ClaimsWAt claimCap)

public section

private theorem claims_end {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {d : DataMem}
    {a : BitVec 64} (h6 : ev.size = 6)
    (h : ClaimsWAt d a (cs ++ (pre ev 5 (valsOf ev 5).size).toArray)) :
    ClaimsWAt d a (cs ++ tableColumnClaims ev) := by
  have hl : (valsOf ev 5).size = (claimsOf ev 5).length := (length_claimsOf 5).symm
  rwa [hl, pre_next, pre_six h6, Array.toArray_toList] at h

variable [Host] {k : Nat}

/-- **`table_column_claims` meets its contract.** -/
theorem tableColumnClaims_spec (hp : Placed code k) (hpush : PushSpec)
    {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} :
    Spec (Labels.label entryLabel) (TableColumnClaimsPre ev cs) (TableColumnClaimsPost ev cs) := by
  intro m0 hpre
  rw [hp.label (j := entryOffset) entry_at]
  show Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m0, Host.addrOf (k + b0Offset)⟩
  have he := hp.label (j := b49Offset) label_37_at
  have hfail : ∀ m, InFrame m0 m → m.regs.X0 = 0 →
      ¬cs.size + (tableColumnClaims ev).size ≤ claimCap →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b49Offset)⟩ := by
    intro m hf hx hn
    exact exit hp hpre hf (by rw [decide_eq_false hn]; exact hx) (fun h ↦ False.elim (hn h))
  have finish : ∀ m, PrefixAt ev cs m0 5 (valsOf ev 5).size m →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b48Offset)⟩ := fun _ h ↦
    success hp hpre h.fr (claims_end (evals_size hpre.2.2.1) h.claims)
  have table5 : ∀ m, PrefixAt ev cs m0 4 (valsOf ev 4).size m →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b40Offset)⟩ := fun _ h ↦
    next (count5 hp) (point5 hp) hpre (by native_decide) h finish (fun m hj h' ↦
      loop hpush (lb5 hp) hpre he (by native_decide) finish hfail _ 0 m rfl hj h')
  have table4 : ∀ m, PrefixAt ev cs m0 3 (valsOf ev 3).size m →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b32Offset)⟩ := fun _ h ↦
    next (count4 hp) (point4 hp) hpre (by native_decide) h table5 (fun m hj h' ↦
      loop hpush (lb4 hp) hpre he (by native_decide) table5 hfail _ 0 m rfl hj h')
  have table3 : ∀ m, PrefixAt ev cs m0 2 (valsOf ev 2).size m →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b24Offset)⟩ := fun _ h ↦
    next (count3 hp) (point3 hp) hpre (by native_decide) h table4 (fun m hj h' ↦
      loop hpush (lb3 hp) hpre he (by native_decide) table4 hfail _ 0 m rfl hj h')
  have table2 : ∀ m, PrefixAt ev cs m0 1 (valsOf ev 1).size m →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b16Offset)⟩ := fun _ h ↦
    next (count2 hp) (point2 hp) hpre (by native_decide) h table3 (fun m hj h' ↦
      loop hpush (lb2 hp) hpre he (by native_decide) table3 hfail _ 0 m rfl hj h')
  have table1 : ∀ m, PrefixAt ev cs m0 0 (valsOf ev 0).size m →
      Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b8Offset)⟩ := fun _ h ↦
    next (count1 hp) (point1 hp) hpre (by native_decide) h table2 (fun m hj h' ↦
      loop hpush (lb1 hp) hpre he (by native_decide) table2 hfail _ 0 m rfl hj h')
  exact entry hp hpre table1 (fun m hj h ↦ loop hpush (lb0 hp) hpre he (by native_decide) table1 hfail _ 0 m rfl hj h)

end

end NativeRustcVmArm.Tables.ColumnClaims
