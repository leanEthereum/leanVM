module

public import NativeRustcVmX64.Whir.InducedWeight.Entry
public import NativeRustcVmX64.Whir.InducedWeight.Inner
public import NativeRustcVmX64.Whir.InducedWeight.Outer

/-! `induced_weight` on x86-64: the subspace table is built once, then each query
contributes a product whose starting value is the current power of λ. -/

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcVmX64.Vm.InducedWeight NativeVm.Model
open NativeRustcVm (EWAt)

public section

variable [Host] {k : Nat} {m : MachineData}

private theorem products (hp : Placed code k) (hkmul : KmulSpec) (hmul : MulSpec) (p : Pre m)
    {j : Nat} {q : UInt64}
    (done : ∀ s : MachineState, s.pc = Host.addrOf (k + b6Offset) → ProdBase m j q s.data →
      reg s.data .rbp = loc m 152 → EWAt s.data.dmem (loc m 40) (prod m j q (len m)) →
      Eventually (step1 Host.exe) (Goal m) s)
    (n : Nat) (i : Nat) (s : MachineState) (hn : len m - i ≤ n)
    (hpc : s.pc = Host.addrOf (k + b11Offset)) (h : Inner m j q i s.data) :
    Eventually (step1 Host.exe) (Goal m) s := by
  induction n generalizing i s with
  | zero => have := h.hi; omega
  | succ n ih =>
    exact innerStep hp hkmul hmul p hpc h
      (fun s' hpc' h' ↦ ih (i + 1) s' (by omega) hpc' h') done

private theorem queries (hp : Placed code k) (hat : AtTableSpec) (hkmul : KmulSpec)
    (hmul : MulSpec) (p : Pre m) (n j : Nat) (s : MachineState) (hn : (qs m).size - j ≤ n)
    (hpc : s.pc = Host.addrOf (k + b8Offset)) (h : Outer m j s.data) :
    Eventually (step1 Host.exe) (Goal m) s := by
  induction n generalizing j s with
  | zero => have := h.hj; omega
  | succ n ih =>
    have done (q : UInt64) (s' : MachineState) (hpc' : s'.pc = Host.addrOf (k + b6Offset))
        (h' : ProdBase m j q s'.data) (hptr : reg s'.data .rbp = loc m 152)
        (hval : EWAt s'.data.dmem (loc m 40) (prod m j q (len m))) :=
      accumulate hp hmul p hpc' h' hptr hval (fun s'' hpc'' h'' ↦ ih (j + 1) s'' (by omega) hpc'' h'')
    exact outerStep hp hat p hpc h done fun q s' hpc' h' ↦
      products hp hkmul hmul p (done q) (len m) 0 s' (Nat.sub_le _ _) hpc' h'

/-- `induced_weight` at a dimension supplied by the WHIR level schedule. -/
theorem inducedWeight_spec (hp : Placed code k) (htab : TableSpec) (hsat : AtTableSpec)
    (hkmul : KmulSpec) (hmul : MulSpec) (hmemcpy : MemSpec) :
    Spec (Kraken.Labels.label! entryLabel) Pre InducedWeightPost := by
  intro m hpre
  rw [hp.label entry_at]
  exact entry hp htab hmemcpy hpre fun s hpc h ↦
    queries hp hsat hkmul hmul hpre (qs m).size 0 s (Nat.sub_le _ _) hpc h

end
end NativeRustcVmX64.Whir.InducedWeight

/-- info: 'NativeRustcVmX64.Whir.InducedWeight.inducedWeight_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NativeRustcVmX64.Whir.InducedWeight.inducedWeight_spec
