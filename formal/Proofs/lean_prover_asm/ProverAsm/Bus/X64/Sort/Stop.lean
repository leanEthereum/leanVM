module

public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Contract.Sort.Unstable

/-!
# The sorts' contracts with the stop as a parameter

`SpecOrStop` lets a run end at any stop entry. `SpecS Stp` lets it end where `Stp` says: `SpecS AtStop` is `SpecOrStop`,
and `SpecS NoStop` is `Spec` (`SpecS.spec`). The unstable sorts' shapes follow (`UnstableS`, `QuicksortS`, `Median3S`,
`IpnsortS`), each the contract of `Contract.Sort` for `AtStop` by definition. A proof of a sort is thus read twice: with
the stop, as its callers have it, and without one, when its callees have none (`IpnP.ipnsort_nostop`).
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

@[expose] public section

/-- A contract whose run returns, or ends at `Stp`. -/
def SpecS [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- `UnstableSpec`, a run ending at its return or at `Stp`. -/
def UnstableS [Host] (Stp : MachineState → Prop) {α : Type} (l : Label) (rt : Runtime) (S : Nat)
    (At : DataMem → BitVec 64 → α → Prop) (sz n0 n1 : Nat) (Le : α → α → Prop) : Prop :=
  ∀ σ xs, SpecS Stp (Kraken.label! l) (fun m ↦ SortPre rt S σ At sz n0 xs m ∧ xs.length ≤ n1)
    (SortPost rt S σ At sz (List.Pairwise Le) xs)

/-- `QuicksortSpec`, a run ending at its return or at `Stp`. -/
def QuicksortS [Host] (Stp : MachineState → Prop) {α : Type} (l : Label) (rt : Runtime) (S : Nat)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (Le : α → α → Prop) (L : Nat) : Prop :=
  ∀ σ xs, SpecS Stp (Kraken.label! l) (QuicksortPre rt S σ At sz Le L xs) (SortPost rt S σ At sz (List.Pairwise Le) xs)

/-- `Median3Spec`, a run ending at its return or at `Stp`. -/
def Median3S [Host] (Stp : MachineState → Prop) {α : Type} (l : Label) (rt : Runtime) (S : Nat)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) : Prop :=
  ∀ σ xs v, SpecS Stp (Kraken.label! l) (Median3Pre rt S σ At sz xs v) (Median3Post rt S σ sz xs.length v)

/-- `IpnsortSpec`, a run ending at its return or at `Stp`. -/
def IpnsortS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecS Stp (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs)
    (SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs)

section
variable [Host] {Stp : MachineState → Prop} {entry : Int64} {P : MachineData → Prop}
  {Q : MachineData → MachineData → Prop}

/-- **Without a stop** the contract is `Spec`. -/
theorem SpecS.spec (h : SpecS NoStop entry P Q) : Spec entry P Q :=
  fun m hm => (h m hm).mono fun _ h => h.resolve_right id

theorem SpecS.of_spec (h : Spec entry P Q) : SpecS Stp entry P Q := fun m hm => (h m hm).mono fun _ h => .inl h

/-- A contract without a stop is one for any `Stp`. -/
theorem SpecS.any (h : SpecS NoStop entry P Q) : SpecS Stp entry P Q := .of_spec h.spec

end

end

end ProverAsm.Bus.X64.Sort
