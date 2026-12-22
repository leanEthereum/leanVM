module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `AdditiveNttF64::standard`'s contract, as the proof reads it

`standard`'s contract is the statement's (`StandardPre`, `StandardPost`, `StandardSpec` in
`Bridge/ProverAsm/Statement/Commit/X64.lean`, the read-only data's shape in `Statement/Tables.lean`). This module
names it for the proof under `ProverAsm.Commit.X64` (`export`), and states the part of `StandardPre` the run uses
first (`StdPre`): the runtime at the entry, the result mapped, `standard`'s own constant pools (`standardTables`,
the statement's `standardPools`: `FROBENIUS`, which `F64::inv` reads, is taken apart, `FrobEntry`) and their
regions, and the dimension. `StdPre.of_pre` gives it from `StandardPre`.
-/

@[expose] public section

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

export ProverAsm.Statement (tableAlign stackOf BufAt TableAt TablesAt tableRegions)
export ProverAsm.Statement.Commit.X64 (OffStack Regions nttRegions Fresh nibbleReduceBytes standardLabel
  StandardPre StandardPost StandardSpec)

/-- `standard`'s own constant pools and `F64::inv`'s product lookup: the statement's `standardPools`, the part of
`standardTables` but `FROBENIUS`. -/
abbrev standardTables : List (Label × List UInt8) := ProverAsm.Statement.Commit.X64.standardPools

section
variable [Kraken.Labels]

/-- The part of `StandardPre` the run uses from the entry: the runtime at `σ`, the result's 48 bytes at RDI mapped,
`standard`'s constant pools at their labels, the result and the pools apart, off the stack and not the runtime's,
`1 ≤ dim ≤ 63` in RSI. -/
def StdPre (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) nttBytes ∧ TablesAt m S standardTables ∧
    Regions σ m S ((reg m .rdi, nttBytes) :: tableRegions standardTables) ∧
    (reg m .rsi).toNat = dim ∧ 1 ≤ dim ∧ dim ≤ 63

end

end ProverAsm.Commit.X64

end

public section

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

variable [Kraken.Labels]

/-- **`StandardPre` gives `StdPre`**: its pools are a prefix of `standardTables`, their regions a sublist. -/
theorem StdPre.of_pre {rt : Runtime} {S : Nat} {σ : RtState} {dim : Nat} {m : MachineData}
    (h : StandardPre rt S σ dim m) : StdPre rt S σ dim m := by
  obtain ⟨-, -, hrt, hmap, ht, ⟨hr, hp⟩, hd⟩ := h
  have hsub : ((reg m .rdi, nttBytes) :: tableRegions standardTables).Sublist
      ((reg m .rdi, nttBytes) :: tableRegions ProverAsm.Statement.Commit.X64.standardTables) := by
    simp only [ProverAsm.Statement.Commit.X64.standardTables, tableRegions, List.map_append]
    exact (List.sublist_append_left _ _).cons_cons _
  exact ⟨hrt, hmap, fun t ht' ↦ ht t (List.mem_append_left _ ht'),
    ⟨fun r hr' ↦ hr r (hsub.subset hr'), hp.sublist hsub⟩, hd⟩

end ProverAsm.Commit.X64

end
