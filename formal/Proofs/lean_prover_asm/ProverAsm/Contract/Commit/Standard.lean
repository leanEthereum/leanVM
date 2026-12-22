module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# What `StandardPre` gives of `FROBENIUS`

`standard` calls `F64::inv`, which reads `gf2_64::FROBENIUS`. `StandardPre` (`Statement/Commit/X64.lean`) states
it through `standardTables`, which holds `frobeniusTables`: the table's bytes at its Kraken.label! off the stack
(`TablesAt`), and the table among the regions apart from the result, none of the runtime's (`Regions`).
`StandardPre.frob` reads these four facts off it, the shape `standard`'s proof takes `FROBENIUS` in at its entry
(`FrobEntry`, which states the bytes as `FrobeniusAt`, the words of `frobenius_table(6, 12, 24)`; `frobeniusBytes`
are those words, as `rodata.sh --check` compares with the assembly's data). The direction flag and RSP's
alignment are `StandardPre`'s first two clauses.
-/

namespace ProverAsm.Contract.Commit.Standard

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64

@[expose] public section

theorem length_words (xs : List Nat) :
    (xs.flatMap fun v ↦ LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
    omega

theorem length_frobeniusTable (k : Nat) : (frobeniusTable k).length = 256 := by
  simp only [frobeniusTable, List.length_map, List.length_range]

theorem length_frobeniusBytes : frobeniusBytes.length = 6144 := by
  simp only [frobeniusBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    length_words, length_frobeniusTable]

end

public section

variable [Kraken.Labels]

/-- **`StandardPre` gives `FROBENIUS` at its entry**: its bytes at its label, data memory off the stack, none of
the runtime's, apart from the result. -/
theorem StandardPre.frob {rt : Runtime} {S : Nat} {σ : RtState} {dim : Nat} {m : MachineData}
    (h : StandardPre rt S σ dim m) :
    BytesAt m.dmem (addrOf frobeniusLabel) frobeniusBytes ∧ BufAt m S (addrOf frobeniusLabel) 6144 ∧
      (∀ i < 6144, ¬ σ.own (off (addrOf frobeniusLabel) i)) ∧
      Apart (reg m .rdi) nttBytes (addrOf frobeniusLabel) 6144 := by
  obtain ⟨-, -, -, -, ht, ⟨hr, hp⟩, -⟩ := h
  have hmem : (frobeniusLabel, frobeniusBytes) ∈ standardTables :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hreg : ((Kraken.label! frobeniusLabel).toBitVec, 6144) ∈ tableRegions standardTables := by
    rw [← length_frobeniusBytes]
    exact List.mem_map_of_mem (f := fun t ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) hmem
  obtain ⟨hb, hbuf, -⟩ := ht _ hmem
  rw [length_frobeniusBytes] at hbuf
  exact ⟨hb, hbuf, (hr _ (List.mem_cons_of_mem _ hreg)).2.1, List.rel_of_pairwise_cons hp hreg⟩

end

end ProverAsm.Contract.Commit.Standard
