module

public import ProverAsm.Contract.Commit.TransformJobs

/-!
# `DeepPass::in_place`'s closure: the held conditions, from `transform`'s precondition

The claim's proof takes three label or argument facts that `DeepInPlaceSpec` does not state (held changes
`drafts/deep-sinkdata.diff`, `drafts/deep-tablealign.diff`, `drafts/deep-logd.diff`). `transform`'s caller has
each from `TransformPre`, so none is a new hypothesis of the end theorem:
- `sinkData_of_pre`: the sink's environment is not null (`a.sink.data ≠ 0`);
- `tableAlign_of_pre`: `run_layers`' tables are aligned (`TablesAt m S transformTables`, `runLayersTables` being
  `transformTables`' first entries, `runLayersTables_sub`);
- `logD_pos_of_pre`: `1 ≤ N` (`1 ≤ start ≤ N`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

/-- `run_layers`' tables are among `transform`'s. -/
theorem runLayersTables_sub {t : Label × List UInt8} (ht : t ∈ runLayersTables) : t ∈ transformTables :=
  List.mem_append_left _ ht

section
variable [Kraken.Labels] {exe : Executable} {rt : Runtime} {S Ss : Nat} {σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : TransformArgs} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}

/-- **The sink's environment is not null**, from `transform`'s precondition (`a.sink.data ≠ 0`): the held
condition of `DeepInPlaceSpec` for the sink `transform` passes. -/
theorem sinkData_of_pre (h : TransformPre exe rt S Ss σ T pool wp cell sc a j J H m) :
    ∀ s ∈ some (a.sink, j), s.1.data ≠ 0 := by
  dsimp only [TransformPre] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h
  intro s hs
  rw [Option.mem_def, Option.some.injEq] at hs
  subst hs
  exact hd

/-- **`run_layers`' tables are aligned**, from `transform`'s precondition (`TablesAt m S transformTables`): the
held label condition of `DeepInPlaceSpec`. -/
theorem tableAlign_of_pre (h : TransformPre exe rt S Ss σ T pool wp cell sc a j J H m) :
    ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  dsimp only [TransformPre] at h
  obtain ⟨-, -, -, -, -, -, -, -, hT, -⟩ := h
  exact fun t ht ↦ (hT t (runLayersTables_sub ht)).1.2

/-- **`log_d` is positive**, from `transform`'s precondition (`1 ≤ start ≤ N`). -/
theorem logD_pos_of_pre (h : TransformPre exe rt S Ss σ T pool wp cell sc a j J H m) : 1 ≤ a.N := by
  dsimp only [TransformPre] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := h
  omega

end

end

end ProverX64V3Clmul.Ntt.Deep
