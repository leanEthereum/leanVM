module

public import ProverAsm.Contract.Commit.MleEvalPar
public import ProverX64V3Clmul.Shim.Spec

/-!
# `mle_eval`'s machine-code contract on any thread

`primitives::multilinear::mle_eval(table, point) -> F192` called by a pool's worker inside a dispatch
(`table_sumcheck::prove`'s claims job calls it once a column, from `map_collect`'s closure) or by the
dispatcher. It never dispatches: its `eq` table has `2^min(|point|, 10)` entries, below
`fill_eq_table`'s `EQ_PAR_LEN = 2^16`. So the contract has no pool, no `IN_TASK`, no `tls_index` and no
vtable, which a worker could not supply: a worker runs with `IN_TASK` set, and the pool is not idle.

- `MleEvalTaskPre` is what a job's trampoline has at its call: the runtime's precondition
  (`JobPre`'s stack, `RtAt` and `OffRt`), the table, the point and the constants in place, and the
  result's 24 bytes apart from them. The table, the point and the constants are only read, so they may
  share bytes (`RegionsRo`): the linker merges `.LCPI751_0`, `.LCPI758_1` and `.LCPI761_0`, and a job's
  invariant need not say that a column is apart from the point. A region of no byte is dropped: an
  empty slice's address is any.
- `MleEvalTaskPost` is what the trampoline's own return needs: memory changed only in the result, on
  the stack and where the runtime may write (`RtPost`), nothing given to the runtime (`NoGift`), the
  live blocks and the hole as they were (`HoleKept`), and the value at the result.
- `MleEvalTaskSpec` stops only on an allocation failure (`SpecOrAlloc`).

No caller proof yet; C8 (the claims job, `EvalsJobSpec`) is to use it. `S` is the stack of the run that calls it.

`MleEvalPre.task`: `mle_eval`'s precondition on the dispatching thread gives this one.
-/

namespace ProverAsm.Contract.Commit.MleEvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim

@[expose] public section

/-- The read-only data `mle_eval` and its callees read when `fill_eq_table` does not dispatch: `.LCPI751_0`
(`mle_eval`), `.LCPI758_0`, `.LCPI758_1` and `.Lanon.94652743c5a109e45c8ff487e7f2c5e1.51`
(`fill_eq_doubling`), `.LCPI761_0` (`fold_ladder`); those tables of `oodTables`, with the same bytes. -/
def mleEvalTables : List (Label × List UInt8) :=
  [(".LCPI751_0", reduceShuffleBytes), (".LCPI758_0", layersShuffleBytes), (".LCPI758_1", reduceShuffleBytes),
    (".LCPI761_0", reduceShuffleBytes),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0)]

theorem mleEvalTables_sub {t : Label × List UInt8} (h : t ∈ mleEvalTables) : t ∈ oodTables := by
  simp only [mleEvalTables, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [oodTables]

section
variable [Kraken.Labels]

/-- The regions `mle_eval` only reads: the table, the point and the constants (`mleEvalTables`), those of no
byte dropped. -/
def mleEvalRo (m : MachineData) (tableLen pointLen : Nat) : List (BitVec 64 × Nat) :=
  ([(reg m .rsi, 8 * tableLen), (reg m .rcx, 24 * pointLen)] ++ tableRegions mleEvalTables).filter (0 < ·.2)

/-- **`mle_eval`'s entry state on any thread**, a pool's worker or the dispatcher, inside a dispatch or not: with
`S` bytes of stack, the direction flag clear and RSP `8` modulo `16`; the runtime at `σ`; the table's words
`table` at RSI, its length in RDX, `2^|point|` of them (else `mle_eval`'s `assert_eq!` panics); the point's
scalars `point` at RCX, its length in R8, at most `63`; the result's 24 bytes at RDI mapped; the read-only data
(`mleEvalTables`). The result, the table, the point and the constants are off the stack, none of the runtime's and
apart from its GOT slots, and the result is apart from the rest; the regions that are only read (`mleEvalRo`) may
share bytes. -/
def MleEvalTaskPre (rt : Runtime) (S : Nat) (σ : RtState) (table : List K) (point : List E)
    (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧
    KsAt m.dmem (reg m .rsi) table ∧ (reg m .rdx).toNat = table.length ∧ table.length = 2 ^ point.length ∧
    BytesAt m.dmem (reg m .rcx) (point.flatMap E.toBytes) ∧ (reg m .r8).toNat = point.length ∧
    point.length ≤ 63 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ TablesAt m S mleEvalTables ∧
    RegionsRo σ m S [(reg m .rdi, 24)] (mleEvalRo m table.length point.length)

/-- **`mle_eval`'s return on any thread**: the table's multilinear at the point (`mleValue`) at the result; memory
changed only in the result, the runtime's memory, the stack and where it was unmapped (`RtPost`); the runtime
given nothing (`NoGift`); the live blocks as they were (the buffers it allocates are freed); the direction flag
clear; the hole left alone (`HoleKept`). -/
def MleEvalTaskPost (rt : Runtime) (S : Nat) (σ : RtState) (table : List K) (point : List E)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    m'.df = false ∧ HoleKept m m' ∧ BytesAt m'.dmem (reg m .rdi) (mleValue table point).toBytes

/-- A region `mle_eval` only reads is the table, the point or a constant. -/
theorem mem_mleEvalRo {m : MachineData} {a b : Nat} {r : BitVec 64 × Nat} (h : r ∈ mleEvalRo m a b) :
    r = (reg m .rsi, 8 * a) ∨ r = (reg m .rcx, 24 * b) ∨ r ∈ tableRegions mleEvalTables := by
  have h' := (List.mem_filter.mp h).1
  simpa only [List.cons_append, List.nil_append, List.mem_cons] using h'

theorem mem_mleEvalRo_of {m : MachineData} {a b : Nat} {r : BitVec 64 × Nat}
    (h : r = (reg m .rsi, 8 * a) ∨ r = (reg m .rcx, 24 * b) ∨ r ∈ tableRegions mleEvalTables)
    (hpos : 0 < r.2) : r ∈ mleEvalRo m a b :=
  List.mem_filter.mpr ⟨by simpa only [List.cons_append, List.nil_append, List.mem_cons] using h,
    decide_eq_true hpos⟩

omit [Kraken.Labels] in
theorem apart_swap {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at h ⊢
  omega

/-- **`mle_eval`'s precondition on the dispatching thread gives the one on any thread**, on a table of
`2^|point|` words. -/
theorem MleEvalPre.task {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {table : List K} {point : List E} {m : MachineData}
    (h : MleEvalPre rt S σ T pool wp cell sc table point m) (hlen : table.length = 2 ^ point.length) :
    MleEvalTaskPre rt S σ table point m := by
  obtain ⟨hdf, hal, hrt, -, htab, hdx, hpt, hpl, hle, hmo, htabs, -, -, hrg, -⟩ := h
  obtain ⟨⟨hoff, hpw⟩, hts, hap⟩ := hrg
  have hpw3 : (mleRegions m table.length point.length).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp hpw).1
  have hrd := (List.pairwise_cons.mp hpw3).1
  have hin : ∀ r ∈ mleRegions m table.length point.length,
      r ∈ mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] :=
    fun r hr ↦ List.mem_append_left _ hr
  have hdi : (reg m .rdi, 24) ∈ mleRegions m table.length point.length := by simp [mleRegions]
  have hsi : (reg m .rsi, 8 * table.length) ∈ mleRegions m table.length point.length := by simp [mleRegions]
  have hcx : (reg m .rcx, 24 * point.length) ∈ mleRegions m table.length point.length := by simp [mleRegions]
  have hsub : ∀ r ∈ tableRegions mleEvalTables, r ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] := fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    exact List.mem_map.mpr ⟨t, mleEvalTables_sub ht, rfl⟩
  refine ⟨hdf, hal, hrt, htab, hdx, hlen, hpt, hpl, hle, hmo, fun t ht ↦ htabs t (mleEvalTables_sub ht),
    ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun t ht ↦ ?_, fun t ht r hr ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact hoff _ (hin _ hdi)
  · rcases mem_mleEvalRo ht with rfl | rfl | ht
    · exact hoff _ (hin _ hsi)
    · exact hoff _ (hin _ hcx)
    · exact hts _ (hsub _ ht)
  · obtain rfl := List.mem_singleton.mp hr
    rcases mem_mleEvalRo ht with rfl | rfl | ht
    · exact apart_swap (hrd (reg m .rsi, 8 * table.length) (by simp))
    · exact apart_swap (hrd (reg m .rcx, 24 * point.length) (by simp))
    · exact hap _ (hsub _ ht) _ (hin _ hdi)

end

/-- **`mle_eval`'s contract on any thread** (`MleEvalTaskPre`, `MleEvalTaskPost`), with `S` bytes of stack: the
table's multilinear at the point, or an allocation failure's entry. -/
def MleEvalTaskSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ table point, SpecOrAlloc (Kraken.label! mleEvalLabel) (MleEvalTaskPre rt S σ table point)
    (MleEvalTaskPost rt S σ table point)

end

end ProverAsm.Contract.Commit.MleEvalPar
