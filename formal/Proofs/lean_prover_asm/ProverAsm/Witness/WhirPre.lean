module

public import ProverAsm.Contract.Whir.X64
public import ProverAsm.Witness.Commit
public import ProverAsm.Heavy

/-!
# The opening's entry hypotheses hold together

One memory `dm` and entry states on which all the hypotheses on the entry state of
`open_batch_mixed_whir_stacked` (`Statement.Whir.X64.OpenPre`), `recursive_prover_with_prepared_basis`
(`Contract.Whir.RecPre`), level 0's rounds and the other fragments (`RoundsPre`, `ProjectPre`, `LiftPre`,
`InducePre`, `BasisPre`, `RingPre`), and `whir_lanes::fold_rows`'s (`FoldRowsPre`), hold, so none of them is
vacuous: `open_pre`, `rec_pre`, `rounds_pre`, `project_pre`, `lift_pre`, `induce_pre`, `basis_pre`, `ring_pre`,
`foldRows_pre` (no rows), `foldRows_pre_two` (two rows). The instance is the smallest stack the ladder admits
(`μ = 16`, `ρ = 1`): one lane of `2^10` zero words, no column or out-of-domain claim, the ring claim at
the default placement with 64 zero slices, the basis with no term.

The memory is the bytes of a list of apart regions in groups (`groups`), with `ProverAsm.Witness.Commit`'s
`storeAll`, runtime, pool and sponge, and its own labels (`labelsW`), which also place the read-only data
(`openTables` and the callees' `calleeTables`, aligned as `tableAlign` says), `grind`'s closure vtable and
`GLOBAL_PANIC_COUNT`; the callees' needs (`CalleesPre`) hold by `calleesPre_of`. The large buffers (the stack's
words, the NTT's table, the
tree's nodes) are stored as the specification's lists and never evaluated, only their lengths. The
regions' apartness is decided on their addresses and sizes alone (`layGroups`).
-/

@[expose] public section

namespace ProverAsm.Witness.WhirPre

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Transcript
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Witness.Commit (vtEnts vtLay vtEnts_len vtablesAt_ents vtablesAt_sub Ent storeAll LayOk holdsAt_storeAll mapped_of mapped_cell mapped_inRange
  usizeAt_of noWrap_of regionsApart_of rt sponge
  spongeBytes spongeBytes_state length_spongeBytes w z)
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)
open ProverAsm.Statement (TableAt TableDataAt BufAt TablesAt stackOf tableAlign ApartTables tableRegions RodataSafe)

set_option maxRecDepth 100000

/-! ## The labels -/

/-- The read-only data: the opening's and its callees'. -/
def allTables : List (Label × List UInt8) := openTables ++ calleeTables

/-- The read-only data's labels, in `allTables`' order. -/
def tableLabels : List Label := allTables.map (·.1)

/-- Table `i`. -/
def tbl (i : Nat) : Label × List UInt8 := allTables.getD i ("", [])

/-- The address of table `i`: `0x7000 + 0x100·i`. -/
def tableAddr (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x7000 + 0x100 * i)

/-- The vtables the opening and its callees read, besides `grind`'s. -/
def vtW : List (Label × Label) :=
  whirVtables ++ openVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables

/-- `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, `grind`'s closure vtable at `0x6100`,
`GLOBAL_PANIC_COUNT` at `0x6200`, `IN_TASK`'s `tls_index` at `0x6300` (`tlsW`), the vtables `vtW` from `0xE0000`,
`64` bytes apart, table `i` at `tableAddr i`, `WORKER_ID`'s `@DTPOFF` at `-0x400` (the block `tbW`, `0x6400`,
plus it is `WORKER_ID`'s word at `0x6000`), the others (`IN_TASK`'s `@DTPOFF` among them) at `0`; the GOT slot of the `j`-th of `runtimeSyms` at `0x6500 + 8 j`, holding `0x1000`, every runtime function's address; `SCRATCH`'s `tls_index` is `IN_TASK`'s and its `@DTPOFF` `0x30C00`. -/
instance labelsW : Kraken.Labels where
  label? l := some <| if l ∈ gotLabels then Int64.ofNat (0x6500 + 8 * gotLabels.idxOf l) else if l = topologyLabel then 0x2000 else if l = poolLabel then 0x3000
    else if l = Statement.TranscriptTier.grindVtableLabel then 0x6100
    else if l = Statement.TranscriptTier.panicCountLabel then 0x6200
    else if l = inTaskTlsIndexLabel ∨ l = scratchTlsIndexLabel then 0x6300
    else if l = scratchDtpoffLabel then 0x30C00
    else if l ∈ runtimeSyms then 0x1000
    else if l = workerIdDtpoffLabel then -0x400
    else if l ∈ vtW.map (·.1) then Int64.ofNat (0xE0000 + 0x40 * (vtW.map (·.1)).idxOf l)
    else if l ∈ tableLabels then Int64.ofNat (0x7000 + 0x100 * tableLabels.idxOf l) else 0

theorem addr_topology : addrOf topologyLabel = (0x2000 : BitVec 64) := by decide

theorem addr_pool : addrOf poolLabel = (0x3000 : BitVec 64) := by decide

/-! ## The instance -/

/-- One lane of `2^10` zero words. -/
def stackW : List K := List.replicate 1024 0

theorem stackW_len : stackW.length = 1024 := List.length_replicate

/-- The levels `Whir.ladder 16 1` gives. -/
def levels : List Whir.Level := [⟨6, 1, 223⟩, ⟨4, 4, 56⟩, ⟨4, 7, 30⟩]

theorem ladder_eq : Whir.ladder 16 1 = some levels := by decide

/-- The layout: `2^16` cells, one committed lane, `q_keccak` at the default placement. -/
def layout0 : Verifier.Layout :=
  { logMemory := 0, logBytecode := 0, bytecode := [], push := [], pull := [], count := [],
    placements := [], stackLog := 16, stackLanes := 1, tableLogHeights := [] }

/-- The model's terms with no claim and no ring, lanes of `2^10` words. -/
def terms0 : Model.Whir.StackOpen.Terms := ⟨10, 10, #[], [], [], [], #[]⟩

/-- The basis of those terms. -/
def basis0 : Model.Whir.StackOpen.InitialBasis := ⟨#[], terms0⟩

/-- The lane rounds over the stack and those terms, no round run. -/
def lr0 : Model.Whir.Induce.LaneRounds := ⟨stackW.toArray, 1024, 0, #[], #[], []⟩

/-! ## Addresses -/

abbrev aSc : BitVec 64 := 0x37000
abbrev line0 : BitVec 64 × Nat := (0x40, 0)
abbrev aPs : BitVec 64 := 0x60000
abbrev aStackVec : BitVec 64 := 0x70000
abbrev aData : BitVec 64 := 0x80000
abbrev aConfig : BitVec 64 := 0x90000
abbrev aRates : BitVec 64 := 0x91000
abbrev aFolds : BitVec 64 := 0x92000
abbrev aQueries : BitVec 64 := 0x93000
abbrev aRing : BitVec 64 := 0xA0000
abbrev aRingClaim : BitVec 64 := 0xA1000
abbrev aSlices : BitVec 64 := 0xA2000
abbrev aPoint : BitVec 64 := 0xA3000
abbrev aClaims : BitVec 64 := 0xA4000
abbrev aBasis : BitVec 64 := 0xB0000
abbrev aTarget : BitVec 64 := 0xB1000
abbrev aLanes : BitVec 64 := 0xC0000
abbrev aP : BitVec 64 := 0xC1000
abbrev aW : BitVec 64 := 0xC2000
/-- The fragments' results, a query, a `RingSwitchOpen`'s bytes. -/
abbrev aOut : BitVec 64 := 0xD0000
abbrev aWts : BitVec 64 := 0xD1000
abbrev aStates : BitVec 64 := 0xD3000
abbrev aQ : BitVec 64 := 0xD4000
abbrev aRB : BitVec 64 := 0xD5000
abbrev aStackBuf : BitVec 64 := 0x100000
abbrev aEv : BitVec 64 := 0x200000
abbrev aTb : BitVec 64 := 0x300000
abbrev aNodes : BitVec 64 := 0x400000
/-- The entry stacks: `open_batch_mixed_whir_stacked`'s and the recursive prover's,
RSP `8` mod `16`. -/
abbrev rspO : BitVec 64 := 0x1000008
abbrev rspR : BitVec 64 := 0x1100008
/-- The fragments' stack, RSP `0` mod `16`. -/
abbrev rspF : BitVec 64 := 0x1200000
/-- The thread's block of thread-local storage, `IN_TASK` at its offset `0`; the `tls_index`. -/
abbrev tbW : BitVec 64 := 0x6400
abbrev tlsW : BitVec 64 := 0x6300
/-- The stack the entries are given: `openStack 0`. -/
abbrev S0 : Nat := openStack 0

/-- The committed word. -/
def word0 : Word := committedWord 16 1 stackW

/-- The ring's 64 zero slices. -/
def slices0 : List E := List.replicate 64 0

/-! ## The memory -/

/-- An empty `Vec` at `a`, its dangling pointer `8`. -/
def emptyVec (a : BitVec 64) : List Ent := [(a, 8, w 0), (off a 8, 8, w 8), (off a 16, 8, w 0)]

/-- The `Terms` of `terms0` at `t`. -/
def termsEnts (t : BitVec 64) : List Ent :=
  emptyVec t ++ emptyVec (off t 24) ++ emptyVec (off t 48) ++ emptyVec (off t 72) ++ emptyVec (off t 96) ++
    [(off t 120, 8, w 10), (off t 128, 8, w 10)]


/-- The runtime's GOT slots: each holds its function's address, `0x1000`. -/
def gotBytes : List UInt8 := (List.replicate 13 (w 0x1000)).flatten

theorem length_gotBytes : gotBytes.length = 104 := by decide

/-- The regions, in groups. -/
def groups : List (List Ent) := [
  -- 0: `TOPOLOGY`, `POOL`, the pool, its worker and `WORKER_ID`, as `Witness.Commit`'s.
  [(0x2000, 8, w 1), (0x2000 + 8#64, 8, w 0), (0x2000 + 16#64, 4, z 4), (0x3000, 8, w 0x4000),
    (0x3000 + 8#64, 4, z 4), (0x4000, 640, z 576 ++ w 0x5000 ++ w 1 ++ z 48),
    (0x5000, 24, z 8 ++ [1, 0, 0, 0] ++ z 12), (0x6000, 8, w 0)],
  -- 1: the scratch's cell, its lines empty.
  [(aSc, 8, w 0), (off aSc 8, 8, w 0), (off aSc 16, 8, w 0x40), (off aSc 24, 8, w 0), (off aSc 32, 8, [0, 0, 0, 0, 0, 0, 0, 0])],
  -- 2: the `ProverState`: the sponge, an empty proof (dangling `1`), no opening (dangling `8`).
  [(aPs, 240, spongeBytes), (off aPs 240, 8, w 0), (off (off aPs 240) 8, 8, w 1),
    (off (off aPs 240) 16, 8, w 0), (off aPs 264, 8, w 0), (off aPs 272, 8, w 8), (off aPs 280, 8, w 0)],
  -- 3: the stack's `Vec`.
  [(aStackVec, 8, w 1024), (off aStackVec 8, 8, w aStackBuf.toNat), (off aStackVec 16, 8, w 1024)],
  -- 4: the `ProverData`: the `Nothing` codeword of one lane, the table of `standard(11)`, the tree.
  [(aData, 8, w 2), (off aData 8, 8, w 11), (off aData 16, 8, w 8), (off aData 24, 8, w 1),
    (off aData 32, 8, w 1), (off aData 40, 8, w 0), (off aData 48, 8, w 1),
    (off aData 72, 8, w 66), (off (off aData 72) 8, 8, w aEv.toNat), (off (off aData 72) 16, 8, w 66),
    (off (off aData 72) 24, 8, w 11), (off (off (off aData 72) 24) 8, 8, w aTb.toNat),
    (off (off (off aData 72) 24) 16, 8, w 11),
    (off aData 120, 8, w 4095), (off (off aData 120) 8, 8, w aNodes.toNat), (off (off aData 120) 16, 8, w 4095),
    (off (off aData 120) 24, 8, w 0), (off (off aData 120) 32, 8, w 2048), (off aData 160, 8, w 8)],
  -- 5: the `WhirConfig`.
  [(aConfig, 8, w 3), (off aConfig 8, 8, w aRates.toNat), (off aConfig 16, 8, w 3), (off aConfig 24, 8, w 3),
    (off (off aConfig 24) 8, 8, w aFolds.toNat), (off (off aConfig 24) 16, 8, w 3),
    (off aConfig 48, 8, w aQueries.toNat), (off aConfig 56, 8, w 3)],
  -- 6: its rate exponents, folds and query counts.
  [(off aRates (8 * 0), 8, w 1), (off aRates (8 * 1), 8, w 4), (off aRates (8 * 2), 8, w 7),
    (off aFolds (8 * 0), 8, w 6), (off aFolds (8 * 1), 8, w 4), (off aFolds (8 * 2), 8, w 4),
    (off aQueries (8 * 0), 8, w 223), (off aQueries (8 * 1), 8, w 56), (off aQueries (8 * 2), 8, w 30)],
  -- 7: the `RingSwitchOpen` of one claim at offset `0`, and the claim: an empty point, 64 slices.
  [(aRing, 8, w 1), (off aRing 8, 8, w aRingClaim.toNat), (off aRing 16, 8, w 1), (off aRing 24, 8, w 0),
    (aRingClaim, 8, w 0), (off aRingClaim 8, 8, w aPoint.toNat), (off aRingClaim 16, 8, w 0),
    (off aRingClaim 24, 8, w 64), (off (off aRingClaim 24) 8, 8, w aSlices.toNat),
    (off (off aRingClaim 24) 16, 8, w 64)],
  -- 8: the slices.
  [(aSlices, 1536, slices0.flatMap E.toBytes)],
  -- 9: the basis's `a`, and the target `0`.
  emptyVec aBasis ++ [(aTarget, 24, (0 : E).toBytes)],
  -- 10: the lane rounds (but their terms), and the results' bytes.
  [(aLanes, 8, w 1024), (off aLanes 8, 8, w aStackBuf.toNat), (off aLanes 16, 8, w 1024)] ++
    emptyVec (off aLanes 160) ++ emptyVec (off aLanes 184) ++ emptyVec (off aLanes 208) ++
    [(off aLanes 232, 8, w 1024), (off aLanes 240, 8, w 0), (aP, 24, z 24), (aW, 24, z 24)],
  -- 11: the stacks and their stack words: the claims' count `0` and the `RingSwitchOpen`; the
  -- `ProverState`.
  [(rspO - BitVec.ofNat 64 S0, S0 + 8, z (S0 + 8)), (off rspO 8, 16, w 0 ++ w aRing.toNat),
    (rspR - BitVec.ofNat 64 S0, S0 + 8, z (S0 + 8)), (off rspR 8, 8, w aPs.toNat),
    (rspF - BitVec.ofNat 64 S0, S0 + 8, z (S0 + 8))],
  -- 12: the large buffers: the stack's words, the NTT's evaluations and tables, the tree's nodes.
  [(aStackBuf, 8192, stackW.flatMap K.toBytes), (aEv, 528, (nttEvals 11).flatMap K.toBytes),
    (aTb, 67584, (nttTables 11).flatMap K.toBytes),
    (aNodes, 131040, (cutNodes 11 (cutOf 11) word0).flatMap digestBytes)],
  -- 13, 14: the terms of the basis and of the lane rounds.
  termsEnts (off aBasis 24),
  termsEnts (off aLanes 24),
  -- 15: the read-only data.
  (List.range 113).map fun i ↦ (tableAddr i, (tbl i).2.length, (tbl i).2),
  -- 16: `grind`'s closure vtable (its `call` slot `0`, the closure's label), `GLOBAL_PANIC_COUNT`,
  -- the `tls_index` (offset `0`), `IN_TASK`, the runtime's 13 GOT slots; the other vtables' `call` slots.
  [(0x6100, 48, z 48), (0x6200, 8, z 8), (tlsW, 16, z 16), (tbW, 1, [0]), (0x6500, 104, gotBytes)] ++
    vtEnts 0xE0000 vtW,
  -- 17: the fragments' results, a query `0`, a `RingSwitchOpen`'s 32 bytes, its offset `0`.
  [(aOut, 248, z 248), (aWts, 4608, z 4608), (aStates, 24, z 24), (aQ, 8, w 0), (aRB, 24, z 24),
    (off aRB 24, 8, w 0)]]

/-- An empty `Vec`'s regions. -/
def emptyLay (a : BitVec 64) : List (BitVec 64 × Nat) := [(a, 8), (off a 8, 8), (off a 16, 8)]

/-- The `Terms`' regions. -/
def termsLay (t : BitVec 64) : List (BitVec 64 × Nat) :=
  emptyLay t ++ emptyLay (off t 24) ++ emptyLay (off t 48) ++ emptyLay (off t 72) ++ emptyLay (off t 96) ++
    [(off t 120, 8), (off t 128, 8)]

/-- The regions' addresses and byte counts, group by group. -/
def layGroups : List (List (BitVec 64 × Nat)) := [
  [(0x2000, 8), (0x2000 + 8#64, 8), (0x2000 + 16#64, 4), (0x3000, 8), (0x3000 + 8#64, 4), (0x4000, 640),
    (0x5000, 24), (0x6000, 8)],
  [(aSc, 8), (off aSc 8, 8), (off aSc 16, 8), (off aSc 24, 8), (off aSc 32, 8)],
  [(aPs, 240), (off aPs 240, 8), (off (off aPs 240) 8, 8), (off (off aPs 240) 16, 8), (off aPs 264, 8),
    (off aPs 272, 8), (off aPs 280, 8)],
  [(aStackVec, 8), (off aStackVec 8, 8), (off aStackVec 16, 8)],
  [(aData, 8), (off aData 8, 8), (off aData 16, 8), (off aData 24, 8), (off aData 32, 8), (off aData 40, 8),
    (off aData 48, 8), (off aData 72, 8), (off (off aData 72) 8, 8), (off (off aData 72) 16, 8),
    (off (off aData 72) 24, 8), (off (off (off aData 72) 24) 8, 8), (off (off (off aData 72) 24) 16, 8),
    (off aData 120, 8), (off (off aData 120) 8, 8), (off (off aData 120) 16, 8), (off (off aData 120) 24, 8),
    (off (off aData 120) 32, 8), (off aData 160, 8)],
  [(aConfig, 8), (off aConfig 8, 8), (off aConfig 16, 8), (off aConfig 24, 8), (off (off aConfig 24) 8, 8),
    (off (off aConfig 24) 16, 8), (off aConfig 48, 8), (off aConfig 56, 8)],
  [(off aRates (8 * 0), 8), (off aRates (8 * 1), 8), (off aRates (8 * 2), 8), (off aFolds (8 * 0), 8),
    (off aFolds (8 * 1), 8), (off aFolds (8 * 2), 8), (off aQueries (8 * 0), 8), (off aQueries (8 * 1), 8),
    (off aQueries (8 * 2), 8)],
  [(aRing, 8), (off aRing 8, 8), (off aRing 16, 8), (off aRing 24, 8), (aRingClaim, 8), (off aRingClaim 8, 8),
    (off aRingClaim 16, 8), (off aRingClaim 24, 8), (off (off aRingClaim 24) 8, 8),
    (off (off aRingClaim 24) 16, 8)],
  [(aSlices, 1536)],
  emptyLay aBasis ++ [(aTarget, 24)],
  [(aLanes, 8), (off aLanes 8, 8), (off aLanes 16, 8)] ++ emptyLay (off aLanes 160) ++
    emptyLay (off aLanes 184) ++ emptyLay (off aLanes 208) ++
    [(off aLanes 232, 8), (off aLanes 240, 8), (aP, 24), (aW, 24)],
  [(rspO - BitVec.ofNat 64 S0, S0 + 8), (off rspO 8, 16), (rspR - BitVec.ofNat 64 S0, S0 + 8), (off rspR 8, 8),
    (rspF - BitVec.ofNat 64 S0, S0 + 8)],
  [(aStackBuf, 8192), (aEv, 528), (aTb, 67584), (aNodes, 131040)],
  termsLay (off aBasis 24),
  termsLay (off aLanes 24),
  (List.range 113).map fun i ↦ (tableAddr i, (tbl i).2.length),
  [(0x6100, 48), (0x6200, 8), (tlsW, 16), (tbW, 1), (0x6500, 104)] ++ vtLay 0xE0000 vtW.length,
  [(aOut, 248), (aWts, 4608), (aStates, 24), (aQ, 8), (aRB, 24), (off aRB 24, 8)]]

/-- The regions. -/
def ents : List Ent := groups.flatten

theorem nttEvals_len : (nttEvals 11).length = 66 := by decide

theorem cutNodes_len : (cutNodes 11 (cutOf 11) word0).length = 4095 := by decide

theorem length_flatMap_E : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_E xs, List.length_cons]
    simp only [E.toBytes, K.toBytes, List.length_append, NativeRustc.length_wordBytes]
    omega

theorem length_flatMap_digest : ∀ xs : List Digest256, (xs.flatMap digestBytes).length = 32 * xs.length
  | [] => rfl
  | x :: xs => by
    have : ∀ l : List UInt64, (l.flatMap wordBytes).length = 8 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons y l ih => rw [List.flatMap_cons, List.length_append, ih, NativeRustc.length_wordBytes,
          List.length_cons]; omega
    rw [List.flatMap_cons, List.length_append, length_flatMap_digest xs, List.length_cons, digestBytes, this,
      Vector.length_toList]
    omega

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by
  intro e he
  obtain ⟨g, hg, he⟩ := List.mem_flatten.mp he
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp he
    rfl
  all_goals
    simp only [emptyVec, termsEnts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    repeat' rcases he with rfl | he
  all_goals try exact vtEnts_len _ _ _ ‹_›
  all_goals simp only [NativeRustc.length_wordBytes, length_flatMap_toBytes, length_flatMap_E,
    length_flatMap_digest, length_nttTables, nttEvals_len, cutNodes_len, length_spongeBytes, length_gotBytes, stackW_len, slices0,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, E.toBytes, K.toBytes]

theorem lay_eq : groups.map (·.map fun e ↦ (e.1, e.2.1)) = layGroups := rfl

theorem layOk' : LayOk layGroups.flatten := by decide +kernel

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by
  rw [ents, List.map_flatten, lay_eq]; exact layOk'

/-- The memory. -/
def dm : DataMem := storeAll {} ents

/-- An entry of group `k` holds its bytes. -/
theorem hold_mem (k : Nat) (hk : k < groups.length) (e : Ent) (he : e ∈ groups[k]) : HoldsAt dm e.1 e.2.2 :=
  holdsAt_storeAll ents {} ents_len layOk _ (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, he⟩)

/-- Entry `i` of group `k` holds its bytes. -/
theorem hold (k : Nat) (hk : k < groups.length) (i : Nat) (hi : i < groups[k].length) :
    HoldsAt dm groups[k][i].1 groups[k][i].2.2 :=
  hold_mem k hk _ (List.getElem_mem hi)

/-- The number in the first `n` bytes of entry `i` of group `k`. -/
theorem wordOf_hold (k : Nat) (hk : k < groups.length) (i : Nat) (hi : i < groups[k].length) {n : Nat}
    (hn : n ≤ groups[k][i].2.2.length) :
    wordOf dm groups[k][i].1 n = ((List.range n).map fun j ↦ (groups[k][i].2.2.getD j 0).toNat * 256 ^ j).sum :=
  ProverAsm.Witness.Commit.wordOf_base (hold k hk i hi) n hn

/-- A `usize` from a holding. -/
theorem usz_of {a b : BitVec 64} {bs : List UInt8} {n : Nat} (h : HoldsAt dm a bs) (ha : a = b)
    (hb : bs = w n) (hn : n < 2 ^ 64) : UsizeAt dm b n :=
  by subst ha hb; exact usizeAt_of h hn

/-- A `usize` entry. -/
theorem usz (k : Nat) (hk : k < groups.length) (i : Nat) (hi : i < groups[k].length) {a : BitVec 64} {n : Nat}
    (ha : groups[k][i].1 = a) (hb : groups[k][i].2.2 = w n) (hn : n < 2 ^ 64) : UsizeAt dm a n :=
  usz_of (hold k hk i hi) ha hb hn

/-- A `Vec` header of three `usize`s. -/
theorem vecAt_of {a ptr : BitVec 64} {cap len : Nat} (h0 : UsizeAt dm a cap) (h1 : UsizeAt dm (off a 8) ptr.toNat)
    (h2 : UsizeAt dm (off a 16) len) (hl : len ≤ cap) (hc : cap < 2 ^ 63) (hp : ptr ≠ 0)
    (ha : ptr.toNat % 8 = 0) : VecAt dm a ptr len :=
  ⟨cap, h0, h1, h2, hl, hc, hp, ha⟩

/-- An empty `Vec` of anything, its dangling pointer `8`. -/
theorem emptyVecOf {α : Type} {a : BitVec 64} (size align : Nat) (elem : BitVec 64 → α → Prop)
    (h0 : UsizeAt dm a 0) (h1 : UsizeAt dm (off a 8) (8 : BitVec 64).toNat) (h2 : UsizeAt dm (off a 16) 0)
    (ha : 8 % align = 0) : VecOfAt dm a 8 size align elem [] :=
  ⟨⟨0, h0, le_refl _, by decide⟩, h1, h2, by decide, ha, noWrap_of (by simp), fun _ h ↦ absurd h (by simp)⟩

/-- A table at its label, held at its address. -/
theorem tableAt_of {m : MachineData} (hd : m.dmem = dm) {n : Nat} {t : Label × List UInt8}
    {a : BitVec 64} (h : HoldsAt dm a t.2) (ha : (Kraken.label! t.1).toBitVec = a)
    (hw : a.toNat + t.2.length ≤ 2 ^ 64) (hs : a.toNat + t.2.length ≤ (stackOf m n).toNat)
    (hal : a.toNat % tableAlign t.1 = 0) : TableAt m n t := by
  unfold TableAt TableDataAt BufAt
  rw [hd, ha]
  exact ⟨⟨h, hal⟩, mapped_of h _ le_rfl, hw, Or.inl hs⟩

/-- The `Terms` of `terms0` at `t`, held. -/
theorem termsAt_of (t : BitVec 64) (h : ∀ e ∈ termsEnts t, HoldsAt dm e.1 e.2.2) :
    ProverAsm.Contract.Whir.TermsAt dm t terms0 := by
  have u : ∀ i (hi : i < (termsEnts t).length) {a : BitVec 64} {n : Nat}, ((termsEnts t)[i]).1 = a →
      ((termsEnts t)[i]).2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz_of (h _ (List.getElem_mem hi)) ha hb hn
  exact ⟨⟨8, emptyVecOf 24 8 _ (u 0 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (u 1 (by simp [termsEnts, emptyVec]) rfl rfl (by decide)) (u 2 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (by decide)⟩,
    ⟨8, emptyVecOf 16 8 _ (u 3 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (u 4 (by simp [termsEnts, emptyVec]) rfl rfl (by decide)) (u 5 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (by decide)⟩,
    ⟨8, emptyVecOf 120 8 _ (u 6 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (u 7 (by simp [termsEnts, emptyVec]) rfl rfl (by decide)) (u 8 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (by decide)⟩,
    ⟨8, emptyVecOf 120 8 _ (u 9 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (u 10 (by simp [termsEnts, emptyVec]) rfl rfl (by decide)) (u 11 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (by decide)⟩,
    ⟨8, emptyVecOf 1 1 _ (u 12 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (u 13 (by simp [termsEnts, emptyVec]) rfl rfl (by decide)) (u 14 (by simp [termsEnts, emptyVec]) rfl rfl (by decide))
      (by decide)⟩,
    u 15 (by simp [termsEnts, emptyVec]) rfl rfl (by decide), u 16 (by simp [termsEnts, emptyVec]) rfl rfl (by decide)⟩

/-! ## The shared facts -/

/-- The runtime state: it owns nothing; the stack's and the `ProverData`'s buffers are live. -/
def owned0 : List (BitVec 64 × Nat) := [(aStackBuf, 8192), (aEv, 528), (aTb, 67584), (aNodes, 131040)]

/-- The live blocks: the stack's, the `ProverData`'s and the basis's buffers, the `Pool` at `0x4000` and its workers' array at
`0x5000`. -/
def σ0 : RtState := ⟨fun _ ↦ False, owned0 ++ [(0x4000, 640), (0x5000, 24)], ProverAsm.Runtime.Witness.oneTls tbW, fun _ ↦ 0, fun _ ↦ 0⟩

/-- A runtime whose invariant fixes only the threads' blocks: the one thread's at `tbW`. -/
abbrev rt : Runtime.Runtime := ProverAsm.Runtime.Witness.oneRuntime tbW

/-- The one worker's scratch: its `SCRATCH` at `aSc`, `tbW` plus its `@DTPOFF`, no line. -/
abbrev scW : Scratches := ⟨fun _ ↦ tbW, 0x30C00, fun _ ↦ line0⟩

/-- Entry `i` of group `1`, the scratch's cell, holds the number `v` in its first `n` bytes. -/
theorem scratchWord (i : Nat) (hi : i < groups[1].length) (n v : Nat) (hn : n ≤ groups[1][i].2.2.length)
    (hv : ((List.range n).map fun j ↦ (groups[1][i].2.2.getD j 0).toNat * 256 ^ j).sum = v) :
    WordAt dm groups[1][i].1 n v :=
  ⟨mapped_of (hold 1 (by decide) i hi) n hn, (wordOf_hold 1 (by decide) i hi hn).trans hv⟩

/-- Entry `i` of group `1`, the scratch's cell, holds a whole 8-byte word. -/
theorem scratchMapped (i : Nat) (hi : i < groups[1].length) (hn : 8 ≤ groups[1][i].2.2.length) :
    Mapped dm groups[1][i].1 8 :=
  mapped_of (hold 1 (by decide) i hi) 8 hn

theorem scratchAt0 : Runtime.ScratchAt dm (scratchCell tbW 0x30C00) line0 :=
  ⟨scratchWord 0 (by decide) 8 0 (by decide) (by decide), scratchWord 1 (by decide) 8 0 (by decide) (by decide),
    scratchWord 2 (by decide) 8 0x40 (by decide) (by decide),
    ⟨0, scratchWord 3 (by decide) 8 0 (by decide) (by decide), le_refl _⟩,
    ⟨0, scratchWord 4 (by decide) 1 0 (by decide) (by decide), Or.inl rfl⟩, by decide,
    noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mapped_cell fun k hk ↦ by
      interval_cases k
      · exact scratchMapped 0 (by decide) (by decide)
      · exact scratchMapped 1 (by decide) (by decide)
      · exact scratchMapped 2 (by decide) (by decide)
      · exact scratchMapped 3 (by decide) (by decide)
      · exact scratchMapped 4 (by decide) (by decide),
    noWrap_of (by decide)⟩

/-- The one worker's scratch. -/
theorem tlsScratch : TlsScratch σ0 1 scW.tbs scW.off scW.lines dm := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨scratchAt0, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij,
    fun _ _ ↦ ⟨fun h ↦ h,
      fun h ↦ absurd h (Nat.not_lt_zero _)⟩, rfl,
    ProverAsm.Witness.Commit.tls_word (c := scratchCell tbW 0x30C00) (cell := 0x6000) (by decide +kernel) rfl (fun _ h ↦ h)
      (mapped_of (hold 0 (by decide) 7 (by decide)) 8 (by decide))
      (fun p h1 h2 ↦ regionsApart_of [(0x6000, 8)] [(scratchCell tbW 0x30C00, scratchCellBytes)] (by decide) p
        ⟨_, List.mem_singleton_self _, h1⟩ ⟨_, List.mem_singleton_self _, h2⟩)
      fun p hp b hb h ↦ regionsApart_of [(scratchCell tbW 0x30C00, scratchCellBytes), (0x6000, 8)] σ0.live (by decide) p
        (hp.elim (fun h ↦ ⟨_, List.mem_cons_self .., h⟩) fun h ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩)
        ⟨b, hb, h⟩⟩

theorem poolReady : PoolReady σ0 1 0x4000 0x5000 0x6000 scW dm := by
  have hw : ∀ i (hi : i < groups[0].length) n (hn : n ≤ groups[0][i].2.2.length), Mapped dm groups[0][i].1 n :=
    fun i hi n hn ↦ mapped_of (hold 0 (by decide) i hi) n hn
  refine ⟨⟨⟨1, 0, ?_, ?_, ?_, rfl, le_refl _⟩, fun h ↦ absurd h (by decide),
    ⟨hw 7 (by decide) 8 (by decide),
    (wordOf_hold 0 (by decide) 7 (by decide) (by decide)).trans (by decide)⟩, tlsScratch, by decide,
    by unfold NoWrap; decide, fun h ↦ absurd h (by decide), ?_, ?_⟩,
    ProverAsm.Witness.Commit.cellsGot_one (g := 0x6500) (cell := 0x6000) (c := scratchCell tbW 0x30C00) (by decide +kernel) rfl (by decide +kernel)
      (by decide) (by decide) (by decide) (.inl (by decide)), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  · rw [addr_topology]
    exact ⟨hw 0 (by decide) 8 (by decide), (wordOf_hold 0 (by decide) 0 (by decide) (by decide)).trans (by decide)⟩
  · rw [addr_topology]
    exact ⟨hw 1 (by decide) 8 (by decide), (wordOf_hold 0 (by decide) 1 (by decide) (by decide)).trans (by decide)⟩
  · rw [addr_topology]
    exact ⟨hw 2 (by decide) 4 (by decide), (wordOf_hold 0 (by decide) 2 (by decide) (by decide)).trans (by decide)⟩
  · rw [addr_pool]
    intro i hi
    by_cases h8 : i < 8
    · exact hw 3 (by decide) 8 (by decide) i h8
    · have := (show Mapped dm 0x3008 4 from hw 4 (by decide) 4 (by decide)) (i - 8)
        (by unfold poolStaticBytes at hi; omega)
      rwa [show (0x3008 : BitVec 64) + BitVec.ofNat 64 (i - 8) = 0x3000 + BitVec.ofNat 64 i by bv_omega] at this
  · rw [NoPanic, show addrOf globalPanicCountLabel = (0x6200 : BitVec 64) by decide]
    exact ⟨mapped_of (hold 16 (by decide) 1 (by decide)) 8 (by decide),
      (wordOf_hold 16 (by decide) 1 (by decide) (by decide)).trans (by decide)⟩

theorem scratchPre (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ scW.regions 1, ∀ r' ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
      (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)) : ScratchPre 1 scW rs :=
  regionsApart_of _ _ h

theorem regions_of (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat))
    (h1 : ∀ r ∈ rs, ProverAsm.Witness.Commit.OffStackD m S r.1 r.2)
    (h2 : rs.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
    (h3 : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 0x6500 ∨ 0x6568 ≤ r.1.toNat) :
    Regions σ0 m S rs :=
  ⟨fun r hr ↦ ⟨h1 r hr, fun _ _ h ↦ h, ProverAsm.Witness.Commit.gotApart_at (g := 0x6500) (by decide +kernel)
    (h1 r hr).1 (by decide) (h3 r hr).symm⟩, h2⟩

/-- A block of the `n` bytes of an entry of group `k` is mapped. -/
theorem mapped_ent (k : Nat) (hk : k < groups.length) (i : Nat) (hi : i < groups[k].length) :
    Mapped dm groups[k][i].1 groups[k][i].2.1 :=
  mapped_of (hold k hk i hi) _
    (ents_len _ (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, List.getElem_mem hi⟩)).ge

theorem gotSlots : GotSlots σ0 dm :=
  ProverAsm.Witness.Commit.gotSlots_at (g := 0x6500) (v := 0x1000) (by decide +kernel) (by decide +kernel)
    (ProverAsm.Witness.Commit.gotWords_of
      (hold 16 (by decide) 4 (by decide) : HoldsAt dm (BitVec.ofNat 64 0x6500) gotBytes) (by decide)
      (by decide +kernel))
    (by decide) (fun _ h ↦ h) (by decide)

theorem rtPre (m : MachineData) (hd : m.dmem = dm) (hg : GotOffStack m S0) (hs : StackOk m S0) :
    RtPre rt S0 σ0 m := by
  refine ⟨hs, ProverAsm.Runtime.Witness.one_inv, ⟨fun _ _ _ _ h ↦ h, by simp only [LiveDisjoint, σ0, owned0, Apart]; decide, ?_⟩,
    fun _ _ h ↦ h, hd ▸ gotSlots, hg⟩
  intro b hb
  rw [hd]
  simp only [σ0, owned0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨mapped_ent 12 (by decide) 0 (by decide), noWrap_of (by decide), by decide⟩,
    ⟨mapped_ent 12 (by decide) 1 (by decide), noWrap_of (by decide), by decide⟩,
    ⟨mapped_ent 12 (by decide) 2 (by decide), noWrap_of (by decide), by decide⟩,
    ⟨mapped_ent 12 (by decide) 3 (by decide), noWrap_of (by decide), by decide⟩,
    ⟨mapped_ent 0 (by decide) 5 (by decide), noWrap_of (by decide), by decide⟩,
    ⟨mapped_ent 0 (by decide) 6 (by decide), noWrap_of (by decide), by decide⟩]

theorem psAt : ProverStateAt dm aPs sponge [] [] ⟨(1, 0), (8, 0), []⟩ :=
  ⟨⟨spongeBytes, spongeBytes_state, hold 2 (by decide) 0 (by decide)⟩,
    ⟨usz 2 (by decide) 1 (by decide) rfl rfl (by decide), usz 2 (by decide) 2 (by decide) rfl rfl (by decide),
      usz 2 (by decide) 3 (by decide) rfl rfl (by decide), le_refl _, by decide, by decide, noWrap_of (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    usz 2 (by decide) 4 (by decide) rfl rfl (by decide), usz 2 (by decide) 5 (by decide) rfl rfl (by decide),
    usz 2 (by decide) 6 (by decide) rfl rfl (by decide), le_refl _, by decide, by decide, by decide,
    noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem stackVecAt : VecKAt dm aStackVec aStackBuf stackW :=
  ⟨vecAt_of (usz 3 (by decide) 0 (by decide) rfl rfl (by decide)) (usz 3 (by decide) 1 (by decide) rfl rfl (by decide))
      (usz 3 (by decide) 2 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
    noWrap_of (by decide), hold 12 (by decide) 0 (by decide)⟩

theorem dataAt : ProverDataAt dm aData ⟨aEv, aTb, aNodes⟩ 16 1 stackW := by
  have u : ∀ i (hi : i < groups[4].length) {a : BitVec 64} {n : Nat}, groups[4][i].1 = a →
      groups[4][i].2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz 4 (by decide) i hi ha hb hn
  refine ⟨⟨u 1 (by decide) rfl rfl (by decide), u 2 (by decide) rfl (by decide) (by decide),
      u 3 (by decide) rfl rfl (by decide), 1, 0, u 4 (by decide) rfl rfl (by decide),
      u 5 (by decide) rfl rfl (by decide), le_refl _, by decide,
      Or.inr (Or.inr ⟨u 0 (by decide) rfl rfl (by decide),
        1, u 6 (by decide) rfl rfl (by decide), fun t ↦ by rw [stackW_len]⟩)⟩,
    ⟨⟨vecAt_of (u 7 (by decide) rfl rfl (by decide)) (u 8 (by decide) rfl rfl (by decide))
        (u 9 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
        noWrap_of (by decide), hold 12 (by decide) 1 (by decide)⟩,
      vecAt_of (u 10 (by decide) rfl rfl (by decide)) (u 11 (by decide) rfl rfl (by decide))
        (u 12 (by decide) rfl rfl (by decide)) (le_refl _) (by decide) (by decide) (by decide),
      noWrap_of (by rw [length_nttTables]; decide), hold 12 (by decide) 2 (by decide)⟩,
    ⟨vecAt_of (u 13 (by decide) rfl rfl (by decide)) (u 14 (by decide) rfl rfl (by decide))
        (u 15 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      ⟨noWrap_of (by decide), hold 12 (by decide) 3 (by decide)⟩,
      u 16 (by decide) rfl (by decide) (by decide), u 17 (by decide) rfl rfl (by decide)⟩,
    u 18 (by decide) rfl (by decide) (by decide)⟩

theorem configAt : WhirConfigAt dm aConfig ⟨aRates, aFolds, aQueries⟩ levels := by
  have u : ∀ i (hi : i < groups[5].length) {a : BitVec 64} {n : Nat}, groups[5][i].1 = a →
      groups[5][i].2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz 5 (by decide) i hi ha hb hn
  have v : ∀ i (hi : i < groups[6].length) {a : BitVec 64} {n : Nat}, groups[6][i].1 = a →
      groups[6][i].2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz 6 (by decide) i hi ha hb hn
  refine ⟨⟨vecAt_of (u 0 (by decide) rfl rfl (by decide)) (u 1 (by decide) rfl rfl (by decide))
      (u 2 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      noWrap_of (by decide), fun i h ↦ ?_⟩,
    ⟨vecAt_of (u 3 (by decide) rfl rfl (by decide)) (u 4 (by decide) rfl rfl (by decide))
      (u 5 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      noWrap_of (by decide), fun i h ↦ ?_⟩,
    u 6 (by decide) rfl rfl (by decide), u 7 (by decide) rfl (by decide) (by decide), by decide, by decide,
    noWrap_of (by decide), fun i h ↦ ?_⟩
  all_goals
    simp only [levels, List.length_map, List.length_cons, List.length_nil] at h
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      first
      | exact v 0 (by decide) rfl rfl (by decide +revert)
      | exact v 1 (by decide) rfl rfl (by decide +revert)
      | exact v 2 (by decide) rfl rfl (by decide +revert)
      | exact v 3 (by decide) rfl rfl (by decide +revert)
      | exact v 4 (by decide) rfl rfl (by decide +revert)
      | exact v 5 (by decide) rfl rfl (by decide +revert)
      | exact v 6 (by decide) rfl rfl (by decide +revert)
      | exact v 7 (by decide) rfl rfl (by decide +revert)
      | exact v 8 (by decide) rfl rfl (by decide +revert)

theorem ringAt : RingOpenAt dm aRing ⟨aRingClaim, aPoint, aSlices⟩ (ringBlock 16 layout0) [] slices0 := by
  have u : ∀ i (hi : i < groups[7].length) {a : BitVec 64} {n : Nat}, groups[7][i].1 = a →
      groups[7][i].2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz 7 (by decide) i hi ha hb hn
  exact ⟨vecAt_of (u 0 (by decide) rfl rfl (by decide)) (u 1 (by decide) rfl rfl (by decide))
      (u 2 (by decide) rfl rfl (by decide)) (le_refl _) (by decide) (by decide) (by decide),
    u 3 (by decide) rfl (by decide) (by decide),
    ⟨vecAt_of (u 4 (by decide) rfl rfl (by decide)) (u 5 (by decide) rfl rfl (by decide))
      (u 6 (by decide) rfl (by decide) (by decide)) (le_refl _) (by decide) (by decide) (by decide),
      noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨vecAt_of (u 7 (by decide) rfl rfl (by decide)) (u 8 (by decide) rfl rfl (by decide))
      (u 9 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      noWrap_of (by decide), hold 8 (by decide) 0 (by decide)⟩⟩

/-! ## `open_batch_mixed_whir_stacked` -/

/-- The arguments. -/
def oa : OpenArgs where
  ps := aPs
  sponge := sponge
  proof := []
  openings := []
  psBufs := ⟨(1, 0), (8, 0), []⟩
  μ := 16
  ρ := 1
  levels := levels
  stackVec := aStackVec
  stackBuf := aStackBuf
  stack := stackW
  data := aData
  dataBufs := ⟨aEv, aTb, aNodes⟩
  config := aConfig
  configBufs := ⟨aRates, aFolds, aQueries⟩
  claims := aClaims
  claimPtrs := []
  rest := []
  ring := aRing
  ringBufs := ⟨aRingClaim, aPoint, aSlices⟩
  layout := layout0
  point := []
  slices := slices0
  owned := owned0

/-- The entry state. -/
def mO : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspO, rdi := UInt64.ofBitVec aPs, rsi := 16,
              rdx := UInt64.ofBitVec aStackVec, rcx := UInt64.ofBitVec aData, r8 := UInt64.ofBitVec aConfig,
              r9 := UInt64.ofBitVec aClaims },
    dmem := dm }

theorem stackOkO : StackOk mO S0 :=
  ⟨by decide, by decide, mapped_of (hold 11 (by decide) 0 (by decide)) (S0 + 8) (by decide)⟩

theorem taken_eq : oa.taken dm = owned0 := by
  have h1 : wordOf dm oa.stackVec 8 = 1024 := (wordOf_hold 3 (by decide) 0 (by decide) (by decide)).trans (by decide)
  have h2 : wordOf dm (off oa.data 72) 8 = 66 := (wordOf_hold 4 (by decide) 7 (by decide) (by decide)).trans (by decide)
  have h3 : wordOf dm (off oa.data 96) 8 = 11 :=
    (wordOf_hold 4 (by decide) 10 (by decide) (by decide)).trans (by decide)
  have h4 : wordOf dm (off oa.data 120) 8 = 4095 :=
    (wordOf_hold 4 (by decide) 13 (by decide) (by decide)).trans (by decide)
  have h5 : wordOf dm oa.data 8 = 2 := (wordOf_hold 4 (by decide) 0 (by decide) (by decide)).trans (by decide)
  unfold OpenArgs.taken
  rw [h1, h2, h3, h4, h5]
  decide

/-! ## The callees' needs -/

theorem allTables_len : allTables.length = 113 := rfl

/-- Table `i` is held at its address. -/
theorem hold_table (i : Nat) (h : i < 113) : HoldsAt dm (tableAddr i) (tbl i).2 :=
  hold_mem 15 (by decide) _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩)

/-- Table `i`'s label is its address, in `[0x7000, 0x10000)`, aligned. -/
theorem table_facts : ∀ i < 113, (Kraken.label! (tbl i).1).toBitVec = tableAddr i ∧ 0x7000 ≤ (tableAddr i).toNat ∧
    (tableAddr i).toNat + (tbl i).2.length ≤ 0x10000 ∧ (tableAddr i).toNat % tableAlign (tbl i).1 = 0 := by
  decide +kernel

theorem mem_tbl {t : Label × List UInt8} (ht : t ∈ allTables) : ∃ i < 113, tbl i = t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  exact ⟨i, allTables_len ▸ hi, by simp [tbl, hi]⟩

/-- The tables of `ts`, all among `allTables`, at their labels below the stack. -/
theorem tablesAt_of (m : MachineData) (hd : m.dmem = dm) (hs : 0x10000 ≤ (stackOf m S0).toNat)
    (ts : List (Label × List UInt8)) (hts : ∀ t ∈ ts, t ∈ allTables) : TablesAt m S0 ts := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_tbl (hts t ht)
  obtain ⟨hl, -, hb, hal⟩ := table_facts i hi
  exact tableAt_of hd (hold_table i hi) hl (by omega) (by omega) hal

/-- Regions below `0x6200` or from `0x10000` on are apart from the tables. -/
theorem apartTables_of (ts : List (Label × List UInt8)) (hts : ∀ t ∈ ts, t ∈ allTables)
    (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 0x6200 ∨ (0x10000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)) :
    ∀ r ∈ rs, ApartTables r.1 r.2 ts := by
  intro r hr t ht
  obtain ⟨i, hi, rfl⟩ := mem_tbl (hts t ht)
  obtain ⟨hl, h1, h2, -⟩ := table_facts i hi
  unfold Apart
  rw [hl]
  rcases h r hr with h' | ⟨h', -⟩ <;> omega

theorem inRange_lt {a q : BitVec 64} {n : Nat} (h : InRange a n q) (hn : a.toNat + n ≤ 0x6500) :
    q.toNat < 0x6500 := by
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have := q.isLt
  omega

theorem not_inRegions {q : BitVec 64} (hq : q.toNat < 0x6500) (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)) : ¬ InRegions rs q := by
  rintro ⟨r, hr, hin⟩
  unfold InRange at hin
  rw [BitVec.toNat_sub] at hin
  have := r.1.isLt
  rcases h r hr with h' | h' <;> omega

/-- What `grind` reads besides its state is below `0x6500`. -/
theorem shared_lt {q : BitVec 64} (h : Statement.TranscriptTier.GrindShared 0x4000 0x5000 1 tbW 0x6000 dm q) :
    q.toNat < 0x6500 := by
  unfold Statement.TranscriptTier.GrindShared DispatchShared DispatchStatics PoolMem at h
  rcases h with (((⟨-, h | h | ⟨i, hi, hw, -⟩⟩) | h | h | h) | h | h)
  all_goals first
    | exact inRange_lt h (by decide)
    | (obtain rfl : i = 0 := by omega
       exact absurd ((ProverAsm.Witness.Commit.wordOf_at (hold 0 (by decide) 6 (by decide)) 8 4 (by decide)).symm.trans
         hw.2) (by decide))

/-- What a dispatch reads is below `0x6500`. -/
theorem reads_lt {q : BitVec 64} (h : DispatchReads 0x4000 0x5000 1 0x6000 dm q) : q.toNat < 0x6500 := by
  unfold DispatchReads PoolMem at h
  rcases h with ((⟨-, h | h | ⟨i, hi, hw, -⟩⟩) | h | h | h | h)
  all_goals first
    | exact inRange_lt h (by decide)
    | (obtain rfl : i = 0 := by omega
       exact absurd ((ProverAsm.Witness.Commit.wordOf_at (hold 0 (by decide) 6 (by decide)) 8 4 (by decide)).symm.trans
         hw.2) (by decide))

/-- The pool's memory (`0x4000`, `0x5000`) is none of the statics a dispatch reads (`TOPOLOGY` at `0x2000`,
`POOL` at `0x3000`, `WORKER_ID` at `0x6000`, `GLOBAL_PANIC_COUNT` at `0x6200`). -/
theorem pool_not_statics {q : BitVec 64} (hp : PoolMem 0x4000 0x5000 1 dm q) :
    ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange 0x6000 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) := by
  rw [addr_topology, addr_pool, show addrOf globalPanicCountLabel = (0x6200 : BitVec 64) by decide]
  rcases hp with ⟨-, hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩⟩
  · simp only [InRange, poolBytes, topoBytes, poolStaticBytes] at hq ⊢; bv_omega
  · simp only [InRange, workerBytes, topoBytes, poolStaticBytes] at hq ⊢; bv_omega
  · obtain rfl : j = 0 := by omega
    exact absurd ((ProverAsm.Witness.Commit.wordOf_at (hold 0 (by decide) 6 (by decide)) 8 4 (by decide)).symm.trans
      hz) (by decide)

/-- **The pool's memory and the statics are safe** at `m` with `S` bytes of stack from the scratch and the
regions `rs`: they are below `0x6500` (`shared_lt`), the runtime's GOT slots from `0x6500`, the stack and
the regions above. -/
theorem sharedApart_w (S : Nat) (m : MachineData) (hd : m.dmem = dm) (rs : List (BitVec 64 × Nat))
    (hst : ∀ r ∈ [Statement.TranscriptTier.stackRegion m S],
      r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64))
    (hrs : ∀ r ∈ scW.regions 1 ++ rs, r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)) :
    SharedApart σ0 S 0x4000 0x5000 1 0x6000 scW rs m := by
  rw [SharedApart, hd]
  have hc0 : scW.tbs 0 + addrOf workerIdDtpoffLabel = (0x6000 : BitVec 64) := by decide
  refine ⟨fun _ ↦ pool_not_statics, by rw [addr_topology]; unfold NoWrap; decide,
    by rw [addr_pool]; unfold NoWrap; decide, fun q hq ↦ ?_, fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide)⟩
  have hlt : q.toNat < 0x6500 := hq.elim reads_lt fun h ↦
    inRange_lt (ProverAsm.Witness.Commit.workerMem_one hc0 h) (by decide)
  refine ⟨fun h ↦ not_inRegions hlt _ hst ⟨_, List.mem_singleton_self _, h⟩, fun h ↦ h, ?_,
    not_inRegions hlt _ hrs⟩
  exact ProverAsm.Witness.Commit.gotApart_at (g := 0x6500) (by decide +kernel) (by omega) (by decide)
    (Or.inr (by omega))

/-- Regions of data memory apart from the pool (`0x4000`, `0x5000`) are none of the runtime's or the pool's. -/
theorem rodataSafe_of (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x4000 ∨ 0x4000 + 640 ≤ r.1.toNat) ∧
      (r.1.toNat + r.2 ≤ 0x5000 ∨ 0x5000 + 24 ≤ r.1.toNat)) (hm : ∀ r ∈ rs, Mapped dm r.1 r.2) :
    RodataSafe σ0 0x4000 0x5000 1 dm rs := by
  intro r hr
  refine ⟨hm r hr, fun i hi ↦ ?_⟩
  obtain ⟨hno, hp, hw⟩ := h r hr
  refine ⟨fun h ↦ h, ?_⟩
  rintro ⟨-, hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩⟩
  · simp only [InRange, poolBytes] at hq; bv_omega
  · simp only [InRange, workerBytes] at hq; bv_omega
  · obtain rfl : j = 0 := by omega
    have := (ProverAsm.Witness.Commit.wordOf_at (hold 0 (by decide) 6 (by decide)) 8 4 (by decide)).symm.trans hz
    exact absurd this (by decide)

/-- The round constants, table `11`. -/
theorem rcAt : Statement.TranscriptTier.RcAt dm := by
  unfold Statement.TranscriptTier.RcAt
  rw [show Statement.TranscriptTier.rcAddr = tableAddr 101 by decide +kernel]
  exact hold_table 101 (by decide)

/-- The vtables `vtW` hold their functions. -/
theorem vtablesAt_vtW : VtablesAt dm vtW :=
  vtablesAt_ents (by decide) (by decide +kernel) fun e he ↦
    hold_mem 16 (by decide) e (List.mem_append_right _ he)

theorem vtablesAt_callees : VtablesAt dm (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) :=
  vtablesAt_sub vtablesAt_vtW fun _ h ↦ by simp only [vtW, List.mem_append] at h ⊢; tauto

theorem vtablesAt_open : VtablesAt dm openVtables :=
  vtablesAt_sub vtablesAt_vtW fun _ h ↦ by simp only [vtW, List.mem_append] at h ⊢; tauto

/-- **The callees' needs** on a state of `dm` with `S0` bytes of stack above the tables, for the
read-only data `ts` and the written regions `rs`. -/
theorem calleesPre_of (m : MachineData) (hd : m.dmem = dm) (hs : 0x10000 ≤ (stackOf m S0).toNat)
    (ts : List (Label × List UInt8)) (hts : ∀ t ∈ ts ++ calleeTables, t ∈ allTables) (rs : List (BitVec 64 × Nat))
    (hrs : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 0x6200 ∨ (0x10000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64))
    (hgr : ∀ r ∈ Statement.TranscriptTier.stackRegion m S0 :: tableRegions (ts ++ calleeTables) ++ rs,
      r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64))
    (hro : ∀ r ∈ tableRegions (ts ++ calleeTables) ++ [(Statement.TranscriptTier.panicCountAddr, 8),
        (Statement.TranscriptTier.rcAddr, Statement.TranscriptTier.rcSize),
        (addrOf Statement.TranscriptTier.grindVtableLabel, 48)],
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x4000 ∨ 0x4000 + 640 ≤ r.1.toNat) ∧
        (r.1.toNat + r.2 ≤ 0x5000 ∨ 0x5000 + 24 ≤ r.1.toNat)) :
    CalleesPre S0 σ0 1 0x4000 0x5000 tbW 0x6000 ts rs m := by
  have hv := hold 16 (by decide) 0 (by decide)
  have ht := hold 16 (by decide) 2 (by decide)
  have hi := hold 16 (by decide) 3 (by decide)
  have htab := tablesAt_of m hd hs _ hts
  have hm : ∀ r ∈ tableRegions (ts ++ calleeTables) ++ [(Statement.TranscriptTier.panicCountAddr, 8),
      (Statement.TranscriptTier.rcAddr, Statement.TranscriptTier.rcSize),
      (addrOf Statement.TranscriptTier.grindVtableLabel, 48)], Mapped dm r.1 r.2 := by
    refine ProverAsm.Witness.Commit.mapped_regions_append (hd ▸ ProverAsm.Witness.Commit.mapped_tables htab) ?_
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [show Statement.TranscriptTier.panicCountAddr = (0x6200 : BitVec 64) by decide]
      exact mapped_of (hold 16 (by decide) 1 (by decide)) 8 (by decide)
    · exact ProverAsm.Witness.Commit.mapped_rc rcAt
    · rw [show addrOf Statement.TranscriptTier.grindVtableLabel = (0x6100 : BitVec 64) by decide]
      exact mapped_of hv 48 (by decide)
  unfold CalleesPre
  rw [hd]
  refine ⟨⟨?_, ?_⟩, ?_, htab, apartTables_of _ hts rs hrs,
    rodataSafe_of _ hro hm, ?_, vtablesAt_callees,
    mapped_of ht 16 (by decide),
    ⟨ProverAsm.Witness.Commit.mapped_at ht 8 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at ht 8 8 (by decide)).trans (by decide)⟩,
    ⟨ProverAsm.Witness.Commit.mapped_at hi 0 1 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hi 0 1 (by decide)).trans (by decide)⟩,
    fun q hq ↦ ⟨not_inRegions (shared_lt hq) _ hgr, fun h ↦ h⟩⟩
  · rw [show Statement.TranscriptTier.panicCountAddr = (0x6200 : BitVec 64) by decide]
    refine ⟨noWrap_of (by decide), Or.inl ?_⟩
    unfold stackOf at hs
    have : (0x6200 : BitVec 64).toNat = 0x6200 := rfl
    omega
  · rw [show Statement.TranscriptTier.panicCountAddr = (0x6200 : BitVec 64) by decide]
    refine regionsApart_of _ _ fun r hr r' hr' ↦ ?_
    rw [List.mem_singleton] at hr
    subst hr
    have : (0x6200 : BitVec 64).toNat = 0x6200 := rfl
    dsimp only
    rcases hrs r' hr' with h | h <;> exact ⟨by decide, by omega, by omega⟩
  · exact rcAt
  · rw [show addrOf Statement.TranscriptTier.grindVtableLabel = (0x6100 : BitVec 64) by decide]
    exact ⟨⟨ProverAsm.Witness.Commit.mapped_at hv vtableCall 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hv vtableCall 8 (by decide)).trans (by decide)⟩, noWrap_of (by decide)⟩

set_option maxHeartbeats 1000000 in
/-- **`open_batch_mixed_whir_stacked`'s entry hypotheses hold together.** -/
theorem open_pre : OpenPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW oa mO := by
  have hs := hold 11 (by decide) 1 (by decide)
  refine ⟨rtPre mO rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkO, poolReady, by decide, rfl,
    calleesPre_of mO rfl (by decide) _ (fun _ h ↦ h) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel), vtablesAt_open, rfl, psAt, by decide, ladder_eq, rfl,
    stackVecAt,
    by decide, by decide, by decide, rfl, dataAt, rfl, configAt, rfl,
    (wordOf_hold 11 (by decide) 1 (by decide) (n := 8) (by decide)).trans (by decide),
    ⟨noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, fun _ h ↦ absurd h List.not_mem_nil,
    (ProverAsm.Witness.Commit.wordOf_at hs 8 8 (by decide)).trans (by decide), ringAt, by decide, by decide,
    by decide, rfl, by decide, mapped_of hs 16 (by decide), fun _ h ↦ List.mem_append_left _ h,
    fun b hb ↦ by rw [show mO.dmem = dm from rfl, taken_eq] at hb; exact hb, by decide, ?_, ?_,
    sharedApart_w S0 mO rfl _ (by decide +kernel) (by decide +kernel)⟩
  · exact regions_of mO S0 _ (by decide) (by decide) (by decide)
  · exact scratchPre _ (by decide +kernel)

/-! ## `recursive_prover_with_prepared_basis` -/

/-- The arguments. -/
def ra : RecArgs where
  config := aConfig
  configBufs := ⟨aRates, aFolds, aQueries⟩
  μ := 16
  ρ := 1
  levels := levels
  stackVec := aStackVec
  stackBuf := aStackBuf
  stack := stackW
  basis := aBasis
  B := basis0
  target := aTarget
  targetVal := 0
  data := aData
  dataBufs := ⟨aEv, aTb, aNodes⟩
  ps := aPs
  sponge := sponge
  proof := []
  openings := []
  psBufs := ⟨(1, 0), (8, 0), []⟩
  owned := owned0

/-- The entry state. -/
def mR : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspR, rdi := UInt64.ofBitVec aConfig, rsi := 16,
              rdx := UInt64.ofBitVec aStackVec, rcx := UInt64.ofBitVec aBasis, r8 := UInt64.ofBitVec aTarget,
              r9 := UInt64.ofBitVec aData },
    dmem := dm }

theorem stackOkR : StackOk mR S0 :=
  ⟨by decide, by decide, mapped_of (hold 11 (by decide) 2 (by decide)) (S0 + 8) (by decide)⟩

theorem basisAt0 : ProverAsm.Contract.Whir.BasisAt dm aBasis basis0 :=
  ⟨⟨8, emptyVecOf 24 8 _ (usz 9 (by decide) 0 (by decide) rfl rfl (by decide))
      (usz 9 (by decide) 1 (by decide) rfl rfl (by decide)) (usz 9 (by decide) 2 (by decide) rfl rfl (by decide))
      (by decide)⟩,
    termsAt_of _ fun e he ↦ hold_mem 13 (by decide) e he⟩

/-- `recTables`' and the callees' read-only data are among `allTables`. -/
theorem rec_tables : ∀ t ∈ recTables ++ calleeTables, t ∈ allTables := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ h

set_option maxHeartbeats 1000000 in
/-- **`recursive_prover_with_prepared_basis`'s entry hypotheses hold together.** -/
theorem rec_pre : RecPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW ra mR := by
  refine ⟨rtPre mR rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkR, poolReady, by decide, rfl,
    calleesPre_of mR rfl (by decide) _ rec_tables _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel), rfl, configAt, ladder_eq, by decide, rfl,
    stackVecAt, by decide, by decide, by decide, rfl, basisAt0, rfl, hold 9 (by decide) 3 (by decide), rfl, dataAt,
    (wordOf_hold 11 (by decide) 3 (by decide) (by decide)).trans (by decide), psAt,
    mapped_of (hold 11 (by decide) 3 (by decide)) 8 (by decide), fun _ h ↦ List.mem_append_left _ h, by decide,
    ?_, ?_,
    sharedApart_w S0 mR rfl _ (by decide +kernel) (by decide +kernel)⟩
  · exact regions_of mR S0 _ (by decide) (by decide) (by decide)
  · exact scratchPre _ (by decide +kernel)

/-! ## Level 0's rounds -/

/-- Where the rounds' state is: nothing of the frame clobbered, no live register. -/
def roundsLoc : RoundsLoc := ⟨fun _ ↦ aLanes, fun _ ↦ aPs, fun _ ↦ 6, fun _ ↦ aP, fun _ ↦ aW, fun _ ↦ [], []⟩

theorem lanesAt : ProverAsm.Contract.Whir.LaneRoundsAt dm aLanes lr0 terms0 := by
  have u : ∀ i (hi : i < groups[10].length) {a : BitVec 64} {n : Nat}, groups[10][i].1 = a →
      groups[10][i].2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz 10 (by decide) i hi ha hb hn
  exact ⟨⟨aStackBuf, vecAt_of (u 0 (by decide) rfl rfl (by decide)) (u 1 (by decide) rfl rfl (by decide))
        (u 2 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      noWrap_of (by decide), hold 12 (by decide) 0 (by decide)⟩,
    termsAt_of _ fun e he ↦ hold_mem 14 (by decide) e he,
    ⟨8, emptyVecOf 24 8 _ (u 3 (by decide) rfl rfl (by decide)) (u 4 (by decide) rfl rfl (by decide))
      (u 5 (by decide) rfl rfl (by decide)) (by decide)⟩,
    ⟨8, emptyVecOf 24 8 _ (u 6 (by decide) rfl rfl (by decide)) (u 7 (by decide) rfl rfl (by decide))
      (u 8 (by decide) rfl rfl (by decide)) (by decide)⟩,
    ⟨8, emptyVecOf 24 8 _ (u 9 (by decide) rfl rfl (by decide)) (u 10 (by decide) rfl rfl (by decide))
      (u 11 (by decide) rfl rfl (by decide)) (by decide)⟩,
    u 12 (by decide) rfl rfl (by decide), u 13 (by decide) rfl rfl (by decide), by decide, by decide⟩

/-- The fragments' state: RSP `rspF`. -/
def mF : MachineData := { regs := { rsp := UInt64.ofBitVec rspF }, dmem := dm }

theorem stackOkF : StackOk mF S0 :=
  ⟨by decide, by decide, mapped_of (hold 11 (by decide) 4 (by decide)) (S0 + 8) (by decide)⟩

set_option maxHeartbeats 1000000 in
/-- **Level 0's rounds' entry hypotheses hold together.** -/
theorem rounds_pre : RoundsPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW roundsLoc lr0 terms0 sponge
    [] [] ⟨(1, 0), (8, 0), []⟩ mF :=
  ⟨⟨rtPre mF rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkF, poolReady, by decide, rfl,
      calleesPre_of mF rfl (by decide) _ (fun _ h ↦ h) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
      regions_of mF S0 _ (by decide) (by decide) (by decide),
      ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩,
      scratchPre _ (by decide +kernel), sharedApart_w S0 mF rfl _ (by decide +kernel) (by decide +kernel)⟩,
    lanesAt, rfl, psAt, rfl, by decide, mapped_of (hold 10 (by decide) 14 (by decide)) 24 (by decide),
    mapped_of (hold 10 (by decide) 15 (by decide)) 24 (by decide)⟩

/-! ## The other fragments -/

/-- A fragment's entry state on `mF`, no frame slot clobbered, for the regions `rs`. -/
theorem fragPre (rs : List (BitVec 64 × Nat))
    (hrs : ∀ r ∈ rs ++ [] ++ scW.regions 1,
      r.1.toNat + r.2 ≤ 0x6200 ∨ (0x10000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64))
    (hgr : ∀ r ∈ Statement.TranscriptTier.stackRegion mF S0 :: tableRegions (openTables ++ calleeTables) ++
      (rs ++ [] ++ scW.regions 1), r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64))
    (h1 : ∀ r ∈ rs, ProverAsm.Witness.Commit.OffStackD mF S0 r.1 r.2)
    (h2 : rs.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
    (hsc : ∀ r ∈ scW.regions 1, ∀ r' ∈ rs ++ [] ++ tableRegions (openTables ++ calleeTables),
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
        (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)) :
    FragmentPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW [] rs mF :=
  ⟨rtPre mF rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkF, poolReady, by decide, rfl,
    calleesPre_of mF rfl (by decide) _ (fun _ h ↦ h) _ hrs hgr (by decide +kernel),
    regions_of mF S0 _ h1 h2 fun r hr ↦
      (hrs r (List.mem_append_left _ (List.mem_append_left _ hr))).imp (fun h ↦ by omega) (fun h ↦ by omega),
    ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩, scratchPre _ hsc,
    sharedApart_w S0 mF rfl _
      (fun r hr ↦ hgr r (by rw [List.mem_singleton] at hr; exact hr ▸ List.mem_cons_self ..))
      fun r hr ↦ hgr r (List.mem_cons_of_mem _ (List.mem_append_right _
        (by rw [List.mem_append] at hr ⊢; exact hr.symm)))⟩

/-- The empty `E`s at `a`. -/
theorem esNil (a : BitVec 64) (h : a.toNat ≤ 2 ^ 64) : EsAt dm a [] :=
  ⟨noWrap_of (by simpa using h), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- `Terms::project` on the basis's terms and the stack, its result at `aOut`. -/
def projectLoc : ProjectLoc := ⟨fun _ ↦ off aBasis 24, fun _ ↦ aStackBuf, fun _ ↦ 1024, fun _ ↦ aOut, fun _ ↦ [], []⟩

/-- **`Terms::project`'s entry hypotheses hold together.** -/
theorem project_pre : ProjectPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW projectLoc terms0 stackW mF :=
  ⟨fragPre _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    termsAt_of _ fun e he ↦ hold_mem 13 (by decide) e he, ⟨noWrap_of (by decide), hold 12 (by decide) 0 (by decide)⟩,
    stackW_len.symm, by decide, mapped_of (hold 17 (by decide) 0 (by decide)) 24 (by decide)⟩

/-- `Terms::lift` on the basis's terms and an empty row, its result at `aOut`. -/
def liftLoc : LiftLoc := ⟨fun _ ↦ off aBasis 24, fun _ ↦ aQ, fun _ ↦ 0, fun _ ↦ aOut, fun _ ↦ [], []⟩

/-- **`Terms::lift`'s entry hypotheses hold together.** -/
theorem lift_pre : LiftPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW liftLoc terms0 [] mF :=
  ⟨fragPre _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    termsAt_of _ fun e he ↦ hold_mem 13 (by decide) e he, esNil _ (by decide), rfl, by decide, by decide,
    by decide, mapped_of (hold 17 (by decide) 0 (by decide)) 24 (by decide)⟩

/-- `induce_basis_auto` on one query `0` of weight `0`, `mu = rate = 1`, its result at `aOut`. -/
def induceLoc : InduceLoc :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ aQ, fun _ ↦ aTarget, fun _ ↦ 1, fun _ ↦ aOut, fun _ ↦ [], []⟩

/-- **`induce_basis_auto`'s entry hypotheses hold together.** -/
theorem induce_pre : InducePre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW induceLoc [0] [0] mF :=
  ⟨fragPre _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    ⟨noWrap_of (by decide), fun i h ↦ by
      obtain rfl : i = 0 := by simpa using h
      exact usz 17 (by decide) 3 (by decide) rfl rfl (by decide +revert)⟩,
    ⟨noWrap_of (by decide), by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hold 9 (by decide) 3 (by decide)⟩,
    rfl, rfl, by decide, by decide, by decide, mapped_of (hold 17 (by decide) 0 (by decide)) 24 (by decide)⟩

/-- Two adjacent mapped ranges are one. -/
theorem mapped_two {a : BitVec 64} {n k : Nat} (h1 : Mapped dm a n) (h2 : Mapped dm (off a n) k) :
    Mapped dm a (n + k) := by
  intro i hi
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- `initial_basis` on the stack, no claim, the ring's offset `0`, no ring weight, its result at
`aOut`. -/
def basisLoc : BasisLoc :=
  ⟨fun _ ↦ aStackBuf, fun _ ↦ 1024, fun _ ↦ 16, fun _ ↦ 10, fun _ ↦ aClaims, fun _ ↦ 0, fun _ ↦ aPoint,
    fun _ ↦ aRB, fun _ ↦ off aLanes 160, fun _ ↦ aOut, fun _ ↦ [], []⟩

/-- **`initial_basis`'s entry hypotheses hold together.** -/
theorem basis_pre : BasisPre rt S0 σ0 1 0x4000 0x5000 tbW 0x6000 scW basisLoc stackW [] [] [] 0 8 [] mF :=
  ⟨fragPre _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    ⟨noWrap_of (by decide), hold 12 (by decide) 0 (by decide)⟩, stackW_len.symm,
    ⟨noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, rfl, esNil _ (by decide), rfl,
    mapped_two (n := 24) (mapped_of (hold 17 (by decide) 4 (by decide)) 24 (by decide))
      (mapped_of (hold 17 (by decide) 5 (by decide)) 8 (by decide)),
    usz 17 (by decide) 5 (by decide) rfl rfl (by decide),
    emptyVecOf ringWeightBytes 8 _ (usz 10 (by decide) 3 (by decide) rfl rfl (by decide))
      (usz 10 (by decide) 4 (by decide) rfl rfl (by decide)) (usz 10 (by decide) 5 (by decide) rfl rfl (by decide))
      (by decide),
    by decide, by decide, mapped_of (hold 17 (by decide) 0 (by decide)) basisBytes (by decide)⟩

/-- The ring switch on the `ProverState` and the `RingSwitchOpen`, its results at `aStates` and
`aWts`. -/
def ringLoc : RingLoc := ⟨fun _ ↦ aPs, fun _ ↦ aRing, fun _ ↦ aStates, fun _ ↦ aWts, fun _ ↦ [], []⟩

/-- **The ring switch's entry hypotheses hold together.** -/
theorem ring_pre : RingPre rt S0 σ0 ringLoc sponge ⟨aRingClaim, aPoint, aSlices⟩ (ringBlock 16 layout0) []
    slices0 mF :=
  ⟨rtPre mF rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkF, by decide, rfl, rcAt,
    tablesAt_of mF rfl (by decide) _ fun _ ht ↦ List.mem_append_left _ ht, fun _ _ _ _ h ↦ h, psAt.1, ringAt,
    by decide, mapped_of (hold 17 (by decide) 2 (by decide)) 24 (by decide),
    mapped_of (hold 17 (by decide) 1 (by decide)) 4608 (by decide), regions_of mF S0 _ (by decide) (by decide) (by decide),
    fun _ h ↦ absurd h List.not_mem_nil, fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩

/-! ## `whir_lanes::fold_rows` -/

/-- `fold_rows` on no rows, width `1`, the challenge `0` at `aTarget`, its result at `aOut`, on `mR`'s stack. -/
def mFR : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspR, rdi := UInt64.ofBitVec aOut, rsi := UInt64.ofBitVec aW, rdx := 0,
              rcx := 1, r8 := UInt64.ofBitVec aTarget },
    dmem := dm }

/-- **`fold_rows`' entry hypotheses hold**, its table `.LCPI693_0` among the callees' at its label. -/
theorem foldRows_pre : FoldRowsPre rt S0 σ0 [] 1 0 mFR := by
  have hts : ∀ t ∈ foldRowsTables, t ∈ allTables := by decide +kernel
  refine ⟨rtPre mFR rfl (by unfold GotOffStack scratchRet InRange; decide)
      ⟨by decide, by decide, mapped_of (hold 11 (by decide) 2 (by decide)) (S0 + 8) (by decide)⟩,
    by decide, rfl, tablesAt_of mFR rfl (by decide) _ hts, fun _ _ _ _ h ↦ h,
    apartTables_of _ hts [(aOut, 24)] (by decide) _ (List.mem_singleton_self _),
    mapped_of (hold 17 (by decide) 0 (by decide)) 24 (by decide), esNil _ (by decide), rfl, rfl, by decide,
    by decide, hold 9 (by decide) 3 (by decide), regions_of mFR S0 _ (by decide) (by decide) (by decide)⟩

/-- `fold_rows` on two zero rows at `aOut`, width `1`, the challenge `0` at `aTarget`, its result at `aStates`. -/
def mFR2 : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspR, rdi := UInt64.ofBitVec aStates, rsi := UInt64.ofBitVec aOut,
              rdx := 2, rcx := 1, r8 := UInt64.ofBitVec aTarget },
    dmem := dm }

/-- A prefix of held bytes is held. -/
theorem holdsAt_prefix {d : DataMem} {a : BitVec 64} {bs bs' : List UInt8} (h : HoldsAt d a bs)
    (hp : bs' <+: bs) : HoldsAt d a bs' :=
  fun i hi ↦ (h i (Nat.lt_of_lt_of_le hi hp.length_le)).trans (by rw [hp.getElem hi])

/-- **`fold_rows`' entry hypotheses hold on two rows**, a non-empty rows region among the regions. -/
theorem foldRows_pre_two : FoldRowsPre rt S0 σ0 [0, 0] 1 0 mFR2 := by
  have hts : ∀ t ∈ foldRowsTables, t ∈ allTables := by decide +kernel
  refine ⟨rtPre mFR2 rfl (by unfold GotOffStack scratchRet InRange; decide)
      ⟨by decide, by decide, mapped_of (hold 11 (by decide) 2 (by decide)) (S0 + 8) (by decide)⟩,
    by decide, rfl, tablesAt_of mFR2 rfl (by decide) _ hts, fun _ _ _ _ h ↦ h,
    apartTables_of _ hts [(aStates, 24)] (by decide) _ (List.mem_singleton_self _),
    mapped_of (hold 17 (by decide) 2 (by decide)) 24 (by decide),
    ⟨noWrap_of (by decide), holdsAt_prefix (hold 17 (by decide) 0 (by decide)) (by decide)⟩, rfl, rfl, by decide,
    by decide, hold 9 (by decide) 3 (by decide), regions_of mFR2 S0 _ (by decide) (by decide) (by decide)⟩

#guard_axioms poolReady

end ProverAsm.Witness.WhirPre

end
