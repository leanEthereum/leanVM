module

public import Bridge.ProverAsm.Statement.Commit.X64
public import XmssAsm.Witness.Mem
public import NativeRustc.Bytes
public import NativeProver.Transcript.Bytes
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Contract.Commit.MleEvalPar
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Heavy

/-!
# The commitment's preconditions hold together

One memory `dm` and one entry state per contract of `ProverAsm.Statement.Commit.X64` on which all the
contract's hypotheses on the entry state hold at once, so none of them is vacuous:

- `twiddle_pre`: `TwiddlePre` of `twiddle(0, 0)` on the table of `standard(1)`;
- `standard_pre`: `StandardPre` of `standard(1)`;
- `runLayers_pre`: `RunLayersPre` of the one layer of `standard(1)` on a buffer of two rows;
- `transform_pre`: `TransformPre` of a lane-major message of one word on a window of two rows, with a sink
  (`sinkJob`, a writing sink: each call writes `1` at `0x61000`, on a block handed its finished rows with
  `0x61000` mapped (`Pre`), its invariant the job bytes mapped, which `SinkJob.Steps` (keeping the other blocks'
  `Pre`), `SinkJob.Composes` (`sinkJob_composes`, no block allocated) and `SinkAdmissible` accept), its job
  bytes the live block at `0x61000` (`jobBytes`) that its heap keeps
  (`jobHeap`), the `tls_index` at `0x67000` and `IN_TASK` at `0x37100`; `sinkCall_clauses`: the sink's call clauses with those bytes and that heap;
- `rows_pre`: `RowsPre` of a codeword kept as nothing (`CodewordAt`'s `Nothing`) at one position;
- `commit_pre`: `CommitPre` of a message of one lane of two words, `log_n = 7`, at the rate `1/2`, the `tls_index` at
  `0x67000` and `IN_TASK` at `0x37100`;
- `ood_pre`: `OodPre` at `proveOodLoc` of a stack of one word, `log_n = 1`, a sponge with nothing waiting and an
  empty proof, RBP and R13 nonzero frame words, the `tls_index` at `0x67000` and `IN_TASK` at `0x37100`;
- `mleEvalPar_pre`: `MleEvalParPre` of a table of two words at a point of one scalar, `IN_TASK`'s `tls_index` at
  `0x67000`, `IN_TASK` at `0x37100` and `WORKER_ID`'s `tls_index` at `0x68000`;
- `mleEval_pre`: `MleEvalPre` of the same table and point, `2 = 2^1` words, the path through `fold_low_k`;
- `fragmentFrame_prove`: `FragmentFrame` at `proveCommitLoc`'s values, `prove_execution`'s `2888`-byte frame apart
  from the runtime's GOT slots (`commit_pre` takes an 8-byte frame; `ood_pre` is at `proveOodLoc`, its frame
  `frameO`).

The runtime is one whose invariant always holds, owning nothing, with the proof's buffer live; the pool is one
started thread; the labels put `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, the read-only tables from `0x80000`
(`commitLabelTab`), `keccak_f`'s round constants at `0x82800` and `GLOBAL_PANIC_COUNT` (zero) at `0x6008`.
The memory is the bytes of a list of apart regions (`storeAll`, `holdsAt_storeAll`), whose layout is checked once
(`layOk`).
-/

@[expose] public section

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Transcript
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)

set_option maxRecDepth 100000

/-! ## A memory of apart regions -/

/-- A region: its address, its byte count, its bytes. -/
abbrev Ent := BitVec 64 × Nat × List UInt8

/-- The regions' bytes written in order. -/
def storeAll (d : DataMem) : List Ent → DataMem
  | [] => d
  | e :: l => storeAll (storeBytes d e.1 e.2.2) l

/-- The regions do not wrap around and are pairwise apart. -/
abbrev LayOk (lay : List (BitVec 64 × Nat)) : Prop :=
  (∀ r ∈ lay, r.1.toNat + r.2 ≤ 2 ^ 64) ∧
    lay.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat

theorem holdsAt_storeAll_keep : ∀ (l : List Ent) (d : DataMem) (a : BitVec 64) (bs : List UInt8),
    HoldsAt d a bs → a.toNat + bs.length ≤ 2 ^ 64 →
    (∀ e ∈ l, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 ∧
      (a.toNat + bs.length ≤ e.1.toNat ∨ e.1.toNat + e.2.1 ≤ a.toNat)) →
    HoldsAt (storeAll d l) a bs
  | [], _, _, _, h, _, _ => h
  | e :: l, d, a, bs, h, ha, hl => by
    obtain ⟨hlen, hno, hdis⟩ := hl e List.mem_cons_self
    exact holdsAt_storeAll_keep l _ a bs
      (holdsAt_storeBytes_other h ha (by omega) (by omega)) ha fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')

theorem holdsAt_storeAll : ∀ (l : List Ent) (d : DataMem),
    (∀ e ∈ l, e.2.2.length = e.2.1) → LayOk (l.map fun e ↦ (e.1, e.2.1)) →
    ∀ e ∈ l, HoldsAt (storeAll d l) e.1 e.2.2
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | e :: l, d, hlen, ⟨hno, hpw⟩, x, hx => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hno' : ∀ r ∈ l.map fun e ↦ (e.1, e.2.1), r.1.toNat + r.2 ≤ 2 ^ 64 :=
      fun r hr ↦ hno r (List.mem_cons_of_mem _ hr)
    rcases List.mem_cons.mp hx with rfl | hx
    · have he := hlen x List.mem_cons_self
      have hxno := hno (x.1, x.2.1) List.mem_cons_self
      refine holdsAt_storeAll_keep l _ x.1 x.2.2 (holdsAt_storeBytes _ _ _ (by simp at hxno; omega))
        (by simp at hxno; omega) fun e' he' ↦ ?_
      have hd := hpw.1 (e'.1, e'.2.1) (List.mem_map.mpr ⟨e', he', rfl⟩)
      have hn := hno' (e'.1, e'.2.1) (List.mem_map.mpr ⟨e', he', rfl⟩)
      have hl' := hlen e' (List.mem_cons_of_mem _ he')
      simp only at hd hn
      exact ⟨hl', hn, by omega⟩
    · exact holdsAt_storeAll l _ (fun e' he' ↦ hlen e' (List.mem_cons_of_mem _ he')) ⟨hno', hpw.2⟩ x hx

/-! ## Reading it back -/

/-- The `n` bytes from `j` of a region are data memory. -/
theorem mapped_at {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (j n : Nat)
    (hn : j + n ≤ bs.length) : Mapped d (a + BitVec.ofNat 64 j) n := fun i hi ↦ by
  rw [add_ofNat_add, h (j + i) (by omega)]; rfl

theorem mapped_of {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (n : Nat)
    (hn : n ≤ bs.length) : Mapped d a n := fun i hi ↦ by rw [h i (by omega)]; rfl

/-- A scratch's 40-byte cell is data memory when each of its five words is. -/
theorem mapped_cell {d : DataMem} {a : BitVec 64} (h : ∀ k < 5, Mapped d (a + BitVec.ofNat 64 (8 * k)) 8) :
    Mapped d a 40 := fun i hi ↦ by
  have := h (i / 8) (by omega) (i % 8) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this

/-- The little-endian number in `n` bytes from `j` of a region. -/
theorem wordOf_at {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (j n : Nat)
    (hn : j + n ≤ bs.length) :
    wordOf d (a + BitVec.ofNat 64 j) n = ((List.range n).map fun i ↦ (bs.getD (j + i) 0).toNat * 256 ^ i).sum := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [add_ofNat_add, h (j + i) (by omega), Option.getD_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem wordOf_base {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (n : Nat)
    (hn : n ≤ bs.length) :
    wordOf d a n = ((List.range n).map fun i ↦ (bs.getD i 0).toNat * 256 ^ i).sum := by
  have := wordOf_at h 0 n (by omega)
  simpa using this

theorem mapped_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := h _ hq
  have e : a + (q - a) = q := by bv_omega
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, e] at this

theorem usizeAt_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : HoldsAt d a (wordBytes n.toUInt64))
    (hn : n < 2 ^ 64) : UsizeAt d a n := ⟨hn, h⟩

theorem length_nttEvals_one : (nttEvals 1).length = 1 := by simp [nttEvals, evalRow]

/-! ## Vtables -/

/-- The `call` slots of the vtables `vs`, the `i`-th's vtable at `base + 64 i`: each holds its function's address,
whatever the labels make it. -/
def vtEnts [Kraken.Labels] (base : Nat) (vs : List (Label × Label)) : List Ent :=
  (List.range vs.length).map fun i ↦
    (BitVec.ofNat 64 (base + 0x40 * i + vtableCall), 8, wordBytes (Kraken.label! (vs.getD i default).2).toUInt64)

/-- Their regions. -/
def vtLay (base n : Nat) : List (BitVec 64 × Nat) :=
  (List.range n).map fun i ↦ (BitVec.ofNat 64 (base + 0x40 * i + vtableCall), 8)

theorem vtEnts_lay [Kraken.Labels] (base : Nat) (vs : List (Label × Label)) :
    (vtEnts base vs).map (fun e ↦ (e.1, e.2.1)) = vtLay base vs.length := by
  simp only [vtEnts, vtLay, List.map_map]
  rfl

theorem vtEnts_len [Kraken.Labels] (base : Nat) (vs : List (Label × Label)) :
    ∀ e ∈ vtEnts base vs, e.2.2.length = e.2.1 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact NativeRustc.length_wordBytes _

/-- **The vtables `vs` hold their functions** in a memory holding `vtEnts base vs`, when the labels put the `i`-th
vtable at `base + 64 i`. -/
theorem vtablesAt_ents [Kraken.Labels] {d : DataMem} {base : Nat} {vs : List (Label × Label)}
    (hb : base + 0x40 * vs.length ≤ 2 ^ 64)
    (ha : ∀ i < vs.length, addrOf (vs.getD i default).1 = BitVec.ofNat 64 (base + 0x40 * i))
    (hh : ∀ e ∈ vtEnts base vs, HoldsAt d e.1 e.2.2) : VtablesAt d vs := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hg : vs.getD i default = vs[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have h := ProverAsm.Witness.TranscriptTier.wordAt8
    (hh _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  rw [hg] at h
  rw [VtableSlotAt, ← hg, ha i hi, hg, ← BitVec.ofNat_add]
  refine ⟨h, ?_⟩
  show (BitVec.ofNat 64 (base + 0x40 * i)).toNat + (vtableCall + 8) ≤ 2 ^ 64
  rw [BitVec.toNat_ofNat]
  have := Nat.mod_le (base + 0x40 * i) (2 ^ 64)
  simp only [vtableCall]
  omega

/-- Vtables among those `vs` hold. -/
theorem vtablesAt_sub {d : DataMem} [Kraken.Labels] {vs ws : List (Label × Label)} (h : VtablesAt d vs)
    (hs : ∀ v ∈ ws, v ∈ vs) : VtablesAt d ws :=
  fun v hv ↦ h v (hs v hv)

/-! ## The labels, the runtime, the sponge -/

/-- The labels' addresses: `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT` at `0x6008`, `FROBENIUS` at `0x81000`, the
other read-only tables from `0x80000`, the vtable of `absorb`'s `OnceLock` closure at `0x91000`, `IN_TASK`'s
`tls_index` at `0x67000` and its `@DTPOFF` `0x100`, `WORKER_ID`'s `tls_index` at `0x68000` and its `@DTPOFF`
`-0x31000`, so that the scratches' block `sc` (`0x37000`) plus it is `WORKER_ID`'s word at `0x6000`;
`SCRATCH`'s `tls_index` at `0x69000` (its `@DTPOFF` `0`, the scratches' `off`); every runtime function (`runtimeSyms`) at `0x401000`. -/
def commitLabelTab : List (Label × Int64) :=
  [(topologyLabel, 0x2000), (poolLabel, 0x3000), (globalPanicCountLabel, 0x6008), (frobeniusLabel, 0x81000),
    (inTaskTlsIndexLabel, 0x67000), (inTaskDtpoffLabel, 0x100),
    (workerIdTlsIndexLabel, 0x68000), (workerIdDtpoffLabel, -0x31000), (scratchTlsIndexLabel, 0x69000),
    (".LCPI638_0", 0x80000), (".LCPI638_1", 0x80020), (".LCPI638_2", 0x80028), (".LCPI638_3", 0x80030),
    (".LCPI638_4", 0x80038), (".LCPI638_5", 0x80040),
    (".LCPI615_0", 0x80060), (".LCPI615_1", 0x80080), (".LCPI615_2", 0x800A0), (".LCPI615_3", 0x800C0),
    (".LCPI615_4", 0x800E0), (".LCPI615_5", 0x80100), (".LCPI615_6", 0x80120), (".LCPI615_7", 0x80140),
    (".LCPI615_8", 0x80160), (".LCPI615_9", 0x80180), (".LCPI615_10", 0x801A0), (".LCPI615_11", 0x801C0),
    (".LCPI615_12", 0x801E0), (".LCPI615_13", 0x80200), (".LCPI615_14", 0x80208), (".LCPI615_16", 0x80210),
    (".LCPI615_17", 0x80218), (".LCPI615_18", 0x80220), (".LCPI615_19", 0x80228), (".LCPI615_15", 0x80230),
    (".LCPI747_0", 0x80240), (".LCPI635_0", 0x80260), (".LCPI636_0", 0x80280), (".LCPI637_0", 0x802A0),
    (".Lanon.8452a034753561ef8dfe2924a1481160.106", 0x802C0),
    (".LCPI751_0", 0x802D0), (".LCPI756_0", 0x802E0), (".LCPI758_0", 0x80300), (".LCPI758_1", 0x80320),
    (".LCPI759_0", 0x80340), (".LCPI761_0", 0x80360), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 0x80370),
    (ProverAsm.Statement.Keccak.rcLabel, 0x82800), (claimOnceVtableLabel, 0x91000),
    (zeroStateTable.1, 0x80400), (".LCPI203_0", 0x80500), (".LCPI203_1", 0x80520), (".LCPI203_2", 0x80540),
    (".LCPI203_3", 0x80548), (".LCPI203_4", 0x80550)]

/-- The vtables the entry points read. -/
def vtC : List (Label × Label) :=
  commitVtables ++ transformVtables ++ rowsVtables ++ mleEvalVtables ++ fillEqVtables

/-- `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, the read-only tables from `0x80000` (`commitLabelTab`), the
vtables `vtC` from `0x90000`, `64` bytes apart, the rest at `0`; the GOT slot of the `j`-th of `runtimeSyms` at
`8 j`. -/
instance labels : Kraken.Labels where
  label? l := some <| if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l)
    else if l ∈ vtC.map (·.1) then Int64.ofNat (0x90000 + 0x40 * (vtC.map (·.1)).idxOf l)
    else if l ∈ runtimeSyms then 0x401000
    else (commitLabelTab.lookup l).getD 0

/-- Each table's region in the memory (`ents`). -/
def tabIdx (l : Label) : Nat :=
  ((([".LCPI638_0", ".LCPI638_1", ".LCPI638_2", ".LCPI638_3", ".LCPI638_4", ".LCPI638_5"].zip
      (List.range' 58 6)) ++
    ([".LCPI615_0", ".LCPI615_1", ".LCPI615_2", ".LCPI615_3", ".LCPI615_4", ".LCPI615_5", ".LCPI615_6",
      ".LCPI615_7", ".LCPI615_8", ".LCPI615_9", ".LCPI615_10", ".LCPI615_11", ".LCPI615_12", ".LCPI615_13",
      ".LCPI615_14", ".LCPI615_16", ".LCPI615_17", ".LCPI615_18", ".LCPI615_19", ".LCPI615_15", ".LCPI747_0",
      ".LCPI635_0", ".LCPI636_0", ".LCPI637_0", ".Lanon.8452a034753561ef8dfe2924a1481160.106",
      ".LCPI751_0", ".LCPI756_0", ".LCPI758_0", ".LCPI758_1", ".LCPI759_0", ".LCPI761_0",
      ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"].zip
      (List.range' 65 32)) ++
    ([zeroStateTable.1, ".LCPI203_0", ".LCPI203_1", ".LCPI203_2", ".LCPI203_3", ".LCPI203_4"].zip
      (List.range' 115 6))).lookup l).getD 0

theorem addr_topology : addrOf topologyLabel = (0x2000 : BitVec 64) := by decide

theorem addr_pool : addrOf poolLabel = (0x3000 : BitVec 64) := by decide

theorem addr_panic : addrOf globalPanicCountLabel = (0x6008 : BitVec 64) := by decide

/-- A runtime whose invariant always holds. -/
def rt : Runtime := ⟨fun _ _ ↦ True, fun _ _ _ _ _ ↦ trivial⟩

/-- The runtime owns nothing; the proof's buffer, 8 bytes at `0x61000`, the `Pool` at `0x4000` and its workers'
array at `0x5000` are live. -/
def σ : RtState := ⟨fun _ ↦ False, [(0x61000, 8), (0x4000, 640), (0x5000, 24)]⟩

/-- A sponge with nothing waiting. -/
def sponge : Sponge := ⟨Vector.replicate 25 0, [], none⟩

/-- Its state's 240 bytes. -/
def spongeBytes : List UInt8 :=
  groundBytes sponge.ground (List.replicate scalarSize 0) ++ lanesBytes (duplexInput sponge) ++
    wordBytes sponge.pending.length.toUInt64

theorem spongeBytes_state : StateBytes spongeBytes sponge :=
  ⟨Nat.zero_le _, List.replicate scalarSize 0, List.length_replicate, rfl⟩

theorem length_spongeBytes : spongeBytes.length = 240 :=
  NativeProver.Transcript.length_stateBytes spongeBytes_state

/-! ## The memory -/

/-- `prove_execution`'s frame at `ood_sample`'s start, 2888 bytes: `log_n = 1` at `120`, R13's value at `136`, the
stack's buffer `0x62000` at `160`, the `ProverState` at `960` (the sponge, the proof's `Vec`: capacity 8, buffer
`0x61000`, length 0; the openings' `Vec` empty, zeros), RBP's value at `1696`, zeros elsewhere. -/
def frameO (r13 rbp : Nat) : List UInt8 :=
  List.replicate 120 0 ++ wordBytes (1 : Nat).toUInt64 ++ List.replicate 8 0 ++ wordBytes r13.toUInt64 ++
    List.replicate 16 0 ++ wordBytes (0x62000 : Nat).toUInt64 ++ List.replicate 792 0 ++ spongeBytes ++
    wordBytes (8 : Nat).toUInt64 ++ wordBytes (0x61000 : Nat).toUInt64 ++ wordBytes (0 : Nat).toUInt64 ++
    List.replicate 472 0 ++ wordBytes rbp.toUInt64 ++ List.replicate 1184 0

theorem length_frameO (r13 rbp : Nat) : (frameO r13 rbp).length = 2888 := by
  simp only [frameO, List.length_append, List.length_replicate, NativeRustc.length_wordBytes, length_spongeBytes]

/-- The live-ins' values: RBP and R13, the frame words `1696` and `136`. -/
abbrev rbpO : Nat := 0x1696
abbrev r13O : Nat := 0x136



/-- A word's bytes. -/
abbrev w (n : Nat) : List UInt8 := wordBytes n.toUInt64

/-- `n` zero bytes. -/
abbrev z (n : Nat) : List UInt8 := List.replicate n 0

/-- `n` zero words of `K`. -/
abbrev zs (n : Nat) : List K := List.replicate n 0

/-- Their bytes. -/
abbrev ks (n : Nat) : List UInt8 := (zs n).flatMap K.toBytes

/-- The table of `standard(1)` at `0x10000`, its evaluations at `0x11000`, its tables at `0x12000`. -/
abbrev nttP : BitVec 64 := 0x10000
abbrev nttEv : BitVec 64 := 0x11000
abbrev nttTb : BitVec 64 := 0x12000

/-- The scratch's cell at `0x37000`, its lines empty (the dangling `0x40`). -/
abbrev sc : BitVec 64 := 0x37000

/-- The one worker's scratch: its block of thread-local storage at `sc`, `SCRATCH` at offset `0`, its lines empty
(the dangling `0x40`). -/
abbrev scr : Scratches := ⟨fun _ ↦ sc, 0, fun _ ↦ (0x40, 0)⟩

/-- The stacks: one per entry state. -/
abbrev rspTw : BitVec 64 := 0x740000
abbrev rspRl : BitVec 64 := 0x710008
abbrev rspTr : BitVec 64 := 0x720008
abbrev rspRo : BitVec 64 := 0x730008
abbrev rspC : BitVec 64 := 0x750000
abbrev rspO : BitVec 64 := 0x760000
abbrev rspSt : BitVec 64 := 0x770008
abbrev rspM : BitVec 64 := 0x780008

/-- `FROBENIUS`'s bytes, irreducible: the deciders on the memory's regions would otherwise compute its 768 words. -/
@[irreducible] def frobW : List UInt8 := frobeniusBytes

theorem frobW_eq : frobW = frobeniusBytes := by unfold frobW; rfl

theorem length_frobW : frobW.length = 6144 := by
  simp only [frobW_eq, frobeniusBytes, frobeniusTable, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_flatMap, NativeRustc.length_wordBytes, List.map_const', List.length_map, List.length_range,
    List.sum_replicate, List.length_nil, smul_eq_mul]

/-- `keccak_f`'s round constants' bytes, irreducible as `frobW`. -/
@[irreducible] def rcW : List UInt8 := ProverAsm.Statement.Keccak.rcBytes

theorem rcW_eq : rcW = ProverAsm.Statement.Keccak.rcBytes := by unfold rcW; rfl

theorem length_rcW : rcW.length = 192 := by rw [rcW_eq]; decide

/-- The vtables' bytes before their `call` slots, zero, the `i`-th vtable at `base + 64 i`. -/
def vtHeads (base n : Nat) : List Ent :=
  (List.range n).map fun i ↦ (BitVec.ofNat 64 (base + 0x40 * i), vtableCall, z vtableCall)

/-- Their regions. -/
def vtHeadLay (base n : Nat) : List (BitVec 64 × Nat) :=
  (List.range n).map fun i ↦ (BitVec.ofNat 64 (base + 0x40 * i), vtableCall)

theorem vtHeads_lay (base n : Nat) : (vtHeads base n).map (fun e ↦ (e.1, e.2.1)) = vtHeadLay base n := by
  simp only [vtHeads, vtHeadLay, List.map_map]
  rfl

theorem vtHeads_len (base n : Nat) : ∀ e ∈ vtHeads base n, e.2.2.length = e.2.1 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact List.length_replicate

/-- A Merkle builder's header (`MerkleAt`): a `Direct` leaf hasher of `8`-byte rows from the zero state, the
`Vec` of `3` nodes at `2^61` and their base, `2` leaves, the cut `0`, the units' slices at `0xA1000` (`2` of
them), the flags' pointer and count `0`, the `Once` word `INCOMPLETE` (`3`), `2` leaves and the cut `0` again. -/
def mHdr : List UInt8 :=
  w 0 ++ w 8 ++ z 200 ++ z 8 ++ w 3 ++ w (2 ^ 61) ++ w 3 ++ w (2 ^ 61) ++ w 2 ++ w 0 ++ w 0xA1000 ++ w 2 ++
    z 8 ++ z 8 ++ w 3 ++ w 2 ++ w 0

/-- Its units' slices: level `j`'s counters at `2^60 + j 2^45`, one each. -/
def mUnits : List UInt8 := w (2 ^ 60) ++ w 1 ++ w (2 ^ 60 + 2 ^ 45) ++ w 1

/-- The regions. -/
def ents : List Ent := [
  -- `TOPOLOGY`: one performance worker, no efficiency worker, initialized.
  (0x2000, 8, w 1), (0x2000 + 8#64, 8, w 0), (0x2000 + 16#64, 4, z 4),
  -- `POOL` holds the pool at `0x4000`, initialized.
  (0x3000, 8, w 0x4000), (0x3000 + 8#64, 4, z 4),
  -- The pool: free locks, no payload, one worker at `0x5000`.
  (0x4000, 640, z 576 ++ w 0x5000 ++ w 1 ++ z 48),
  -- The worker: its thread's `Once` not complete (`1`), so no parker word.
  (0x5000, 24, z 8 ++ [1, 0, 0, 0] ++ z 12),
  -- The dispatcher's `WORKER_ID`, then `GLOBAL_PANIC_COUNT`: no thread has panicked.
  (0x6000, 16, z 16),
  -- The table of `standard(1)`.
  (nttP, 8, w 1), (off nttP 8, 8, w nttEv.toNat), (off nttP 16, 8, w (nttEvals 1).length),
  (off nttP 24, 8, w 1), (off (off nttP 24) 8, 8, w nttTb.toNat), (off (off nttP 24) 16, 8, w 1),
  (nttEv, 8, (nttEvals 1).flatMap K.toBytes), (nttTb, 6144, (nttTables 1).flatMap K.toBytes),
  -- The scratch's cell.
  (sc, 8, w 0), (off sc 8, 8, w 0), (off sc 16, 8, w 0x40), (off sc 24, 8, w 0), (off sc 32, 8, [0, 0, 0, 0, 0, 0, 0, 0]),
  -- `twiddle`'s stack.
  (rspTw - BitVec.ofNat 64 twiddleStack, 32, z 32),
  -- `run_layers`: its stack (`num_ntts = 1`, `first = outer = sub = 0`, no `live`) and its buffer.
  (rspRl, 56, w 0 ++ w 1 ++ w 0 ++ w 0 ++ w 0 ++ w 0 ++ w 0), (0x20000, 16, ks 2),
  -- `transform`: its stack (the sink's vtable `0x35000`), result, window, words, source, message, vtable.
  (rspTr, 16, w 0 ++ w 0x35000), (0x36000, 48, z 48),
  (0x30000, 8, w 0x31000), (off 0x30000 8, 8, w 2), (off 0x30000 16, 8, w 1), (off 0x30000 24, 8, w 0),
  (off 0x30000 32, 8, z 8), (0x31000, 16, z 16),
  (0x32000, 8, w 3), (off 0x32000 8, 8, w 0x33000), (off 0x32000 16, 8, w 1), (off 0x32000 24, 8, w 1),
  (0x33000, 8, ks 1), (off 0x35000 vtableCall, 8, w 0x34000),
  -- `rows`: its stack (one position), result, codeword (`Nothing`, one lane), message, positions.
  (rspRo, 16, w 0 ++ w 1), (0x40000, 24, z 24),
  (0x41000, 8, w 2), (off 0x41000 8, 8, w 1), (off 0x41000 16, 8, w 1), (off 0x41000 24, 8, w 1),
  (off 0x41000 32, 8, w 1), (off 0x41000 40, 8, w 1), (off 0x41000 48, 8, w 1),
  (0x42000, 8, ks 1), (off 0x43000 (8 * 0), 8, w 0),
  -- `commit_keeping`: its stack, message, result's fields.
  (rspC, 8, w 0), (0x50000, 16, ks 2), (0x51000, 32, z 32), (0x52000, 48, z 48), (0x53000, 72, z 72),
  (0x54000, 8, z 8), (0x55000, 40, z 40),
  -- `ood_sample`: its stack, the `ProverState` (the sponge, the proof's `Vec`), the stack's word, the claim.
  (rspO, 2888, frameO r13O rbpO), (0x62000, 8, ks 1),
  -- `twiddle`'s tables.
  (0x80000, 32, w 0 ++ w 1 ++ w 2 ++ w 3), (0x80020, 8, w 4), (0x80028, 8, w 8), (0x80030, 8, w 12),
  (0x80038, 8, w 63), (0x80040, 8, w 16),
  -- The runtime's 13 GOT slots, each holding `0x401000`, every runtime function's address.
  (0, 104, (List.replicate 13 (w 0x401000)).flatten),
  -- `standard`'s tables, `F64::inv`'s, `run_layers`' closures' and the zero word `transform` takes.
  (0x80060, 32, w 1 ++ w 2 ++ w 4 ++ w 8), (0x80080, 32, w 16 ++ w 32 ++ w 64 ++ w 128),
  (0x800A0, 32, w 256 ++ w 512 ++ w 1024 ++ w 2048), (0x800C0, 32, w 4096 ++ w 8192 ++ w 16384 ++ w 32768),
  (0x800E0, 32, w 65536 ++ w 131072 ++ w 262144 ++ w 524288),
  (0x80100, 32, w 1048576 ++ w 2097152 ++ w 4194304 ++ w 8388608),
  (0x80120, 32, w 16777216 ++ w 33554432 ++ w 67108864 ++ w 134217728),
  (0x80140, 32, w 268435456 ++ w 536870912 ++ w 1073741824 ++ w 2147483648),
  (0x80160, 32, w 4294967296 ++ w 8589934592 ++ w 17179869184 ++ w 34359738368),
  (0x80180, 32, w 68719476736 ++ w 137438953472 ++ w 274877906944 ++ w 549755813888),
  (0x801A0, 32, w 1099511627776 ++ w 2199023255552 ++ w 4398046511104 ++ w 8796093022208),
  (0x801C0, 32, w 17592186044416 ++ w 35184372088832 ++ w 70368744177664 ++ w 140737488355328),
  (0x801E0, 32, w 0 ++ w 1 ++ w 2 ++ w 3), (0x80200, 8, w 1), (0x80208, 8, w 4), (0x80210, 8, w 8),
  (0x80218, 8, w 12), (0x80220, 8, w 63), (0x80228, 8, w 16), (0x80230, 16, nibbleReduceBytes),
  (0x80240, 16, nibbleReduceBytes), (0x80260, 32, layersShuffleBytes), (0x80280, 32, layersShuffleBytes),
  (0x802A0, 32, layersShuffleBytes), (0x802C0, 8, z 8),
  -- The `ood_sample` fragment's callees' tables.
  (0x802D0, 16, reduceShuffleBytes), (0x802E0, 16, reduceShuffleBytes), (0x80300, 32, layersShuffleBytes),
  (0x80320, 16, reduceShuffleBytes), (0x80340, 32, layersShuffleBytes), (0x80360, 16, reduceShuffleBytes),
  (0x80370, 24, w 1 ++ z 16),
  -- `standard`: its stack and result.
  (rspSt, 8, w 0), (0x56000, 48, z 48),
  -- The proof's live buffer.
  (0x61000, 8, z 8),
  -- `FROBENIUS`.
  (0x81000, 6144, frobW),
  -- `keccak_f`'s round constants.
  (0x82800, 192, rcW),
  -- `mle_eval_par`: its stack, result, table of two words, point of one scalar.
  (rspM, 8, w 0), (0x64000, 24, z 24), (0x65000, 16, ks 2), (0x66000, 24, z 24),
  -- `IN_TASK@TLSLD`'s `tls_index` (offset `0`) and the thread's `IN_TASK` at `sc + 0x100`, clear.
  (0x67000, 16, z 16), (0x37100, 1, z 1),
  -- `WORKER_ID@TLSLD`'s `tls_index` (offset `0`).
  (0x68000, 16, z 16),
  -- The `call_mut` slot of the vtable `OnceLock::initialize` hands to `Once::call`.
  (claimOnceSlot.1, 8, wordBytes (Kraken.label! claimOnceClosureLabel).toUInt64),
  -- The Merkle builder of `CommitMerkle.lean`: its header, its units' slices, its nodes' buffer, its counters.
  (0xA0000, 328, mHdr), (0xA1000, 32, mUnits), (BitVec.ofNat 64 (2 ^ 61), 96, z 96),
  (BitVec.ofNat 64 (2 ^ 60), 8, z 8), (BitVec.ofNat 64 (2 ^ 60 + 2 ^ 45), 8, z 8),
  -- `absorb`'s tables but the round constants: `ZERO_STATE` and `hash_many_from_state_uninit`'s.
  (0x80400, 200, z 200), (0x80500, 32, ProverAsm.Statement.Keccak.rot8Shuffle),
  (0x80520, 32, ProverAsm.Statement.Keccak.rot56Shuffle),
  (0x80540, 8, w 0x8000000000000000), (0x80548, 8, w (LeanVM.Parameters.keccakRC.getD 22 0).toNat),
  (0x80550, 8, w (LeanVM.Parameters.keccakRC.getD 23 0).toNat)] ++
  -- The vtables' `call` slots, and their bytes before.
  vtEnts 0x90000 vtC ++ vtHeads 0x90000 vtC.length ++
  -- `SCRATCH@TLSLD`'s `tls_index` (offset `0`).
  [(0x69000, 16, z 16)]

/-- The regions' addresses and byte counts. -/
def lay : List (BitVec 64 × Nat) := [
  (0x2000, 8), (0x2000 + 8#64, 8), (0x2000 + 16#64, 4), (0x3000, 8), (0x3000 + 8#64, 4), (0x4000, 640),
  (0x5000, 24), (0x6000, 16),
  (nttP, 8), (off nttP 8, 8), (off nttP 16, 8), (off nttP 24, 8), (off (off nttP 24) 8, 8),
  (off (off nttP 24) 16, 8), (nttEv, 8), (nttTb, 6144),
  (sc, 8), (off sc 8, 8), (off sc 16, 8), (off sc 24, 8), (off sc 32, 8),
  (rspTw - BitVec.ofNat 64 twiddleStack, 32),
  (rspRl, 56), (0x20000, 16),
  (rspTr, 16), (0x36000, 48), (0x30000, 8), (off 0x30000 8, 8), (off 0x30000 16, 8), (off 0x30000 24, 8),
  (off 0x30000 32, 8), (0x31000, 16), (0x32000, 8), (off 0x32000 8, 8), (off 0x32000 16, 8),
  (off 0x32000 24, 8), (0x33000, 8), (off 0x35000 vtableCall, 8),
  (rspRo, 16), (0x40000, 24), (0x41000, 8), (off 0x41000 8, 8), (off 0x41000 16, 8), (off 0x41000 24, 8),
  (off 0x41000 32, 8), (off 0x41000 40, 8), (off 0x41000 48, 8), (0x42000, 8), (off 0x43000 (8 * 0), 8),
  (rspC, 8), (0x50000, 16), (0x51000, 32), (0x52000, 48), (0x53000, 72), (0x54000, 8), (0x55000, 40),
  (rspO, 2888), (0x62000, 8),
  (0x80000, 32), (0x80020, 8), (0x80028, 8), (0x80030, 8), (0x80038, 8), (0x80040, 8), (0, 104),
  (0x80060, 32), (0x80080, 32), (0x800A0, 32), (0x800C0, 32), (0x800E0, 32), (0x80100, 32), (0x80120, 32),
  (0x80140, 32), (0x80160, 32), (0x80180, 32), (0x801A0, 32), (0x801C0, 32), (0x801E0, 32), (0x80200, 8),
  (0x80208, 8), (0x80210, 8), (0x80218, 8), (0x80220, 8), (0x80228, 8), (0x80230, 16), (0x80240, 16),
  (0x80260, 32), (0x80280, 32), (0x802A0, 32), (0x802C0, 8),
  (0x802D0, 16), (0x802E0, 16), (0x80300, 32), (0x80320, 16), (0x80340, 32), (0x80360, 16), (0x80370, 24),
  (rspSt, 8), (0x56000, 48), (0x61000, 8), (0x81000, 6144), (0x82800, 192),
  (rspM, 8), (0x64000, 24), (0x65000, 16), (0x66000, 24), (0x67000, 16), (0x37100, 1), (0x68000, 16),
  claimOnceSlot,
  (0xA0000, 328), (0xA1000, 32), (BitVec.ofNat 64 (2 ^ 61), 96), (BitVec.ofNat 64 (2 ^ 60), 8),
  (BitVec.ofNat 64 (2 ^ 60 + 2 ^ 45), 8),
  (0x80400, 200), (0x80500, 32), (0x80520, 32), (0x80540, 8), (0x80548, 8), (0x80550, 8)] ++
    vtLay 0x90000 vtC.length ++ vtHeadLay 0x90000 vtC.length ++ [(0x69000, 16)]

theorem lay_eq : ents.map (fun e ↦ (e.1, e.2.1)) = lay := by
  rw [ents, List.map_append, List.map_append, List.map_append, vtEnts_lay, vtHeads_lay]
  rfl

theorem layOk : LayOk lay := by decide +kernel

theorem length_gotW : ((List.replicate 13 (w 0x401000)).flatten).length = 104 := by decide

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by
  rw [ents, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨⟨?_, vtEnts_len _ _⟩, vtHeads_len _ _⟩, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  simp only [NativeRustc.length_wordBytes, length_flatMap_toBytes, length_nttTables, length_nttEvals_one,
    length_frameO, length_frobW, length_rcW, length_gotW, mHdr, mUnits, nibbleReduceBytes, layersShuffleBytes, reduceShuffleBytes,
    ProverAsm.Statement.Keccak.rot8Shuffle, ProverAsm.Statement.Keccak.rot56Shuffle, List.length_map, List.length_range,
    List.length_append,
    List.length_replicate,
    List.length_cons, List.length_nil]
  simp only [and_true]

/-- The memory. -/
def dm : DataMem := storeAll {} ents

/-- Writing bytes elsewhere keeps a byte. -/
theorem get?_storeBytes_out {d : DataMem} {base p : BitVec 64} {bs : List UInt8}
    (h : ∀ i < bs.length, base + BitVec.ofNat 64 i ≠ p) : (storeBytes d base bs).get? p = d.get? p := by
  have key : ∀ (l : List (UInt8 × Nat)) (m : DataMem), (∀ x ∈ l, base + BitVec.ofNat 64 x.2 ≠ p) →
      (l.foldl (fun m (b, i) => m.insert (base + BitVec.ofNat 64 i) b) m).get? p = m.get? p := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro m hy
      simp only [List.foldl_cons]
      rw [ih _ fun x hx ↦ hy x (List.mem_cons_of_mem _ hx)]
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hbf : (base + BitVec.ofNat 64 y.2 == p) = false := beq_false_of_ne (hy y List.mem_cons_self)
      simp [hbf]
  exact key _ _ fun x hx ↦ h x.2 (by
    obtain ⟨b, i⟩ := x
    have := List.mem_zipIdx hx
    simp at this ⊢
    omega)

/-- Writing regions elsewhere keeps a byte. -/
theorem get?_storeAll_out (p : BitVec 64) : ∀ (l : List Ent) (d : DataMem),
    (∀ e ∈ l, ∀ i < e.2.2.length, e.1 + BitVec.ofNat 64 i ≠ p) → (storeAll d l).get? p = d.get? p
  | [], _, _ => rfl
  | e :: l, d, h => by
    show (storeAll (storeBytes d e.1 e.2.2) l).get? p = d.get? p
    rw [get?_storeAll_out p l _ fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'),
      get?_storeBytes_out (h e List.mem_cons_self)]

/-- **The hole is unmapped** in the witness's memory: every region ends below `2 ^ 62`. -/
theorem holeUnmapped_dm : HoleUnmapped dm := fun q hq => by
  have hl : ∀ r ∈ lay, r.1.toNat + r.2 ≤ 2 ^ 62 := by decide +kernel
  unfold dm
  rw [get?_storeAll_out q ents {} fun e he i hi he' ↦ ?_]
  · simp
  have hm : (e.1, e.2.1) ∈ lay := lay_eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩
  have hr := hl _ hm
  rw [ents_len e he] at hi
  simp only at hr
  have e1 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have := hq.1
  rw [← he', e1] at this
  omega

/-- Region `i` of the memory holds its bytes. -/
theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} ents_len (lay_eq ▸ layOk) _ (List.getElem_mem h)

/-- The Merkle builder's regions (`CommitMerkle.lean`). -/
theorem hold_mHdr : HoldsAt dm 0xA0000 mHdr := hold 110 (by decide)
theorem hold_mUnits : HoldsAt dm 0xA1000 mUnits := hold 111 (by decide)
theorem hold_mNodes : HoldsAt dm (BitVec.ofNat 64 (2 ^ 61)) (z 96) := hold 112 (by decide)
theorem hold_mCnt0 : HoldsAt dm (BitVec.ofNat 64 (2 ^ 60)) (z 8) := hold 113 (by decide)
theorem hold_mCnt1 : HoldsAt dm (BitVec.ofNat 64 (2 ^ 60 + 2 ^ 45)) (z 8) := hold 114 (by decide)

/-- The number in `n` bytes from byte `j` of region `i`. -/
theorem word (i : Nat) (hi : i < ents.length) (j n : Nat) (hj : j + n ≤ ents[i].2.2.length) :
    wordOf dm (ents[i].1 + BitVec.ofNat 64 j) n =
      ((List.range n).map fun k ↦ (ents[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum :=
  wordOf_at (hold i hi) j n hj

/-- The number in the first `n` bytes of region `i`. -/
theorem word0 (i : Nat) (hi : i < ents.length) (n : Nat) (hn : n ≤ ents[i].2.2.length) :
    wordOf dm ents[i].1 n = ((List.range n).map fun k ↦ (ents[i].2.2.getD k 0).toNat * 256 ^ k).sum :=
  wordOf_base (hold i hi) n hn

/-- The `n` bytes from byte `j` of a region. -/
theorem hold_sub {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (j n : Nat)
    (hn : j + n ≤ bs.length) : HoldsAt d (a + BitVec.ofNat 64 j) ((bs.drop j).take n) := fun i hi ↦ by
  rw [List.length_take, List.length_drop] at hi
  rw [add_ofNat_add, h (j + i) (by omega), List.getElem_take, List.getElem_drop]

/-! ## What the entry states share -/

theorem noWrap_of {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) : NoWrap a n := h

/-- The slot of the `j`-th of `runtimeSyms` at `g + 8 j` is the number `g + 8 j`. -/
theorem toNat_gotAddr [Kraken.Labels] {g : Nat} (hg : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (g + 8 * runtimeSyms.idxOf l))
    (hgn : g + 104 ≤ 2 ^ 64) {l : Label} (hl : l ∈ runtimeSyms) :
    (gotAddr l).toNat = g + 8 * runtimeSyms.idxOf l := by
  have := runtimeSyms_idxOf_lt l hl
  rw [hg l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- With the runtime's GOT slots the 13 words from `g`, the `n` bytes from `a`, not wrapping around
and apart from the 104 bytes, hold none of them. -/
theorem gotApart_at [Kraken.Labels] {g : Nat} (hg : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (g + 8 * runtimeSyms.idxOf l))
    {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (hgn : g + 104 ≤ 2 ^ 64)
    (h : g + 104 ≤ a.toNat ∨ a.toNat + n ≤ g) : GotApart a n := by
  intro l hl i hi hr
  have := runtimeSyms_idxOf_lt l hl
  have hgl := toNat_gotAddr hg hgn hl
  simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hgl] at hr
  omega

/-- With the runtime's GOT slots the 13 words from `g`, a byte of a `SCRATCH` cell at `c`, not
wrapping around and apart from the 104 bytes, is none of them (`TlsScratch`'s last clause). -/
theorem gotApart_cell [Kraken.Labels] {g : Nat}
    (hg : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (g + 8 * runtimeSyms.idxOf l))
    {c : BitVec 64} (hw : c.toNat + scratchCellBytes ≤ 2 ^ 64) (hgn : g + 104 ≤ 2 ^ 64)
    (h : g + 104 ≤ c.toNat ∨ c.toNat + scratchCellBytes ≤ g) {p : BitVec 64}
    (hp : InRange c scratchCellBytes p) : GotApart p 1 := by
  unfold InRange scratchCellBytes at hp
  unfold scratchCellBytes at hw h
  exact gotApart_at hg (by have := p.isLt; omega) hgn (by bv_omega)

/-- **The pool at a dispatch** on one worker: the `Pool` at `0x4000`, the worker at `0x5000` not started (its
`Once` word not `0`), a runtime that owns nothing, `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, `WORKER_ID` at
`0x6000`, `GLOBAL_PANIC_COUNT` and the GOT slots (the 13 words from `g`) below the pool or above the worker,
`IN_TASK` above the worker. -/
theorem poolPre_one [Kraken.Labels] {d : DataMem} {σ : RtState} {it : BitVec 64} {g : Nat}
    (hpool : PoolAt 0x4000 0x5000 1 d) (honce : ¬ WordAt d (onceAddr 0x5000 0) 4 0) (hown : ∀ q, ¬ σ.own q)
    (htopo : addrOf topologyLabel = (0x2000 : BitVec 64)) (hpl : addrOf poolLabel = (0x3000 : BitVec 64))
    (hpanic : (addrOf globalPanicCountLabel).toNat + 8 ≤ 0x4000 ∨
      0x5018 ≤ (addrOf globalPanicCountLabel).toNat ∧ (addrOf globalPanicCountLabel).toNat + 8 ≤ 2 ^ 64)
    (hg : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (g + 8 * runtimeSyms.idxOf l))
    (hgw : g + 104 ≤ 0x4000 ∨ 0x5018 ≤ g ∧ g + 104 ≤ 2 ^ 64) (hit : 0x5018 ≤ it.toNat) :
    PoolPre 0x4000 0x5000 1 it 0x6000 σ d := by
  have hmem : ∀ q, PoolMem 0x4000 0x5000 1 d q → 0x4000 ≤ q.toNat ∧ q.toNat < 0x5018 := by
    rintro q (hq | hq | ⟨i, hi, hz, -⟩)
    · simp only [InRange, poolBytes] at hq
      bv_omega
    · simp only [InRange, workerBytes] at hq
      bv_omega
    · obtain rfl : i = 0 := by omega
      exact absurd hz honce
  have off : ∀ q, (q.toNat < 0x4000 ∨ 0x5018 ≤ q.toNat) → ¬ PoolMem 0x4000 0x5000 1 d q := fun q h hq ↦ by
    have := hmem q hq
    omega
  refine ⟨hpool, by unfold Apart poolBytes workerBytes; decide, fun q hq ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩,
    off it (.inr hit), fun i hi ↦ off _ (.inr (by bv_omega)), fun q _ ↦ hown q, fun l hl i hi ↦ off _ ?_,
    fun i hi h0 ↦ absurd (by obtain rfl : i = 0 := (by omega); exact h0) honce⟩
  · refine off q ?_ hq
    unfold DispatchStatics at hs
    rw [htopo, hpl] at hs
    rcases hs with hs | hs | hs <;> simp only [InRange, topoBytes, poolStaticBytes] at hs <;> bv_omega
  · refine off q ?_ hq
    simp only [InRange] at hs
    bv_omega
  · have := runtimeSyms_idxOf_lt l hl
    have hgl := toNat_gotAddr hg (by omega) hl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hgl]
    omega

/-- The 12 words from `g` of a region at `g` whose bytes give `v` in each word. -/
theorem gotWords_of {d : DataMem} {g v : Nat} {bs : List UInt8} (h : HoldsAt d (BitVec.ofNat 64 g) bs)
    (hl : 104 ≤ bs.length) (hv : ∀ j < 13, ((List.range 8).map fun i ↦ (bs.getD (8 * j + i) 0).toNat * 256 ^ i).sum = v) :
    ∀ j < 13, WordAt d (BitVec.ofNat 64 (g + 8 * j)) 8 v := by
  intro j hj
  rw [BitVec.ofNat_add]
  exact ⟨mapped_at h (8 * j) 8 (by omega), (wordOf_at h (8 * j) 8 (by omega)).trans (hv j hj)⟩

/-- With the runtime's GOT slots the 13 words from `g`, each holding `v`, every runtime symbol's
label: the slots of a runtime that owns nothing, its live blocks apart from them. -/
theorem gotSlots_at [Kraken.Labels] {σ : RtState} {d : DataMem} {g v : Nat}
    (hg : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (g + 8 * runtimeSyms.idxOf l))
    (hv : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = v)
    (hw : ∀ j < 13, WordAt d (BitVec.ofNat 64 (g + 8 * j)) 8 v) (hgn : g + 104 ≤ 2 ^ 64) (ho : ∀ p, ¬ σ.own p)
    (hl : ∀ b ∈ σ.live, b.1.toNat + b.2 ≤ 2 ^ 64 ∧ (g + 104 ≤ b.1.toNat ∨ b.1.toNat + b.2 ≤ g)) :
    GotSlots σ d := by
  refine ⟨fun l hl' ↦ ⟨?_, ?_, fun _ _ ↦ ho _⟩, fun b hb ↦ gotApart_at hg (hl b hb).1 hgn (hl b hb).2,
    gotPairwise_of (base := g) fun l hl' ↦ toNat_gotAddr hg hgn hl'⟩
  · rw [hg l hl', hv l hl']; exact hw _ (runtimeSyms_idxOf_lt l hl')
  · have := runtimeSyms_idxOf_lt l hl'
    rw [NoWrap, toNat_gotAddr hg hgn hl']; omega

/-- The slot of the `j`-th of `runtimeSyms` is at `8 j`. -/
theorem gotAddr_dm : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0 + 8 * runtimeSyms.idxOf l) :=
  by decide +kernel

/-- The runtime's GOT slots, the 13 words from `0` (`gotSlotAt`), hold `0`, every runtime
symbol's label. -/
theorem gotSlots_dm : GotSlots σ dm :=
  gotSlots_at (g := 0) (v := 0x401000) gotAddr_dm (by decide)
    (gotWords_of (hold 64 (by decide) : HoldsAt dm (BitVec.ofNat 64 0) (List.replicate 13 (w 0x401000)).flatten) (by decide) (by decide +kernel))
    (by decide) (fun _ h ↦ h) (by decide)

/-- The labels put the `i`-th vtable of `vtC` at `0x90000 + 64 i`. -/
theorem vtC_addr : ∀ i < vtC.length, addrOf (vtC.getD i default).1 = BitVec.ofNat 64 (0x90000 + 0x40 * i) := by
  decide +kernel

/-- The vtables `vtC` hold their functions. -/
theorem vtablesAt_vtC : VtablesAt dm vtC :=
  vtablesAt_ents (by decide) vtC_addr fun e he ↦
    holdsAt_storeAll ents {} ents_len (lay_eq ▸ layOk) e
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))

/-- A vtable of `vtC` is data memory, its bytes before the `call` slot and the slot. -/
theorem mapped_vtC {v : Label × Label} (hv : v ∈ vtC) : Mapped dm (addrOf v.1) (vtableCall + 8) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hg : vtC.getD i default = vtC[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have ha := vtC_addr i hi
  rw [hg] at ha
  rw [ha]
  have hh : HoldsAt dm (BitVec.ofNat 64 (0x90000 + 0x40 * i)) (z vtableCall) :=
    holdsAt_storeAll ents {} ents_len (lay_eq ▸ layOk) _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
  have hs := holdsAt_storeAll ents {} ents_len (lay_eq ▸ layOk) _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
  have hc : vtableCall = 40 := rfl
  intro j hj
  by_cases hj' : j < vtableCall
  · exact mapped_of hh vtableCall (by simp) j hj'
  · have := mapped_of hs 8 (by simp [NativeRustc.length_wordBytes]) (j - vtableCall) (by omega)
    simp only at this
    rwa [← BitVec.ofNat_add, show 0x90000 + 0x40 * i + vtableCall + (j - vtableCall) = 0x90000 + 0x40 * i + j by
      omega, BitVec.ofNat_add] at this

/-- The vtables `ood_sample`'s callees publish are data memory. -/
theorem mapped_vt_ood (vs : List (Label × Label)) (hs : ∀ v ∈ vs, v ∈ vtC) :
    ∀ r ∈ vtableRegions (dispatchVtables vs), Mapped dm r.1 r.2 := by
  intro r hr
  simp only [vtableRegions, dispatchVtables, List.map_map, List.mem_map] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  exact mapped_vtC (hs v hv)

theorem mapped_vt_mle : ∀ r ∈ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)), Mapped dm r.1 r.2 :=
  mapped_vt_ood (mleEvalVtables ++ fillEqVtables) fun _ h ↦ by simp only [vtC, List.mem_append] at h ⊢; tauto

theorem mapped_vt_fillEq : ∀ r ∈ vtableRegions (dispatchVtables fillEqVtables), Mapped dm r.1 r.2 :=
  mapped_vt_ood fillEqVtables fun _ h ↦ by simp only [vtC, List.mem_append] at h ⊢; tauto

theorem vtablesAt_transform : VtablesAt dm transformVtables := vtablesAt_sub vtablesAt_vtC fun _ h ↦ by
  simp only [vtC, List.mem_append] at h ⊢; tauto

theorem vtablesAt_rows : VtablesAt dm rowsVtables := vtablesAt_sub vtablesAt_vtC fun _ h ↦ by
  simp only [vtC, List.mem_append] at h ⊢; tauto

theorem vtablesAt_commit : VtablesAt dm (commitVtables ++ transformVtables) :=
  vtablesAt_sub vtablesAt_vtC fun _ h ↦ by
    simp only [vtC, List.mem_append] at h ⊢; tauto

/-- The `call_mut` slot `absorb`'s `Once::call` calls through holds the closure. -/
theorem claimOnceVtableAt_dm : ClaimOnceVtableAt dm :=
  ⟨ProverAsm.Witness.TranscriptTier.wordAt8 (hold 109 (by decide) :
      HoldsAt dm claimOnceSlot.1 (wordBytes (Kraken.label! claimOnceClosureLabel).toUInt64)),
    by unfold NoWrap; decide +kernel⟩

theorem vtablesAt_ood : VtablesAt dm (mleEvalVtables ++ fillEqVtables) :=
  vtablesAt_sub vtablesAt_vtC fun _ h ↦ by
    simp only [vtC, List.mem_append] at h ⊢; tauto

theorem rtPre (m : MachineData) (hd : m.dmem = dm) (hg : GotOffStack m 0) (h : StackOk m 0) : RtPre rt 0 σ m :=
  ⟨h, trivial,
    ⟨fun _ _ _ _ h ↦ h, by unfold LiveDisjoint Apart; decide, fun b hb ↦ by
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨hd ▸ mapped_of (hold 99 (by decide)) 8 (by decide), noWrap_of (by decide), by decide⟩
      · exact ⟨hd ▸ mapped_of (hold 5 (by decide)) 640 (by decide), noWrap_of (by decide), by decide⟩
      · exact ⟨hd ▸ mapped_of (hold 6 (by decide)) 24 (by decide), noWrap_of (by decide), by decide⟩⟩,
    fun _ _ h ↦ h, hd ▸ gotSlots_dm, hg⟩

theorem stackOk0 (m : MachineData) (i : Nat) (hi : i < ents.length) (hr : rspOf m = ents[i].1)
    (hd : m.dmem = dm) (hl : 8 ≤ ents[i].2.2.length) (hno : (rspOf m).toNat + 8 ≤ 2 ^ 64) : StackOk m 0 := by
  refine ⟨Nat.zero_le _, hno, ?_⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, hd, hr]
  exact mapped_of (hold i hi) 8 hl

/-- `OffStack`, unfolded so that it decides. -/
abbrev OffStackD (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧
    (a.toNat + n ≤ (rspOf m - BitVec.ofNat 64 S).toNat ∨ (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ a.toNat)

theorem regions_of (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat))
    (h1 : ∀ r ∈ rs, OffStackD m S r.1 r.2)
    (h2 : rs.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
    (h3 : ∀ r ∈ rs, 104 ≤ r.1.toNat) :
    Regions σ m S rs :=
  ⟨fun r hr ↦ ⟨h1 r hr, fun _ _ h ↦ h, gotApart_at gotAddr_dm (h1 r hr).1 (by decide)
    (Or.inl (h3 r hr))⟩, h2⟩

theorem regionsApart_of (rs rs' : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, ∀ r' ∈ rs', r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
      (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)) : RegionsApart rs rs' := by
  rintro p ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
  obtain ⟨hn, hn', hd⟩ := h r hr r' hr'
  simp only [InRange, BitVec.toNat_sub] at h1 h2
  have := r.1.isLt
  have := r'.1.isLt
  have := p.isLt
  omega

/-- The scratch: its cell at `0x37000`, its lines empty. -/
theorem scratchAt_dm : ScratchAt dm (scratchCell sc 0) (0x40, 0) := by
  rw [show scratchCell sc 0 = sc by decide]
  exact ⟨⟨mapped_of (hold 16 (by decide)) 8 (by decide), (word0 16 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (hold 17 (by decide)) 8 (by decide), (word0 17 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (hold 18 (by decide)) 8 (by decide), (word0 18 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨0, ⟨mapped_of (hold 19 (by decide)) 8 (by decide), (word0 19 (by decide) 8 (by decide)).trans (by decide)⟩,
      le_refl _⟩,
    ⟨0, ⟨mapped_of (hold 20 (by decide)) 1 (by decide), (word0 20 (by decide) 1 (by decide)).trans (by decide)⟩,
      Or.inl rfl⟩, by decide, noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mapped_cell fun k hk ↦ by
      interval_cases k
      · exact mapped_of (hold 16 (by decide)) 8 (by decide)
      · exact mapped_of (hold 17 (by decide)) 8 (by decide)
      · exact mapped_of (hold 18 (by decide)) 8 (by decide)
      · exact mapped_of (hold 19 (by decide)) 8 (by decide)
      · exact mapped_of (hold 20 (by decide)) 8 (by decide),
    noWrap_of (by decide)⟩

/-- The one worker's scratch. -/
theorem tlsScratch : TlsScratch σ 1 scr.tbs scr.off scr.lines dm := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨scratchAt_dm, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij,
    fun _ hp ↦ ⟨fun h ↦ h, gotApart_cell gotAddr_dm (c := sc) (by decide) (by decide) (.inl (by decide))
      (by rwa [show scratchCell (scr.tbs 0) scr.off = sc by decide] at hp),
      fun h ↦ absurd h (Nat.not_lt_zero _)⟩⟩

/-- The pool: one started thread, at `0x4000`, its worker at `0x5000`; `WORKER_ID` at `0x6000`, worker `0`;
`IN_TASK` at `sc + 0x100`, above the worker; `WORKER_ID` at `sc` plus its `@DTPOFF`. -/
theorem poolReady : PoolReady σ 1 0x4000 0x5000 0x6000 scr dm := by
  have honce : ¬ WordAt dm (onceAddr 0x5000 0) 4 0 := by
    rintro ⟨-, hz⟩
    exact absurd ((word 6 (by decide) 8 4 (by decide)).symm.trans hz) (by decide)
  refine ⟨⟨1, 0, ?_, ?_, ?_, rfl, le_refl _⟩, poolPre_one ?_ honce (fun _ h ↦ h) addr_topology addr_pool
    (by rw [addr_panic]; decide) gotAddr_dm (by decide) (by decide), ⟨0, ⟨mapped_of (hold 7 (by decide)) 8 (by decide),
    (word0 7 (by decide) 8 (by decide)).trans (by decide)⟩, Nat.one_pos⟩, tlsScratch, by decide,
    by unfold NoWrap; decide, by decide, by decide, fun i hi ho ↦ by
      obtain rfl : i = 0 := by omega
      exact absurd ho honce⟩
  · rw [addr_topology]
    exact ⟨mapped_of (hold 0 (by decide)) 8 (by decide), (word0 0 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addr_topology]
    exact ⟨mapped_of (hold 1 (by decide)) 8 (by decide), (word0 1 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addr_topology]
    exact ⟨mapped_of (hold 2 (by decide)) 4 (by decide), (word0 2 (by decide) 4 (by decide)).trans (by decide)⟩
  · unfold PoolAt
    rw [addr_pool]
    have hp := mapped_of (hold 5 (by decide)) 640 (by decide)
    have hw := mapped_of (hold 6 (by decide)) 24 (by decide)
    refine ⟨⟨mapped_of (hold 3 (by decide)) 8 (by decide), (word0 3 (by decide) 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_of (hold 4 (by decide)) 4 (by decide), (word0 4 (by decide) 4 (by decide)).trans (by decide)⟩,
      hp, noWrap_of (by decide),
      ⟨mapped_at (hold 5 (by decide)) 536 5 (by decide), (word 5 (by decide) 536 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (hold 5 (by decide)) 544 5 (by decide), (word 5 (by decide) 544 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (hold 5 (by decide)) 552 8 (by decide), (word 5 (by decide) 552 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (hold 5 (by decide)) 576 8 (by decide), (word 5 (by decide) 576 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (hold 5 (by decide)) 584 8 (by decide), (word 5 (by decide) 584 8 (by decide)).trans (by decide)⟩,
      hw, noWrap_of (by decide), ?_, ?_⟩
    · rintro q (hq | hq | ⟨i, hi, ⟨-, hz⟩, -⟩)
      · exact mapped_inRange hp hq
      · exact mapped_inRange hw hq
      · obtain rfl : i = 0 := by omega
        have := (word 6 (by decide) 8 4 (by decide)).symm.trans hz
        exact absurd this (by decide)
    · rw [NoPanic, show addrOf globalPanicCountLabel = (0x6000 : BitVec 64) + BitVec.ofNat 64 8 by decide]
      exact ⟨mapped_at (hold 7 (by decide)) 8 8 (by decide), (word 7 (by decide) 8 8 (by decide)).trans (by decide)⟩

/-- The table of `standard(1)`. -/
theorem nttAt_dm : NttAt dm nttP nttEv nttTb 1 :=
  ⟨⟨⟨1, usizeAt_of (hold 8 (by decide)) (by decide), usizeAt_of (hold 9 (by decide)) (by decide),
      usizeAt_of (hold 10 (by decide)) (by rw [length_nttEvals_one]; decide), by rw [length_nttEvals_one],
      by decide, by decide, by decide⟩,
    ⟨by show _ + _ ≤ _; rw [length_nttEvals_one]; decide, hold 14 (by decide)⟩⟩,
   ⟨1, usizeAt_of (hold 11 (by decide)) (by decide), usizeAt_of (hold 12 (by decide)) (by decide),
      usizeAt_of (hold 13 (by decide)) (by decide), le_refl _, by decide, by decide, by decide⟩,
   ⟨by show _ + _ ≤ _; rw [length_nttTables]; decide, hold 15 (by decide)⟩⟩

theorem nttRegions_eq : nttRegions nttP nttEv nttTb 1 = [(nttP, 48), (nttEv, 8), (nttTb, 6144)] := by
  simp [nttRegions, length_nttEvals_one]

theorem scratchPre (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ scr.regions 1, ∀ r' ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
      (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)) : ScratchPre 1 scr rs :=
  regionsApart_of _ _ h

/-! ## The read-only tables -/

/-- The tables `ts` hold, each the region `tabIdx` gives, off the `n` bytes of stack of `m`. -/
theorem tablesAt_of (m : MachineData) (hm : m.dmem = dm) (n : Nat) (ts : List (Label × List UInt8))
    (h : ∀ t ∈ ts, ∃ hi : tabIdx t.1 < ents.length, ents[tabIdx t.1].1 = (Kraken.label! t.1).toBitVec ∧
      ents[tabIdx t.1].2.2 = t.2 ∧ (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 ∧
      OffStackD m n (Kraken.label! t.1).toBitVec t.2.length) :
    TablesAt m n ts := by
  intro t ht
  obtain ⟨hi, ha, hb, hal, hs⟩ := h t ht
  have hh := hold (tabIdx t.1) hi
  rw [ha, hb] at hh
  rw [TableAt, TableDataAt, BufAt, hm]
  exact ⟨⟨hh, hal⟩, mapped_of hh _ (le_refl _), hs.1, hs.2⟩

theorem tablesAt_append [Kraken.Labels] {m : MachineData} {n : Nat} {ts ts' : List (Label × List UInt8)} (h : TablesAt m n ts)
    (h' : TablesAt m n ts') : TablesAt m n (ts ++ ts') :=
  fun t ht ↦ (List.mem_append.mp ht).elim (h t) (h' t)

/-- The tables' regions are data memory where the tables hold. -/
theorem mapped_tables [Kraken.Labels] {m : MachineData} {n : Nat} {ts : List (Label × List UInt8)}
    (h : TablesAt m n ts) : ∀ r ∈ tableRegions ts, Mapped m.dmem r.1 r.2 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact (h t ht).2.1

/-- The round constants' bytes are data memory where they hold. -/
theorem mapped_rc [Kraken.Labels] {d : DataMem} (h : TranscriptTier.RcAt d) :
    Mapped d TranscriptTier.rcAddr TranscriptTier.rcSize := fun i hi ↦ by
  rw [h i (by rw [← rcW_eq, length_rcW]; exact hi)]; rfl

/-- Regions of two lists, each data memory, are. -/
theorem mapped_regions_append {d : DataMem} {xs ys : List (BitVec 64 × Nat)}
    (hx : ∀ r ∈ xs, Mapped d r.1 r.2) (hy : ∀ r ∈ ys, Mapped d r.1 r.2) : ∀ r ∈ xs ++ ys, Mapped d r.1 r.2 :=
  fun r hr ↦ (List.mem_append.mp hr).elim (hx r) (hy r)

/-- `FROBENIUS` at `0x81000`, its bytes the stored ones by definition (`hold`), not decided. -/
theorem frobeniusAt (m : MachineData) (hm : m.dmem = dm) (n : Nat) (hs : OffStackD m n 0x81000 6144) :
    TablesAt m n frobeniusTables := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  have hh : HoldsAt dm 0x81000 frobeniusBytes := frobW_eq ▸ hold 100 (by decide)
  have ha : (Kraken.label! frobeniusLabel).toBitVec = 0x81000 := by decide
  have hl : frobeniusBytes.length = 6144 := frobW_eq ▸ length_frobW
  rw [TableAt, TableDataAt, BufAt, hm, ha, hl]
  exact ⟨⟨hh, by decide⟩, mapped_of hh _ hl.ge, hs.1, hs.2⟩

/-- The round constants at `0x82800`. -/
theorem rcAt_dm : TranscriptTier.RcAt dm := by
  have ha : TranscriptTier.rcAddr = (0x82800 : BitVec 64) := by decide
  unfold TranscriptTier.RcAt
  rw [ha, ← rcW_eq]
  exact hold 101 (by decide)

/-- `GLOBAL_PANIC_COUNT`, at `0x6008`, is data memory. -/
theorem mapped_panic : ∀ r ∈ [(TranscriptTier.panicCountAddr, 8)], Mapped dm r.1 r.2 := by
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  rw [show TranscriptTier.panicCountAddr = (0x6000 : BitVec 64) + BitVec.ofNat 64 8 by decide]
  exact mapped_at (hold 7 (by decide)) 8 8 (by decide)

/-- `GLOBAL_PANIC_COUNT` and the round constants are data memory. -/
theorem mapped_panicRc :
    ∀ r ∈ [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)],
      Mapped dm r.1 r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact mapped_panic _ (List.mem_singleton_self _)
  · rw [List.mem_singleton] at hr
    subst hr
    exact mapped_rc rcAt_dm

/-- `GLOBAL_PANIC_COUNT`, the round constants and the `call_mut` slot of `absorb`'s `Once::call` are data memory. -/
theorem mapped_panicRcSlot :
    ∀ r ∈ [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot],
      Mapped dm r.1 r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact mapped_panic _ (List.mem_singleton_self _)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact mapped_rc rcAt_dm
  rw [List.mem_singleton] at hr
  subst hr
  exact mapped_of (hold 109 (by decide)) 8 (by decide)

/-! ## `twiddle` -/

def sTw : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspTw, rdi := UInt64.ofBitVec nttP, rsi := 0, rdx := 0 }, dmem := dm }

/-- **`twiddle(0, 0)` of `standard(1)`'s preconditions hold.** -/
theorem twiddle_pre : TwiddlePre 1 0 0 sTw := by
  refine ⟨⟨by decide, by decide, mapped_of (hold 21 (by decide)) 32 (by decide)⟩,
    tablesAt_of sTw rfl _ _ (by decide),
    ⟨nttEv, nttTb, nttAt_dm, ?_⟩, by decide, rfl, by decide, rfl, by decide⟩
  rw [show reg sTw .rdi = nttP from rfl, nttRegions_eq]
  exact fun r hr ↦ (show ∀ r ∈ [(nttP, 48), (nttEv, 8), (nttTb, 6144)], OffStackD sTw twiddleStack r.1 r.2 by
    decide) r hr

/-! ## `run_layers` -/

def sRl : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspRl, rdi := UInt64.ofBitVec nttP, rsi := 0x20000, rdx := 2,
              rcx := 0, r8 := 0, r9 := 1 },
    dmem := dm }

/-- The one layer of `standard(1)` on two rows, one word each, from `0x20000`. -/
def aRl : RunLayersArgs := ⟨1, 1, 0x20000, zs 2, none, 1, 0, 0, 0, none⟩

/-- `memcpy`'s GOT slot, the sixth of the runtime's at `40` (`gotSlots_dm`), holds `0x401000`, its label; it is
apart from the stack and from the buffer. -/
theorem runLayers_got : GotAt sRl 0 [(aRl.bufPtr, 8 * aRl.buf.length)] ["memcpy"] := by
  have hg : gotAddr "memcpy" = 40#64 := (gotAddr_dm "memcpy" (by decide)).trans (by decide)
  refine ⟨fun l hl ↦ ?_, List.pairwise_singleton _ _⟩
  obtain rfl := List.mem_singleton.mp hl
  refine ⟨fun i hi ↦ ?_, by rw [hg]; unfold NoWrap; decide, by rw [hg]; unfold Apart; decide, fun r hr ↦ ?_⟩
  · have hz : (Kraken.label! "memcpy").toBitVec.toInt = 0x401000 := by decide
    simp only [hz, Int.toBytes_length] at hi ⊢
    have hh : HoldsAt dm (BitVec.ofNat 64 0) (List.replicate 13 (w 0x401000)).flatten := hold 64 (by decide)
    have h := hh (40 + i) (by rw [length_gotW]; omega)
    rw [hg, show (40#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 0 + BitVec.ofNat 64 (40 + i) by
      rw [BitVec.ofNat_add, BitVec.zero_add]]
    refine h.trans ?_
    congr 1
    clear h hh
    interval_cases i <;> decide +revert
  · obtain rfl := List.mem_singleton.mp hr
    rw [hg]; unfold Apart; decide

/-- **`run_layers`' preconditions hold.** -/
theorem runLayers_pre : RunLayersPre 0 aRl sRl := by
  refine ⟨rfl, by decide, stackOk0 sRl 22 (by decide) rfl rfl (by decide) (by decide), tablesAt_of sRl rfl _ _ (by decide),
    by unfold ApartTables Apart; decide, runLayers_got,
    ⟨nttEv, nttTb, nttAt_dm, ?_, ?_⟩, rfl,
    rfl, ⟨noWrap_of (by decide), hold 23 (by decide)⟩, by unfold OffStack NoWrap Apart; decide, rfl,
    by decide, rfl, rfl,
    (word 22 (by decide) (8 * 1) 8 (by decide)).trans (by decide),
    (word 22 (by decide) (8 * 2) 8 (by decide)).trans (by decide),
    (word 22 (by decide) (8 * 3) 8 (by decide)).trans (by decide),
    (word 22 (by decide) (8 * 4) 8 (by decide)).trans (by decide),
    (word 22 (by decide) (8 * 5) 8 (by decide)).trans (by decide),
    mapped_at (hold 22 (by decide)) 8 48 (by decide), by unfold runLayersArgs NoWrap rspOf; decide,
    by unfold runLayersArgs Apart; decide, by decide, by decide, by decide,
    by decide,
    by decide⟩
  all_goals
    rw [show reg sRl .rdi = nttP from rfl, show aRl.dim = 1 from rfl, nttRegions_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [OffStack, NoWrap, Apart]; decide)

/-! ## `transform`, with a sink -/

/-- The writing sink's one write: the byte `1` at `0x61000`, the first byte of the job's block. -/
def wr (d : DataMem) : DataMem := d.insert 0x61000 1

theorem get?_wr (d : DataMem) (q : BitVec 64) : (wr d).get? q = if q = 0x61000 then some 1 else d.get? q := by
  rw [wr, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?]
  by_cases h : q = 0x61000
  · subst h; simp only [beq_self_eq_true, ↓reduceIte]
  · have : ((0x61000 : BitVec 64) == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp only [this, h, Bool.false_eq_true, ↓reduceIte]

theorem kept_wr (d : DataMem) : Kept d (wr d) := fun q h ↦ by
  rw [get?_wr]; split
  · rfl
  · exact h

theorem wr_wr (d : DataMem) : wr (wr d) = wr d :=
  Std.ExtHashMap.ext_getElem? fun q ↦ by
    simp only [← Std.ExtHashMap.get?_eq_getElem?, get?_wr]
    by_cases h : q = 0x61000 <;> simp only [h, ↓reduceIte]

/-- **A claim of the writing sink** writes `1` at `0x61000` if it has a block, else nothing. -/
theorem claimEff_wr (c : Claim) (d : DataMem) :
    claimEff (fun _ ↦ wr) c d = if c.start < c.stop then wr d else d := by
  unfold claimEff
  have h : ∀ (l : List Nat) d, l.foldl (fun d _ ↦ wr d) d = if l = [] then d else wr d := by
    intro l
    induction l with
    | nil => intro d; rfl
    | cons x l ih =>
      intro d
      rw [List.foldl_cons, ih]
      simp only [reduceCtorEq, ↓reduceIte]
      split
      · rfl
      · exact wr_wr d
  rw [h]
  by_cases hc : c.start < c.stop
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show c.stop - c.start ≠ 0 by omega)
    simp only [hn, List.range'_succ, reduceCtorEq, hc, ↓reduceIte]
  · simp only [show c.stop - c.start = 0 by omega, List.range'_zero, hc, ↓reduceIte]

theorem claimEff_wr_get (c : Claim) (d : DataMem) (q : BitVec 64) :
    (claimEff (fun _ ↦ wr) c d).get? q =
      if c.start < c.stop ∧ q = 0x61000 then some 1 else d.get? q := by
  rw [claimEff_wr]
  by_cases hc : c.start < c.stop <;> simp only [hc, true_and, false_and, ↓reduceIte, get?_wr]

/-- **The writing sink's calls are admissible**: each claim writes `1` at `0x61000`, a byte of the job's word
there; concurrent claims race on it only as an aligned word written with the same byte, so they commute. -/
theorem sinkAdmissible {exe : Executable} {rt : Runtime} {Ss : Nat} {sink : Sink} {j : SinkJob} {first k : Nat}
    {blk : Nat → List K} (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64) (Pre Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Ready : Claim → DataMem → Prop)
    (hR : ∀ c d d', Ready c d → Kept d d' → Ready c d') (hI : ∀ d d', Inv d → Kept d d' → Inv d')
    (hJ : ∀ p, J p → OffRt σ T sc.tbs sc.off sc.lines p)
    (Free : BitVec 64 → Prop) (rs : List (BitVec 64 × Nat)) (n : Nat)
    (hW : J 0x61000 ∧ ¬ InRegions rs 0x61000 ∧ ¬ Free 0x61000)
    (hcell : ∀ i < 8, cell + BitVec.ofNat 64 i ≠ 0x61000) :
    SinkAdmissible exe rt Ss sink j first k blk σ T sc cell (fun _ ↦ wr) Eq Pre Inv J H Ready Free rs n := by
  refine ⟨fun _ _ ↦ False, fun _ ↦ False, fun _ p ↦ p = 0x61000, fun _ _ ↦ False,
    ⟨fun _ ↦ rfl, fun _ _ h ↦ h.symm, fun _ _ _ h h' ↦ h.trans h', fun _ _ _ h ↦ h ▸ rfl,
      fun _ _ h _ _ _ _ ↦ h ▸ rfl⟩,
    ⟨fun c d p hp ↦ ?_, fun c d d' h p hp ↦ ?_, fun _ i hi ↦ ⟨hcell i hi, id⟩⟩,
    fun _ _ h ↦ h.elim, fun d d' h hk _ ↦ hI d d' h hk, fun _ _ h hi ↦ h ▸ hi, fun _ _ _ h hr ↦ h ▸ hr,
    ⟨fun d d' h hk _ ↦ hI d d' h hk, fun c d d' h hk _ ↦ hR c d d' h hk, fun c d d' hs p hp ↦ ?_⟩,
    hJ, fun _ p hp ↦ by subst hp; exact ⟨hW.1, hW.2.1⟩,
    Or.inl ⟨fun p ↦ InRange 0x61000 8 p, fun _ _ h ↦ h, fun _ _ _ p hp _ ↦ ?_, fun p hp ↦ ?_, fun c c' _ d ↦ ?_,
      fun c d d' h hk _ ↦ hR c d d' h hk⟩⟩
  · rw [claimEff_wr_get]
    split
    · next h => exact absurd (Or.inl h.2) hp
    · rfl
  · subst hp
    rw [claimEff_wr_get, claimEff_wr_get]
    split
    · rfl
    · exact h _ (.inr rfl)
  · rw [claimEff_wr_get, claimEff_wr_get]
    split
    · rfl
    · exact (hs p hp).symm
  · subst hp; show InRange (0x61000 : BitVec 64) 8 0x61000; unfold InRange; decide
  · refine ⟨0x61000, by decide, hp, fun i hi ↦ ?_⟩
    show ((0x61000 : BitVec 64) + BitVec.ofNat 64 i - 0x61000).toNat < 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  · exact Std.ExtHashMap.ext_getElem? fun q ↦ by
      simp only [← Std.ExtHashMap.get?_eq_getElem?, claimEff_wr_get]
      by_cases h1 : c.start < c.stop <;> by_cases h2 : c'.start < c'.stop <;> by_cases h3 : q = 0x61000 <;>
        simp [h1, h2, h3]

/-- No thread has panicked: `GLOBAL_PANIC_COUNT`, at `0x6008`, is zero. -/
theorem panicFree (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) (hoff : OffStack m S 0x6008 8)
    (hap : RegionsApart [(0x6008, 8)] rs) : PanicFree S rs m := by
  have hp : TranscriptTier.panicCountAddr = (0x6008 : BitVec 64) := by decide
  rw [PanicFree, hp]
  exact ⟨hoff, hap⟩

/-- Regions of data memory apart from the pool and its one worker (not started: no parker word) are none of the
runtime's or the pool's. -/
theorem rodataSafe (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x4000 ∨ 0x4000 + 640 ≤ r.1.toNat) ∧
      (r.1.toNat + r.2 ≤ 0x5000 ∨ 0x5000 + 24 ≤ r.1.toNat)) (hm : ∀ r ∈ rs, Mapped dm r.1 r.2) :
    RodataSafe σ 0x4000 0x5000 1 dm rs := by
  intro r hr
  refine ⟨hm r hr, fun i hi ↦ ?_⟩
  obtain ⟨hno, hp, hw⟩ := h r hr
  refine ⟨fun h ↦ h, ?_⟩
  rintro (hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩)
  · simp only [InRange, poolBytes] at hq; bv_omega
  · simp only [InRange, workerBytes] at hq; bv_omega
  · obtain rfl : j = 0 := by omega
    have := (word 6 (by decide) 8 4 (by decide)).symm.trans hz
    exact absurd this (by decide)

/-- The pool's memory (the `Pool` at `0x4000`, its worker at `0x5000`) and the statics a dispatch reads
(`TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, `WORKER_ID` at `0x6000`, `GLOBAL_PANIC_COUNT` at `0x6008`). -/
def poolLay : List (BitVec 64 × Nat) := [(0x4000, 640), (0x5000, 24)]

/-- The statics at any labels with `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, `WORKER_ID` at `cell` and
`GLOBAL_PANIC_COUNT` at `gp`. -/
def staticsLay (cell gp : BitVec 64) : List (BitVec 64 × Nat) :=
  [(0x2000, topoBytes), (0x3000, poolStaticBytes), (cell, 8), (gp, 8)]

def staticLay : List (BitVec 64 × Nat) := staticsLay 0x6000 0x6008

theorem poolMem_in {q : BitVec 64} (h : PoolMem 0x4000 0x5000 1 dm q) : InRegions poolLay q := by
  rcases h with hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩
  · exact ⟨_, List.mem_cons_self .., hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩
  · obtain rfl : j = 0 := by omega
    have := (word 6 (by decide) 8 4 (by decide)).symm.trans hz
    exact absurd this (by decide)

/-- The statics a dispatch reads, at any labels with `TOPOLOGY` at `0x2000`, `POOL` at `0x3000` and
`GLOBAL_PANIC_COUNT` at `gp`, and `WORKER_ID` at `cell`. -/
theorem statics_in [Kraken.Labels] (ht : addrOf topologyLabel = (0x2000 : BitVec 64))
    (hp : addrOf poolLabel = (0x3000 : BitVec 64)) {cell gp q : BitVec 64} (hg : addrOf globalPanicCountLabel = gp)
    (h : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) : InRegions (staticsLay cell gp) q := by
  rw [ht, hp, hg] at h
  rcases h with hq | hq | hq | hq
  · exact ⟨_, List.mem_cons_self .., hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_singleton_self _))), hq⟩

theorem inRegions_append_left {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRegions rs q) :
    InRegions (rs ++ rs') q :=
  let ⟨r, hr, hq⟩ := h; ⟨r, List.mem_append_left _ hr, hq⟩

theorem inRegions_append_right {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRegions rs' q) :
    InRegions (rs ++ rs') q :=
  let ⟨r, hr, hq⟩ := h; ⟨r, List.mem_append_right _ hr, hq⟩

/-- A byte a dispatch reads is in the regions of the pool's memory and the statics. -/
theorem dispatchReads_in {q : BitVec 64} (h : DispatchReads 0x4000 0x5000 1 0x6000 dm q) :
    InRegions (poolLay ++ staticLay) q :=
  h.elim (fun h ↦ inRegions_append_left (poolMem_in h)) fun h ↦
    inRegions_append_right (statics_in addr_topology addr_pool addr_panic h)

/-- **The pool's memory and the statics are safe**, at any labels with the runtime's GOT slots at `g`, `8` bytes
apart: the pool's memory in the regions `PL`, the statics a dispatch reads in `SL` (`TOPOLOGY`'s and `POOL`'s
not wrapping), apart from each other, none of the runtime's, above the GOT and not wrapping, and apart from the
stack and the return address, the scratches and `rs`. -/
theorem sharedApart_regions [Kraken.Labels] {σ : RtState} {S : Nat} {pool wp cell : BitVec 64} {T : Nat}
    {sc : Scratches} {rs : List (BitVec 64 × Nat)} {m : MachineData} (PL SL : List (BitVec 64 × Nat))
    (hp : ∀ q, PoolMem pool wp T m.dmem q → InRegions PL q)
    (hs : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q → InRegions SL q)
    (htw : NoWrap (addrOf topologyLabel) topoBytes) (hpw : NoWrap (addrOf poolLabel) poolStaticBytes)
    (hap : RegionsApart PL SL) (hst : RegionsApart (PL ++ SL) [(rspOf m - BitVec.ofNat 64 S, S + 8)])
    (hrs : RegionsApart (PL ++ SL) (sc.regions T ++ rs)) (ho : ∀ q, InRegions (PL ++ SL) q → ¬ σ.own q)
    {g : Nat} (hg : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (g + 8 * runtimeSyms.idxOf l))
    (hgn : g + 104 ≤ 2 ^ 64) (hl : ∀ r ∈ PL ++ SL, g + 104 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64) :
    SharedApart σ S pool wp T cell sc rs m := by
  refine ⟨fun q h1 h2 ↦ hap q (hp q h1) (hs q h2), htw, hpw, fun q hq ↦ ?_⟩
  have hin : InRegions (PL ++ SL) q :=
    hq.elim (fun h ↦ inRegions_append_left (hp q h)) fun h ↦ inRegions_append_right (hs q h)
  refine ⟨fun h ↦ hst q hin ⟨_, List.mem_singleton_self _, h⟩, ho q hin, ?_, hrs q hin⟩
  obtain ⟨r, hr, hq'⟩ := hin
  have hb : g + 104 ≤ q.toNat ∧ q.toNat + 1 ≤ 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := hl r hr
    simp only [InRange, BitVec.toNat_sub] at hq'
    have := r.1.isLt
    have := q.isLt
    omega
  exact gotApart_at hg hb.2 hgn (Or.inl hb.1)

/-- **The pool's memory and the statics are safe**, at `m` with `S` bytes of stack, from the regions `rs`:
their regions apart from the stack and the return address, the scratch and `rs`. -/
theorem sharedApart_of (S : Nat) (m : MachineData) (rs : List (BitVec 64 × Nat)) (hd : m.dmem = dm)
    (hst : RegionsApart (poolLay ++ staticLay) [(rspOf m - BitVec.ofNat 64 S, S + 8)])
    (hrs : RegionsApart (poolLay ++ staticLay) (scr.regions 1 ++ rs)) :
    SharedApart σ S 0x4000 0x5000 1 0x6000 scr rs m :=
  sharedApart_regions poolLay staticLay (fun _ h ↦ poolMem_in (hd ▸ h))
    (fun _ ↦ statics_in addr_topology addr_pool addr_panic)
    (by rw [addr_topology]; exact noWrap_of (by decide)) (by rw [addr_pool]; exact noWrap_of (by decide))
    (regionsApart_of _ _ (by decide)) hst hrs (fun _ _ h ↦ h) gotAddr_dm (by decide) (by decide)

/-- `IN_TASK`'s `tls_index` at `0x67000`: mapped, its offset word `0`. -/
theorem tlsIndex_m :
    Mapped dm (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt dm (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := by
  rw [show addrOf inTaskTlsIndexLabel = (0x67000 : BitVec 64) by decide]
  exact ⟨mapped_of (hold 106 (by decide)) 16 (by decide),
    mapped_at (hold 106 (by decide)) 8 8 (by decide), (word 106 (by decide) 8 8 (by decide)).trans (by decide)⟩

/-- `SCRATCH`'s `tls_index` at `0x69000`: mapped, not wrapping, its offset word `0`. -/
theorem scratchTls_m : TlsIndexAt dm (addrOf scratchTlsIndexLabel) := by
  rw [show addrOf scratchTlsIndexLabel = (0x69000 : BitVec 64) by decide]
  exact ⟨mapped_of (hold (ents.length - 1) (by decide)) 16 (by decide), noWrap_of (by decide),
    mapped_at (hold (ents.length - 1) (by decide)) 8 8 (by decide),
    (word (ents.length - 1) (by decide) 8 8 (by decide)).trans (by decide)⟩

/-- `SCRATCH`'s `@DTPOFF` is the scratches' `off`, `0`. -/
theorem scratchDtpoff_scr : ScratchDtpoff scr.off := by unfold ScratchDtpoff; decide

/-- `__cxa_thread_atexit_impl`'s address, its GOT slot's index's, is not null. -/
theorem cxaLinked : CxaThreadAtexitLinked := by unfold CxaThreadAtexitLinked; decide

/-- `SCRATCH`'s `tls_index`'s region is data memory. -/
theorem mapped_scratchTls : ∀ r ∈ tlsIndexRegions [addrOf scratchTlsIndexLabel], Mapped dm r.1 r.2 := by
  intro r hr
  simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  exact scratchTls_m.1

/-- The `tls_index`'s region is data memory. -/
theorem mapped_tls : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel], Mapped dm r.1 r.2 := by
  intro r hr
  simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  exact tlsIndex_m.1

/-- `IN_TASK` at `sc + 0x100` is clear. -/
theorem inTask_m : WordAt dm (scr.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
  rw [show scr.tbs 0 + addrOf inTaskDtpoffLabel = (0x37100 : BitVec 64) by decide]
  exact ⟨mapped_of (hold 107 (by decide)) 1 (by decide), (word0 107 (by decide) 1 (by decide)).trans (by decide)⟩

/-- `WORKER_ID`'s `tls_index` at `0x68000`: mapped, not wrapping around, its offset word `0`. -/
theorem workerTls_m :
    Mapped dm (addrOf workerIdTlsIndexLabel) 16 ∧ NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧
      WordAt dm (addrOf workerIdTlsIndexLabel + 8#64) 8 0 := by
  rw [show addrOf workerIdTlsIndexLabel = (0x68000 : BitVec 64) by decide]
  exact ⟨mapped_of (hold 108 (by decide)) 16 (by decide), noWrap_of (by decide),
    mapped_at (hold 108 (by decide)) 8 8 (by decide), (word 108 (by decide) 8 8 (by decide)).trans (by decide)⟩

/-- `WORKER_ID`'s `tls_index` region is data memory. -/
theorem mapped_tlsW : ∀ r ∈ tlsIndexRegions [addrOf workerIdTlsIndexLabel], Mapped dm r.1 r.2 := by
  intro r hr
  simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  exact workerTls_m.1

/-- `IN_TASK`'s and `WORKER_ID`'s `tls_index` regions are data memory. -/
theorem mapped_tls₂ :
    ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel], Mapped dm r.1 r.2 := by
  intro r hr
  simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact tlsIndex_m.1
  · exact workerTls_m.1

/-- The vtables `transform`'s dispatches publish are data memory. -/
theorem mapped_vt_transform : ∀ r ∈ vtableRegions (dispatchVtables transformVtables), Mapped dm r.1 r.2 :=
  mapped_vt_ood transformVtables fun _ h ↦ by simp only [vtC, List.mem_append] at h ⊢; tauto

/-- **What a dispatch inlined in the call's code needs**, at `m` over `dm` with no stack: the vtables `vs` (of
`vtC`) and the `tls_index` data memory and none of the runtime's or the pool's, the scratch off the stack, the
`tls_index` at `0x67000`, `IN_TASK` at `sc + 0x100` clear. -/
theorem inlineDispatchPre (m : MachineData) (hd : m.dmem = dm) (vs : List (Label × Label))
    (hm : ∀ r ∈ vtableRegions (dispatchVtables vs), Mapped dm r.1 r.2)
    (hb : ∀ r ∈ vtableRegions (dispatchVtables vs) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel],
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x4000 ∨ 0x4000 + 640 ≤ r.1.toNat) ∧
        (r.1.toNat + r.2 ≤ 0x5000 ∨ 0x5000 + 24 ≤ r.1.toNat))
    (hstk : StackOk m 0) (hoff : ∀ r ∈ scr.regions 1, OffStack m 0 r.1 r.2) :
    InlineDispatchPre 0 σ 1 0x4000 0x5000 scr vs m := by
  have hsc := ProverAsm.Runtime.Fragment.not_scratchRet_of_offStacks hstk hoff
  unfold InlineDispatchPre
  rw [hd]
  exact ⟨rodataSafe _ hb (mapped_regions_append hm mapped_tls), hsc, tlsIndex_m.1, tlsIndex_m.2, inTask_m⟩

def sTr : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspTr, rdi := 0x36000, rsi := UInt64.ofBitVec nttP, rdx := 0x30000,
              rcx := 1, r8 := 0x32000, r9 := 0x34000 },
    dmem := dm }

/-- One lane-major word, a window of one row, `start = 1` of `standard(1)`, the sink at `0x34000`. -/
def aTr : TransformArgs :=
  ⟨1, 0x30000, 0x31000, 1, 0, 2, 1, 0x32000, 0x33000, zs 1, 1, ⟨0x34000, 0x35000, 0x34000⟩⟩

theorem aTr_regions : aTr.regions (reg sTr .rdi) (reg sTr .rsi) nttEv nttTb =
    [(0x36000, 48), (0x30000, 40), (0x31000, 16), (0x32000, 32), (0x33000, 8), (nttP, 48), (nttEv, 8),
      (nttTb, 6144)] := by
  simp [TransformArgs.regions, aTr, nttRegions, length_nttEvals_one]
  exact ⟨rfl, rfl⟩

/-- The sink's job bytes: the live 8-byte block at `0x61000`, which its heap keeps (`jobHeap`). -/
def jobBytes (p : BitVec 64) : Prop := InRange 0x61000 8 p

/-- The sink's heap: the live block at `0x61000`. -/
def jobHeap : DataMem → List (BitVec 64 × Nat) := fun _ ↦ [(0x61000, 8)]

/-- **A writing sink** that takes every block of `aTr`'s window: each call writes `1` at `0x61000` (`wr`);
its invariant is its job bytes mapped; its `Pre` reads memory: the block handed its finished rows, and
`0x61000` mapped; its `Fresh` the memory the runtime could hand out at `transform`'s entry. -/
def sinkJob : SinkJob :=
  ⟨fun d ↦ Mapped d 0x61000 8, fun _ _ ↦ False, fun _ _ _ _ ↦ True, fun _ _ ↦ wr, Eq,
    fun f xs d ↦ xs = blockRows aTr.N aTr.start aTr.numNtts (aTr.blockLog 1) aTr.lane f ∧
      (d.get? 0x61000).isSome, RtMem σ 1 scr.lines dm⟩

/-- A change of memory that keeps mapped memory mapped keeps the sink's invariant. -/
theorem sinkJob_inv_kept {d d' : DataMem} (h : sinkJob.Inv d) (hk : Kept d d') : sinkJob.Inv d' :=
  fun i hi ↦ hk _ (h i hi)

/-- The sink's calls keep its invariant and the other blocks' `Pre` (the write keeps `0x61000` mapped). -/
theorem sinkJob_steps : sinkJob.Steps :=
  fun _ _ _ d _ hI _ _ _ ↦ ⟨sinkJob_inv_kept hI (kept_wr d), fun _ h ↦ h, fun _ _ _ _ ↦
    ⟨fun h ↦ h, fun _ h ↦ h, fun h ↦ ⟨h.1, kept_wr d _ h.2⟩⟩⟩

/-- The byte `i` of the job's block is a job byte. -/
theorem jobBytes_at {i : Nat} (hi : i < 8) : jobBytes (0x61000 + BitVec.ofNat 64 i) := by
  show ((0x61000 : BitVec 64) + BitVec.ofNat 64 i - 0x61000).toNat < 8
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **The writing sink's calls compose**, with no allocated block: its write is inside its job bytes, its
invariant and `Pre` read only them, and its `Same` is equality. -/
theorem sinkJob_composes : sinkJob.Composes jobBytes jobHeap := by
  have j0 : jobBytes 0x61000 := jobBytes_at (i := 0) (by decide)
  refine ⟨fun _ ↦ rfl, fun _ _ h ↦ h.symm, fun _ _ d p hp ↦ ?_, fun _ _ _ _ h ↦ .inl h, fun d p h hp ↦ ?_,
    fun d d' h hI i hi ↦ ?_, fun _ _ h hi ↦ h ▸ hi, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h,
    fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial,
    fun d d' h _ _ hp ↦ ⟨hp.1, h 0x61000 (.inl j0) ▸ hp.2⟩, fun _ _ h _ _ hp ↦ h ▸ hp,
    fun R d e d' e' (h : d = e) h1 h2 h3 _ ↦ Std.ExtHashMap.ext_getElem? fun p ↦ by
      simp only [← Std.ExtHashMap.get?_eq_getElem?]
      by_cases hR : R p
      · exact h3 p hR
      · rw [h1 p hR, h2 p hR, h],
    fun G F _ _ m e m' _ _ _ ⟨_, he, h1⟩ ⟨_, hw, h2⟩ ↦ ⟨wr e, rfl, fun p hp ↦ ?_⟩⟩
  · show (wr d).get? p = d.get? p
    rw [get?_wr]; split
    · next h => exact absurd (.inl (h ▸ j0)) hp
    · rfl
  · have e : (0x61000 : BitVec 64) + BitVec.ofNat 64 (p - 0x61000).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact e ▸ h _ hp
  · rw [← h _ (.inl (jobBytes_at hi))]; exact hI i hi
  · rw [he] at h1; rw [hw] at h2
    change SameOutside (wr m) m' F at h2
    have hF : ¬ F p := fun h ↦ hp (.inr h)
    have hG : ¬ G p := fun h ↦ hp (.inl ⟨h, fun ⟨_, hb, hn, _⟩ ↦ hn hb⟩)
    show m'.get? p = (wr e).get? p
    rw [h2 p hF, get?_wr, get?_wr, h1 p hG]

/-- `0x61000`'s 8 bytes are mapped at `transform`'s memory: the sink's invariant. -/
theorem mapped_jobBytes : Mapped dm 0x61000 8 := by
  have h := mapped_of (hold 99 (by decide)) 8 (by decide)
  rwa [show ents[99].1 = 0x61000 by decide] at h

/-- `0x61000` is mapped at `transform`'s memory. -/
theorem mapped_61000 : (dm.get? 0x61000).isSome := by
  simpa using mapped_jobBytes 0 (by decide)

/-- **The window's words are none of the sink's `Fresh`** (`TransformSpec`'s hypothesis, with `transform_pre`'s
`Fresh` clause): they are mapped, the runtime owns nothing, and the worker's scratch has no line. -/
theorem sinkJob_window {p : BitVec 64} (hp : InRange aTr.w (8 * (aTr.windowRows * aTr.numNtts)) p) :
    ¬ sinkJob.Fresh p := by
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · exact ho
  · have hm : Mapped dm 0x31000 16 := mapped_of (hold 31 (by decide)) 16 (by decide)
    have e : (0x31000 : BitVec 64) + BitVec.ofNat 64 (p - 0x31000).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hm _ (show (p - 0x31000).toNat < 16 from hp)
    rw [e, Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact absurd hl (by unfold InRange lineBlock; simp)

/-- A byte of a region apart from the job's block is no job byte. -/
theorem not_jobBytes {rs : List (BitVec 64 × Nat)} (hap : RegionsApart rs [(0x61000, 8)]) {p : BitVec 64}
    (hp : InRegions rs p) : ¬ jobBytes p :=
  fun h ↦ hap p hp ⟨_, List.mem_singleton_self _, h⟩

/-- **The job's bytes are off the runtime's state** (`OffRt`): none of the runtime's, apart from its GOT slots
and from the worker's scratch. -/
theorem jobBytes_offRt {p : BitVec 64} (h : jobBytes p) : OffRt σ 1 scr.tbs scr.off scr.lines p := by
  refine ⟨fun h ↦ h, ?_, fun i hi hs ↦ ?_⟩
  · have hb : 104 ≤ p.toNat ∧ p.toNat + 1 ≤ 2 ^ 64 := by
      simp only [jobBytes, InRange, BitVec.toNat_sub] at h
      have h0 : (0x61000 : BitVec 64).toNat = 0x61000 := rfl
      have := p.isLt
      rw [h0] at h
      omega
    exact gotApart_at gotAddr_dm hb.2 (by decide) (Or.inl hb.1)
  · obtain rfl : i = 0 := by omega
    refine regionsApart_of (scr.regions 1) [(0x61000, 8)] (by decide) p ?_ ⟨_, List.mem_singleton_self _, h⟩
    rcases hs with hs | hs
    · exact ⟨_, List.mem_cons_self, hs⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hs⟩

/-- The job's block is off `transform`'s stack and return address. -/
theorem jobBytes_off_stack {p : BitVec 64} (hs : scratchRet sTr 0 p) : ¬ jobBytes p :=
  not_jobBytes (regionsApart_of [(rspOf sTr - BitVec.ofNat 64 0, 0 + 8)] _ (by decide)) ⟨_, List.mem_singleton_self _, hs⟩

/-- **The sink's call clauses hold, with a job byte and a heap block** (`SinkSpec`'s stack, `J`, `H` and rows
clauses, S1 to S4), at `transform`'s state and the window's two rows of one word. -/
theorem sinkCall_clauses :
    (∀ p, scratchRet sTr 0 p → ¬ jobBytes p) ∧ (∀ p, jobBytes p → ¬ σ.own p ∧ GotApart p 1) ∧
      (∀ b ∈ jobHeap sTr.dmem, b ∈ σ.live) ∧
      OffStack sTr 0 0x31000 16 ∧ (∀ i < 16, ¬ σ.own (off 0x31000 i)) ∧ GotApart 0x31000 16 ∧
      ∀ i < 16, ¬ jobBytes (off 0x31000 i) := by
  have h := regions_of sTr 0 [(0x31000, 16)] (by decide) (by simp) (by decide)
  obtain ⟨h1, h2, h3⟩ := h.1 _ List.mem_cons_self
  exact ⟨fun _ ↦ jobBytes_off_stack, fun _ hp ↦ ⟨fun h ↦ h, (jobBytes_offRt hp).2.1⟩,
    fun b hb ↦ by simp [jobHeap] at hb; subst hb; simp [σ], h1, h2, h3,
    fun i hi ↦ not_jobBytes (regionsApart_of [(0x31000, 16)] _ (by decide)) ⟨_, List.mem_singleton_self _,
      by unfold InRange off; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
         exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi⟩⟩

/-- The witnesses' live blocks are off a frame apart from each of them. -/
theorem stackOffLive_of {a : BitVec 64} {n : Nat}
    (h : ∀ b ∈ σ.live, b.1.toNat + b.2 ≤ a.toNat ∨ a.toNat + n ≤ b.1.toNat) : StackOffLive σ a n := h

/-- **`transform`'s preconditions hold at `sTr`, for a sink's job `j` with bytes `J` and heap `H`**, in the laid out
program `exe` with `Ss` bytes of stack for the sink, from the clauses that name them: the window's readiness, `J` off
the stack, what `transform` writes and the dispatch's shared memory, each block's fit, the calls admissible, the
heap (ignoring what `transform` writes), `J` mapped, the window's words off the heap, and the memory the runtime
could hand out among `j.Fresh`. -/
theorem transform_pre_of (exe : Executable) (Ss : Nat) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat))
    (hready : j.Ready aTr.firstRow aTr.windowRows (aTr.blockLog 1)
      (blockRows aTr.N aTr.start aTr.numNtts (aTr.blockLog 1) aTr.lane) dm)
    (hstack : ∀ p, scratchRet sTr 0 p → ¬ J p) (hwrites : ∀ p, InRegions (transformWrites sTr aTr scr) p → ¬ J p)
    (hfits : ∀ i < aTr.windowRows / 2 ^ aTr.blockLog 1,
      j.Fits (aTr.blockLog 1) (aTr.firstRow + i * 2 ^ aTr.blockLog 1) (2 ^ aTr.blockLog 1 * aTr.numNtts) dm)
    (hshared : ∀ p, DispatchReads 0x4000 0x5000 1 0x6000 dm p → ¬ J p)
    (hadm : SinkAdmissible exe rt Ss aTr.sink j aTr.firstRow (aTr.blockLog 1)
      (blockRows aTr.N aTr.start aTr.numNtts (aTr.blockLog 1) aTr.lane) σ 1 scr 0x6000
      (aTr.blockEff j (aTr.blockLog 1)) j.Same
      (j.Ready aTr.firstRow aTr.windowRows (aTr.blockLog 1)
        (blockRows aTr.N aTr.start aTr.numNtts (aTr.blockLog 1) aTr.lane)) j.Inv J H
      (aTr.claimReady j (aTr.blockLog 1))
      (fun p ↦ ∃ i < 1, InRange (scratchCell (scr.tbs i) scr.off) scratchCellBytes p)
      ([(0x36000, 48), (0x30000, 40), (0x31000, 16), (0x32000, 32), (0x33000, 8), (nttP, 48), (nttEv, 8),
        (nttTb, 6144)] ++ tableRegions transformTables ++ scr.regions 1)
      (aTr.windowRows / 2 ^ aTr.blockLog 1))
    (hreads : HeapReads J H) (hheap : HeapPre 0 σ 1 scr.tbs scr.off scr.lines H sTr)
    (hign : HeapIgnores H (InRegions (transformWrites sTr aTr scr))) (hjmap : ∀ p, J p → (dm.get? p).isSome)
    (hwh : ∀ i < 8 * (aTr.windowRows * aTr.numNtts), ∀ b ∈ H dm, ¬ InRange b.1 b.2 (off aTr.w i))
    (hpool : ∀ b ∈ H dm, ∀ p, InRange b.1 b.2 p → ¬ PoolMem 0x4000 0x5000 1 dm p)
    (hfresh : ∀ p, RtMem σ 1 scr.lines dm p → j.Fresh p) :
    TransformPre exe rt 0 Ss σ 1 0x4000 0x5000 0x6000 scr aTr j J H sTr := by
  have ht : TablesAt sTr 0 transformTables := tablesAt_of sTr rfl _ _ (by decide)
  refine ⟨rfl, by decide, rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOk0 sTr 24 (by decide) rfl rfl (by decide) (by decide)), poolReady,
    hready, hstack, hwrites, hfits, ht,
    vtablesAt_transform, nttEv,
    nttTb, nttAt_dm, rfl,
    ⟨usizeAt_of (hold 26 (by decide)) (by decide), usizeAt_of (hold 27 (by decide)) (by decide),
      usizeAt_of (hold 28 (by decide)) (by decide), usizeAt_of (hold 29 (by decide)) (by decide),
      mapped_of (hold 30 (by decide)) 1 (by decide), noWrap_of (by decide), by decide,
      mapped_of (hold 31 (by decide)) 16 (by decide)⟩,
    rfl, le_refl _, le_refl _, by decide, Or.inl rfl, rfl, by decide, rfl,
    usizeAt_of (hold 32 (by decide)) (by decide), usizeAt_of (hold 33 (by decide)) (by decide),
    usizeAt_of (hold 34 (by decide)) (by decide), usizeAt_of (hold 35 (by decide)) (by decide),
    ⟨noWrap_of (by decide), hold 36 (by decide)⟩, rfl, by decide, le_refl _, rfl, by decide,
    mapped_at (hold 24 (by decide)) 8 8 (by decide),
    (word 24 (by decide) (8 * 1) 8 (by decide)).trans (by decide),
    ⟨⟨mapped_of (hold 37 (by decide)) 8 (by decide), (word0 37 (by decide) 8 (by decide)).trans (by decide)⟩,
      noWrap_of (by decide)⟩,
    mapped_of (hold 25 (by decide)) 48 (by decide), ?_, ?_, ?_,
    rodataSafe _ (by decide) (mapped_regions_append (mapped_regions_append (mapped_tables ht) mapped_panic)
      mapped_scratchTls),
    inlineDispatchPre sTr rfl _ mapped_vt_transform (by decide)
      (stackOk0 sTr 24 (by decide) rfl rfl (by decide) (by decide)) (by unfold OffStack NoWrap Apart; decide),
    scratchTls_m, scratchDtpoff_scr, cxaLinked,
    sharedApart_of _ _ _ rfl (regionsApart_of _ _ (by decide)) ?_, hshared,
    by rw [aTr_regions]; exact hadm, hreads, hheap, hign, stackOffLive_of (by decide), hjmap, hwh, hpool, hfresh,
    by decide⟩
  · rw [aTr_regions]; exact regions_of _ _ _ (by decide) (by decide) (by decide)
  · rw [aTr_regions]; exact scratchPre _ (by decide)
  · rw [aTr_regions]
    exact panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide))
  · rw [aTr_regions]; exact regionsApart_of _ _ (by decide)

/-- **`transform`'s preconditions hold, with a sink** whose job bytes are a live block that its heap keeps. -/
theorem transform_pre :
    TransformPre ⟨0, []⟩ rt 0 0 σ 1 0x4000 0x5000 0x6000 scr aTr sinkJob jobBytes jobHeap sTr := by
  refine transform_pre_of _ _ sinkJob jobBytes jobHeap ⟨mapped_jobBytes, fun _ _ _ h ↦ h, fun _ _ ↦ ⟨rfl, mapped_61000⟩⟩
    (fun _ ↦ jobBytes_off_stack)
    (fun _ hp ↦ not_jobBytes (regionsApart_of (transformWrites sTr aTr scr) _ (by decide)) hp)
    (fun _ _ ↦ trivial) (fun p hp ↦ ?_)
    (sinkAdmissible _ 1 _ 0x6000 _ _ _ _ _
      (fun _ _ _ h hk i h1 h2 ↦ ⟨(h i h1 h2).1, (h i h1 h2).2.1, (h i h1 h2).2.2.1, hk _ (h i h1 h2).2.2.2⟩)
      (fun _ _ h hk ↦ sinkJob_inv_kept h hk) (fun _ ↦ jobBytes_offRt) _ _ _
      ⟨by unfold jobBytes InRange; decide, ?_, ?_⟩ (by decide))
    (fun _ _ _ ↦ rfl)
    ⟨fun b hb ↦ by simp [jobHeap] at hb; subst hb; exact ⟨by simp [σ], fun _ ↦ jobBytes_offRt⟩,
      fun b hb p hp hs ↦ by simp [jobHeap] at hb; subst hb; exact jobBytes_off_stack hs hp⟩
    (fun _ _ _ ↦ rfl) (fun p hp ↦ sinkJob_composes.mapped _ p mapped_jobBytes hp)
    (fun i hi b hb ↦ by
      simp only [jobHeap, List.mem_singleton] at hb; subst hb
      unfold InRange off; simp only [aTr] at hi ⊢; bv_omega)
    (fun b hb p hp hpm ↦ by
      simp only [jobHeap, List.mem_singleton] at hb; subst hb
      exact not_jobBytes (regionsApart_of poolLay _ (by decide)) (poolMem_in hpm) hp)
    fun _ h ↦ h
  · exact not_jobBytes (regionsApart_of (poolLay ++ staticLay) _ (by decide)) (dispatchReads_in hp)
  · exact fun h ↦ not_jobBytes (regionsApart_of _ _ (by decide)) h (by unfold jobBytes InRange; decide)
  · rintro ⟨i, hi, hin⟩
    obtain rfl : i = 0 := by omega
    exact not_jobBytes (regionsApart_of [(scratchCell (scr.tbs 0) scr.off, scratchCellBytes)] _ (by decide))
      ⟨_, List.mem_singleton_self _, hin⟩ (by unfold jobBytes InRange; decide)

/-- **The sink's job clauses at a claim** (`SinkSpec`'s stack, `J` and `H` clauses): the pool's trampoline has
them from its own contract, the stack off `J` from `ClaimPre`, `J` off the runtime from `OffRt`, the heap
live from `JobHeap`. -/
theorem sinkJob_clauses {S : Nat} {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {c : Claim} {m : MachineData} {σ' : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)}
    (hc : ClaimPre S job cell Inv J Ready c m) (ho : ∀ p, J p ∨ scratchRet m S p → OffRt σ' T tbs off lines p)
    (hh : HeapPre S σ' T tbs off lines H m) :
    (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ'.own p ∧ GotApart p 1) ∧ ∀ b ∈ H m.dmem, b ∈ σ'.live :=
  ⟨hc.2.2.2.2.2.1, fun p hp ↦ ⟨(ho p (.inl hp)).1, (ho p (.inl hp)).2.1⟩, fun b hb ↦ (hh.1 b hb).1⟩

/-! ## `rows` -/

def sRo : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspRo, rdi := 0x40000, rsi := UInt64.ofBitVec nttP, rdx := 0x41000,
              rcx := 0x42000, r8 := 1, r9 := 0x43000 },
    dmem := dm }

/-- The lanes of one lane-major word. -/
def laneRo : Nat → Array K := laneMsg (zs 1) 1 1 (2 ^ (1 - 1))

theorem codewordAt_ro : CodewordAt dm 0x41000 1 1 1 laneRo (zs 1) :=
  ⟨usizeAt_of (hold 41 (by decide)) (by decide), usizeAt_of (hold 42 (by decide)) (by decide),
    usizeAt_of (hold 43 (by decide)) (by decide), 1, 1, usizeAt_of (hold 44 (by decide)) (by decide),
    usizeAt_of (hold 45 (by decide)) (by decide), le_refl _, le_refl _,
    Or.inr (Or.inr ⟨usizeAt_of (hold 40 (by decide)) (by decide), 1, usizeAt_of (hold 46 (by decide)) (by decide),
      fun _ ↦ rfl⟩)⟩

theorem codewordBuf_ro : CodewordBuf sRo.dmem (reg sRo .rdx) = none := by
  have h : wordOf dm 0x41000 8 = 2 := (word0 40 (by decide) 8 (by decide)).trans (by decide)
  show (if wordOf dm 0x41000 8 = 2 then none else _) = none
  simp only [h, ↓reduceIte]

theorem rowsRegions_ro : rowsRegions sRo (zs 1).length [0].length nttEv nttTb 1 =
    [(0x40000, 24), (0x41000, 72), (0x42000, 8), (0x43000, 8), (nttP, 48), (nttEv, 8), (nttTb, 6144)] := by
  simp only [rowsRegions, codewordBuf_ro, Option.toList_none, List.append_nil]
  rfl

/-- **`rows`' preconditions hold**, on a codeword kept as nothing, at position `0`. -/
theorem rows_pre : RowsPre rt 0 σ 1 0x4000 0x5000 0x6000 scr 1 1 1 laneRo (zs 1) [0] sRo := by
  have ht : TablesAt sRo 0 runLayersTables := tablesAt_of sRo rfl _ _ (by decide)
  refine ⟨rfl, by decide, rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOk0 sRo 38 (by decide) rfl rfl (by decide) (by decide)), poolReady, nttEv, nttTb,
    nttAt_dm, codewordAt_ro, rfl, ⟨noWrap_of (by decide), hold 47 (by decide)⟩,
    (word 38 (by decide) (8 * 1) 8 (by decide)).trans (by decide), by decide, ?_, by decide,
    by decide, by decide, by decide, mapped_of (hold 39 (by decide)) 24 (by decide),
    mapped_at (hold 38 (by decide)) 8 8 (by decide), ht,
    vtablesAt_rows, rodataSafe _ (by decide) (mapped_regions_append (mapped_tables ht) mapped_panic), ?_, ?_, ?_,
    sharedApart_of _ _ _ rfl (regionsApart_of _ _ (by decide)) ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact usizeAt_of (hold 48 (by decide)) (by simp)
  · rw [rowsRegions_ro]; exact regions_of _ _ _ (by decide) (by decide) (by decide)
  · rw [rowsRegions_ro]; exact scratchPre _ (by decide)
  · rw [rowsRegions_ro]
    exact panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide))
  · rw [rowsRegions_ro]; exact regionsApart_of _ _ (by decide)

/-! ## `commit_keeping` -/

/-- The fragment's arguments and result at fixed addresses, no frame, no live register. -/
def locC : CommitLoc :=
  ⟨fun _ ↦ 0x50000, fun _ ↦ 2, fun _ ↦ 7, fun _ ↦ 1, fun _ ↦ 0x51000, fun _ ↦ 0x52000, fun _ ↦ 0x53000,
    fun _ ↦ 0x54000, fun _ ↦ 0x55000, fun _ ↦ [], [], fun _ ↦ [], fun _ ↦ True, 8⟩

/-- An enclosing frame of `size` bytes in the region at entry `i` of the memory, above the GOT slots: its
bytes and the 8 below them none of the runtime's and in no scratch; the pool's memory and the statics apart from
the stack, the frame and the regions `rs` (`sharedApart_of`). -/
theorem fragmentFrame_of (size : Nat) (rs : List (BitVec 64 × Nat)) (m : MachineData) (i : Nat)
    (hi : i < ents.length) (hr : rspOf m = ents[i].1) (hd : m.dmem = dm) (hl : size ≤ ents[i].2.2.length)
    (h8 : 8 ≤ (rspOf m).toNat) (hno : (rspOf m).toNat + size ≤ 2 ^ 64)
    (hsc : RegionsApart [(rspOf m - BitVec.ofNat 64 8, size + 8)] (scr.regions 1))
    (hst : RegionsApart (poolLay ++ staticLay) [(rspOf m - BitVec.ofNat 64 0, 0 + 8)])
    (hrs : RegionsApart (poolLay ++ staticLay) (scr.regions 1 ++ (rspOf m - BitVec.ofNat 64 8, size + 8) :: rs))
    (hgot : 104 + 8 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + size ≤ 2 ^ 64)
    (hstk : StackOk m 0) (hss : ∀ r ∈ scr.regions 1, OffStack m 0 r.1 r.2)
    (hlv : StackOffLive σ (rspOf m - BitVec.ofNat 64 8) (size + 8)) :
    FragmentFrame σ 0x4000 0x5000 0x6000 1 scr 0 size rs m := by
  refine ⟨h8, hno, ?_, fun j hj ↦ ⟨fun h ↦ h, hsc _ ⟨_, List.mem_singleton_self _, ?_⟩⟩,
      sharedApart_of 0 m _ hd hst hrs,
      gotApart_at gotAddr_dm (by bv_omega) (by decide) (Or.inl (by bv_omega)),
      fun p hs hin ↦ ProverAsm.Runtime.Fragment.not_scratchRet_of_offStacks hstk hss p hin hs, hlv⟩
  · rw [hd, hr]; exact mapped_of (hold i hi) size hl
  · simp only [InRange, off]
    bv_omega

theorem fragmentFrame8 (rs : List (BitVec 64 × Nat)) (m : MachineData) (i : Nat) (hi : i < ents.length)
    (hr : rspOf m = ents[i].1) (hd : m.dmem = dm) (hl : 8 ≤ ents[i].2.2.length) (h8 : 8 ≤ (rspOf m).toNat)
    (hno : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hsc : RegionsApart [(rspOf m - BitVec.ofNat 64 8, 16)] (scr.regions 1))
    (hst : RegionsApart (poolLay ++ staticLay) [(rspOf m - BitVec.ofNat 64 0, 0 + 8)])
    (hrs : RegionsApart (poolLay ++ staticLay) (scr.regions 1 ++ (rspOf m - BitVec.ofNat 64 8, 16) :: rs))
    (hgot : 104 + 8 ≤ (rspOf m).toNat)
    (hss : ∀ r ∈ scr.regions 1, OffStack m 0 r.1 r.2)
    (hlv : StackOffLive σ (rspOf m - BitVec.ofNat 64 8) (8 + 8)) :
    FragmentFrame σ 0x4000 0x5000 0x6000 1 scr 0 8 rs m :=
  fragmentFrame_of 8 rs m i hi hr hd hl h8 hno hsc hst hrs ⟨hgot, hno⟩ (stackOk0 m i hi hr hd hl hno) hss hlv

/-- A state whose RSP is at `0x81000`, the start of `FROBENIUS`'s 6144 bytes: a mapped region of more than `2888`
bytes, `0` modulo `16`, apart from the GOT, `TOPOLOGY`, the pool and the scratch (`FragmentFrame` asks the frame
only mapped). -/
def sF : MachineData := { regs := { rsp := 0x81000 }, dmem := dm }

/-- **The enclosing frame at the deployed values** (`proveCommitLoc`'s): `prove_execution`'s `2888` bytes, the
runtime's GOT slots (at `8 j` for the `j`-th of `runtimeSyms`) apart from it. -/
theorem fragmentFrame_prove :
    FragmentFrame σ 0x4000 0x5000 0x6000 1 scr 0 proveCommitLoc.frameBytes
      (proveCommitLoc.results sF ++ proveCommitLoc.frame sF) sF :=
  fragmentFrame_of 2888 _ sF 100 (by decide) rfl rfl (show 2888 ≤ frobW.length by rw [length_frobW]; decide)
    (by decide) (by decide) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
    (regionsApart_of _ _ (by decide)) (by decide)
    (stackOk0 sF 100 (by decide) rfl rfl (show 8 ≤ frobW.length by rw [length_frobW]; decide) (by decide))
    (by unfold OffStack NoWrap Apart; decide) (stackOffLive_of (by decide))

def sC : MachineData := { regs := { rsp := UInt64.ofBitVec rspC }, dmem := dm }

/-- `CommitPre`'s regions `rs` at `sC`: the message, the result's fields, the tables, the vtables, the round
constants, the `call_mut` slot, `IN_TASK`'s byte and the `tls_index`es. -/
def rsC : List (BitVec 64 × Nat) :=
  (locC.msg sC, 8 * (zs 2).length) :: locC.results sC ++ tableRegions commitTables ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++ [(scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

/-! Each of `CommitPre`'s checks on the long region list `rsC` is its own declaration, so that each
declaration's elaboration stays within the default heartbeats. -/

theorem regionsC : Regions σ sC 0 rsC :=
  regions_of _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem scratchPreC : ScratchPre 1 scr (rsC ++ locC.frame sC) := scratchPre _ (by decide +kernel)

theorem panicFreeC : PanicFree 0 (rsC ++ locC.frame sC ++ scr.regions 1) sC :=
  panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide +kernel))

/-- **`commit_keeping`'s preconditions hold**: one lane of two words, `log_n = 7`, the rate `1/2`. -/
theorem commit_pre : CommitPre rt 0 σ 1 0x4000 0x5000 0x6000 scr locC (zs 2) sC := by
  have ht : TablesAt sC 0 commitTables :=
    tablesAt_append (tablesAt_append (tablesAt_append (tablesAt_of sC rfl _ _ (by decide))
      (frobeniusAt sC rfl _ (by decide))) (tablesAt_of sC rfl _ _ (by decide))) (tablesAt_of sC rfl _ _ (by decide))
  refine ⟨rfl, by decide,
    fragmentFrame8 _ sC 49 (by decide) rfl rfl (by decide) (by decide) (by decide)
      (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
      (by decide) (by unfold OffStack NoWrap Apart; decide) (stackOffLive_of (by decide)),
    rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOk0 sC 49 (by decide) rfl rfl (by decide) (by decide)), poolReady, trivial,
    ht, vtablesAt_commit, claimOnceVtableAt_dm, rcAt_dm,
    ⟨noWrap_of (by decide), hold 50 (by decide)⟩, rfl, by decide, le_refl _, by decide, ⟨1, rfl, le_refl _, by decide⟩,
    ?_, ?_, fun _ h ↦ absurd h List.not_mem_nil, fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, ?_, ?_,
    rodataSafe _ (by decide) (mapped_regions_append (mapped_regions_append (mapped_regions_append (mapped_tables ht)
      (mapped_vt_ood (commitVtables ++ transformVtables) fun _ h ↦ by
        simp only [vtC, List.mem_append] at h ⊢; tauto)) mapped_panicRcSlot) mapped_scratchTls),
    inlineDispatchPre sC rfl _ mapped_vt_transform (by decide)
      (stackOk0 sC 49 (by decide) rfl rfl (by decide) (by decide)) (by unfold OffStack NoWrap Apart; decide),
    scratchTls_m, scratchDtpoff_scr, cxaLinked, stackOffLive_of (by decide), holeUnmapped_dm⟩
  · exact regionsC
  swap
  · exact scratchPreC
  swap
  · exact panicFreeC
  intro r hr
  simp only [CommitLoc.results, locC, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact mapped_of (hold 51 (by decide)) 32 (by decide)
  · exact mapped_of (hold 52 (by decide)) 48 (by decide)
  · exact mapped_of (hold 53 (by decide)) 72 (by decide)
  · exact mapped_of (hold 54 (by decide)) 8 (by decide)
  · exact mapped_of (hold 55 (by decide)) 40 (by decide)

/-! ## `ood_sample` -/

/-- `ood_sample`'s start at `prove_execution`'s frame (`frameO`, at `rspO`): RBP and R13 the live-ins' values, R14
the stack's length `1`. -/
def sO : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspO, rbp := UInt64.ofNat rbpO, r13 := UInt64.ofNat r13O, r14 := 1 },
    dmem := dm }

/-- The frame holds its bytes. -/
theorem holdF : HoldsAt dm rspO (frameO r13O rbpO) := hold 56 (by decide)

/-- The frame's bytes from `j`. -/
theorem holdO (j n : Nat) (hn : j + n ≤ 2888) :
    HoldsAt dm (rspO + BitVec.ofNat 64 j) (((frameO r13O rbpO).drop j).take n) :=
  hold_sub holdF j n (by rw [length_frameO]; exact hn)

/-- **`ood_sample`'s preconditions hold at `prove_execution`'s site** (`proveOodLoc`): a stack of one word,
`log_n = 1`, a sponge with nothing waiting and an empty proof in the live buffer of 8 bytes at `0x61000`, RBP and
R13 the frame's words at `1696` and `136` (nonzero), the `tls_index` at `0x67000`, `IN_TASK` at `sc + 0x100`. -/
theorem ood_pre :
    OodPre rt 0 σ 1 0x4000 0x5000 0x6000 scr proveOodLoc sponge [] 0x61000 8 (zs 1) sO := by
  have ht : TablesAt sO 0 oodTables := tablesAt_of sO rfl _ _ (by decide)
  have hps : ∀ o, off (proveOodLoc.ps sO) o = rspO + BitVec.ofNat 64 (960 + o) := fun o ↦ by
    show rspO + BitVec.ofNat 64 960 + BitVec.ofNat 64 o = _
    rw [add_ofNat_add]
  have hwd : ∀ o v, o + 8 ≤ 2888 → ((frameO r13O rbpO).drop o).take 8 = wordBytes (v : Nat).toUInt64 →
      v < 2 ^ 64 → UsizeAt dm (rspO + BitVec.ofNat 64 o) v := fun o v ho h hv ↦
    usizeAt_of (h ▸ holdO o 8 ho) hv
  have hlog : proveOodLoc.logN sO = 1 := by
    show wordOf dm (rspO + BitVec.ofNat 64 120) 8 = 1
    rw [wordOf_at holdF 120 8 (by rw [length_frameO]; decide)]
    decide
  have hst : proveOodLoc.stack sO = 0x62000 := by
    show BitVec.ofNat 64 (wordOf dm (rspO + BitVec.ofNat 64 160) 8) = _
    rw [wordOf_at holdF 160 8 (by rw [length_frameO]; decide)]
    decide
  have hreg : proveOodLoc.regions sO 0x61000 8 (zs 1).length =
      [(rspO + BitVec.ofNat 64 960, 288), (0x61000, 8), (0x62000, 8), (rspO + BitVec.ofNat 64 2360, 56)] := by
    simp only [OodLoc.regions, hst]
    rfl
  refine ⟨rfl, by decide, ?_,
    rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide)
      (stackOk0 sO 56 (by decide) rfl rfl (show 8 ≤ (frameO r13O rbpO).length by rw [length_frameO]; decide)
        (by decide)), poolReady,
    ⟨?_, ?_⟩, ht, vtablesAt_ood, rcAt_dm,
    ⟨spongeBytes, spongeBytes_state, ?_⟩, rfl,
    ⟨8, ?_, ?_, ?_, by decide, by decide, by decide, noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ?_, ?_, ?_, ?_, List.mem_cons_self, by decide, ?_, rfl, by decide, by rw [hlog]; decide, by rw [hlog],
    by rw [hlog]; decide, mapped_at holdF 2360 56 (by rw [length_frameO]; decide), ?_, ?_, ?_, ?_,
    ?_, rodataSafe _ (by decide) (mapped_regions_append (mapped_tables ht) mapped_panicRc),
    inlineDispatchPre sO rfl _ mapped_vt_mle (by decide)
      (stackOk0 sO 56 (by decide) rfl rfl (show 8 ≤ (frameO r13O rbpO).length by rw [length_frameO]; decide)
        (by decide)) (by unfold OffStack NoWrap Apart; decide),
    rodataSafe _ (by decide) mapped_tlsW, workerTls_m⟩
  · rw [hreg]
    exact fragmentFrame_of 2888 _ sO 56 (by decide) rfl rfl
      (show 2888 ≤ (frameO r13O rbpO).length by rw [length_frameO]) (by decide) (by decide)
      (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
      (by decide) (stackOk0 sO 56 (by decide) rfl rfl (show 8 ≤ (frameO r13O rbpO).length by rw [length_frameO]; decide)
        (by decide)) (by unfold OffStack NoWrap Apart; decide) (stackOffLive_of (by decide))
  · show reg sO .rbp = BitVec.ofNat 64 (wordOf dm (rspO + BitVec.ofNat 64 1696) 8)
    rw [wordOf_at holdF 1696 8 (by rw [length_frameO]; decide)]
    decide
  · show reg sO .r13 = BitVec.ofNat 64 (wordOf dm (rspO + BitVec.ofNat 64 136) 8)
    rw [wordOf_at holdF 136 8 (by rw [length_frameO]; decide)]
    decide
  · show HoldsAt dm (rspO + BitVec.ofNat 64 960) spongeBytes
    exact (show ((frameO r13O rbpO).drop 960).take 240 = spongeBytes by decide) ▸ holdO 960 240 (by decide)
  · rw [hps]; exact hwd 1200 8 (by decide) (by decide) (by decide)
  · rw [hps]; exact hwd 1208 0x61000 (by decide) (by decide) (by decide)
  · rw [hps]; exact hwd 1216 0 (by decide) (by decide) (by decide)
  · rw [hps]; exact hwd 1200 8 (by decide) (by decide) (by decide)
  · rw [hps]; exact hwd 1224 0 (by decide) (by decide) (by decide)
  · rw [hps]; exact ⟨0, hwd 1232 0 (by decide) (by decide) (by decide)⟩
  · rw [hps]; exact hwd 1240 0 (by decide) (by decide) (by decide)
  · rw [hst]; exact ⟨noWrap_of (by decide), hold 57 (by decide)⟩
  · rw [hreg]; exact regions_of _ _ _ (by decide) (by decide) (by decide)
  · intro r hr
    simp only [proveOodLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact mapped_at holdF _ _ (by rw [length_frameO]; decide)
  · rw [hreg]; exact regionsApart_of _ _ (by decide)
  · rw [hreg]; exact scratchPre _ (by decide)
  · rw [hreg]
    exact panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide))

/-! ## `mle_eval_par` -/

open ProverAsm.Contract.Commit.MleEvalPar in
def sM : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspM, rdi := 0x64000, rsi := 0x65000, rdx := 2, rcx := 0x66000, r8 := 1 },
    dmem := dm }

open ProverAsm.Contract.Commit.MleEvalPar in
theorem mleRegions_m : mleRegions sM (zs 2).length [(0 : E)].length =
    [(0x64000, 24), (0x65000, 16), (0x66000, 24)] := rfl

/-- The worker's scratch is off `sM`'s stack and return address. -/
theorem stackScratch_m : ∀ p, InRegions (scr.regions 1) p → ¬ scratchRet sM 0 p :=
  ProverAsm.Runtime.Fragment.not_scratchRet_of_offStacks (stackOk0 sM 102 (by decide) rfl rfl (by decide) (by decide))
    (by unfold OffStack NoWrap Apart; decide)

open ProverAsm.Contract.Commit.MleEvalPar in
/-- **`mle_eval_par`'s preconditions hold**: a table of two words, a point of one scalar, `2 ≤ 2^1`; the
`tls_index` at `0x67000`, `IN_TASK` at `sc + 0x100`, `WORKER_ID`'s `tls_index` at `0x68000`. -/
theorem mleEvalPar_pre : MleEvalParPre rt 0 σ 1 0x4000 0x5000 0x6000 scr (zs 2) [0] sM := by
  refine ⟨rfl, by decide,
    rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOk0 sM 102 (by decide) rfl rfl (by decide) (by decide)),
    poolReady, ⟨noWrap_of (by decide), hold 104 (by decide)⟩, by decide, ?_, by decide, by decide,
    mapped_of (hold 103 (by decide)) 24 (by decide), tablesAt_of sM rfl _ _ (by decide), vtablesAt_ood,
    rodataSafe _ (by decide) (mapped_regions_append (mapped_regions_append (mapped_regions_append
      (mapped_tables (tablesAt_of sM rfl 0 _ (by decide))) mapped_vt_mle) mapped_tls₂) mapped_panic),
    ?_, ?_, ?_, ?_, stackScratch_m, tlsIndex_m.1, tlsIndex_m.2, inTask_m, workerTls_m⟩
  · have h : HoldsAt dm 0x66000 (z 24) := hold 105 (by decide)
    rwa [show z 24 = [(0 : E)].flatMap E.toBytes by decide] at h
  · rw [mleRegions_m]; exact regions_of _ _ _ (by decide) (by decide) (by decide)
  · rw [mleRegions_m]; exact scratchPre _ (by decide)
  · rw [mleRegions_m]
    exact panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide))
  · rw [mleRegions_m]; exact sharedApart_of _ _ _ rfl (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))

open ProverAsm.Contract.Commit.MleEvalPar in
/-- **`mle_eval`'s preconditions hold**: `mle_eval_par`'s state, a table of `2 = 2^1` words at a point of one
scalar. -/
theorem mleEval_pre : MleEvalPre rt 0 σ 1 0x4000 0x5000 0x6000 scr (zs 2) [0] sM := by
  refine ⟨rfl, by decide,
    rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOk0 sM 102 (by decide) rfl rfl (by decide) (by decide)),
    poolReady, ⟨noWrap_of (by decide), hold 104 (by decide)⟩, by decide, ?_, by decide, by decide,
    mapped_of (hold 103 (by decide)) 24 (by decide), tablesAt_of sM rfl _ _ (by decide),
    fun v h ↦ vtablesAt_ood v (List.mem_append_right _ h),
    rodataSafe _ (by decide) (mapped_regions_append (mapped_regions_append (mapped_regions_append
      (mapped_tables (tablesAt_of sM rfl 0 _ (by decide))) mapped_vt_fillEq) mapped_tls) mapped_panic),
    ?_, ?_, ?_, ?_,
    stackScratch_m, tlsIndex_m.1, tlsIndex_m.2, inTask_m⟩
  · have h : HoldsAt dm 0x66000 (z 24) := hold 105 (by decide)
    rwa [show z 24 = [(0 : E)].flatMap E.toBytes by decide] at h
  · rw [mleRegions_m]; exact regions_of _ _ _ (by decide) (by decide) (by decide)
  · rw [mleRegions_m]; exact scratchPre _ (by decide)
  · rw [mleRegions_m]
    exact panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide))
  · rw [mleRegions_m]; exact sharedApart_of _ _ _ rfl (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))

/-! ## `standard` -/

def sSt : MachineData := { regs := { rsp := UInt64.ofBitVec rspSt, rdi := 0x56000, rsi := 1 }, dmem := dm }

/-- **`standard(1)`'s preconditions hold**: the result at `0x56000`, the tables in place. -/
theorem standard_pre : StandardPre rt 0 σ 1 sSt :=
  ⟨rfl, by decide,
    rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOk0 sSt 97 (by decide) rfl rfl (by decide) (by decide)),
    mapped_of (hold 98 (by decide)) 48 (by decide),
    tablesAt_append (tablesAt_of sSt rfl _ _ (by decide)) (frobeniusAt sSt rfl _ (by decide)),
    regions_of _ _ _ (by decide) (by decide) (by decide), rfl, le_refl _, by decide⟩

#guard_axioms poolReady
#guard_axioms mleEvalPar_pre

end ProverAsm.Witness.Commit

end
