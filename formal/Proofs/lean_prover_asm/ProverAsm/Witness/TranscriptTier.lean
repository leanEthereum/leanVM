module

public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import ProverAsm.Runtime.Witness
public import NativeProver.Transcript.Bytes
public import XmssAsm.Witness.Mem
public import ProverAsm.Heavy

/-!
# The transcript contracts' preconditions can hold

Checks of `formal-statements`' section 3 on `ProverAsm.Statement.TranscriptTier`, on one concrete
memory `dmT e` (`segsT e`: a stack, the round constants and `first_nonce`'s tables, the closure's vtable,
`TOPOLOGY` and `GLOBAL_PANIC_COUNT`, a `ProverState` with an empty proof and no openings, buffers for
the arguments, a `tls_index`, `IN_TASK`, `WORKER_ID` and the grind closure's environment) under the
labels `labels`, with a runtime that owns nothing (`σ1`), or worker `1`'s `CURRENT` alone (`σG e` for `grind`, the pool's blocks live):

- `duplex_pre`, `observe_pre`, `add_scalar_pre`, `add_root_pre`, `into_proof_pre`: each function's
  precondition holds of an entry state;
- `grind_claim_pre`: the grind closure's, on a nonempty range of tasks;
- `grind_pre`, `grind_pre_two`: `grind`'s, on one thread and on two (`poolAt`: the pool between two
  dispatches, its workers started);
- `observePost_rejects`: `ObservePost` rejects an `observe` that leaves the state as it was.

The contracts themselves (`Spec`) need a host whose code meets them: the union pin's machine
proofs.
-/

@[expose] public section

namespace ProverAsm.Witness.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Witness ProverAsm.Statement.Transcript
open ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak XmssAsm.Witness
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (Scratches ScratchPre)

/-! ## Memories of disjoint segments -/

/-- Writes the segments, the last first. -/
def storeAll (d : DataMem) : List (BitVec 64 × List UInt8) → DataMem
  | [] => d
  | s :: rest => storeBytes (storeAll d rest) s.1 s.2

/-- Each segment (address, length) does not wrap and is apart from the later ones. -/
def segsOk : List (Nat × Nat) → Bool
  | [] => true
  | s :: rest => decide (s.1 + s.2 ≤ 2 ^ 64) &&
      rest.all (fun t ↦ decide (s.1 + s.2 ≤ t.1 ∨ t.1 + t.2 ≤ s.1)) && segsOk rest

theorem segsOk_noWrap : ∀ (l : List (Nat × Nat)), segsOk l = true → ∀ s ∈ l, s.1 + s.2 ≤ 2 ^ 64
  | [], _, _, hs => nomatch hs
  | t :: rest, h, s, hs => by
    simp only [segsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1.1
    · exact segsOk_noWrap rest h.2 s hs

/-- Every segment of disjoint segments is there. -/
theorem holdsAt_storeAll (d : DataMem) : ∀ (segs : List (BitVec 64 × List UInt8)),
    segsOk (segs.map fun s ↦ (s.1.toNat, s.2.length)) = true →
    ∀ s ∈ segs, HoldsAt (storeAll d segs) s.1 s.2
  | [], _, _, hs => nomatch hs
  | t :: rest, h, s, hs => by
    have hrest : segsOk (rest.map fun s ↦ (s.1.toNat, s.2.length)) = true := by
      simp only [List.map_cons, segsOk, Bool.and_eq_true] at h; exact h.2
    have hno := segsOk_noWrap _ h
    have ht := hno _ List.mem_cons_self
    rcases List.mem_cons.mp hs with rfl | hs
    · exact holdsAt_storeBytes _ _ _ (by simp only at ht; omega)
    · have hs' := hno _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))
      simp only [List.map_cons, segsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_map] at h
      have hap := h.1.2 _ ⟨s, hs, rfl⟩
      simp only at ht hs' hap
      exact holdsAt_storeBytes_other (holdsAt_storeAll d rest hrest s hs) hs' ht (by omega)

/-! ## Words -/

theorem byte_wordBytes (w : UInt64) {i : Nat} (hi : i < 8) (h : i < (wordBytes w).length) :
    ((wordBytes w)[i]).toNat = w.toNat / 256 ^ i % 256 := by
  simp only [wordBytes, List.getElem_map, List.getElem_range, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    simp [Nat.toUInt64]; omega
  rw [h1, Nat.pow_mul]

/-- The first `n ≤ 8` bytes of a word's bytes are a word. -/
theorem wordAt_of_holdsAt {d : DataMem} {a : BitVec 64} {w : UInt64}
    (h : HoldsAt d a (wordBytes w)) {n : Nat} (hn : n ≤ 8) : WordAt d a n (w.toNat % 256 ^ n) := by
  have hl : (wordBytes w).length = 8 := NativeRustc.length_wordBytes w
  refine ⟨fun i hi ↦ by rw [h i (by omega)]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun i ↦ w.toNat / 256 ^ i % 256 * 256 ^ i)
    (fun i hi ↦ by
      have := List.mem_range.mp hi
      rw [h i (by omega), Option.getD_some, byte_wordBytes w (by omega)]),
    digits_sum]

/-- A word's 8 bytes are the word. -/
theorem wordAt8 {d : DataMem} {a : BitVec 64} {w : UInt64} (h : HoldsAt d a (wordBytes w)) :
    WordAt d a 8 w.toNat := by
  have := wordAt_of_holdsAt h (Nat.le_refl 8)
  rwa [Nat.mod_eq_of_lt (by have := w.toNat_lt; simpa using this)] at this

/-- A byte is a one-byte word. -/
theorem wordAt1 {d : DataMem} {a : BitVec 64} {b : UInt8} (h : HoldsAt d a [b]) :
    WordAt d a 1 b.toNat := by
  have hb : d.get? (a + BitVec.ofNat 64 0) = some b := h 0 (by simp)
  refine ⟨fun i hi ↦ by rw [show i = 0 by omega, hb]; rfl, ?_⟩
  rw [show wordOf d a 1 = ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat by simp [wordOf], hb]
  rfl

/-! ## The labels and the memory -/

/-- The labels: the tables, the vtable, `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT` and `IN_TASK`'s `tls_index`
apart, `IN_TASK`'s `@DTPOFF` `0`, `WORKER_ID`'s `0x1000` (the block `tbA` plus it is `cellA`), what only the pool's threads
use from `0x1900` (their statics, GOT slots, vtables and `tls_index`es), every other
Kraken.label! at `0x1800`. -/
def labelAddr (l : Label) : Int64 :=
  if l = rcLabel then 0x1000 else if l = ".LCPI202_0" then 0x1100
  else if l = ".LCPI202_1" then 0x1200 else if l = ".LCPI202_2" then 0x1300
  else if l = ".LCPI202_3" then 0x1400 else if l = grindVtableLabel then 0x1500
  else if l = topologyLabel then 0x1600 else if l = panicCountLabel then 0x1700
  else if l = poolLabel then 0x1780 else if l = inTaskTlsIndexLabel then 0x10003000
  else if l = inTaskDtpoffLabel then 0 else if l = workerIdDtpoffLabel then 0x1000
  else if l ∈ startLocals.map (·.1) then 0x1008 else if l = currentDtpoffLabel then 0x2000
  else if l ∈ startStatics.map (·.1) then 0x1900 else if l ∈ threadSyms.map gotLabel then 0x1920
  else if l = startVtableLabel then 0x1940 else if l = handleVtableLabel then 0x1980
  else if l ∈ threadTlsIndexes then 0x19C0 else 0x1800

/-- The GOT slot of the `j`-th of `runtimeSyms` at `0x1800 + 8 j` (`gotSegs`), holding `0x1800`, every
runtime symbol's label. -/
instance labels : Kraken.Labels := ⟨fun l ↦ some (if l ∈ gotLabels then Int64.ofNat (0x1800 + 8 * gotLabels.idxOf l) else labelAddr l)⟩

/-- The GOT's 13 words, each `0x1800`. -/
def gotSegs : List (BitVec 64 × List UInt8) :=
  (List.range 13).map fun j ↦ (BitVec.ofNat 64 (0x1800 + 8 * j), wordBytes 0x1800)

/-- RSP at entry, and the stack below it. -/
abbrev rsp0 : Nat := 0x6FFFFFF8
abbrev stackBytes : Nat := 4096

/-- The `ProverState`. -/
abbrev psA : Nat := 0x10000000
/-- `into_proof`'s result, a scalar, a root. -/
abbrev outA : Nat := 0x10001000
abbrev xA : Nat := 0x10002000
abbrev rootA : Nat := 0x10002100
/-- The `tls_index`, the thread's block (`IN_TASK` at offset `0`), `WORKER_ID`. -/
abbrev tlsA : Nat := 0x10003000
abbrev tbA : Nat := 0x10004000
abbrev cellA : Nat := 0x10005000
/-- The closure's environment and what it points to. -/
abbrev dataA : Nat := 0x10006000
abbrev bestA : Nat := 0x10006100
abbrev ctxA : Nat := 0x10006200
abbrev innerA : Nat := 0x10006300
abbrev windowA : Nat := 0x10006400
abbrev templateA : Nat := 0x10006500
abbrev laneA : Nat := 0x10006600
abbrev bitsA : Nat := 0x10006700
/-- The pool and its workers' array, for `grind`'s parameters; the array's one worker's handle. -/
abbrev poolA : Nat := 0x20000000
abbrev wpA : Nat := 0x20001000

/-- The scratches' cells of the two workers, at `SCRATCH`'s offset `0x100` in their blocks of
thread-local storage (`tbA` and `0x10009000`). -/
abbrev cell0A : Nat := 0x10004100
abbrev cell1A : Nat := 0x10009100
/-- Worker `1`'s `WORKER_ID`. -/
abbrev cell1W : Nat := 0x1000A000

/-- Worker `1`'s `CURRENT`, a word of the runtime's: its record's address plus `16`. -/
abbrev curA : Nat := 0x1000B000

/-- A `SCRATCH` cell between two passes: borrow flag `0`, no lines (capacity and length `0`, the
dangling buffer `0x40`), state byte `0` (alive). -/
def scratchV : List UInt8 := wordBytes 0 ++ wordBytes 0 ++ wordBytes 0x40 ++ wordBytes 0 ++ wordBytes 0

/-- The workers' scratches: worker `0`'s block at `tbA`, worker `1`'s at `0x10009000`, `SCRATCH` at
offset `0x100`, no lines. -/
def scW : Scratches :=
  ⟨fun i ↦ if i = 0 then BitVec.ofNat 64 tbA else 0x10009000#64, 0x100, fun _ ↦ scratchEmpty⟩

/-- The sponge: the zero state, nothing waiting. -/
def sponge0 : Sponge := ⟨Vector.replicate 25 0, [], none⟩

/-- A state of `sponge0`, its spare bytes zero. -/
def stateV : List UInt8 :=
  groundBytes sponge0.ground (List.replicate scalarSize 0) ++ lanesBytes (duplexInput sponge0) ++
    wordBytes sponge0.pending.length.toUInt64

theorem stateV_stateBytes : StateBytes stateV sponge0 :=
  ⟨Nat.zero_le _, List.replicate scalarSize 0, List.length_replicate, rfl⟩

theorem length_stateV : stateV.length = 240 :=
  NativeProver.Transcript.length_stateBytes stateV_stateBytes

/-- The zero template. -/
def template0 : KeccakState := Vector.replicate 25 0

/-- The pool's 640 bytes, with `1 + e` workers: the entry closed, free locks, no job, no panic payload, the workers'
array at `wpA`. -/
def poolV (e : UInt64) : List UInt8 :=
  List.replicate 256 0 ++ wordBytes 0x8000000000000000 ++ List.replicate 312 0 ++ wordBytes (UInt64.ofNat wpA) ++
    wordBytes (1 + e) ++ List.replicate 48 0

/-- The workers' array: two started workers (their `Once` words `0`), their threads' handles at
`0x30000000` and `0x30001000`, neither parked. -/
def workersV : List UInt8 :=
  wordBytes 0x30000000 ++ wordBytes 0 ++ wordBytes 0 ++ wordBytes 0x30001000 ++ wordBytes 0 ++
    wordBytes 0

/-- The memory's segments, with `e` efficiency workers in `TOPOLOGY` (one performance worker). -/
def segsT (e : UInt64) : List (BitVec 64 × List UInt8) :=
  [ (BitVec.ofNat 64 (rsp0 - stackBytes), List.replicate stackBytes 0),
    (BitVec.ofNat 64 rsp0, wordBytes 0x12345678),
    (0x1000#64, rcBytes),
    (0x1100#64, wordsBytes [0, 1, 2, 3]), (0x1200#64, rot8Shuffle), (0x1300#64, rot56Shuffle),
    (0x1400#64, wordsBytes [keccakRC.getD 22 0]),
    (0x1500#64, List.replicate 40 0), (0x1528#64, wordBytes 0x1800),
    (0x1600#64, wordBytes 1), (0x1608#64, wordBytes e), (0x1610#64, wordBytes 0),
    (0x1700#64, wordBytes 0),
    (BitVec.ofNat 64 psA, stateV),
    (BitVec.ofNat 64 (psA + 240), wordBytes 0), (BitVec.ofNat 64 (psA + 248), wordBytes 1),
    (BitVec.ofNat 64 (psA + 256), wordBytes 0), (BitVec.ofNat 64 (psA + 264), wordBytes 0),
    (BitVec.ofNat 64 (psA + 272), wordBytes 8), (BitVec.ofNat 64 (psA + 280), wordBytes 0),
    (BitVec.ofNat 64 outA, List.replicate 24 0),
    (BitVec.ofNat 64 xA, (0 : E).toBytes),
    (BitVec.ofNat 64 rootA, digestBytes (Vector.replicate 4 0)),
    (BitVec.ofNat 64 tlsA, wordBytes 0), (BitVec.ofNat 64 (tlsA + 8), wordBytes 0),
    (BitVec.ofNat 64 tbA, [0]),
    (BitVec.ofNat 64 cellA, wordBytes 0),
    (BitVec.ofNat 64 dataA, wordBytes (UInt64.ofNat bestA)),
    (BitVec.ofNat 64 (dataA + 8), wordBytes (UInt64.ofNat ctxA)),
    (BitVec.ofNat 64 ctxA, wordBytes (UInt64.ofNat innerA)),
    (BitVec.ofNat 64 (ctxA + 8), wordBytes (UInt64.ofNat windowA)),
    (BitVec.ofNat 64 innerA, wordBytes (UInt64.ofNat templateA)),
    (BitVec.ofNat 64 (innerA + 8), wordBytes (UInt64.ofNat laneA)),
    (BitVec.ofNat 64 (innerA + 16), wordBytes (UInt64.ofNat bitsA)),
    (BitVec.ofNat 64 windowA, wordBytes 0),
    (BitVec.ofNat 64 templateA, lanesBytes template0),
    (BitVec.ofNat 64 laneA, wordBytes 0),
    (BitVec.ofNat 64 bitsA, [17]),
    (BitVec.ofNat 64 bestA, wordBytes 0),
    (BitVec.ofNat 64 wpA, workersV),
    (0x1780#64, wordBytes (UInt64.ofNat poolA)), (0x1788#64, wordBytes 0),
    (BitVec.ofNat 64 poolA, poolV e),
    (0x30000000#64, List.replicate threadBytes 0), (0x30001000#64, List.replicate threadBytes 0) ] ++ gotSegs ++
  [ (BitVec.ofNat 64 cell0A, scratchV), (BitVec.ofNat 64 cell1A, scratchV),
    (BitVec.ofNat 64 cell1W, wordBytes 1), (0x10009000#64, [0]),
    (0x1000A008#64, List.replicate 32 0),
    (0x1900#64, List.replicate 16 0), (0x1920#64, wordBytes 0x1800),
    (0x1940#64, List.replicate 24 0), (0x1958#64, wordBytes 0x1800),
    (0x1980#64, List.replicate 32 0), (0x19A0#64, wordBytes 0x1800),
    (0x19C0#64, wordBytes 0), (0x19C8#64, wordBytes 0),
    (BitVec.ofNat 64 curA, wordBytes 0x30001010) ]

/-- The memory. Irreducible: unifying `m.dmem` with `dmT e` otherwise unfolds `storeAll` (seconds
per unification); `holds` is the one place that opens it. -/
@[irreducible] def dmT (e : UInt64) : DataMem := storeAll ∅ (segsT e)

/-- The memory with one worker. -/
abbrev dm : DataMem := dmT 0

set_option maxRecDepth 100000 in
theorem segs_lengths (e : UInt64) : (segsT e).map (fun s ↦ (s.1.toNat, s.2.length)) =
    [ (rsp0 - stackBytes, stackBytes), (rsp0, 8), (0x1000, 192),
      (0x1100, 32), (0x1200, 32), (0x1300, 32), (0x1400, 8), (0x1500, 40), (0x1528, 8),
      (0x1600, 8), (0x1608, 8), (0x1610, 8), (0x1700, 8),
      (psA, 240), (psA + 240, 8), (psA + 248, 8), (psA + 256, 8), (psA + 264, 8), (psA + 272, 8),
      (psA + 280, 8), (outA, 24), (xA, 24), (rootA, 32), (tlsA, 8), (tlsA + 8, 8), (tbA, 1), (cellA, 8),
      (dataA, 8), (dataA + 8, 8), (ctxA, 8), (ctxA + 8, 8), (innerA, 8), (innerA + 8, 8),
      (innerA + 16, 8), (windowA, 8), (templateA, 200), (laneA, 8), (bitsA, 1), (bestA, 8),
      (wpA, 48), (0x1780, 8), (0x1788, 8), (poolA, 640), (0x30000000, 48), (0x30001000, 48),
      (0x1800, 8), (0x1808, 8), (0x1810, 8), (0x1818, 8), (0x1820, 8), (0x1828, 8), (0x1830, 8),
      (0x1838, 8), (0x1840, 8), (0x1848, 8), (0x1850, 8), (0x1858, 8), (0x1860, 8),
      (cell0A, 40), (cell1A, 40), (cell1W, 8), (0x10009000, 1), (0x1000A008, 32), (0x1900, 16), (0x1920, 8), (0x1940, 24),
      (0x1958, 8), (0x1980, 32), (0x19A0, 8), (0x19C0, 8), (0x19C8, 8), (curA, 8) ] := by
  simp only [segsT, gotSegs, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, poolV, workersV, scratchV, List.length_append, List.map_cons, List.map_nil, NativeRustc.length_wordBytes, length_stateV,
    List.length_replicate, threadBytes, NativeProver.Transcript.length_toBytes,
    NativeProver.Transcript.length_digestBytes, NativeProver.Transcript.length_lanesBytes,
    List.length_cons, List.length_nil, BitVec.toNat_ofNat]
  decide

set_option maxRecDepth 100000 in
theorem segs_ok (e : UInt64) : segsOk ((segsT e).map fun s ↦ (s.1.toNat, s.2.length)) = true := by
  rw [segs_lengths]; decide

/-- Every segment is in `dm`. -/
theorem holds {e : UInt64} {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ segsT e) :
    HoldsAt (dmT e) a bs :=
  by unfold dmT; exact holdsAt_storeAll ∅ (segsT e) (segs_ok e) _ h

/-- Segment `k` is in `dm`. -/
theorem seg {e : UInt64} (k : Nat) (hk : k < (segsT e).length) :
    HoldsAt (dmT e) (segsT e)[k].1 (segsT e)[k].2 :=
  holds (List.getElem_mem hk)

/-- The segment at index `k`. -/
theorem holdsIdx {e : UInt64} (k : Nat) {a : BitVec 64} {bs : List UInt8}
    (h : (segsT e)[k]? = some (a, bs)) : HoldsAt (dmT e) a bs :=
  holds (List.mem_of_getElem? h)

/-- The word of the segment at index `k`. -/
theorem wordIdx {e : UInt64} (k : Nat) {a : BitVec 64} {w : UInt64} {v : Nat}
    (h : (segsT e)[k]? = some (a, wordBytes w)) (hv : w.toNat = v) : WordAt (dmT e) a 8 v :=
  hv ▸ wordAt8 (holdsIdx k h)

theorem mapped_of {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) {n : Nat}
    (hn : n ≤ bs.length) : Mapped d a n :=
  fun i hi ↦ by rw [h i (by omega)]; rfl

/-- Regions given as numbers, checked by evaluation, are `Disjoint`. -/
theorem disjoint_of : ∀ (rs : List Region),
    segsOk (rs.map fun r ↦ (r.1.toNat, r.2)) = true → ProverAsm.Statement.TranscriptTier.Disjoint rs
  | [], _ => And.intro (fun _ h ↦ nomatch h) List.Pairwise.nil
  | r :: rest, h => by
    simp only [List.map_cons, segsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_map] at h
    obtain ⟨⟨hr, hap⟩, hrest⟩ := h
    obtain ⟨hno, hpw⟩ := disjoint_of rest hrest
    refine And.intro (fun x hx ↦ ?_) (List.Pairwise.cons (fun x hx ↦ ?_) hpw)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact hno x hx
    · exact hap _ ⟨x, hx, rfl⟩

/-! ## Entry states -/

set_option maxRecDepth 100000

/-- The runtime state: it owns nothing, no block is live. -/
def σ1 : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The `ProverState`'s heap: an empty proof and no openings, capacity `0` (dangling pointers). -/
def h0 : PsHeap := ⟨⟨0, 1⟩, ⟨0, 8⟩, []⟩

theorem stackOk_dm {e : UInt64} (m : MachineData) (hd : m.dmem = dmT e) (hr : rspOf m = 0x6FFFFFF8#64) {n : Nat}
    (hn : n ≤ stackBytes) : StackOk m n := by
  have hs : HoldsAt (dmT e) (BitVec.ofNat 64 (rsp0 - stackBytes)) (List.replicate stackBytes 0) :=
    holdsIdx 0 rfl
  have hret : HoldsAt (dmT e) (BitVec.ofNat 64 rsp0) (wordBytes 0x12345678) := holdsIdx 1 rfl
  have hn' : n ≤ 4096 := hn
  refine ⟨by rw [hr]; show n ≤ 0x6FFFFFF8; omega, by rw [hr]; decide, fun i hi ↦ ?_⟩
  rw [hd, hr]
  by_cases hlt : i < n
  · have e : 0x6FFFFFF8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        BitVec.ofNat 64 (rsp0 - stackBytes) + BitVec.ofNat 64 (stackBytes - n + i) := by
      simp only [rsp0, stackBytes]; bv_omega
    rw [e, hs _ (by rw [List.length_replicate]; omega)]; rfl
  · have e : 0x6FFFFFF8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        BitVec.ofNat 64 rsp0 + BitVec.ofNat 64 (i - n) := by
      simp only [rsp0]; bv_omega
    rw [e, hret _ (by rw [NativeRustc.length_wordBytes]; omega)]; rfl

theorem gotAddr_eqT {l : Label} (hl : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (0x1800 + 8 * runtimeSyms.idxOf l) :=
  (by decide +kernel : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x1800 + 8 * runtimeSyms.idxOf l)) l hl

/-- The slot of the `j`-th of `runtimeSyms` is the `j`-th word of `gotSegs`. -/
theorem gotAddr_mem {l : Label} (hl : l ∈ runtimeSyms) :
    (gotAddr l, wordBytes 0x1800) ∈ gotSegs := by
  rw [gotAddr_eqT hl]
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr (runtimeSyms_idxOf_lt l hl), rfl⟩

theorem toNat_gotAddrT {l : Label} (hl : l ∈ runtimeSyms) :
    (gotAddr l).toNat = 0x1800 + 8 * runtimeSyms.idxOf l := by
  have := runtimeSyms_idxOf_lt l hl
  rw [gotAddr_eqT hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem gotSlots (e : UInt64) : GotSlots σ1 (dmT e) := by
  have key : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0x1800 := by decide +kernel
  refine ⟨fun l hl ↦ ⟨?_, ?_, fun _ _ h ↦ h⟩, fun _ hb ↦ by simp [σ1] at hb,
    gotPairwise_of (base := 0x1800) fun _ hl ↦ toNat_gotAddrT hl⟩
  · rw [key l hl]
    exact wordAt8 (holds (List.mem_append_left _ (List.mem_append_right _ (gotAddr_mem hl))))
  · have := runtimeSyms_idxOf_lt l hl
    unfold NoWrap
    rw [toNat_gotAddrT hl]
    omega

/-- The `n` bytes from `a`, above the runtime's GOT slots (the 13 words from `0x1800`), hold none
of them. -/
theorem gotApart_above {a n : Nat} (ha : 0x1868 ≤ a) (hn : a + n ≤ 2 ^ 63) :
    GotApart (BitVec.ofNat 64 a) n := by
  intro l hl i hi hr
  have := runtimeSyms_idxOf_lt l hl
  have hgl := toNat_gotAddrT hl
  simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hgl] at hr
  omega

theorem gotApart_ps : GotApart (BitVec.ofNat 64 psA) psSize :=
  gotApart_above (by decide) (by decide)

theorem rtPre {e : UInt64} (m : MachineData) (hd : m.dmem = dmT e) (hr : rspOf m = 0x6FFFFFF8#64) {n : Nat}
    (hn : n ≤ stackBytes) : RtPre trivialRuntime n σ1 m := by
  refine ⟨stackOk_dm m hd hr hn, trivial_inv,
    ⟨fun _ hb ↦ by simp [σ1] at hb, by simp [LiveDisjoint, σ1], fun _ hb ↦ by simp [σ1] at hb⟩,
    fun _ _ h ↦ h, hd ▸ gotSlots e, fun l hl i hi h ↦ ?_⟩
  have := runtimeSyms_idxOf_lt l hl
  rw [gotAddr_eqT hl] at h
  simp only [scratchRet, InRange, hr] at h
  simp only [stackBytes] at hn
  bv_omega

theorem blocks_nil {σ : RtState} (h : VecHdr) (hc : h.cap = 0) (size : Nat) (d : DataMem) :
    BlocksLive σ d (h.block size) := by
  intro b hb; simp [VecHdr.block, hc] at hb

theorem fsAt {e : UInt64} : FsAt (dmT e) (BitVec.ofNat 64 psA) sponge0 := ⟨stateV, stateV_stateBytes, holdsIdx 13 rfl⟩

/-- `duplex`'s entry: the state at RSI, 24 bytes at RDI. -/
def mD : MachineData := { regs := { rsp := 0x6FFFFFF8, rdi := 0x10001000, rsi := 0x10000000 }, dmem := dm }
/-- `observe`'s and `add_scalar`'s entry: the state at RDI, the scalar at RSI. -/
def mO : MachineData := { regs := { rsp := 0x6FFFFFF8, rdi := 0x10000000, rsi := 0x10002000 }, dmem := dm }
/-- `add_root`'s entry: the state at RDI, the root at RSI. -/
def mR : MachineData := { regs := { rsp := 0x6FFFFFF8, rdi := 0x10000000, rsi := 0x10002100 }, dmem := dm }
/-- `into_proof`'s entry: the result at RDI, the state at RSI. -/
def mI : MachineData := { regs := { rsp := 0x6FFFFFF8, rdi := 0x10001000, rsi := 0x10000000 }, dmem := dm }
/-- The grind closure's entry: its environment at RDI, the tasks `0 .. 1`. -/
def mC : MachineData := { regs := { rsp := 0x6FFFFFF8, rdi := 0x10006000, rsi := 0, rdx := 1 }, dmem := dm }

theorem mD_rsp : rspOf mD = 0x6FFFFFF8#64 := rfl
theorem mO_rsp : rspOf mO = 0x6FFFFFF8#64 := rfl
theorem mR_rsp : rspOf mR = 0x6FFFFFF8#64 := rfl
theorem mI_rsp : rspOf mI = 0x6FFFFFF8#64 := rfl
theorem mD_rdi : reg mD .rdi = 0x10001000#64 := rfl
theorem mD_rsi : reg mD .rsi = 0x10000000#64 := rfl
theorem mO_rdi : reg mO .rdi = 0x10000000#64 := rfl
theorem mO_rsi : reg mO .rsi = 0x10002000#64 := rfl
theorem mR_rdi : reg mR .rdi = 0x10000000#64 := rfl
theorem mR_rsi : reg mR .rsi = 0x10002100#64 := rfl
theorem mI_rdi : reg mI .rdi = 0x10001000#64 := rfl
theorem mI_rsi : reg mI .rsi = 0x10000000#64 := rfl

theorem rcAddr_eq : rcAddr = 0x1000#64 := by decide +kernel

/-- `grind`'s entry, on the memory with `e` efficiency workers: the state at RDI. -/
def mG (e : UInt64) : MachineData := { regs := { rsp := 0x6FFFFFF8, rdi := 0x10000000 }, dmem := dmT e }

theorem mG_rsp {e : UInt64} : rspOf (mG e) = 0x6FFFFFF8#64 := rfl
theorem mG_rdi {e : UInt64} : reg (mG e) .rdi = 0x10000000#64 := rfl

/-- Disjoint regions by evaluation. -/
macro "disj" : tactic => `(tactic| (
  try simp only [stackRegion, mD_rsp, mO_rsp, mR_rsp, mI_rsp, mD_rdi, mD_rsi, mO_rdi, mO_rsi,
    mR_rdi, mR_rsi, mI_rdi, mI_rsi, mG_rsp, mG_rdi]
  exact disjoint_of _ (by decide +kernel)))


theorem rcAt {e : UInt64} : RcAt (dmT e) := by
  unfold RcAt; rw [rcAddr_eq]; exact holdsIdx 2 rfl

theorem outMapped : Mapped dm (BitVec.ofNat 64 outA) 24 :=
  mapped_of (holdsIdx 20 rfl) (by rw [List.length_replicate])

/-- The `ProverState` at `psA` holds `sponge0`, an empty proof and no openings. -/
theorem proverStateAt {e : UInt64} {σ : RtState} : ProverStateAt σ (dmT e) (BitVec.ofNat 64 psA) sponge0 [] [] h0 :=
  ⟨fsAt, ⟨⟨wordIdx 14 rfl rfl, wordIdx 15 rfl rfl, wordIdx 16 rfl rfl, by decide⟩,
    blocks_nil _ rfl _ _, fun _ h ↦ absurd h (by simp)⟩,
    ⟨wordIdx 17 rfl rfl, wordIdx 18 rfl rfl, wordIdx 19 rfl rfl, by decide⟩, blocks_nil _ rfl _ _,
    rfl, fun _ hi ↦ absurd hi (by simp), by disj⟩

/-! ## The preconditions hold -/

theorem duplex_pre : DuplexPre sponge0 mD :=
  ⟨rfl, stackOk_dm _ rfl rfl (by decide), rcAt, fsAt, outMapped, by disj⟩

theorem observe_pre : ObservePre sponge0 0 mO :=
  ⟨rfl, stackOk_dm _ rfl rfl (by decide), rcAt, fsAt, rfl, holdsIdx 21 rfl, by disj⟩

theorem add_scalar_pre : AddScalarPre trivialRuntime 16 σ1 sponge0 [] [] h0 0 mO :=
  ⟨⟨rfl, by rw [mO_rsp]; rfl, rtPre _ rfl rfl (by decide), proverStateAt, by disj, fun _ _ h ↦ h,
    gotApart_ps⟩, rcAt, rfl, holdsIdx 21 rfl⟩

theorem add_root_pre :
    AddRootPre trivialRuntime 16 σ1 sponge0 [] [] h0 (Vector.replicate 4 0) mR :=
  ⟨⟨rfl, by rw [mR_rsp]; rfl, rtPre _ rfl rfl (by decide), proverStateAt, by disj, fun _ _ h ↦ h,
    gotApart_ps⟩, rcAt, rfl, holdsIdx 22 rfl⟩

theorem into_proof_pre : IntoProofPre trivialRuntime 16 σ1 sponge0 [] [] h0 mI :=
  ⟨⟨rfl, by rw [mI_rsp]; rfl, rtPre _ rfl rfl (by decide), proverStateAt, by disj, fun _ _ h ↦ h,
    gotApart_ps⟩, outMapped, gotApart_above (a := outA) (by decide) (by decide)⟩

/-- The grind closure's environment in `dm`. -/
def env0 : GrindEnv :=
  ⟨BitVec.ofNat 64 bestA, BitVec.ofNat 64 ctxA, BitVec.ofNat 64 innerA, BitVec.ofNat 64 windowA,
    BitVec.ofNat 64 templateA, BitVec.ofNat 64 laneA, BitVec.ofNat 64 bitsA⟩

theorem mC_rdi : reg mC .rdi = BitVec.ofNat 64 dataA := rfl
theorem mC_rsp : rspOf mC = 0x6FFFFFF8#64 := rfl

/-- A table at its address `a` in `labels`, segment `k` of `dm`, on an entry with RSP at
`0x6FFFFFF8`. -/
theorem tableAt_of {e : UInt64} {m : MachineData} (hd : m.dmem = dmT e) (hr : rspOf m = 0x6FFFFFF8#64) {n : Nat}
    (hn : n ≤ stackBytes) {t : Label × List UInt8} {a : BitVec 64}
    (k : Nat) (hseg : (segsT e)[k]? = some (a, t.2)) (ha : (Kraken.label! t.1).toBitVec = a)
    (hno : a.toNat + t.2.length ≤ 2 ^ 64)
    (hap : a.toNat + t.2.length ≤ 0x6FFFFFF8 - stackBytes) (hal : a.toNat % tableAlign t.1 = 0) :
    TableAt m n t := by
  have hn' : n ≤ 4096 := hn
  have hst : (stackOf m n).toNat = 0x6FFFFFF8 - n := by
    unfold stackOf; rw [hr]; bv_omega
  rw [TableAt, TableDataAt, BufAt, ha, hd]
  exact ⟨⟨holdsIdx k hseg, hal⟩, mapped_of (holdsIdx k hseg) (Nat.le_refl _), hno,
    Or.inl (by rw [hst]; simp only [stackBytes] at hap; omega)⟩

/-- `first_nonce`'s tables, at their addresses in `labels`. -/
theorem tablesAt {e : UInt64} {m : MachineData} (hd : m.dmem = dmT e) (hr : rspOf m = 0x6FFFFFF8#64) {n : Nat}
    (hn : n ≤ stackBytes) : TablesAt m n firstNonceTables := by
  intro t ht
  simp only [firstNonceTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact tableAt_of hd hr hn 2 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact tableAt_of hd hr hn 3 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact tableAt_of hd hr hn 4 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact tableAt_of hd hr hn 5 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact tableAt_of hd hr hn 6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-- The `n` bytes from `a`, below the runtime's GOT slots, hold none of them. -/
theorem gotApart_below {a : BitVec 64} {n : Nat} (ha : a.toNat + n ≤ 0x1800) : GotApart a n := by
  intro l hl i hi hr
  have := runtimeSyms_idxOf_lt l hl
  have hgl := toNat_gotAddrT hl
  simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hgl] at hr
  omega

/-- `first_nonce`'s tables lie below the runtime's GOT slots. -/
theorem tablesGot : ∀ t ∈ firstNonceTables, GotApart (Kraken.label! t.1).toBitVec t.2.length := by
  intro t ht
  refine gotApart_below ?_
  simp only [firstNonceTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem tablesHeld : TablesHeld dm firstNonceTables := fun t ht ↦
  have h := tablesAt (m := mC) rfl mC_rsp (n := 0) (by decide) t ht
  ⟨h.1.1, h.2.2.1, h.1.2⟩

/-- A byte in a region apart from each of `forb`'s, all checked by evaluation, is in none of
them. -/
theorem not_inRegions_of {q : BitVec 64} (r : Region) (hq : InRange r.1 r.2 q) (forb : List Region)
    (h : (forb.all fun f ↦ segsOk [(r.1.toNat, r.2), (f.1.toNat, f.2)]) = true) :
    ¬ InRegions forb q := by
  rintro ⟨f, hf, hin⟩
  have hc := List.all_eq_true.mp h f hf
  simp only [segsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨hr, hap⟩, hf'⟩ := hc
  obtain ⟨a, n⟩ := r
  obtain ⟨b, k⟩ := f
  unfold InRange at hq hin
  simp only at hr hap hf' hq hin
  bv_omega

theorem grind_claim_pre : GrindClaimPre env0 template0 0 17 0 0 0 1 mC := by
  unfold GrindClaimPre GrindInv GrindEnvAt
  rw [mC_rdi]
  have e1 : WordAt dm (BitVec.ofNat 64 dataA) 8 bestA := wordIdx 27 rfl rfl
  have e2 : WordAt dm (BitVec.ofNat 64 dataA + 8#64) 8 ctxA := wordIdx 28 rfl rfl
  have e3 : WordAt dm (BitVec.ofNat 64 ctxA) 8 innerA := wordIdx 29 rfl rfl
  have e4 : WordAt dm (BitVec.ofNat 64 ctxA + 8#64) 8 windowA := wordIdx 30 rfl rfl
  have e5 : WordAt dm (BitVec.ofNat 64 windowA) 8 0 := wordIdx 34 rfl rfl
  have e6 : WordAt dm (BitVec.ofNat 64 innerA) 8 templateA := wordIdx 31 rfl rfl
  have e7 : WordAt dm (BitVec.ofNat 64 innerA + 8#64) 8 laneA := wordIdx 32 rfl rfl
  have e8 : WordAt dm (BitVec.ofNat 64 innerA + 16#64) 8 bitsA := wordIdx 33 rfl rfl
  have e9 : HoldsAt dm (BitVec.ofNat 64 templateA) (lanesBytes template0) := holdsIdx 35 rfl
  have e10 : WordAt dm (BitVec.ofNat 64 laneA) 8 0 := wordIdx 36 rfl rfl
  have e11 : WordAt dm (BitVec.ofNat 64 bitsA) 1 17 := wordAt1 (holdsIdx 37 rfl)
  have e12 : WordAt dm (BitVec.ofNat 64 bestA) 8 0 := wordIdx 38 rfl rfl
  have hj : ∀ p, scratchRet mC grindClaimStack p → ¬ GrindJ env0 (BitVec.ofNat 64 dataA) p := by
    intro p hp
    unfold scratchRet at hp
    rw [mC_rsp] at hp
    exact not_inRegions_of (0x6FFFFFF8#64 - BitVec.ofNat 64 grindClaimStack, grindClaimStack + 8)
      hp _ (by decide +kernel)
  have h : ((env0.reads (BitVec.ofNat 64 dataA) ++ tableRegions firstNonceTables).all fun r ↦
      segsOk [(env0.best.toNat, 8), (r.1.toNat, r.2)]) = true := by decide +kernel
  refine ⟨rfl, rfl, rfl, by decide, stackOk_dm _ rfl rfl (by decide), hj,
    ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, e12.1, tablesHeld, by decide, by decide,
      by decide, fun r hr ↦ disjoint_of _ (by simpa using List.all_eq_true.mp h r hr)⟩, e12⟩

/-! ## `grind` -/

/-- `grind`'s closure's vtable, the 48 bytes at `0x1500`, is data memory. -/
theorem vtMapped {e : UInt64} : Mapped (dmT e) 0x1500#64 48 := by
  have h0 : HoldsAt (dmT e) 0x1500#64 (List.replicate 40 0) := holdsIdx 7 rfl
  have h1 : HoldsAt (dmT e) 0x1528#64 (wordBytes 0x1800) := holdsIdx 8 rfl
  have l := NativeRustc.length_wordBytes 0x1800
  intro i hi
  by_cases hlt : i < 40
  · rw [h0 i (by simp; omega)]; rfl
  · have e : (0x1500#64 : BitVec 64) + BitVec.ofNat 64 i = 0x1528#64 + BitVec.ofNat 64 (i - 40) := by
      bv_omega
    rw [e, h1 _ (by omega)]; rfl

theorem tlsMapped {e : UInt64} : Mapped (dmT e) (BitVec.ofNat 64 tlsA) 16 := by
  have h0 : HoldsAt (dmT e) (BitVec.ofNat 64 tlsA) (wordBytes 0) := holdsIdx 23 rfl
  have h1 : HoldsAt (dmT e) (BitVec.ofNat 64 (tlsA + 8)) (wordBytes 0) := holdsIdx 24 rfl
  have l := NativeRustc.length_wordBytes 0
  intro i hi
  by_cases hlt : i < 8
  · rw [h0 i (by omega)]; rfl
  · have e : BitVec.ofNat 64 tlsA + BitVec.ofNat 64 i = BitVec.ofNat 64 (tlsA + 8) +
        BitVec.ofNat 64 (i - 8) := by simp only [tlsA]; bv_omega
    rw [e, h1 _ (by omega)]; rfl

theorem topo_eq : addrOf topologyLabel = 0x1600#64 := by decide +kernel
theorem panic_eq : panicCountAddr = 0x1700#64 := by decide +kernel
theorem vtable_eq : addrOf grindVtableLabel = 0x1500#64 := by decide +kernel
theorem pool_eq : addrOf poolLabel = 0x1780#64 := by decide +kernel
theorem claim_eq : (Kraken.label! grindClaimSym).toBitVec.toNat = 0x1800 := by decide +kernel
theorem tls_eq : addrOf inTaskTlsIndexLabel = BitVec.ofNat 64 tlsA := by decide +kernel
theorem dtp_eq : addrOf inTaskDtpoffLabel = (0 : BitVec 64) := by decide +kernel

theorem topologyAt (e : UInt64) : TopologyAt (1 + e.toNat) (dmT e) := by
  unfold TopologyAt; rw [topo_eq]
  have h2 := wordAt_of_holdsAt (holdsIdx (e := e) 11 (a := 0x1610#64) (bs := wordBytes 0) rfl)
    (n := 4) (by decide)
  exact ⟨1, e.toNat, wordIdx 9 rfl rfl, wordIdx 10 rfl rfl, by simpa using h2, rfl, by omega⟩

/-- The stack, the tables and the `ProverState` of `grind`'s call. -/
abbrev grindForb : List Region :=
  (0x6FFFFFF8#64 - BitVec.ofNat 64 (grindStack 16), grindStack 16 + 8) ::
    tableRegions firstNonceTables ++ [(BitVec.ofNat 64 psA, psSize)]

/-- Byte `q` of a region whose bytes are data memory is data memory. -/
theorem isSome_of_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hq : InRange a n q) : (d.get? q).isSome := by
  have := h (q - a).toNat hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show a + (q - a) = q by bv_omega] at this

/-- A prefix of a held list is held. -/
theorem holdsAt_prefix {d : DataMem} {a : BitVec 64} {l₁ l₂ : List UInt8} (h : HoldsAt d a (l₁ ++ l₂)) :
    HoldsAt d a l₁ := fun i hi ↦ by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-- Bytes `k .. k + n` of a held list are held from `a + k`. -/
theorem holdsAt_slice {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : HoldsAt d a l) (k n : Nat)
    (hk : k + n ≤ l.length) : HoldsAt d (a + BitVec.ofNat 64 k) ((l.drop k).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have e : a + BitVec.ofNat 64 k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [e, h (k + i) (by omega), List.getElem_take, List.getElem_drop]

/-- The `n` zero bytes at `a` are the word `0`. -/
theorem wordAt_zeros {d : DataMem} {a : BitVec 64} {n : Nat} (h : HoldsAt d a (List.replicate n 0)) :
    WordAt d a n 0 := by
  refine ⟨fun i hi ↦ by rw [h i (by simpa using hi)]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun _ ↦ 0) (fun i hi ↦ by
    rw [h i (by simpa using List.mem_range.mp hi)]; simp)]
  simp

theorem poolHeld {e : UInt64} : HoldsAt (dmT e) (BitVec.ofNat 64 poolA) (poolV e) := holdsIdx 42 rfl
theorem workersHeld {e : UInt64} : HoldsAt (dmT e) (BitVec.ofNat 64 wpA) workersV := holdsIdx 39 rfl

/-- The word `w` at bytes `k .. k + 8` of a held list. -/
theorem wordAt_slice {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : HoldsAt d a l) (k : Nat)
    {w : UInt64} (hk : k + 8 ≤ l.length) (hw : (l.drop k).take 8 = wordBytes w) :
    WordAt d (a + BitVec.ofNat 64 k) 8 w.toNat :=
  wordAt8 (hw ▸ holdsAt_slice h k 8 hk)

/-- The handle of worker `i`'s thread. -/
theorem worker_handle {e : UInt64} (i : Nat) (hi : i < 2) :
    wordOf (dmT e) (BitVec.ofNat 64 wpA + BitVec.ofNat 64 (workerBytes * i)) 8 =
      0x30000000 + 0x1000 * i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (wordAt_slice workersHeld 0 (w := 0x30000000) (by decide) (by decide +kernel)).2
  · exact (wordAt_slice workersHeld 24 (w := 0x30001000) (by decide) (by decide +kernel)).2

/-- The 12 bytes of `POOL` that a dispatch reads are mapped: its address and its `Once` word. -/
theorem mapped_pool [Kraken.Labels] {d : DataMem} {p s : Nat} (h0 : WordAt d (addrOf poolLabel) 8 p)
    (h1 : WordAt d (addrOf poolLabel + 8#64) 4 s) : Mapped d (addrOf poolLabel) poolStaticBytes := fun i hi ↦ by
  have hi' : i < 12 := hi
  by_cases h : i < 8
  · exact h0.1 i h
  · have := h1.1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
      rw [← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]] at this

/-- **The pool between two dispatches**, with `1 + e` started workers. -/
theorem poolAt {e : UInt64} (he : e.toNat ≤ 1) :
    PoolAt (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e) := by
  have hp := poolHeld (e := e)
  have hl : (poolV e).length = 640 := by simp [poolV, NativeRustc.length_wordBytes]
  have hT : (1 + e).toNat = 1 + e.toNat := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega
  have hw : ((poolV e).drop 584).take 8 = wordBytes (1 + e) := by
    rw [show poolV e = (List.replicate 256 0 ++ wordBytes 0x8000000000000000 ++ List.replicate 312 0 ++ wordBytes (UInt64.ofNat wpA)) ++
        (wordBytes (1 + e) ++ List.replicate 48 0) by simp [poolV],
      List.drop_left' (by simp [NativeRustc.length_wordBytes]),
      List.take_left' (NativeRustc.length_wordBytes _)]
  have hwp : ((poolV e).drop 576).take 8 = wordBytes (UInt64.ofNat wpA) := by
    rw [show poolV e = (List.replicate 256 0 ++ wordBytes 0x8000000000000000 ++ List.replicate 312 0) ++
        (wordBytes (UInt64.ofNat wpA) ++ (wordBytes (1 + e) ++ List.replicate 48 0)) by simp [poolV],
      List.drop_left' (by simp [NativeRustc.length_wordBytes]), List.take_left' (NativeRustc.length_wordBytes _)]
  have z (k n : Nat) (h0 : 264 ≤ k) (hk : k + n ≤ 576) :
      WordAt (dmT e) (BitVec.ofNat 64 poolA + BitVec.ofNat 64 k) n 0 := by
    have hs := holdsAt_slice hp k n (by omega)
    have e : ((poolV e).drop k).take n = List.replicate n 0 := by
      rw [show poolV e = (List.replicate 256 0 ++ wordBytes 0x8000000000000000) ++ (List.replicate 312 0 ++
          (wordBytes (UInt64.ofNat wpA) ++ (wordBytes (1 + e) ++ List.replicate 48 0))) by simp [poolV],
        show k = 264 + (k - 264) by omega, ← List.drop_drop,
        List.drop_left' (by simp [NativeRustc.length_wordBytes]),
        List.drop_append_of_le_length (by rw [List.length_replicate]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, List.length_replicate]; omega),
        List.drop_replicate, List.take_replicate, show min n (312 - (k - 264)) = n by omega]
    rw [e] at hs
    exact wordAt_zeros hs
  unfold PoolAt
  rw [pool_eq]
  refine ⟨wordIdx 40 rfl rfl, by simpa using wordAt_of_holdsAt (holdsIdx (e := e) 41 rfl) (n := 4) (by decide),
    mapped_of hp (by rw [hl]; decide), by unfold NoWrap; decide, z 536 5 (by decide) (by decide), z 544 5 (by decide) (by decide),
    z 552 8 (by decide) (by decide), wordAt_slice hp 576 (w := UInt64.ofNat wpA) (by omega) hwp,
    hT ▸ wordAt_slice hp 584 (w := 1 + e) (by omega) hw,
    mapped_of workersHeld (by simp only [workersV, workerBytes, List.length_append,
      NativeRustc.length_wordBytes]; omega), by unfold NoWrap; simp only [workerBytes, BitVec.toNat_ofNat, wpA]; omega,
    fun q hq ↦ ?_, ?_⟩
  swap
  · show WordAt (dmT e) panicCountAddr 8 0
    rw [panic_eq]; exact wordIdx 12 rfl rfl
  rcases hq with ⟨-, hq | hq | ⟨i, hi, -, hq⟩⟩
  · exact isSome_of_mapped (mapped_of hp (by rw [hl]; decide)) hq
  · have hq' : InRange (BitVec.ofNat 64 wpA) 48 q := by
      unfold InRange at hq ⊢; simp only [workerBytes] at hq; omega
    exact isSome_of_mapped (mapped_of workersHeld (by decide +kernel)) hq'
  · rw [worker_handle i (by omega)] at hq
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact isSome_of_mapped (n := 4)
        (mapped_of (holdsAt_slice (holdsIdx (e := e) 43 rfl) threadParker 4 (by decide)) (by decide)) hq
    · exact isSome_of_mapped (n := 4)
        (mapped_of (holdsAt_slice (holdsIdx (e := e) 44 rfl) threadParker 4 (by decide)) (by decide)) hq

/-- `Pool::entry` is closed. -/
theorem poolClosed {e : UInt64} :
    ∃ v, entryClosed ≤ v ∧ WordAt (dmT e) (BitVec.ofNat 64 poolA + BitVec.ofNat 64 poolEntry) 8 v :=
  ⟨_, by decide, wordAt_slice (w := 0x8000000000000000) poolHeld 256 (by simp [poolV, NativeRustc.length_wordBytes]) (by
    rw [show poolV e = List.replicate 256 0 ++ (wordBytes 0x8000000000000000 ++ (List.replicate 312 0 ++
        (wordBytes (UInt64.ofNat wpA) ++ (wordBytes (1 + e) ++ List.replicate 48 0)))) by simp [poolV],
      List.drop_left' (by simp), List.take_left' (NativeRustc.length_wordBytes _)])⟩

/-- The closure's vtable is none of the pool's memory. -/
theorem vtable_off_pool {e : UInt64} (he : e.toNat ≤ 1) : ∀ i < 48,
    ¬ PoolMem (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e)
      (addrOf grindVtableLabel + BitVec.ofNat 64 i) := by
  intro i hi hq
  unfold PoolMem at hq
  rw [vtable_eq] at hq
  rcases hq with ⟨-, hq | hq | ⟨j, hj, -, hq⟩⟩
  · simp only [InRange, poolBytes, poolA] at hq; bv_omega
  · simp only [InRange, workerBytes, wpA] at hq; bv_omega
  · change InRange (BitVec.ofNat 64 (wordOf (dmT e) _ 8) + _) 4 _ at hq
    rw [worker_handle j (by omega)] at hq
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp only [InRange, threadParker] at hq; bv_omega

/-- The scratches' cells, as regions. -/
abbrev scCells : List Region := [(BitVec.ofNat 64 cell0A, 40), (BitVec.ofNat 64 cell1A, 40)]

theorem cell0_eq : scratchCell (scW.tbs 0) scW.off = BitVec.ofNat 64 cell0A := by decide
theorem cell1_eq : scratchCell (scW.tbs 1) scW.off = BitVec.ofNat 64 cell1A := by decide

/-- A byte of the scratches of at most two workers is one of their cells': their lines are empty. -/
theorem inRegions_scW {T : Nat} (hT : T ≤ 2) {A : List Region} {q : BitVec 64}
    (h : InRegions (A ++ scW.regions T) q) : InRegions (A ++ scCells) q := by
  obtain ⟨r, hr, hin⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨r, List.mem_append_left _ hr, hin⟩
  simp only [Scratches.regions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  obtain ⟨i, hi, rfl | rfl⟩ := hr
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change InRange (scratchCell (scW.tbs 0) scW.off) scratchCellBytes q at hin
      rw [cell0_eq] at hin
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), hin⟩
    · change InRange (scratchCell (scW.tbs 1) scW.off) scratchCellBytes q at hin
      rw [cell1_eq] at hin
      exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hin⟩
  · exfalso
    change InRange 0x40#64 (lineBytes * 0) q at hin
    unfold InRange at hin
    omega

/-- A scratch cell held as `scratchV`, not wrapping around, is a scratch with no lines. -/
theorem scratchAt_of {d : DataMem} {c : BitVec 64} (h : HoldsAt d c scratchV)
    (hw : NoWrap c scratchCellBytes) : ScratchAt d c scratchEmpty := by
  have hl : scratchV.length = 40 := by decide
  have w0 := wordAt_slice h 0 (w := 0) (by omega) (by decide)
  rw [show c + BitVec.ofNat 64 0 = c from BitVec.add_zero c] at w0
  have hb : HoldsAt d (c + BitVec.ofNat 64 32) [0] := by
    have := holdsAt_slice h 32 1 (by omega)
    rwa [show (scratchV.drop 32).take 1 = [0] by decide] at this
  exact ⟨w0, wordAt_slice h 8 (w := 0) (by omega) (by decide),
    wordAt_slice h 16 (w := 0x40) (by omega) (by decide), ⟨0, wordAt_slice h 24 (w := 0) (by omega) (by decide), le_refl _⟩,
    ⟨0, wordAt1 hb, Or.inl rfl⟩, by decide, by unfold NoWrap; decide,
    fun _ h ↦ absurd h (Nat.not_lt_zero _), mapped_of h (by rw [hl]; rfl), hw⟩

/-- The two workers' thread records. -/
def thrW (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x30000000 + 0x1000 * i)

/-- The blocks of the `1 + e` threads. -/
def tlsG (e : UInt64) (i : Nat) : BitVec 64 := if i < 1 + e.toNat then scW.tbs i else 0

/-- What the runtime owns: worker `1`'s `CURRENT`. -/
def ownG (q : BitVec 64) : Prop := InRange (BitVec.ofNat 64 curA) 8 q

/-- A region apart from `CURRENT` holds none of the runtime's memory. -/
theorem off_own (r : Region) {q : BitVec 64} (hq : InRange r.1 r.2 q)
    (h : segsOk [(r.1.toNat, r.2), (curA, 8)] = true) : ¬ ownG q :=
  fun ho ↦ not_inRegions_of r hq [(BitVec.ofNat 64 curA, 8)] (by rw [List.all_cons, List.all_nil, Bool.and_true]; exact h)
    ⟨_, List.mem_singleton_self _, ho⟩

/-- What the runtime owns, by address. -/
theorem ownG_at {q : BitVec 64} (h : ownG q) : curA ≤ q.toNat ∧ q.toNat < curA + 8 := by
  unfold ownG InRange at h
  simp only [curA] at h ⊢
  bv_omega

/-- Worker `1`'s words: its `WORKER_ID`, its `IN_TASK`, and `std`'s words, all at one place. -/
theorem startLocals_w {q : BitVec 64} (h : ∃ l ∈ startLocals, InRange (scW.tbs 1 + addrOf l.1) l.2 q) :
    InRange 0x10009000#64 1 q ∨ InRange 0x1000A008#64 32 q := by
  obtain ⟨l, hl, h⟩ := h
  rcases (by decide +kernel : ∀ l ∈ startLocals, (scW.tbs 1 + addrOf l.1 = 0x10009000#64 ∧ l.2 ≤ 1) ∨
    (scW.tbs 1 + addrOf l.1 = 0x1000A008#64 ∧ l.2 ≤ 32)) l hl with ⟨e, hn⟩ | ⟨e, hn⟩
  · rw [e] at h; exact .inl (by unfold InRange at h ⊢; omega)
  · rw [e] at h; exact .inr (by unfold InRange at h ⊢; omega)

/-- The threads' statics are the 16 bytes at `0x1900`. -/
theorem startStatics_w {q : BitVec 64} (h : ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) :
    InRange 0x1900#64 16 q := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨e, hn⟩ := (by decide +kernel : ∀ l ∈ startStatics, addrOf l.1 = 0x1900#64 ∧ l.2 ≤ 16) l hl
  rw [e] at h; unfold InRange at *; omega

theorem threadSlot_w : ∀ l ∈ threadSyms, gotAddr l = 0x1920#64 := by decide +kernel
theorem startVt_w : addrOf startVtableLabel = 0x1940#64 := by decide +kernel
theorem handleVt_w : addrOf handleVtableLabel = 0x1980#64 := by decide +kernel
theorem threadIdx_w : ∀ l ∈ threadTlsIndexes, addrOf l = 0x19C0#64 := by decide +kernel

/-- The threads' GOT slots, all at `0x1920`, and the two vtables that a worker's start calls through. -/
theorem threadGot_w {q : BitVec 64} (h : ThreadGot q) :
    InRange 0x1920#64 8 q ∨ InRange 0x1940#64 32 q ∨ InRange 0x1980#64 40 q := by
  rcases h with ⟨l, hl, h⟩ | h | h
  · exact .inl (threadSlot_w l hl ▸ h)
  · exact .inr (.inl (startVt_w ▸ h))
  · exact .inr (.inr (handleVt_w ▸ h))

/-- What the pool's threads may write at any time: worker `1`'s record and words, and the statics. -/
abbrev lateRegs : List Region :=
  [(0x30001000#64, threadBytes), (0x10009000#64, 1), (0x1000A008#64, 32), (0x1900#64, 16), (BitVec.ofNat 64 cell1W, 8)]

/-- The workers' scratches, for one or two workers. -/
theorem tlsScratch_w {e : UInt64} {l : List (BitVec 64 × Nat)} (he : e.toNat ≤ 1)
    (hlive : ∀ b ∈ l, 0x20000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 < 2 ^ 63) :
    TlsScratch ⟨ownG, l, tlsG e, thrW, fun _ ↦ 0⟩ (1 + e.toNat) scW.tbs scW.off scW.lines (dmT e) := by
  have h0 : ScratchAt (dmT e) (scratchCell (scW.tbs 0) scW.off) scratchEmpty := by
    rw [cell0_eq]; exact scratchAt_of (holdsIdx 58 rfl) (by unfold NoWrap scratchCellBytes; decide)
  have h1 : ScratchAt (dmT e) (scratchCell (scW.tbs 1) scW.off) scratchEmpty := by
    rw [cell1_eq]; exact scratchAt_of (holdsIdx 59 rfl) (by unfold NoWrap scratchCellBytes; decide)
  have hs : ∀ i < 2, ∀ p, InScratch (scratchCell (scW.tbs i) scW.off) (scW.lines i) p →
      InRegions ([] ++ scW.regions 2) p := fun i hi p hp ↦ by
    rcases hp with hp | hp
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, hp⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hp⟩
  intro i hi
  refine ⟨?_, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij p hp hq ↦ ?_,
    fun p hp ↦ ⟨fun ho ↦ ?_, fun h ↦ absurd h (Nat.not_lt_zero _)⟩, ite_eq_left hi, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h0, h1]
  rotate_left
  · have := ownG_at ho
    simp only [curA] at this
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [cell0_eq] at hp
      unfold InRange at hp; simp only [scratchCellBytes, cell0A] at hp; bv_omega
    · rw [cell1_eq] at hp
      unfold InRange at hp; simp only [scratchCellBytes, cell1A] at hp; bv_omega
  · -- The two workers' `WORKER_ID` words, and no live block at the cells or the words.
    have w0 : scW.tbs 0 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cellA := by decide +kernel
    have w1 : scW.tbs 1 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cell1W := by decide +kernel
    have hw : ∀ p, ThreadWord scW.tbs i p → 0x10005000 ≤ p.toNat ∧ p.toNat < 0x1000A028 ∧
        ((dmT e).get? p).isSome ∧ ∀ j < 2, ¬ InRange (scratchCell (scW.tbs j) scW.off) scratchCellBytes p := by
      intro p hp
      have hm : ∀ {n} a, Mapped (dmT e) a n → InRange a n p → ((dmT e).get? p).isSome := fun a h hq ↦ by
        have := h _ hq
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · replace hp := hp.resolve_right fun h ↦ Nat.lt_irrefl 0 h.1
        rw [w0] at hp
        refine ⟨?_, ?_, hm _ (mapped_of (holdsIdx 26 rfl) (by decide)) hp, fun j hj hq ↦ ?_⟩
        · unfold InRange at hp; simp only [cellA] at hp; bv_omega
        · unfold InRange at hp; simp only [cellA] at hp; bv_omega
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rw [cell0_eq] at hq
            unfold InRange at hp hq; simp only [scratchCellBytes, cell0A, cellA] at hp hq; bv_omega
          · rw [cell1_eq] at hq
            unfold InRange at hp hq; simp only [scratchCellBytes, cell1A, cellA] at hp hq; bv_omega
      · rcases hp with hp | ⟨-, hp⟩
        rotate_left
        · rcases startLocals_w hp with hp | hp
          · refine ⟨by unfold InRange at hp; bv_omega, by unfold InRange at hp; bv_omega,
              hm _ (mapped_of (holdsIdx 61 rfl) (by decide)) hp, fun j hj hq ↦ ?_⟩
            obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
            · rw [cell0_eq] at hq
              unfold InRange at hp hq; simp only [scratchCellBytes, cell0A] at hq; bv_omega
            · rw [cell1_eq] at hq
              unfold InRange at hp hq; simp only [scratchCellBytes, cell1A] at hq; bv_omega
          · refine ⟨by unfold InRange at hp; bv_omega, by unfold InRange at hp; bv_omega,
              hm _ (mapped_of (holdsIdx 62 rfl) (by decide)) hp, fun j hj hq ↦ ?_⟩
            obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
            · rw [cell0_eq] at hq
              unfold InRange at hp hq; simp only [scratchCellBytes, cell0A] at hq; bv_omega
            · rw [cell1_eq] at hq
              unfold InRange at hp hq; simp only [scratchCellBytes, cell1A] at hq; bv_omega
        rw [w1] at hp
        refine ⟨?_, ?_, hm _ (mapped_of (holdsIdx 60 rfl) (by decide)) hp, fun j hj hq ↦ ?_⟩
        · unfold InRange at hp; simp only [cell1W] at hp; bv_omega
        · unfold InRange at hp; simp only [cell1W] at hp; bv_omega
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rw [cell0_eq] at hq
            unfold InRange at hp hq; simp only [scratchCellBytes, cell0A, cell1W] at hp hq; bv_omega
          · rw [cell1_eq] at hq
            unfold InRange at hp hq; simp only [scratchCellBytes, cell1A, cell1W] at hp hq; bv_omega
    refine ⟨fun p hp ↦ ?_, fun p hp b hb hq ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hw p hp
      exact ⟨h3, fun h ↦ by have := ownG_at h; simp only [curA] at this; omega, fun j hj ↦ h4 j (by omega)⟩
    · have hlt : p.toNat < 0x20000000 := by
        rcases hp with hp | hp
        · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · rw [cell0_eq] at hp
            unfold InRange at hp; simp only [scratchCellBytes, cell0A] at hp; bv_omega
          · rw [cell1_eq] at hp
            unfold InRange at hp; simp only [scratchCellBytes, cell1A] at hp; bv_omega
        · have := (hw p hp).2.1; omega
      obtain ⟨h1, h2⟩ := hlive b hb
      unfold InRange at hq
      rw [BitVec.toNat_sub] at hq
      omega
  · have cell : ∀ k < 2, InScratch (scratchCell (scW.tbs k) scW.off) (scW.lines k) p →
        InRange (scratchCell (scW.tbs k) scW.off) scratchCellBytes p := fun k _ h ↦ h.elim id fun h ↦ by
      change InRange 0x40#64 (lineBytes * 0) p at h
      unfold InRange at h; omega
    have hpi := cell i (by omega) hp
    have hqj := cell j (by omega) hq
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hij rfl
    · rw [cell0_eq] at hpi; rw [cell1_eq] at hqj
      unfold InRange at hpi hqj; simp only [scratchCellBytes, cell0A, cell1A] at hpi hqj; bv_omega
    · rw [cell1_eq] at hpi; rw [cell0_eq] at hqj
      unfold InRange at hpi hqj; simp only [scratchCellBytes, cell0A, cell1A] at hpi hqj; bv_omega
    · exact hij rfl

/-- The scratches are apart from `grind`'s stack, tables and state. -/
theorem scratchPre_w {T : Nat} (hT : T ≤ 2) : ScratchPre T scW grindForb := fun p hp hf ↦ by
  obtain ⟨r, hr, hin⟩ := inRegions_scW (A := []) hT hp
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact not_inRegions_of _ hin grindForb (by decide +kernel) hf
  · exact not_inRegions_of _ hin grindForb (by decide +kernel) hf

theorem gpc_eq : addrOf globalPanicCountLabel = 0x1700#64 := by decide +kernel

/-- The pool's memory with at most two workers: the `Pool`, the workers' array, the two workers'
parker words. -/
abbrev poolRegs : List Region :=
  [(BitVec.ofNat 64 poolA, poolBytes), (BitVec.ofNat 64 wpA, 48),
    (BitVec.ofNat 64 (0x30000000 + threadParker), 4), (BitVec.ofNat 64 (0x30001000 + threadParker), 4)]

theorem poolMem_of {e : UInt64} (he : e.toNat ≤ 1) {q : BitVec 64}
    (hq : PoolMem (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e) q) :
    InRegions poolRegs q := by
  rcases hq with ⟨-, hq | hq | ⟨j, hj, -, hq⟩⟩
  · exact ⟨_, List.mem_cons_self .., hq⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    show InRange (BitVec.ofNat 64 wpA) 48 q
    unfold InRange at hq ⊢; simp only [workerBytes] at hq; omega
  · change InRange (BitVec.ofNat 64 (wordOf (dmT e) _ 8) + _) 4 q at hq
    rw [worker_handle j (by omega), ← BitVec.ofNat_add] at hq
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))), hq⟩

/-- **The pool at a dispatch**, with `1 + e` workers. -/
theorem poolPre_w {e : UInt64} {l : List (BitVec 64 × Nat)} (he : e.toNat ≤ 1) :
    PoolPre (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (BitVec.ofNat 64 tbA + 0)
      (BitVec.ofNat 64 cellA) ⟨ownG, l, tlsG e, thrW, fun _ ↦ 0⟩ (dmT e) := by
  have off : ∀ (r : Region) {q : BitVec 64}, InRange r.1 r.2 q →
      (poolRegs.all fun f ↦ segsOk [(r.1.toNat, r.2), (f.1.toNat, f.2)]) = true →
      ¬ PoolMem (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e) q :=
    fun r _ hin h hq ↦ not_inRegions_of r hin poolRegs h (poolMem_of he hq)
  refine ⟨by decide, poolClosed, poolAt he, ?_, fun q hq ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, off (BitVec.ofNat 64 tbA + 0, 1) (by simp [InRange])
    (by decide +kernel), fun i hi ↦ off (BitVec.ofNat 64 cellA, 8) (by simp only [InRange]; bv_omega)
    (by decide +kernel), fun q hq ho ↦ off (BitVec.ofNat 64 curA, 8) ho (by decide +kernel) hq,
    fun l hl i hi hq ↦ ?_, fun i hi _ ↦ ?_⟩
  · unfold Apart; simp only [BitVec.toNat_ofNat, poolA, wpA, poolBytes, workerBytes]; omega
  · unfold DispatchStatics at hs
    rw [topo_eq, pool_eq] at hs
    rcases hs with hs | hs | hs
    · exact off (0x1600#64, topoBytes) hs (by decide +kernel) hq
    · exact off (0x1780#64, poolStaticBytes) hs (by decide +kernel) hq
    · exact off (BitVec.ofNat 64 cellA, 8) hs (by decide +kernel) hq
  · rw [gpc_eq] at hs
    exact off (0x1700#64, 8) hs (by decide +kernel) hq
  · obtain ⟨r, hr, hin⟩ := poolMem_of he hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals exact gotApart_above (by decide) (by decide) l hl i hi hin
  · unfold parkerOf
    rw [worker_handle i (by omega)]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals refine ⟨by unfold NoWrap; decide, fun j hj ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    all_goals simp only [InRange, poolA, wpA, poolBytes, workerBytes, threadParker] at h; bv_omega

/-- The runtime state with `1 + e` workers: it owns worker `1`'s `CURRENT`; the `Pool` at `poolA`, the workers' array at `wpA`
and the `1 + e` started workers' thread blocks, at `0x30000000` and `0x30001000`, are live. -/
def σG (e : UInt64) : RtState :=
  ⟨ownG, (BitVec.ofNat 64 poolA, poolBytes) :: (BitVec.ofNat 64 wpA, workerBytes * (1 + e.toNat)) ::
    (List.range (1 + e.toNat)).map fun i ↦ (BitVec.ofNat 64 (0x30000000 + 0x1000 * i), threadBytes),
    tlsG e, thrW, fun _ ↦ 0⟩

/-- A live block of `σG e` is the `Pool`, the workers' array or a started worker's thread block. -/
theorem mem_σG {e : UInt64} {b : BitVec 64 × Nat} (hb : b ∈ (σG e).live) :
    b = (BitVec.ofNat 64 poolA, poolBytes) ∨ b = (BitVec.ofNat 64 wpA, workerBytes * (1 + e.toNat)) ∨
      ∃ i < 1 + e.toNat, b = (BitVec.ofNat 64 (0x30000000 + 0x1000 * i), threadBytes) := by
  simp only [σG, List.mem_cons, List.mem_map, List.mem_range] at hb
  rcases hb with rfl | rfl | ⟨i, hi, rfl⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨i, hi, rfl⟩)]

/-- `σG e`'s live blocks are apart, mapped and do not wrap around. -/
theorem liveApartG {e : UInt64} (he : e.toNat ≤ 1) : LiveApart (σG e) (dmT e) := by
  have hpool := poolAt (e := e) he
  refine ⟨fun b hb i hi ho ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · have := ownG_at ho
    simp only [curA] at this
    rcases mem_σG hb with rfl | rfl | ⟨j, hj, rfl⟩
    · simp only [poolA, poolBytes] at this hi; bv_omega
    · simp only [wpA, workerBytes] at this hi; bv_omega
    · simp only [threadBytes] at this hi; bv_omega
  · obtain h | h : e.toNat = 0 ∨ e.toNat = 1 := by omega
    all_goals unfold LiveDisjoint Apart σG; rw [h]; dsimp only; decide
  rcases mem_σG hb with rfl | rfl | ⟨i, hi, rfl⟩
  · exact ⟨hpool.2.2.1, hpool.2.2.2.1, by decide, by decide, by decide, by decide⟩
  · have hw : (BitVec.ofNat 64 wpA).toNat = wpA := by rw [BitVec.toNat_ofNat]; unfold wpA; omega
    exact ⟨hpool.2.2.2.2.2.2.2.2.2.1, hpool.2.2.2.2.2.2.2.2.2.2.1, show BitVec.ofNat 64 wpA ≠ 0 by decide,
      by unfold workerBytes; omega, by unfold workerBytes; omega, by rw [hw]; unfold wpA workerBytes; omega⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨mapped_of (holdsIdx (e := e) 43 rfl) (by simp), by unfold NoWrap threadBytes; decide, by decide,
        by decide, by decide, by decide⟩
    · exact ⟨mapped_of (holdsIdx (e := e) 44 rfl) (by simp), by unfold NoWrap threadBytes; decide, by decide,
        by decide, by decide, by decide⟩

theorem gotSlotsG {e : UInt64} (he : e.toNat ≤ 1) : GotSlots (σG e) (dmT e) := by
  refine ⟨fun l hl ↦ ⟨((gotSlots e).1 l hl).1, ((gotSlots e).1 l hl).2.1, fun i hi ho ↦ ?_⟩, fun b hb ↦ ?_, (gotSlots e).2.2⟩
  · refine gotApart_above (a := curA) (n := 8) (by decide) (by decide) l hl i hi ho
  rcases mem_σG hb with rfl | rfl | ⟨i, hi, rfl⟩
  · exact gotApart_above (by decide) (by decide)
  · exact gotApart_above (by decide) (by simp only [wpA, workerBytes]; omega)
  · exact gotApart_above (by omega) (by unfold threadBytes; omega)

/-- **Worker `1`'s record is the one that its `CURRENT` names.** -/
theorem threadRec_w {e : UInt64} (he : e.toNat ≤ 1) {i : Nat} (h0 : 0 < i) (hi : (σG e).tls i ≠ 0) :
    ThreadRec (addrOf currentDtpoffLabel) (σG e) (dmT e) i := by
  have hi1 : i < 1 + e.toNat := Classical.byContradiction fun h ↦ hi (ite_eq_right h)
  obtain rfl : i = 1 := by omega
  unfold ThreadRec
  rw [show (σG e).tls 1 = scW.tbs 1 from ite_eq_left hi1,
    show scW.tbs 1 + addrOf currentDtpoffLabel = BitVec.ofNat 64 curA by decide +kernel]
  refine ⟨fun _ h ↦ h, _, wordAt8 (w := 0x30001010) (holdsIdx 71 rfl), fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
  show _ = (thrW 1 + 16#64).toNat
  decide

/-- The runtime of the `1 + e` threads. -/
abbrev rtG (e : UInt64) : Runtime := trivialRuntimeAt (addrOf currentDtpoffLabel) (tlsG e) thrW

theorem rtPreG {e : UInt64} (he : e.toNat ≤ 1) (m : MachineData) (hd : m.dmem = dmT e)
    (hr : rspOf m = 0x6FFFFFF8#64) {n : Nat} (hn : n ≤ stackBytes) : RtPre (rtG e) n (σG e) m := by
  refine ⟨stackOk_dm m hd hr hn, ⟨rfl, rfl, fun i h0 hi ↦ hd ▸ threadRec_w he h0 hi⟩, hd ▸ liveApartG he, fun p hp ho ↦ ?_, hd ▸ gotSlotsG he,
    (rtPre (e := e) m hd hr hn).2.2.2.2.2⟩
  have := ownG_at ho
  simp only [scratchRet, InRange, hr] at hp
  simp only [stackBytes, curA] at hn this
  bv_omega

/-- **The pool's blocks are live**, with `1 + e` workers. -/
theorem poolLive_w {e : UInt64} (he : e.toNat ≤ 1) :
    PoolLive (σG e) (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e) := by
  have ht : ∀ i < 1 + e.toNat, threadOf (dmT e) (BitVec.ofNat 64 wpA) i = thrW i := fun i hi ↦ by
    unfold threadOf thrW
    rw [worker_handle i (by omega)]
  have key : ∀ i < 1 + e.toNat, (thrW i, threadBytes) ∈ (σG e).live ∧
      (thrW i, threadBytes) ≠ (BitVec.ofNat 64 wpA, workerBytes * (1 + e.toNat)) := ?_
  · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun i hi _ ↦ ht i hi ▸ key i hi,
      fun i _ hi ↦ ⟨(key i hi).1, (key i hi).2, fun _ ↦ ht i hi⟩⟩
  intro i hi
  refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)),
    fun h ↦ ?_⟩
  have := congrArg (fun b : BitVec 64 × Nat ↦ b.1.toNat) h
  simp only [thrW, BitVec.toNat_ofNat, wpA] at this
  omega

/-- `IN_TASK` is none of the bytes the pool's readiness reads. -/
theorem itReads_w {e : UInt64} (he : e.toNat ≤ 1) :
    ¬ PoolReads (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (BitVec.ofNat 64 cellA)
      scW.tbs scW.off (dmT e) (BitVec.ofNat 64 tbA + 0) := by
  have hit : InRegions [(BitVec.ofNat 64 tbA + 0, 1)] (BitVec.ofNat 64 tbA + 0) :=
    ⟨_, List.mem_singleton_self _, by simp [InRange]⟩
  rintro ((h | h | h | h | h) | ⟨i, hi, h⟩)
  · exact not_inRegions_of (BitVec.ofNat 64 tbA + 0, 1) (by simp [InRange]) poolRegs (by decide +kernel)
      (poolMem_of he h)
  · rw [topo_eq] at h
    exact not_inRegions_of (0x1600#64, topoBytes) h _ (by decide +kernel) hit
  · rw [pool_eq] at h
    exact not_inRegions_of (0x1780#64, 12) h _ (by decide +kernel) hit
  · exact not_inRegions_of (BitVec.ofNat 64 cellA, 8) h _ (by decide +kernel) hit
  · rw [gpc_eq] at h
    exact not_inRegions_of (0x1700#64, 8) h _ (by decide +kernel) hit
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact not_inRegions_of (scratchCell (scW.tbs 0) scW.off, scratchCellBytes) h _ (by decide +kernel) hit
    · exact not_inRegions_of (scratchCell (scW.tbs 1) scW.off, scratchCellBytes) h _ (by decide +kernel) hit

/-- The workers' `SCRATCH` cells lie above the runtime's GOT slots. -/
theorem cellsGot_w {e : UInt64} (he : e.toNat ≤ 1) : CellsGot (1 + e.toNat) scW.tbs scW.off := by
  have w0 : scW.tbs 0 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cellA := by decide +kernel
  have w1 : scW.tbs 1 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cell1W := by decide +kernel
  have high : ∀ p : BitVec 64, 0x10005000 ≤ p.toNat ∧ p.toNat < 0x1000A028 → GotApart p 1 := fun p hp ↦ by
    rw [show p = BitVec.ofNat 64 p.toNat by simp]
    exact gotApart_above (by omega) (by omega)
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · refine ⟨by rw [cell0_eq]; exact gotApart_above (by decide) (by decide), fun p hp ↦ high p ?_⟩
    replace hp := hp.resolve_right fun h ↦ Nat.lt_irrefl 0 h.1
    rw [w0] at hp
    unfold InRange at hp; simp only [cellA] at hp; bv_omega
  · refine ⟨by rw [cell1_eq]; exact gotApart_above (by decide) (by decide), fun p hp ↦ high p ?_⟩
    rcases hp with hp | ⟨-, hp⟩
    · rw [w1] at hp
      unfold InRange at hp; simp only [cell1W] at hp; bv_omega
    · rcases startLocals_w hp with hp | hp <;> unfold InRange at hp <;> bv_omega

theorem lateMem_w {e : UInt64} (he : e.toNat ≤ 1) {q : BitVec 64} (h : LateMem (σG e) (1 + e.toNat) scW.tbs q) :
    InRegions lateRegs q := by
  rcases h with (⟨i, h0, hi, h | h⟩ | h) | ⟨i, h0, hi, h⟩
  · obtain rfl : i = 1 := by omega
    exact ⟨_, List.mem_cons_self .., h⟩
  · obtain rfl : i = 1 := by omega
    rcases startLocals_w h with h | h
    · exact ⟨(0x10009000#64, 1), by simp, h⟩
    · exact ⟨(0x1000A008#64, 32), by simp, h⟩
  · exact ⟨(0x1900#64, 16), by simp, startStatics_w h⟩
  · obtain rfl : i = 1 := by omega
    rw [show scW.tbs 1 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cell1W by decide +kernel] at h
    exact ⟨(BitVec.ofNat 64 cell1W, 8), by simp, h⟩

/-- A region apart from what the threads may write holds none of it. -/
theorem off_late {e : UInt64} (he : e.toNat ≤ 1) (r : Region) {q : BitVec 64}
    (h : (lateRegs.all fun f ↦ segsOk [(r.1.toNat, r.2), (f.1.toNat, f.2)]) = true)
    (hq : LateMem (σG e) (1 + e.toNat) scW.tbs q) : ¬ InRange r.1 r.2 q :=
  fun hin ↦ not_inRegions_of r hin lateRegs h (lateMem_w he hq)

/-- **What the threads may write is off what a dispatch reads.** -/
theorem lateOff_w {e : UInt64} (he : e.toNat ≤ 1) :
    LateOff (σG e) (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) scW.tbs (BitVec.ofNat 64 cellA) := by
  refine fun _ q hq ↦ ⟨off_late he (BitVec.ofNat 64 poolA, poolBytes) (by decide +kernel) hq, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · refine off_late he (BitVec.ofNat 64 wpA, 48) (by decide +kernel) hq ?_
    unfold InRange at h ⊢; simp only [workerBytes] at h ⊢; omega
  · unfold DispatchStatics at h
    rw [topo_eq, pool_eq] at h
    rcases h with h | h | h
    · exact off_late he (0x1600#64, topoBytes) (by decide +kernel) hq h
    · exact off_late he (0x1780#64, poolStaticBytes) (by decide +kernel) hq h
    · exact off_late he (BitVec.ofNat 64 cellA, 8) (by decide +kernel) hq h
  · rw [gpc_eq]
    exact off_late he (0x1700#64, 8) (by decide +kernel) hq

/-- The threads do not write the dispatcher's `IN_TASK`. -/
theorem lateTask_w {e : UInt64} (he : e.toNat ≤ 1) :
    ¬ LateMem (σG e) (1 + e.toNat) scW.tbs (scW.tbs 0 + addrOf inTaskDtpoffLabel) := fun h ↦
  off_late he (scW.tbs 0 + addrOf inTaskDtpoffLabel, 1) (by decide +kernel) h (by simp [InRange])

/-- What a worker's start only reads is none of what the pool's code writes. -/
theorem ro_off {e : UInt64} (he : e.toNat ≤ 1) {q : BitVec 64} (h : ThreadRo q) :
    ¬ PoolMem (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e) q ∧ ¬ LateMem (σG e) (1 + e.toNat) scW.tbs q := by
  have key : ∀ r : Region, InRange r.1 r.2 q → (poolRegs.all fun f ↦ segsOk [(r.1.toNat, r.2), (f.1.toNat, f.2)]) = true →
      (lateRegs.all fun f ↦ segsOk [(r.1.toNat, r.2), (f.1.toNat, f.2)]) = true →
      ¬ PoolMem (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) (1 + e.toNat) (dmT e) q ∧ ¬ LateMem (σG e) (1 + e.toNat) scW.tbs q :=
    fun r hr h1 h2 ↦ ⟨fun hp ↦ not_inRegions_of r hr poolRegs h1 (poolMem_of he hp), fun hl ↦ off_late he r h2 hl hr⟩
  rcases h with h | ⟨l, hl, h⟩
  · rcases threadGot_w h with h | h | h
    · exact key (0x1920#64, 8) h (by decide +kernel) (by decide +kernel)
    · exact key (0x1940#64, 32) h (by decide +kernel) (by decide +kernel)
    · exact key (0x1980#64, 40) h (by decide +kernel) (by decide +kernel)
  · rw [threadIdx_w l hl] at h
    exact key (0x19C0#64, 16) h (by decide +kernel) (by decide +kernel)

/-- Each worker's thread exists. -/
theorem workers_w {e : UInt64} (i : Nat) (h0 : 0 < i) (hi : i < 1 + e.toNat) : (σG e).tls i ≠ 0 := by
  rw [show (σG e).tls i = scW.tbs i from ite_eq_left hi,
    show scW.tbs i = 0x10009000#64 from ite_eq_right (Nat.pos_iff_ne_zero.mp h0)]
  decide

/-- The live blocks of `σG` are above the threads' blocks. -/
theorem liveOff_w {e : UInt64} (he : e.toNat ≤ 1) : ∀ b ∈ (σG e).live, 0x20000000 ≤ b.1.toNat ∧ b.1.toNat + b.2  < 2 ^ 63 := by
  intro b hb
  rcases mem_σG hb with rfl | rfl | ⟨i, hi, rfl⟩
  · decide
  · simp only [BitVec.toNat_ofNat, wpA, workerBytes]; omega
  · simp only [BitVec.toNat_ofNat, threadBytes]; omega

/-- **The threads' memory at the dispatch**, with `1 + e` workers: data memory, off both `WORKER_ID` words, their code's words in place. -/
theorem startReady_w {e : UInt64} (he : e.toNat ≤ 1) : StartReady (σG e) (1 + e.toNat) scW.tbs (dmT e) := by
  have hm : ∀ {n q} a, Mapped (dmT e) a n → InRange a n q → ((dmT e).get? q).isSome := fun {n q} a h hq ↦ by
    have := h _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  -- A region held in two parts.
  have two : ∀ {a : BitVec 64} {n k : Nat}, Mapped (dmT e) a n → Mapped (dmT e) (a + BitVec.ofNat 64 n) k →
      Mapped (dmT e) a (n + k) := fun {a n k} h1 h2 i hi ↦ by
    by_cases h : i < n
    · exact h1 i h
    · have := h2 (i - n) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this
  have ro : ∀ q, ThreadRo q → ((dmT e).get? q).isSome := by
    rintro q (h | ⟨l, hl, h⟩)
    · rcases threadGot_w h with h | h | h
      · exact hm _ (mapped_of (holdsIdx 64 rfl) (by decide)) h
      · exact hm _ (two (n := 24) (k := 8) (mapped_of (holdsIdx 65 rfl) (by decide)) (mapped_of (holdsIdx 66 rfl) (by decide))) h
      · exact hm _ (two (n := 32) (k := 8) (mapped_of (holdsIdx 67 rfl) (by decide)) (mapped_of (holdsIdx 68 rfl) (by decide))) h
    · rw [threadIdx_w l hl] at h
      exact hm _ (two (n := 8) (k := 8) (mapped_of (holdsIdx 69 rfl) (by decide)) (mapped_of (holdsIdx 70 rfl) (by decide))) h
  have w0 : scW.tbs 0 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cellA := by decide +kernel
  have w1 : scW.tbs 1 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cell1W := by decide +kernel
  have key : ∀ q, (∀ w < 2, ¬ InRange (scW.tbs w + addrOf workerIdDtpoffLabel) 8 q) ↔
      ¬ InRange (BitVec.ofNat 64 cellA) 8 q ∧ ¬ InRange (BitVec.ofNat 64 cell1W) 8 q := fun q ↦
    ⟨fun h ↦ ⟨w0 ▸ h 0 (by decide), w1 ▸ h 1 (by decide)⟩, fun h w hw ↦ by
      obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
      exacts [w0 ▸ h.1, w1 ▸ h.2]⟩
  have start : ∀ q, StartMem (σG e) (1 + e.toNat) scW.tbs q → ((dmT e).get? q).isSome ∧
      ¬ InRange (BitVec.ofNat 64 cellA) 8 q ∧ ¬ InRange (BitVec.ofNat 64 cell1W) 8 q := by
    rintro q (⟨i, h0, hi, hq | hq⟩ | hq)
    · obtain rfl : i = 1 := by omega
      change InRange (thrW 1) threadBytes q at hq
      refine ⟨hm (thrW 1) (mapped_of (holdsIdx 44 rfl) (by decide)) hq, ?_⟩
      unfold InRange thrW threadBytes at hq; unfold InRange; simp only [cellA, cell1W]; bv_omega
    · obtain rfl : i = 1 := by omega
      rcases startLocals_w hq with hq | hq
      · refine ⟨hm _ (mapped_of (holdsIdx 61 rfl) (by decide)) hq, ?_⟩
        unfold InRange at hq ⊢; simp only [cellA, cell1W]; bv_omega
      · refine ⟨hm _ (mapped_of (holdsIdx 62 rfl) (by decide)) hq, ?_⟩
        unfold InRange at hq ⊢; simp only [cellA, cell1W]; bv_omega
    · have hq := startStatics_w hq
      refine ⟨hm _ (mapped_of (holdsIdx 63 rfl) (by decide)) hq, ?_⟩
      unfold InRange at hq; unfold InRange; simp only [cellA, cell1W]; bv_omega
  have syms : ∀ l ∈ threadSyms, (Kraken.label! l).toBitVec.toNat = 0x1800 := by decide +kernel
  exact fun _ ↦ ⟨fun q h ↦ h.elim (fun h ↦ (start q h).1) (ro q),
    ⟨fun q h w hw ↦ (key q).2 (start q h).2 w (by omega), fun w h0 hw ↦ by
      obtain rfl : w = 1 := by omega
      rw [w1]; unfold NoWrap; decide⟩,
    fun l hl ↦ by rw [threadSlot_w l hl, syms l hl]; exact wordIdx 64 rfl rfl,
    by rw [startVt_w, show (addrOf startCallLabel).toNat = 0x1800 by decide +kernel]; exact wordIdx 66 rfl rfl,
    by rw [handleVt_w, show (addrOf handleClosureLabel).toNat = 0x1800 by decide +kernel]; exact wordIdx 68 rfl rfl,
    fun l hl ↦ by rw [threadIdx_w l hl]; exact wordIdx 70 rfl rfl⟩

/-- `POOL`'s 12 bytes are data memory. -/
theorem poolStatic_w {e : UInt64} : Mapped (dmT e) (addrOf poolLabel) poolStaticBytes := by
  rw [pool_eq]
  intro i hi
  by_cases h8 : i < 8
  · exact mapped_of (d := dmT e) (n := 8) (holdsIdx 40 rfl) (by rw [NativeRustc.length_wordBytes]) i h8
  · have := mapped_of (d := dmT e) (n := 8) (holdsIdx 41 rfl) (by rw [NativeRustc.length_wordBytes]) (i - 8)
      (by unfold poolStaticBytes at hi; omega)
    rwa [show 0x1788#64 + BitVec.ofNat 64 (i - 8) = 0x1780#64 + BitVec.ofNat 64 i by bv_omega] at this

/-- `grind`'s precondition on the memory with `1 + e` workers. -/
theorem grind_pre_of {e : UInt64} (he : e.toNat ≤ 1) :
    GrindPre (rtG e) 16 (BitVec.ofNat 64 tbA) (BitVec.ofNat 64 cellA)
      (σG e) (1 + e.toNat) (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) scW
      sponge0 [] [] h0 (mG e) := by
  have hforb : stackRegion (mG e) (grindStack 16) :: tableRegions firstNonceTables ++
      (reg (mG e) .rdi, psSize) :: h0.blocks = grindForb := by
    rw [stackRegion, mG_rsp, mG_rdi]; rfl
  -- a byte of the call's memory but the tables is one of the call's memory
  have hfull : ∀ {q}, InRegions (stackRegion (mG e) (grindStack 16) :: (reg (mG e) .rdi, psSize) :: h0.blocks ++
      scW.regions (1 + e.toNat)) q → InRegions (grindForb ++ scW.regions (1 + e.toNat)) q := fun ⟨r, hr, hin⟩ ↦ by
    rw [← hforb]
    refine ⟨r, ?_, hin⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hr ⊢
    tauto
  obtain ⟨hw0, hw1, -, -, -, -, -, -, -, -, -, -, hpan⟩ := poolAt he
  refine ⟨⟨rfl, by rw [mG_rsp]; rfl, rtPreG he _ rfl rfl (by decide), proverStateAt, by disj,
    fun q hq ho ↦ not_inRegions_of (BitVec.ofNat 64 curA, 8) ho ((BitVec.ofNat 64 psA, psSize) :: tableRegions firstNonceTables)
      (by decide +kernel) hq, gotApart_ps⟩, rcAt, tablesAt rfl mG_rsp (by decide), tablesGot, rfl,
    ⟨0, by rw [panic_eq]; exact wordIdx 12 rfl rfl, rfl⟩,
    ⟨⟨topologyAt e, fun _ ↦ poolPre_w he, wordIdx 26 rfl rfl, tlsScratch_w he (liveOff_w he), by decide,
      by unfold NoWrap; decide, fun _ ↦ poolLive_w he, poolStatic_w, by rw [NoPanic, gpc_eq]; exact wordIdx 12 rfl rfl⟩, cellsGot_w he, lateOff_w he,
      fun _ ↦ ⟨lateTask_w he, workers_w, fun _ ↦ ro_off he⟩⟩,
    fun _ ↦ poolPre_w he,
    by rw [topo_eq]; unfold NoWrap topoBytes; decide,
    by rw [pool_eq]; unfold NoWrap poolStaticBytes; decide, by rw [gpc_eq]; unfold NoWrap; decide,
    by rw [hforb]; exact scratchPre_w (by omega),
    ⟨by rw [vtable_eq, claim_eq]; exact wordIdx 8 rfl rfl, by rw [vtable_eq]; unfold NoWrap; decide⟩, tlsMapped, by unfold NoWrap; decide, wordIdx 24 rfl rfl,
    wordAt1 (holdsIdx 25 rfl), itReads_w he,
    by rw [dtp_eq, show BitVec.ofNat 64 tbA + 0 = BitVec.ofNat 64 tbA from BitVec.add_zero _]
       exact gotApart_above (by decide) (by decide),
    fun q ⟨r, hr, hin⟩ hv ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [show vtableRegions (dispatchVtables grindVtables) = [(0x1500#64, 48)] by
        simp [vtableRegions, dispatchVtables, grindVtables, vtable_eq]; rfl] at hv
      exact not_inRegions_of _ hin _ (by decide +kernel) hv,
    fun r hr ↦ by
      rw [List.mem_singleton.mp hr]
      refine ⟨?_, fun i hi ↦ ⟨fun h ↦ ?_, vtable_off_pool he i hi⟩⟩
      rotate_left
      · have hi : i < 48 := hi
        have := ownG_at h
        dsimp only at this
        rw [vtable_eq] at this
        simp only [curA] at this
        bv_omega
      show Mapped _ (addrOf grindVtableLabel) (vtableCall + 8)
      rw [vtable_eq]
      exact vtMapped,
    fun q hq ↦ ?_,
    fun q hq ↦ by
      have key : ¬ InRegions (grindForb ++ scCells ++ [(BitVec.ofNat 64 curA, 8)]) q := by
        unfold GrindRo at hq
        rw [vtable_eq, tls_eq] at hq
        rcases hq with hq | hq
        · exact not_inRegions_of (0x1500#64, 48) hq _ (by decide +kernel)
        · exact not_inRegions_of (BitVec.ofNat 64 tlsA, 16) hq _ (by decide +kernel)
      exact ⟨fun hf ↦ key (let ⟨r, hr, h⟩ := inRegions_scW (by omega) (hfull hf); ⟨r, List.mem_append_left _ hr, h⟩),
        fun ho ↦ key ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ho⟩⟩,
    startReady_w he,
    fun _ q hq ↦ by
      have hc : InRange 0x1920#64 8 q ∨ InRange 0x1940#64 32 q ∨ InRange 0x1980#64 40 q ∨ InRange 0x19C0#64 16 q := by
        rcases hq with h | ⟨l, hl, h⟩
        · exact (threadGot_w h).imp_right (Or.imp_right .inl)
        · exact .inr (.inr (.inr (threadIdx_w l hl ▸ h)))
      have hb : 0x1920 ≤ q.toNat ∧ q.toNat < 0x19D0 := by
        rcases hc with h | h | h | h <;> (unfold InRange at h; bv_omega)
      refine ⟨fun hf ↦ ?_, fun h ↦ by have := ownG_at h; simp only [curA] at this; omega, ?_⟩
      · have hf' := inRegions_scW (by omega) (hfull hf)
        rcases hc with h | h | h | h
        · exact not_inRegions_of (0x1920#64, 8) h _ (by decide +kernel) hf'
        · exact not_inRegions_of (0x1940#64, 32) h _ (by decide +kernel) hf'
        · exact not_inRegions_of (0x1980#64, 40) h _ (by decide +kernel) hf'
        · exact not_inRegions_of (0x19C0#64, 16) h _ (by decide +kernel) hf'
      · rw [show q = BitVec.ofNat 64 q.toNat by simp]
        exact gotApart_above (by omega) (by omega),
    fun _ q hq hv ↦ by
      rw [show vtableRegions (dispatchVtables grindVtables) = [(0x1500#64, 48)] by
        simp [vtableRegions, dispatchVtables, grindVtables, vtable_eq]; rfl] at hv
      rw [tls_eq] at hv
      obtain ⟨r, hr, hin⟩ := hv
      rcases List.mem_append.mp hr with hr | hr
      · rw [List.mem_singleton] at hr
        subst hr
        exact off_late he (0x1500#64, 48) (by decide +kernel) hq hin
      · rw [List.mem_singleton] at hr
        subst hr
        exact off_late he (BitVec.ofNat 64 tlsA, 16) (by decide +kernel) hq hin⟩
  rw [hforb]
  suffices key : ¬ InRegions (grindForb ++ scCells ++ [(BitVec.ofNat 64 curA, 8)]) q from
    ⟨fun hf ↦ key (let ⟨r, hr, h⟩ := inRegions_scW (by omega) hf; ⟨r, List.mem_append_left _ hr, h⟩),
      fun ho ↦ key ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ho⟩⟩
  unfold GrindShared DispatchShared DispatchStatics PoolMem at hq
  rw [topo_eq, pool_eq, panic_eq, dtp_eq] at hq
  rcases hq with ((⟨-, hq | hq | ⟨i, hi, -, hq⟩⟩ | hq | hq | hq) | hq | hq) | ⟨i, hi, ⟨-, -, -, hq⟩ | hq⟩ |
    ⟨-, ⟨i, h0, hi, hq | hq⟩ | hq⟩
  · exact not_inRegions_of (BitVec.ofNat 64 poolA, poolBytes) hq _ (by decide +kernel)
  · have hq' : InRange (BitVec.ofNat 64 wpA) 48 q := by
      unfold InRange at hq ⊢; simp only [workerBytes] at hq; omega
    exact not_inRegions_of (BitVec.ofNat 64 wpA, 48) hq' _ (by decide +kernel)
  · change InRange (BitVec.ofNat 64 (wordOf (dmT e) _ 8) + _) 4 q at hq
    rw [worker_handle i (by omega)] at hq
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact not_inRegions_of (BitVec.ofNat 64 0x30000000 + BitVec.ofNat 64 threadParker, 4) hq _
        (by decide +kernel)
    · exact not_inRegions_of (BitVec.ofNat 64 0x30001000 + BitVec.ofNat 64 threadParker, 4) hq _
        (by decide +kernel)
  · exact not_inRegions_of (0x1600#64, topoBytes) hq _ (by decide +kernel)
  · exact not_inRegions_of (0x1780#64, poolStaticBytes) hq _ (by decide +kernel)
  · exact not_inRegions_of (BitVec.ofNat 64 cellA, 8) hq _ (by decide +kernel)
  · exact not_inRegions_of (0x1700#64, 8) hq _ (by decide +kernel)
  · exact not_inRegions_of (BitVec.ofNat 64 tbA + 0, 1) hq _ (by decide +kernel)
  · change InRange (threadOf (dmT e) _ i) threadBytes q at hq
    unfold threadOf at hq
    rw [worker_handle i (by omega)] at hq
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact not_inRegions_of (BitVec.ofNat 64 0x30000000, threadBytes) hq _ (by decide +kernel)
    · exact not_inRegions_of (BitVec.ofNat 64 0x30001000, threadBytes) hq _ (by decide +kernel)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [show scW.tbs 0 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cellA by decide +kernel] at hq
      exact not_inRegions_of (BitVec.ofNat 64 cellA, 8) hq _ (by decide +kernel)
    · rw [show scW.tbs 1 + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 cell1W by decide +kernel] at hq
      exact not_inRegions_of (BitVec.ofNat 64 cell1W, 8) hq _ (by decide +kernel)
  · obtain rfl : i = 1 := by omega
    exact not_inRegions_of (BitVec.ofNat 64 0x30001000, threadBytes) hq _ (by decide +kernel)
  · obtain rfl : i = 1 := by omega
    rcases startLocals_w hq with hq | hq
    · exact not_inRegions_of (0x10009000#64, 1) hq _ (by decide +kernel)
    · exact not_inRegions_of (0x1000A008#64, 32) hq _ (by decide +kernel)
  · exact not_inRegions_of (0x1900#64, 16) (startStatics_w hq) _ (by decide +kernel)

/-- **`grind`'s precondition holds on one thread**, with the thread's block at `tbA`, `IN_TASK`
at its offset `0`, and the pool set up with its one worker (unused: one thread scans alone). -/
theorem grind_pre : GrindPre (rtG 0) 16 (BitVec.ofNat 64 tbA) (BitVec.ofNat 64 cellA)
    (σG 0) 1 (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) scW sponge0 [] [] h0
    (mG 0) :=
  grind_pre_of (e := 0) (by decide)

/-- **`grind`'s precondition holds on two threads**, the pool between two dispatches with two
started workers, whose parker words are data memory apart from the call's memory. -/
theorem grind_pre_two : GrindPre (rtG 1) 16 (BitVec.ofNat 64 tbA) (BitVec.ofNat 64 cellA)
    (σG 1) 2 (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) scW sponge0 [] [] h0
    (mG 1) :=
  grind_pre_of (e := 1) (by decide)

/-! ## A postcondition rejects -/

/-- Byte `232` of a state is the low byte of its count of waiting scalars. -/
theorem countByte {bytes : List UInt8} {s : Sponge} (h : StateBytes bytes s) :
    bytes[232]? = (wordBytes s.pending.length.toUInt64)[0]? := by
  obtain ⟨-, spare, hsp, rfl⟩ := h
  have h1 := NativeProver.Transcript.length_groundBytes s.ground hsp
  have h2 := NativeProver.Transcript.length_lanesBytes (duplexInput s)
  rw [List.getElem?_append_right (by rw [List.length_append, h1, h2]; decide),
    List.length_append, h1, h2]
  rfl

/-- **`ObservePost` rejects an `observe` that leaves the state as it was**: from `mO`, a return to
the same memory does not hold the sponge with the scalar waiting (its count byte is `0`, not
`1`). -/
theorem observePost_rejects : ¬ ObservePost sponge0 0 mO mO := by
  rintro ⟨⟨bytes, hs, hb⟩, -⟩
  have hl : bytes.length = 240 := NativeProver.Transcript.length_stateBytes hs
  have e1 := hb 232 (by omega)
  have e2 := holdsIdx (e := 0) (a := BitVec.ofNat 64 psA) (bs := stateV) 13 rfl 232 (by rw [length_stateV]; decide)
  rw [mO_rdi] at e1
  change dm.get? (BitVec.ofNat 64 psA + BitVec.ofNat 64 232) = _ at e1
  rw [e1] at e2
  have e3 : bytes[232]? = stateV[232]? := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [length_stateV]; decide),
      Option.some.inj e2]
  rw [countByte hs, countByte stateV_stateBytes] at e3
  exact absurd e3 (by decide)

#guard_axioms grind_pre
#guard_axioms grind_pre_two

end ProverAsm.Witness.TranscriptTier

end
