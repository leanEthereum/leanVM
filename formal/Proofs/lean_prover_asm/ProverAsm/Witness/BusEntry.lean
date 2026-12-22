module

public import ProverAsm.Witness.Bus
public import ProverAsm.Witness.TranscriptTier

/-!
# The bus's entry points' preconditions hold together

One memory `dmE` and one entry state per contract on which every hypothesis of the contract holds at once:

- `products_pre`: `ProductsPre` of `gkr::prove_products_with` on three trees of depth `4`, each `Leaves` holding
  nine leaves of sixteen identities (`ProverAsm.Witness.Bus.leaves9`), in live heap blocks;
- `table_pre`: `TablePre` of `table_sumcheck::prove` on the six tables `ProverAsm.Witness.Bus.six` (one of
  height `2^4` with two columns and a product of them) at a point of four coordinates.

Both on the runtime whose invariant always holds, owning nothing, the leaves' buffers live; one started thread;
the thread's scratch empty; a `ProverState` with nothing waiting, an empty proof and no openings; no thread
panicked, the data they read none of the runtime's or the pool's. The labels (`labelTab`) put `TOPOLOGY`, `POOL`,
`GLOBAL_PANIC_COUNT`, the round constants and the entry points' constants apart, each constant aligned as
`tableAlign` asks. The memory is the bytes of a list of apart regions (`entsE`, checked once by `layOkE`),
irreducible (`dmE_eq` unfolds it).
-/

@[expose] public section

namespace ProverAsm.Witness.BusEntry

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Witness.Commit ProverAsm.Witness.Bus XmssAsm.Witness ProverAsm.Statement.Transcript
open LeanVM.Protocol.KeccakHash

set_option maxRecDepth 100000

/-! ## The labels -/

/-- Where the labels the entry points read are. -/
def labelTab : List (Label × Int64) :=
  [(topologyLabel, 0x2000), (poolLabel, 0x3000), (TranscriptTier.panicCountLabel, 0x3800),
    (Keccak.rcLabel, 0x3900),
    (".LCPI384_0", 0x80000), (".LCPI384_1", 0x80040), (".LCPI384_2", 0x80080), (".LCPI384_3", 0x800C0),
    (".LCPI384_4", 0x80100), (".LCPI384_5", 0x80140), (".LCPI384_6", 0x80180), (".LCPI384_7", 0x801C0),
    (".LCPI384_8", 0x80200), (oneLabel, 0x82000),
    (".LCPI308_0", 0x83000), (".LCPI311_0", 0x83040), (".LCPI394_0", 0x83080), (".LCPI396_0", 0x830C0),
    (".LCPI398_0", 0x83100), (".LCPI398_1", 0x83140), (".LCPI398_2", 0x83180), (".LCPI398_3", 0x831C0),
    (".LCPI400_0", 0x83200), (".LCPI400_1", 0x83240), (".LCPI402_0", 0x83280), (".LCPI404_0", 0x832C0),
    (".LCPI758_0", 0x83300), (".LCPI758_1", 0x83340), (".LCPI759_0", 0x83380), (".LCPI355_0", 0x833C0),
    (".LCPI356_0", 0x83400), (".LCPI357_0", 0x83440), (".LCPI358_0", 0x83480), (".LCPI747_0", 0x834C0),
    (".LCPI751_0", 0x83500), (".LCPI761_0", 0x83540),
    (".LCPI336_0", 0x81000), (".LCPI336_1", 0x81040), (".LCPI336_2", 0x81080), (".LCPI336_3", 0x810C0),
    (".LCPI336_5", 0x81100), (".LCPI336_6", 0x81140), (".LCPI336_7", 0x81180)]

/-- The labels of `labelTab`, every other at `0x90000`; every GOT slot at `0x91000`, holding `0x90000`. -/
instance (priority := high) labelsE : Labels where
  label l := (labelTab.lookup l).getD 0x90000
  gotSlot _ := 0x91000

theorem addrE_topology : addrOf topologyLabel = (0x2000 : BitVec 64) := by decide

theorem addrE_pool : addrOf poolLabel = (0x3000 : BitVec 64) := by decide

/-! ## The arguments -/

/-- A word's 24-byte `Vec` header: capacity, pointer, length. -/
def hdr (cap : Nat) (ptr : BitVec 64) (len : Nat) : List UInt8 := w cap ++ w ptr.toNat ++ w len

/-- A `Vec` header's conditions. -/
abbrev HdrOk (cap : Nat) (ptr : BitVec 64) (len : Nat) : Prop :=
  len ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0 ∧ ptr.toNat % 8 = 0

/-- The scalars' bytes. -/
abbrev es (xs : List E) : List UInt8 := xs.flatMap E.toBytes

/-- The `ProverState`: at `0x120000`; its heap: an empty proof and no openings, capacity `0`. -/
abbrev psA : BitVec 64 := 0x120000
def heapE : TranscriptTier.PsHeap := ⟨⟨0, 1⟩, ⟨0, 8⟩, []⟩
def psE : PsArgs := ⟨sponge, [], [], heapE⟩

/-- `prove_products_with`'s stack, result and `Leaves`; tree `t`'s buffers at `bufA t`. -/
abbrev rspP : BitVec 64 := 0x700000
abbrev resA : BitVec 64 := 0x100000
abbrev lvA : BitVec 64 := 0x110000
def bufA (t : Nat) : BitVec 64 := BitVec.ofNat 64 (0x111000 + 0x1000 * t)

/-- Tree `t`'s buffers: nine leaves, three products of four, one of sixteen, one run. -/
def lbufs (t : Nat) : LeavesBufs :=
  ⟨(bufA t, 9), (off (bufA t) 0x100, 3), (off (bufA t) 0x200, 1), (off (bufA t) 0x300, 1)⟩

/-- A `Leaves`' 96 bytes. -/
def lvBytes (b : LeavesBufs) (l : LeafVecs) : List UInt8 :=
  hdr b.values.2 b.values.1 l.values.length ++ hdr b.fours.2 b.fours.1 l.fours.length ++
    hdr b.sixteens.2 b.sixteens.1 l.sixteens.length ++ hdr b.ones.2 b.ones.1 l.ones.length

/-- `table_sumcheck::prove`'s stack, result, inputs and point; table `i`'s data at `tbA i`. -/
abbrev rspT : BitVec 64 := 0x710000
abbrev tresA : BitVec 64 := 0x130000
abbrev inA : BitVec 64 := 0x140000
abbrev zA : BitVec 64 := 0x150000
def tbA (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x160000 + 0x1000 * i)

/-- Table `i`'s buffers: the tall table's two columns, the others' one; an empty products' `Vec` dangling at
`8`. -/
def tbufs (i : Nat) : TableInputBufs :=
  if i = 0 then ⟨tbA 0, off (tbA 0) 0x100, off (tbA 0) 0x200, [off (tbA 0) 0x300, off (tbA 0) 0x400]⟩
  else ⟨tbA i, 8, off (tbA i) 0x200, [off (tbA i) 0x300]⟩

/-- A `TableInput`'s 96 bytes. -/
def inBytes (b : TableInputBufs) (t : TableInputData) : List UInt8 :=
  hdr t.coeffs.length b.coeffs t.coeffs.length ++ hdr t.prods.length b.prods t.prods.length ++
    t.constant.toBytes ++ w b.slice.toNat ++ w t.cols.length ++ w t.tau

/-! ## The memory -/

/-- The regions. -/
def entsE : List Ent := [
  -- `TOPOLOGY`, `POOL`, the pool and its worker, `WORKER_ID`, as `ProverAsm.Witness.Commit`'s: 0 to 7.
  (0x2000, 8, w 1), (0x2000 + 8#64, 8, w 0), (0x2000 + 16#64, 4, z 4),
  (0x3000, 8, w 0x4000), (0x3000 + 8#64, 4, z 4),
  (0x4000, 640, z 576 ++ w 0x5000 ++ w 1 ++ z 48),
  (0x5000, 24, z 8 ++ [1, 0, 0, 0] ++ z 12),
  (0x6000, 8, w 0),
  -- `GLOBAL_PANIC_COUNT`, the round constants: 8, 9.
  (0x3800, 8, w 0), (0x3900, 192, Keccak.rcBytes),
  -- The scratch's cell, its lines empty: 10 to 14.
  (sc, 8, w 0), (off sc 8, 8, w 0), (off sc 16, 8, w 0x40), (off sc 24, 8, w 0), (off sc 32, 1, [0]),
  -- The `ProverState`: 15 to 21.
  (psA, 240, spongeBytes), (off psA 240, 8, w 0), (off psA 248, 8, w 1), (off psA 256, 8, w 0),
  (off psA 264, 8, w 0), (off psA 272, 8, w 8), (off psA 280, 8, w 0),
  -- `prove_products_with`'s constants: 22 to 31.
  (0x80000, 32, wordsLE [0, 0, 8, 0]), (0x80040, 32, wordsLE [8, 0, 0, 8]), (0x80080, 16, wordsLE [0, 8]),
  (0x800C0, 32, wordsLE [0, 8, 0, 0]), (0x80100, 32, wordsLE [0, 0, 1, 0]),
  (0x80140, 32, reduceNibbles ++ reduceNibbles), (0x80180, 16, reduceNibbles), (0x801C0, 32, wordsLE [0, 0, 1, 0]),
  (0x80200, 8, wordsLE [1]), (0x82000, 24, wordsLE [1, 0, 0]),
  -- `table_sumcheck::prove`'s: 32 to 38.
  (0x81000, 32, wordsLE [1, 2, 3, 4]), (0x81040, 8, wordsLE [4]), (0x81080, 8, wordsLE [2 ^ 63]),
  (0x810C0, 8, wordsLE [8]), (0x81100, 16, reduceNibbles), (0x81140, 32, reduceNibbles ++ reduceNibbles),
  (0x81180, 4, [1, 0, 0, 0]),
  -- `prove_products_with`: its stack, result, `Leaves`: 39 to 43.
  (rspP, 8, w 0), (resA, 96, z 96),
  (off lvA 0, 96, lvBytes (lbufs 0) leaves9), (off lvA 96, 96, lvBytes (lbufs 1) leaves9),
  (off lvA 192, 96, lvBytes (lbufs 2) leaves9),
  -- The trees' buffers: 44 to 55.
  (bufA 0, 216, es leaves9.values), (off (bufA 0) 0x100, 72, es leaves9.fours),
  (off (bufA 0) 0x200, 24, es leaves9.sixteens), (off (bufA 0) 0x300, 16, w 9 ++ w 16),
  (bufA 1, 216, es leaves9.values), (off (bufA 1) 0x100, 72, es leaves9.fours),
  (off (bufA 1) 0x200, 24, es leaves9.sixteens), (off (bufA 1) 0x300, 16, w 9 ++ w 16),
  (bufA 2, 216, es leaves9.values), (off (bufA 2) 0x100, 72, es leaves9.fours),
  (off (bufA 2) 0x200, 24, es leaves9.sixteens), (off (bufA 2) 0x300, 16, w 9 ++ w 16),
  -- `table_sumcheck::prove`: its stack, result, point, inputs: 56 to 64.
  (rspT, 8, w 0), (tresA, 24, z 24), (zA, 96, es zeta4),
  (off inA 0, 96, inBytes (tbufs 0) tall), (off inA 96, 96, inBytes (tbufs 1) oneRow),
  (off inA 192, 96, inBytes (tbufs 2) oneRow), (off inA 288, 96, inBytes (tbufs 3) oneRow),
  (off inA 384, 96, inBytes (tbufs 4) oneRow), (off inA 480, 96, inBytes (tbufs 5) oneRow),
  -- The tall table's coefficients, product, columns' slice, columns: 65 to 69.
  (tbA 0, 48, es tall.coeffs), (off (tbA 0) 0x100, 40, w 0 ++ w 1 ++ (1 : E).toBytes),
  (off (tbA 0) 0x200, 32, w (off (tbA 0) 0x300).toNat ++ w 16 ++ w (off (tbA 0) 0x400).toNat ++ w 16),
  (off (tbA 0) 0x300, 128, ks 16), (off (tbA 0) 0x400, 128, ks 16),
  -- The other tables' coefficients, slices, columns: 70 to 84.
  (tbA 1, 24, es oneRow.coeffs), (off (tbA 1) 0x200, 16, w (off (tbA 1) 0x300).toNat ++ w 1),
  (off (tbA 1) 0x300, 8, ks 1),
  (tbA 2, 24, es oneRow.coeffs), (off (tbA 2) 0x200, 16, w (off (tbA 2) 0x300).toNat ++ w 1),
  (off (tbA 2) 0x300, 8, ks 1),
  (tbA 3, 24, es oneRow.coeffs), (off (tbA 3) 0x200, 16, w (off (tbA 3) 0x300).toNat ++ w 1),
  (off (tbA 3) 0x300, 8, ks 1),
  (tbA 4, 24, es oneRow.coeffs), (off (tbA 4) 0x200, 16, w (off (tbA 4) 0x300).toNat ++ w 1),
  (off (tbA 4) 0x300, 8, ks 1),
  (tbA 5, 24, es oneRow.coeffs), (off (tbA 5) 0x200, 16, w (off (tbA 5) 0x300).toNat ++ w 1),
  (off (tbA 5) 0x300, 8, ks 1),
  -- The callees' constants: 85 on.
  (0x83000, 32, reduceNibbles ++ reduceNibbles), (0x83040, 32, reduceNibbles ++ reduceNibbles),
  (0x83080, 32, reduceNibbles ++ reduceNibbles), (0x830C0, 32, reduceNibbles ++ reduceNibbles),
  (0x83100, 32, wordsLE [0, 1, 0, 0]), (0x83140, 32, wordsLE [0, 0, 1, 0]), (0x83180, 32, wordsLE [1, 0, 0, 1]),
  (0x831C0, 32, reduceNibbles ++ reduceNibbles), (0x83200, 8, wordsLE [1]),
  (0x83240, 32, reduceNibbles ++ reduceNibbles), (0x83280, 32, reduceNibbles ++ reduceNibbles),
  (0x832C0, 32, reduceNibbles ++ reduceNibbles), (0x83300, 32, reduceNibbles ++ reduceNibbles),
  (0x83340, 16, reduceNibbles), (0x83380, 32, reduceNibbles ++ reduceNibbles),
  (0x833C0, 32, reduceNibbles ++ reduceNibbles), (0x83400, 32, reduceNibbles ++ reduceNibbles),
  (0x83440, 32, reduceNibbles ++ reduceNibbles), (0x83480, 32, reduceNibbles ++ reduceNibbles),
  (0x834C0, 16, reduceNibbles64), (0x83500, 16, reduceNibbles), (0x83540, 16, reduceNibbles),
  -- The runtime's GOT slot.
  (0x91000, 8, w 0x90000)]

theorem layOkE : LayOk (entsE.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem entsE_len : ∀ e ∈ entsE, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. Irreducible: unifying a state's memory with it would unfold `storeAll`; `dmE_eq` opens it. -/
@[irreducible] def dmE : DataMem := storeAll {} entsE

theorem dmE_eq : dmE = storeAll {} entsE := by unfold dmE; rfl

/-- Region `i` holds its bytes. -/
theorem holdE (i : Nat) (h : i < entsE.length) : HoldsAt dmE entsE[i].1 entsE[i].2.2 := by
  rw [dmE_eq]; exact holdsAt_storeAll entsE {} entsE_len layOkE _ (List.getElem_mem h)

theorem wordE (i : Nat) (hi : i < entsE.length) (j n : Nat) (hj : j + n ≤ entsE[i].2.2.length) :
    wordOf dmE (entsE[i].1 + BitVec.ofNat 64 j) n =
      ((List.range n).map fun k ↦ (entsE[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum :=
  wordOf_at (holdE i hi) j n hj

theorem word0E (i : Nat) (hi : i < entsE.length) (n : Nat) (hn : n ≤ entsE[i].2.2.length) :
    wordOf dmE entsE[i].1 n = ((List.range n).map fun k ↦ (entsE[i].2.2.getD k 0).toNat * 256 ^ k).sum :=
  wordOf_base (holdE i hi) n hn

/-- Region `i`, a word, is the word. -/
theorem wordAtE (i : Nat) (hi : i < entsE.length) {a : BitVec 64} {n : Nat} (ha : entsE[i].1 = a)
    (hb : entsE[i].2.2 = w n) (hn : n < 2 ^ 64) : WordAt dmE a 8 n := by
  have h := holdE i hi
  rw [ha, hb] at h
  have := ProverAsm.Witness.TranscriptTier.wordAt8 h
  rwa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hn] at this

/-! ## Byte lists' pieces -/

theorem holdsAt_append {d : DataMem} {a : BitVec 64} {l₁ l₂ : List UInt8} (h : HoldsAt d a (l₁ ++ l₂)) :
    HoldsAt d a l₁ ∧ HoldsAt d (a + BitVec.ofNat 64 l₁.length) l₂ := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]
  · have := h (l₁.length + i) (by rw [List.length_append]; omega)
    rw [← add_ofNat_add] at this
    rw [this]
    simp [List.getElem_append_right]

theorem length_w (n : Nat) : (w n).length = 8 := NativeRustc.length_wordBytes _

theorem length_hdr (cap : Nat) (ptr : BitVec 64) (len : Nat) : (hdr cap ptr len).length = 24 := by
  simp [hdr, length_w]

/-- A `Vec` header's bytes are the `Vec` and its capacity. -/
theorem vecAt_of {d : DataMem} {a ptr : BitVec 64} {cap len : Nat} (h : HoldsAt d a (hdr cap ptr len))
    (hok : HdrOk cap ptr len) : VecAt d a ptr len ∧ UsizeAt d a cap := by
  obtain ⟨h12, h3⟩ := holdsAt_append h
  obtain ⟨h1, h2⟩ := holdsAt_append h12
  simp only [List.length_append, length_w] at h2 h3
  have u1 : UsizeAt d a cap := ⟨by omega, h1⟩
  exact ⟨⟨cap, u1, ⟨ptr.isLt, h2⟩, ⟨by omega, h3⟩, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2⟩, u1⟩

/-- A `Leaves`' bytes, its buffers holding its vectors, are the `Leaves`. -/
theorem leavesAt_of {d : DataMem} {p : BitVec 64} {b : LeavesBufs} {l : LeafVecs} (h : HoldsAt d p (lvBytes b l))
    (h1 : HdrOk b.values.2 b.values.1 l.values.length) (h2 : HdrOk b.fours.2 b.fours.1 l.fours.length)
    (h3 : HdrOk b.sixteens.2 b.sixteens.1 l.sixteens.length) (h4 : HdrOk b.ones.2 b.ones.1 l.ones.length)
    (hv : EsAt d b.values.1 l.values) (hf : EsAt d b.fours.1 l.fours) (hs : EsAt d b.sixteens.1 l.sixteens)
    (ho : RangesAt d b.ones.1 l.ones) : LeavesAt d p b l := by
  obtain ⟨h123, g4⟩ := holdsAt_append h
  obtain ⟨h12, g3⟩ := holdsAt_append h123
  obtain ⟨g1, g2⟩ := holdsAt_append h12
  simp only [List.length_append, length_hdr] at g2 g3 g4
  obtain ⟨v1, u1⟩ := vecAt_of g1 h1
  obtain ⟨v2, u2⟩ := vecAt_of g2 h2
  obtain ⟨v3, u3⟩ := vecAt_of g3 h3
  obtain ⟨v4, u4⟩ := vecAt_of g4 h4
  exact ⟨⟨⟨v1, hv⟩, u1⟩, ⟨⟨v2, hf⟩, u2⟩, ⟨⟨v3, hs⟩, u3⟩, v4, u4, ho⟩

/-- A `TableInput`'s bytes, its buffers holding its data, are the `TableInput`. -/
theorem tableInputAt_of {d : DataMem} {p : BitVec 64} {b : TableInputBufs} {t : TableInputData}
    (h : HoldsAt d p (inBytes b t)) (h1 : HdrOk t.coeffs.length b.coeffs t.coeffs.length)
    (h2 : HdrOk t.prods.length b.prods t.prods.length) (hc : EsAt d b.coeffs t.coeffs)
    (hp : ProdsAt d b.prods t.prods) (hsl : b.slice ≠ 0 ∧ b.slice.toNat % 8 = 0) (hn : t.cols.length < 2 ^ 64)
    (hτ : t.tau < 2 ^ 64) (hcols : ColsAt d b.slice b.cols t.cols) : TableInputAt d p b t := by
  obtain ⟨h1_5, g6⟩ := holdsAt_append h
  obtain ⟨h1_4, g5⟩ := holdsAt_append h1_5
  obtain ⟨h1_3, g4⟩ := holdsAt_append h1_4
  obtain ⟨h12, g3⟩ := holdsAt_append h1_3
  obtain ⟨g1, g2⟩ := holdsAt_append h12
  simp only [List.length_append, length_hdr, length_w, NativeProver.Transcript.length_toBytes] at g2 g3 g4 g5 g6
  exact ⟨⟨(vecAt_of g1 h1).1, hc⟩, ⟨(vecAt_of g2 h2).1, hp⟩, g3,
    ⟨⟨b.slice.isLt, g4⟩, ⟨hn, g5⟩, hsl.1, hsl.2, hcols⟩, ⟨hτ, g6⟩⟩

/-- Bytes `j .. j + 8` of a region, a word, are the word. -/
theorem usizeAt_slice {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (j n : Nat)
    (hj : j + 8 ≤ bs.length) (hw : (bs.drop j).take 8 = w n) (hn : n < 2 ^ 64) :
    UsizeAt d (a + BitVec.ofNat 64 j) n := by
  refine ⟨hn, fun i hi ↦ ?_⟩
  have hi' : i < 8 := by rw [length_w] at hi; exact hi
  have := h (j + i) (by omega)
  rw [← add_ofNat_add] at this
  rw [this, List.getElem_of_eq hw.symm hi, List.getElem_take, List.getElem_drop]

/-! ## The runtime, the pool, the scratch, the transcript -/

/-- The runtime: it owns nothing; the trees' buffers are live. -/
def σE : RtState := ⟨fun _ ↦ False, (List.finRange 3).flatMap fun t ↦ (lbufs t.val).blocks⟩

/-- A region's bytes are mapped. -/
theorem mappedE {b : BitVec 64 × Nat} (h : b ∈ entsE.map fun e ↦ (e.1, e.2.1)) : Mapped dmE b.1 b.2 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact mapped_of (holdE i hi) _ (entsE_len _ he).ge

theorem gotSlotsE : GotSlots σE dmE :=
  gotSlots_at (g := 0x91000) (v := 0x90000) (fun _ _ ↦ rfl) (by decide +kernel)
    ⟨mappedE (b := (0x91000, 8)) (by decide +kernel),
      (word0E (entsE.length - 1) (by decide) 8 (by decide +kernel)).trans (by decide +kernel)⟩
    (by decide) (fun _ h ↦ h) (by decide +kernel)

theorem rtPreE (m : MachineData) (hd : m.dmem = dmE) (hg : GotOffStack m 0) (h : StackOk m 0) :
    RtPre rt 0 σE m :=
  ⟨h, trivial,
    ⟨fun _ _ _ _ h ↦ h, by simp only [σE, LiveDisjoint, Apart]; decide, fun b hb ↦
      ⟨hd ▸ mappedE ((show ∀ b ∈ σE.live, b ∈ entsE.map fun e ↦ (e.1, e.2.1) by decide +kernel) b hb),
        (show ∀ b ∈ σE.live, b.1.toNat + b.2 ≤ 2 ^ 64 by decide) b hb,
        (show ∀ b ∈ σE.live, b.1 ≠ 0 by decide) b hb⟩⟩,
    fun _ _ h ↦ h, hd ▸ gotSlotsE, hg⟩

theorem stackOkE (m : MachineData) (i : Nat) (hi : i < entsE.length) (hr : rspOf m = entsE[i].1)
    (hd : m.dmem = dmE) (hl : 8 ≤ entsE[i].2.2.length) (hno : (rspOf m).toNat + 8 ≤ 2 ^ 64) : StackOk m 0 := by
  refine ⟨Nat.zero_le _, hno, ?_⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, hd, hr]
  exact mapped_of (holdE i hi) 8 hl

theorem regionsE (m : MachineData) (rs : List (BitVec 64 × Nat)) (h1 : ∀ r ∈ rs, OffStackD m 0 r.1 r.2)
    (h2 : rs.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
    (h3 : ∀ r ∈ rs, 0x91008 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ 0x91000) :
    Regions σE m 0 rs :=
  ⟨fun r hr ↦ ⟨h1 r hr, fun _ _ h ↦ h, gotApart_at (g := 0x91000) (fun _ _ ↦ rfl) (h1 r hr).1 (by decide)
    (h3 r hr)⟩, h2⟩

/-- The scratch: its cell at `sc`, its lines empty. -/
theorem tlsScratchE : TlsScratch σE 1 scr.tbs scr.off scr.lines dmE := by
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨?_, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij⟩
  rw [show scratchCell (scr.tbs 0) scr.off = sc by decide]
  exact ⟨⟨mapped_of (holdE 10 (by decide)) 8 (by decide), (word0E 10 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (holdE 11 (by decide)) 8 (by decide), (word0E 11 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (holdE 12 (by decide)) 8 (by decide), (word0E 12 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨0, ⟨mapped_of (holdE 13 (by decide)) 8 (by decide), (word0E 13 (by decide) 8 (by decide)).trans (by decide)⟩,
      le_refl _⟩,
    ⟨0, ⟨mapped_of (holdE 14 (by decide)) 1 (by decide), (word0E 14 (by decide) 1 (by decide)).trans (by decide)⟩,
      Or.inl rfl⟩, by decide, noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- The pool: one started thread, at `0x4000`, its worker at `0x5000`; `WORKER_ID` at `0x6000`. -/
theorem poolReadyE : PoolReady σE 1 0x4000 0x5000 0x6000 scr dmE := by
  refine ⟨⟨1, 0, ?_, ?_, ?_, rfl, le_refl _⟩, ?_, ⟨0, mapped_of (holdE 7 (by decide)) 8 (by decide),
    (word0E 7 (by decide) 8 (by decide)).trans (by decide)⟩, tlsScratchE⟩
  · rw [addrE_topology]
    exact ⟨mapped_of (holdE 0 (by decide)) 8 (by decide), (word0E 0 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addrE_topology]
    exact ⟨mapped_of (holdE 1 (by decide)) 8 (by decide), (word0E 1 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addrE_topology]
    exact ⟨mapped_of (holdE 2 (by decide)) 4 (by decide), (word0E 2 (by decide) 4 (by decide)).trans (by decide)⟩
  · unfold PoolAt
    rw [addrE_pool]
    have hp := mapped_of (holdE 5 (by decide)) 640 (by decide)
    have hw := mapped_of (holdE 6 (by decide)) 24 (by decide)
    refine ⟨⟨mapped_of (holdE 3 (by decide)) 8 (by decide), (word0E 3 (by decide) 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_of (holdE 4 (by decide)) 4 (by decide), (word0E 4 (by decide) 4 (by decide)).trans (by decide)⟩,
      hp, noWrap_of (by decide),
      ⟨mapped_at (holdE 5 (by decide)) 536 5 (by decide), (wordE 5 (by decide) 536 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdE 5 (by decide)) 544 5 (by decide), (wordE 5 (by decide) 544 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdE 5 (by decide)) 552 8 (by decide), (wordE 5 (by decide) 552 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdE 5 (by decide)) 576 8 (by decide), (wordE 5 (by decide) 576 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdE 5 (by decide)) 584 8 (by decide), (wordE 5 (by decide) 584 8 (by decide)).trans (by decide)⟩,
      hw, noWrap_of (by decide), ?_, ?_⟩
    · rintro q (hq | hq | ⟨i, hi, ⟨-, hz⟩, -⟩)
      · exact mapped_inRange hp hq
      · exact mapped_inRange hw hq
      · obtain rfl : i = 0 := by omega
        have := (wordE 6 (by decide) 8 4 (by decide)).symm.trans hz
        exact absurd this (by decide)
    · rw [NoPanic, show addrOf globalPanicCountLabel = (0x3800 : BitVec 64) by decide]
      exact wordAtE 8 (by decide) rfl rfl (by decide)

/-- The scratch is apart from the regions `rs`. -/
theorem scratchPreE (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ scr.regions 1, ∀ r' ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
      (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)) : ScratchPre 1 scr rs :=
  regionsApart_of _ _ h

/-- `GLOBAL_PANIC_COUNT`, at `0x3800`, is apart from the stack and the regions `rs`. -/
theorem panicFreeE (m : MachineData) (rs : List (BitVec 64 × Nat))
    (hoff : OffStack m 0 0x3800 8) (hap : RegionsApart [(0x3800, 8)] rs) : PanicFree 0 rs m := by
  have hp : TranscriptTier.panicCountAddr = (0x3800 : BitVec 64) := by decide
  rw [PanicFree, hp]
  exact ⟨hoff, hap⟩

/-- Regions apart from the pool and its one worker (not started: no parker word) are none of the runtime's or the
pool's. -/
theorem rodataSafeE (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x4000 ∨ 0x4000 + 640 ≤ r.1.toNat) ∧
      (r.1.toNat + r.2 ≤ 0x5000 ∨ 0x5000 + 24 ≤ r.1.toNat)) : RodataSafe σE 0x4000 0x5000 1 dmE rs := by
  intro r hr i hi
  obtain ⟨hno, hp, hw⟩ := h r hr
  refine ⟨fun h ↦ h, ?_⟩
  rintro (hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩)
  · simp only [InRange, poolBytes] at hq; bv_omega
  · simp only [InRange, workerBytes] at hq; bv_omega
  · obtain rfl : j = 0 := by omega
    have := (wordE 6 (by decide) 8 4 (by decide)).symm.trans hz
    exact absurd this (by decide)

/-- The `ProverState` at `psA` and the round constants. -/
theorem psPreE : PsPre σE psA psE dmE := by
  have hrc : TranscriptTier.rcAddr = (0x3900 : BitVec 64) := by decide
  refine ⟨⟨⟨spongeBytes, spongeBytes_state, holdE 15 (by decide)⟩,
    ⟨⟨wordAtE 16 (by decide) rfl rfl (by decide), wordAtE 17 (by decide) rfl rfl (by decide),
      wordAtE 18 (by decide) rfl rfl (by decide), le_refl _⟩,
      fun _ hb ↦ by simp [psE, heapE, TranscriptTier.VecHdr.block] at hb, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨wordAtE 19 (by decide) rfl rfl (by decide), wordAtE 20 (by decide) rfl rfl (by decide),
      wordAtE 21 (by decide) rfl rfl (by decide), le_refl _⟩,
    fun _ hb ↦ by simp [psE, heapE, TranscriptTier.VecHdr.block] at hb, rfl,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩, rfl, ?_⟩
  · refine ⟨fun r hr ↦ ?_, by simp [psE, heapE, TranscriptTier.PsHeap.blocks, TranscriptTier.VecHdr.block]⟩
    simp [psE, heapE, TranscriptTier.PsHeap.blocks, TranscriptTier.VecHdr.block] at hr
    subst hr
    exact noWrap_of (by decide)
  · unfold TranscriptTier.RcAt; rw [hrc]; exact holdE 9 (by decide)

/-- Each constant of `ts` is a region, aligned, apart from the stack. -/
theorem tablesAtE (m : MachineData) (hd : m.dmem = dmE) (ts : List (Label × List UInt8))
    (h : ∀ t ∈ ts, ((label t.1).toBitVec, t.2.length, t.2) ∈ entsE ∧
      Apart (label t.1).toBitVec t.2.length (stackOf m 0) 8 ∧ (label t.1).toBitVec.toNat % tableAlign t.1 = 0) :
    TablesAt m 0 ts := by
  intro t ht
  obtain ⟨hm, hs, hal⟩ := h t ht
  have hh := holdsAt_storeAll entsE {} entsE_len layOkE _ hm
  rw [← dmE_eq, ← hd] at hh
  have hno := layOkE.1 _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  exact ⟨hh, ⟨mapped_of hh _ (le_refl _), hno, hs⟩, hal⟩

/-! ## `prove_products_with` -/

/-- Its arguments: three trees of depth `4`, each sixteen identities of which nine are stored. -/
def aP : ProductsArgs := ⟨4, fun _ ↦ P16, fun _ ↦ leaves9, fun t ↦ lbufs t.val, psE⟩

def sP : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspP, rdi := UInt64.ofBitVec resA, rsi := UInt64.ofBitVec lvA,
              rdx := UInt64.ofBitVec psA },
    dmem := dmE }

/-- Tree `t`'s `Leaves`. -/
theorem leavesAtE (t : Nat) (ht : t < 3) : LeavesAt dmE (off lvA (leavesBytes * t)) (lbufs t) leaves9 := by
  have hr (k : Nat) (hk : k < 3) : RangesAt dmE (off (bufA k) 0x300) leaves9.ones := by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals
      refine ⟨noWrap_of (by decide), fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := by simpa [leaves9] using hi
    · exact ⟨usizeAt_slice (holdE 47 (by decide)) 0 9 (by decide) (by decide) (by decide),
        usizeAt_slice (holdE 47 (by decide)) 8 16 (by decide) (by decide) (by decide)⟩
    · exact ⟨usizeAt_slice (holdE 51 (by decide)) 0 9 (by decide) (by decide) (by decide),
        usizeAt_slice (holdE 51 (by decide)) 8 16 (by decide) (by decide) (by decide)⟩
    · exact ⟨usizeAt_slice (holdE 55 (by decide)) 0 9 (by decide) (by decide) (by decide),
        usizeAt_slice (holdE 55 (by decide)) 8 16 (by decide) (by decide) (by decide)⟩
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · exact leavesAt_of (holdE 41 (by decide)) (by decide) (by decide) (by decide) (by decide)
      ⟨noWrap_of (by decide), holdE 44 (by decide)⟩ ⟨noWrap_of (by decide), holdE 45 (by decide)⟩
      ⟨noWrap_of (by decide), holdE 46 (by decide)⟩ (hr 0 (by decide))
  · exact leavesAt_of (holdE 42 (by decide)) (by decide) (by decide) (by decide) (by decide)
      ⟨noWrap_of (by decide), holdE 48 (by decide)⟩ ⟨noWrap_of (by decide), holdE 49 (by decide)⟩
      ⟨noWrap_of (by decide), holdE 50 (by decide)⟩ (hr 1 (by decide))
  · exact leavesAt_of (holdE 43 (by decide)) (by decide) (by decide) (by decide) (by decide)
      ⟨noWrap_of (by decide), holdE 52 (by decide)⟩ ⟨noWrap_of (by decide), holdE 53 (by decide)⟩
      ⟨noWrap_of (by decide), holdE 54 (by decide)⟩ (hr 2 (by decide))

/-- **`prove_products_with`'s precondition holds**, on three trees of depth `4` and one thread. -/
theorem products_pre : ProductsPre rt 0 σE 1 0x4000 0x5000 0x6000 scr aP sP := by
  refine ⟨rfl, rtPreE _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOkE sP 39 (by decide) rfl rfl (by decide) (by decide)), poolReadyE,
    mapped_of (holdE 40 (by decide)) 96 (by decide), fun t ↦ ⟨leavesAtE t.val t.isLt, leavesOf_P16⟩,
    fun _ h ↦ h, by decide, psPreE, ⟨tablesAtE _ rfl _ (by unfold Apart; decide), regionsApart_of _ _ (by decide)⟩,
    panicFreeE _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide)),
    rodataSafeE _ (by decide), regionsE _ _ (by decide) (by decide) (by decide), scratchPreE _ (by decide)⟩

/-! ## `table_sumcheck::prove` -/

/-- Its arguments: the six tables, a point of four coordinates. -/
def aT : TableArgs := ⟨six, (List.range 6).map tbufs, zeta4, psE⟩

def sT : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspT, rdi := UInt64.ofBitVec tresA, rsi := UInt64.ofBitVec inA,
              rdx := UInt64.ofBitVec zA, rcx := 4, r8 := UInt64.ofBitVec psA },
    dmem := dmE }

/-- One of the five one-row tables, its input and its data held. -/
theorem oneRowAt (i : Nat) (hi : i ≠ 0)
    (hin : HoldsAt dmE (off inA (tableInputBytes * i)) (inBytes (tbufs i) oneRow))
    (hc : HoldsAt dmE (tbA i) (es oneRow.coeffs))
    (hu1 : UsizeAt dmE (off (off (tbA i) 0x200) 0) (off (tbA i) 0x300).toNat)
    (hu2 : UsizeAt dmE (off (off (tbA i) 0x200) 8) 1) (hcol : HoldsAt dmE (off (tbA i) 0x300) (ks 1))
    (hok : HdrOk 1 (tbA i) 1 ∧ (off (tbA i) 0x200).toNat % 8 = 0 ∧ off (tbA i) 0x200 ≠ 0 ∧
      (off (tbA i) 0x300).toNat % 8 = 0 ∧ off (tbA i) 0x300 ≠ 0 ∧ (tbA i).toNat + 24 ≤ 2 ^ 64 ∧
      (off (tbA i) 0x200).toNat + 16 ≤ 2 ^ 64 ∧ (off (tbA i) 0x300).toNat + 8 ≤ 2 ^ 64) :
    TableInputAt dmE (off inA (tableInputBytes * i)) (tbufs i) oneRow := by
  obtain ⟨h1, s8, s0, c8, c0, n1, n2, n3⟩ := hok
  have hb : tbufs i = ⟨tbA i, 8, off (tbA i) 0x200, [off (tbA i) 0x300]⟩ := by simp [tbufs, hi]
  rw [hb] at hin ⊢
  refine tableInputAt_of hin h1 (show HdrOk 0 8 0 by decide) ⟨noWrap_of n1, hc⟩
    ⟨noWrap_of (show (8 : BitVec 64).toNat + 0 ≤ 2 ^ 64 by decide), fun _ h ↦ absurd h (by simp [oneRow])⟩ ⟨s0, s8⟩
    (by decide) (by decide)
    ⟨noWrap_of n2, rfl, fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by simpa [oneRow] using hj
  exact ⟨hu1, hu2, c0, c8, ⟨noWrap_of n3, hcol⟩⟩

/-- The tall table. -/
theorem tallAt : TableInputAt dmE (off inA (tableInputBytes * 0)) (tbufs 0) tall := by
  have g1 := holdE 67 (by decide)
  refine tableInputAt_of (holdE 59 (by decide)) (by decide) (by decide)
    ⟨noWrap_of (by decide), holdE 65 (by decide)⟩ ⟨noWrap_of (by decide), fun j hj ↦ ?_⟩ (by decide) (by decide)
    (by decide) ⟨noWrap_of (by decide), rfl, fun j hj ↦ ?_⟩
  · obtain rfl : j = 0 := by simpa [tall] using hj
    have g := holdE 66 (by decide)
    exact ⟨usizeAt_slice g 0 0 (by decide) (by decide) (by decide),
      usizeAt_slice g 8 1 (by decide) (by decide) (by decide), (holdsAt_append g).2⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp [tall] at hj; omega
    · exact ⟨usizeAt_slice g1 0 _ (by decide) (by decide) (by decide),
        usizeAt_slice g1 8 16 (by decide) (by decide) (by decide), by decide, by decide,
        ⟨noWrap_of (show (off (tbA 0) 0x300).toNat + 128 ≤ 2 ^ 64 by decide), holdE 68 (by decide)⟩⟩
    · exact ⟨usizeAt_slice g1 16 _ (by decide) (by decide) (by decide),
        usizeAt_slice g1 24 16 (by decide) (by decide) (by decide), by decide, by decide,
        ⟨noWrap_of (show (off (tbA 0) 0x400).toNat + 128 ≤ 2 ^ 64 by decide), holdE 69 (by decide)⟩⟩

/-- **`table_sumcheck::prove`'s precondition holds**, on the six tables at a point of four coordinates and one
thread. -/
theorem table_pre : TablePre rt 0 σE 1 0x4000 0x5000 0x6000 scr aT sT := by
  refine ⟨rfl, rtPreE _ rfl (by unfold GotOffStack scratchRet InRange; decide) (stackOkE sT 56 (by decide) rfl rfl (by decide) (by decide)), poolReadyE,
    mapped_of (holdE 57 (by decide)) 24 (by decide), rfl, rfl, fun i hi ↦ ?_, six_shape, rfl,
    ⟨noWrap_of (by decide), holdE 58 (by decide)⟩, six_n, psPreE,
    ⟨tablesAtE _ rfl _ (by unfold Apart; decide), regionsApart_of _ _ (by decide)⟩,
    panicFreeE _ _ (by unfold OffStack NoWrap Apart; decide) (regionsApart_of _ _ (by decide)),
    rodataSafeE _ (by decide), regionsE _ _ (by decide) (by decide) (by decide), scratchPreE _ (by decide)⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  · exact tallAt
  · exact oneRowAt 1 (by decide) (holdE 60 (by decide)) (holdE 70 (by decide))
      (usizeAt_slice (holdE 71 (by decide)) 0 _ (by decide) (by decide) (by decide))
      (usizeAt_slice (holdE 71 (by decide)) 8 1 (by decide) (by decide) (by decide)) (holdE 72 (by decide))
      (by decide)
  · exact oneRowAt 2 (by decide) (holdE 61 (by decide)) (holdE 73 (by decide))
      (usizeAt_slice (holdE 74 (by decide)) 0 _ (by decide) (by decide) (by decide))
      (usizeAt_slice (holdE 74 (by decide)) 8 1 (by decide) (by decide) (by decide)) (holdE 75 (by decide))
      (by decide)
  · exact oneRowAt 3 (by decide) (holdE 62 (by decide)) (holdE 76 (by decide))
      (usizeAt_slice (holdE 77 (by decide)) 0 _ (by decide) (by decide) (by decide))
      (usizeAt_slice (holdE 77 (by decide)) 8 1 (by decide) (by decide) (by decide)) (holdE 78 (by decide))
      (by decide)
  · exact oneRowAt 4 (by decide) (holdE 63 (by decide)) (holdE 79 (by decide))
      (usizeAt_slice (holdE 80 (by decide)) 0 _ (by decide) (by decide) (by decide))
      (usizeAt_slice (holdE 80 (by decide)) 8 1 (by decide) (by decide) (by decide)) (holdE 81 (by decide))
      (by decide)
  · exact oneRowAt 5 (by decide) (holdE 64 (by decide)) (holdE 82 (by decide))
      (usizeAt_slice (holdE 83 (by decide)) 0 _ (by decide) (by decide) (by decide))
      (usizeAt_slice (holdE 83 (by decide)) 8 1 (by decide) (by decide) (by decide)) (holdE 84 (by decide))
      (by decide)

end ProverAsm.Witness.BusEntry

end
