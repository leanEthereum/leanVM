module

public import ProverAsm.Witness.Commit
public import ProverAsm.Contract.Commit.MerkleAdmissible
public import ProverAsm.Runtime.MerkleInst.WitnessLayout

/-!
# `transform`'s preconditions hold with the Merkle sink

`transform_pre_merkle`: `TransformPre` of `Witness/Commit.lean`'s window of two rows (`aTr`, blocks of one row:
`blockLog_aTr`), with the real Merkle sink's job (`jM`: `merkleJob` with the claims' effect `merkleEff`, the flags
placed at `aM`, and `MerklePre`), its bytes `JM` the builder's header words and its nodes and counters, its
heap `HM` the flags' block once allocated. So `TransformPre` with the Merkle job is satisfiable, its `Arena` (the
job's `Fresh`) the memory the runtime could hand out at the entry, the unmapped memory (`ArenaM`), as
`TransformPre` asks; the flags placed in an unmapped gap (`gap_none`), apart from the window's words, which are
mapped. The claims' steps realized by the sink's code in a program `exe` (`SinkStepsRealized`) stay a hypothesis:
decision 10's open obligation.

The builder (`Witness/Commit.lean`'s `mHdr` at `0xA0000`, `mUnits` at `0xA1000`): a tree of `2` leaves of one
`8`-byte row each, cut at `0`, a `Direct` leaf hasher, its nodes and counters at `MerkleInst/Witness.lean`'s
addresses (`wBase`, `wUptr`), nothing written and the flags not allocated (the `Once` word `INCOMPLETE`). Its
shape `cxW` is one block a leaf, so the window's two blocks are the tree's two, both at their first step
(`repW`), and the calls are admissible (`merkle_sinkAdmissible`, `Arena` the unmapped memory).
-/

@[expose] public section

namespace ProverAsm.Witness.CommitMerkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash XmssAsm.Witness
  ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Witness.Commit

set_option maxRecDepth 100000

/-! ## The block size -/

/-- `transform` hands the sink blocks of one row on `aTr` with one thread: the plan does not fuse rows
(`deep_start = 1 = N`), and hands over `2^(1 - min(log2 4, 1))` rows. -/
theorem blockLog_aTr : aTr.blockLog 1 = 0 := by
  have hds : planDeepStart 1 1 1 1 = 1 := by
    have h : ∀ x : Nat, max (max (1 - x) 0) 1 = 1 := fun x ↦ by omega
    unfold planDeepStart planParLog
    simp only [show ¬ (12 ≤ 1) from by decide, ↓reduceIte]
    exact h _
  have hp : Nat.nextPowerOfTwo 4 = 4 := Nat.nextPowerOfTwo_eq_iff.mpr ⟨le_refl _,
    Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo Nat.isPowerOfTwo_one),
    fun _ hk _ ↦ hk⟩
  show chosenLog 1 1 1 1 = 0
  unfold chosenLog
  simp only [hds, show ¬ (0 < 1 ∧ 1 < 1) from by decide, ↓reduceIte, show 4 * 1 = 4 from rfl, hp]
  decide

/-! ## The shape and the job -/

/-- Two leaves, blocks of one leaf, cut at `0`, one lane. -/
def shW : Shape := ⟨1, 0, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A `Direct` leaf hasher of `8`-byte rows from the zero state. -/
def lhW : LeafHasher := ⟨8, 8, 0⟩

/-- Every row: the word `0`'s bytes. -/
def rowW : List UInt8 := ([0] : List K).flatMap K.toBytes

/-- The tree of the word `0` at every leaf, each block its one row. -/
def cxW : Ctx where
  sh := shW
  π := keccakF1600
  word := fun _ ↦ [0]
  lh := lhW
  rows := fun _ ↦ [rowW]
  rows_len := fun _ ↦ rfl
  leaf := fun _ _ i hi ↦ by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    exact (keccak256With_zeroPrefix keccakF1600 0 rowW).symm

/-- The builder's header, its units' slices, the flags' address (in an unmapped gap of the memory). -/
abbrev pM : BitVec 64 := 0xA0000
abbrev uM : BitVec 64 := 0xA1000
abbrev aM : BitVec 64 := 0x7F0000

/-- `Arena`, the job's `Fresh`: the memory the runtime could hand out at `transform`'s entry (`RtMem`: the runtime
owns nothing and the worker's scratch has no line, so the unmapped memory). The builder's and the tables'
regions, and the window's words, are mapped, so none of it. -/
def ArenaM (q : BitVec 64) : Prop := RtMem σ 1 scr.lines dm q

/-- The scratch cells, as `TransformPre` hands them the pool. -/
def FreeM (q : BitVec 64) : Prop := ∃ i < 1, InRange (scratchCell (scr.tbs i) scr.off) scratchCellBytes q

/-- The finished rows `transform` hands the sink. -/
abbrev blkM : Nat → List K := blockRows aTr.N aTr.start aTr.numNtts (aTr.blockLog 1) aTr.lane

/-- **The real Merkle sink's job** on the witness's builder. -/
noncomputable abbrev jM : SinkJob :=
  merkleJob pM wBase uM wUptr 2 0 lhW [] ArenaM FreeM (merkleEff cxW pM wBase wUptr 2 0 ArenaM aM)
    (MerklePre cxW pM wBase wUptr 2 0 ArenaM FreeM 2 blkM)

/-- `TransformPre`'s regions at `sTr`. -/
abbrev rsT : List (BitVec 64 × Nat) :=
  [(0x36000, 48), (0x30000, 40), (0x31000, 16), (0x32000, 32), (0x33000, 8), (nttP, 48), (nttEv, 8),
    (nttTb, 6144)] ++ tableRegions transformTables ++ scr.regions 1

/-- The job's bytes: the header words the claims write and the nodes and counters. -/
def JM (q : BitVec 64) : Prop := HdrW pM q ∨ InBuilder wBase wUptr 2 0 q

/-- The job's heap: the flags' block once allocated. -/
def HM (d : DataMem) : List (BitVec 64 × Nat) :=
  if wordOf d (pM + BitVec.ofNat 64 mbOnce) 4 = 0 then [(flagsPtr pM d, flagsLen pM d)] else []

/-! ## Regions -/

/-- The nodes' buffer and the counters. -/
def bLay : List (BitVec 64 × Nat) := [(wBase, 96), (wUptr 0, 8), (wUptr 1, 8)]

/-- The units' slices, the nodes' buffer and the counters. -/
def tLay : List (BitVec 64 × Nat) := (uM, 32) :: bLay

/-- The builder's regions. -/
def ownLay : List (BitVec 64 × Nat) := (pM, 328) :: tLay

theorem inRange_iff {a q : BitVec 64} {n : Nat} (hb : a.toNat + n ≤ 2 ^ 64) :
    InRange a n q ↔ a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  omega

theorem inRegions_cons_of {r : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {q : BitVec 64}
    (h : InRegions rs q) : InRegions (r :: rs) q :=
  let ⟨r', hr, hq⟩ := h; ⟨r', List.mem_cons_of_mem _ hr, hq⟩

theorem inRegions_head {r : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {q : BitVec 64}
    (h : InRange r.1 r.2 q) : InRegions (r :: rs) q := ⟨r, List.mem_cons_self, h⟩

/-- Regions apart hold no common byte. -/
theorem apart {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : RegionsApart rs rs') (h1 : InRegions rs q)
    (h2 : InRegions rs' q) : False := h q h1 h2

/-- **A node or counter is in the nodes' buffer or a counter's word.** -/
theorem inBuilder_in {q : BitVec 64} (h : InBuilder wBase wUptr 2 0 q) : InRegions bLay q := by
  have hl : Nat.log2 2 = 1 := by decide
  rcases h with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · obtain ⟨e, -⟩ := wNode_toNat (by decide) hin
    have hj : j ≤ 1 := hl ▸ hin.2.1
    have hi : i < 2 >>> j := hin.2.2
    have hs : 32 * ((2 * 2) >>> 0 - (2 * 2) >>> j + i) + 32 ≤ 96 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at hi ⊢ <;> omega
    have h := toNat_of_inRange hr (by rw [e]; omega)
    rw [e] at h
    exact inRegions_head ((inRange_iff (by decide +kernel)).mpr (by simp only [wBase, BitVec.toNat_ofNat]; omega))
  · obtain ⟨e, -, -⟩ := wUnit_toNat (by decide) hin
    have hj : j ≤ 1 := hl ▸ hin.1
    have hu : u < (2 >>> j + unitSize - 1) / unitSize := hin.2
    have hu0 : u = 0 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [unitSize] at hu <;> omega
    subst hu0
    have h := toNat_of_inRange hr (by rw [e]; have := wOff_le (show j ≤ 50 by omega); omega)
    rw [e] at h
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact inRegions_cons_of (inRegions_head ((inRange_iff (by decide +kernel)).mpr (by
        simp only [wUptr, wOff, BitVec.toNat_ofNat] at h ⊢; omega)))
    · exact inRegions_cons_of (inRegions_cons_of (inRegions_head ((inRange_iff (by decide +kernel)).mpr (by
        simp only [wUptr, wOff, BitVec.toNat_ofNat] at h ⊢; omega))))

/-- A header byte is in the header's region. -/
theorem hdr_in {q : BitVec 64} (h : Hdr pM q) : InRegions ownLay q := by
  obtain ⟨i, hi, rfl⟩ := h
  exact inRegions_head (inRange_add hi)

/-- **The job's bytes are the builder's.** -/
theorem jM_in {q : BitVec 64} (h : JM q) : InRegions ownLay q :=
  h.elim (fun h ↦ hdr_in (hdr_of_hdrW h)) fun h ↦ inRegions_cons_of (inRegions_cons_of (inBuilder_in h))

/-- **The builder's own bytes are in its regions**, those off the header off the flags' pointer. -/
theorem own_in {q : BitVec 64} (h : MerkleOwn pM wBase uM wUptr 2 0 [] q) :
    (InRange pM 328 q ∧ ¬ PtrWord pM q) ∨ InRegions tLay q := by
  rcases h with h | ⟨j, hj, hr⟩ | h | h | ⟨t, ht, -⟩
  · exact .inl h
  · have hj : j ≤ 1 := by have : Nat.log2 2 = 1 := by decide
                          omega
    have eu : uM.toNat = 0xA1000 := rfl
    have e : (uM + BitVec.ofNat 64 (16 * j)).toNat = 0xA1000 + 16 * j := by
      rw [toNat_add_ofNat (by rw [eu]; omega), eu]
    have h := toNat_of_inRange hr (by rw [e]; omega)
    rw [e] at h
    exact .inr (inRegions_head ((inRange_iff (by decide +kernel)).mpr (by rw [eu]; omega)))
  · exact .inr (inRegions_cons_of (inRegions_head h))
  · exact .inr (inRegions_cons_of (inBuilder_in h))
  · exact absurd ht List.not_mem_nil

/-! ## The memory -/

theorem hH0 : HoldsAt dm pM mHdr := hold_mHdr
theorem hU0 : HoldsAt dm uM mUnits := hold_mUnits
theorem hN0 : HoldsAt dm wBase (z 96) := hold_mNodes
theorem hC0 : HoldsAt dm (wUptr 0) (z 8) := hold_mCnt0
theorem hC1 : HoldsAt dm (wUptr 1) (z 8) := hold_mCnt1

theorem mHdr_length : mHdr.length = 328 := by decide

/-- The bytes `bs'` from `j` of a region. -/
theorem holdsAt_drop {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (j n : Nat)
    {bs' : List UInt8} (hb : bs' = (bs.drop j).take n) (hl : j + n ≤ bs.length) :
    HoldsAt d (a + BitVec.ofNat 64 j) bs' := fun i hi ↦ by
  subst hb
  have hi' : i < n := by simp at hi; omega
  rw [ProverAsm.Witness.Commit.add_ofNat_add, h (j + i) (by omega)]
  simp

/-- The first bytes `bs'` of a region. -/
theorem holdsAt_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (n : Nat)
    {bs' : List UInt8} (hb : bs' = bs.take n) (hl : n ≤ bs.length) : HoldsAt d a bs' := fun i hi ↦ by
  subst hb
  have hi' : i < n := by simp at hi; omega
  rw [h i (by omega)]
  simp

/-- A `usize` of the header. -/
theorem uAt (o n : Nat) (hb : wordBytes n.toUInt64 = (mHdr.drop o).take 8) (hn : n < 2 ^ 64) (ho : o + 8 ≤ 328) :
    UsizeAt dm (pM + BitVec.ofNat 64 o) n :=
  ⟨hn, holdsAt_drop hH0 o 8 hb (by rw [mHdr_length]; exact ho)⟩

/-- A `usize` of the units' slices. -/
theorem uAtU (o n : Nat) (hb : wordBytes n.toUInt64 = (mUnits.drop o).take 8) (hn : n < 2 ^ 64) (ho : o + 8 ≤ 32) :
    UsizeAt dm (uM + BitVec.ofNat 64 o) n :=
  ⟨hn, holdsAt_drop hU0 o 8 hb (by rw [show mUnits.length = 32 by decide]; exact ho)⟩

/-- A word of the header. -/
theorem wordM (o n : Nat) (ho : o + n ≤ 328) :
    wordOf dm (pM + BitVec.ofNat 64 o) n = ((List.range n).map fun i ↦ (mHdr.getD (o + i) 0).toNat * 256 ^ i).sum :=
  wordOf_at hH0 o n (by rw [mHdr_length]; exact ho)

/-- The flags are not allocated: the `Once` word is `INCOMPLETE`. -/
theorem not_once : ¬ OnceDone pM dm := by
  unfold OnceDone
  rw [wordM mbOnce 4 (by decide)]
  decide

/-- The builder's regions are mapped. -/
theorem mapped_tLay {q : BitVec 64} (h : InRegions tLay q) : (dm.get? q).isSome := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [tLay, bLay, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact mapped_inRange (mapped_of hU0 32 (by decide +kernel)) hq
  · exact mapped_inRange (mapped_of hN0 96 (by decide +kernel)) hq
  · exact mapped_inRange (mapped_of hC0 8 (by decide +kernel)) hq
  · exact mapped_inRange (mapped_of hC1 8 (by decide +kernel)) hq

/-! ## The builder's layout and invariant -/

theorem free_iff {q : BitVec 64} : FreeM q ↔ InRegions [(scratchCell (scr.tbs 0) scr.off, scratchCellBytes)] q :=
  ⟨fun ⟨i, hi, h⟩ ↦ by obtain rfl : i = 0 := by omega
                       exact inRegions_head h,
   fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton.mp hr] at h; exact ⟨0, by decide, h⟩⟩

/-- **`Arena` is unmapped memory**: the runtime owns nothing, and the worker's scratch has no line. -/
theorem arena_none {q : BitVec 64} (ha : ArenaM q) (hm : (dm.get? q).isSome) : False := by
  rcases ha with ho | hu | ⟨i, hi, hl⟩
  · exact ho
  · rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm
  · obtain rfl : i = 0 := by omega
    exact absurd hl (by unfold InRange lineBlock; simp)

/-- The worker's scratch cell is mapped. -/
theorem mapped_free {q : BitVec 64} (hf : FreeM q) : (dm.get? q).isSome := by
  obtain ⟨i, hi, hq⟩ := hf
  obtain rfl : i = 0 := by omega
  have hc : Mapped dm sc 40 := mapped_cell fun k hk ↦ by
    interval_cases k
    · exact mapped_of (hold 16 (by decide)) 8 (by decide)
    · exact mapped_of (hold 17 (by decide)) 8 (by decide)
    · exact mapped_of (hold 18 (by decide)) 8 (by decide)
    · exact mapped_of (hold 19 (by decide)) 8 (by decide)
    · exact mapped_of (hold 20 (by decide)) 8 (by decide)
  exact mapped_inRange hc (by rw [show scratchCell (scr.tbs 0) scr.off = sc by decide] at hq; exact hq)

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

/-- **The flags' gap is unmapped**: the `G0 = 2` bytes at `aM` are in no region of the memory. -/
theorem gap_none {q : BitVec 64} (hq : InRange aM 2 q) : dm.get? q = none := by
  have hl : ∀ r ∈ lay, r.1.toNat + r.2 ≤ aM.toNat ∨ aM.toNat + 2 ≤ r.1.toNat := by decide +kernel
  have hq' := (inRange_iff (by decide)).mp hq
  unfold dm
  rw [get?_storeAll_out q ents {} fun e he i hi he' ↦ ?_]
  · simp
  have hm : (e.1, e.2.1) ∈ lay := lay_eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩
  have hr := hl _ hm
  have hno := layOk.1 _ hm
  rw [ents_len e he] at hi
  simp only at hr hno
  have e1 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← he', e1] at hq'
  omega

/-- The flags' gap is `Arena`. -/
theorem gap_arena {q : BitVec 64} (hq : InRange aM 2 q) : ArenaM q := .inr (.inl (by rw [gap_none hq]; rfl))

/-- **The witness's layout**: `MerkleInst/WitnessLayout.lean`'s nodes and counters, the header at `0xA0000`,
`Arena` the unmapped memory. -/
theorem layoutM : Layout pM wBase wUptr 2 0 ArenaM FreeM :=
  let hw := layout_witness (N := 2) (cut := 0) (by decide)
  { node_apart := hw.node_apart, unit_apart := hw.unit_apart, node_unit := hw.node_unit,
    unit_node := hw.unit_node,
    hdr := fun i hi ↦
      ⟨fun hb ↦ apart (regionsApart_of [(pM, 328)] bLay (by decide +kernel)) (inRegions_head (inRange_add hi))
          (inBuilder_in hb),
        fun ha ↦ arena_none ha (mapped_inRange (mapped_of hH0 328 (by rw [mHdr_length])) (inRange_add hi)),
        fun hf ↦ apart (regionsApart_of [(pM, 328)] _ (by decide +kernel)) (inRegions_head (inRange_add hi))
          (free_iff.mp hf)⟩,
    arena := fun _ ha hb ↦ arena_none ha (mapped_tLay (inRegions_cons_of (inBuilder_in hb))) }

/-- **The builder's invariant holds.** -/
theorem invM : MerkleInv pM wBase uM wUptr 2 0 lhW [] ArenaM FreeM dm := by
  have hl : Nat.log2 2 = 1 := by decide
  refine ⟨fun q hq ↦ ?_, ⟨⟨1, rfl, by decide⟩, Nat.zero_le _, ?_, ?_, uAt mbBase wBase.toNat (by decide) (by decide)
      (by decide), uAt mbNumLeaves 2 (by decide) (by decide) (by decide),
      uAt mbCut 0 (by decide) (by decide) (by decide), uAt 312 2 (by decide) (by decide) (by decide),
      uAt 320 0 (by decide) (by decide) (by decide), uAt mbUnits uM.toNat (by decide) (by decide) (by decide),
      by rw [hl]; exact uAt 280 2 (by decide) (by decide) (by decide), fun j hj ↦ ?_⟩,
    fun i hi ↦ by rw [hH0 _ (by rw [mHdr_length]; unfold mbFlagsPtr; omega)]; rfl,
    fun _ h ↦ absurd h List.not_mem_nil, by unfold NoWrap; decide, by unfold Apart; decide⟩
  · rcases own_in hq with ⟨hr, hp⟩ | hr
    · refine ⟨fun ha ↦ arena_none ha (mapped_inRange (mapped_of hH0 328 (by rw [mHdr_length])) hr),
        fun hf ↦ apart (regionsApart_of [(pM, 328)] _ (by decide +kernel)) (inRegions_head hr) (free_iff.mp hf), hp,
        mapped_inRange (mapped_of hH0 328 (by rw [mHdr_length])) hr⟩
    · refine ⟨fun ha ↦ arena_none ha (mapped_tLay hr),
        fun hf ↦ apart (regionsApart_of tLay _ (by decide +kernel)) hr (free_iff.mp hf),
        fun hp ↦ apart (regionsApart_of tLay [(pM + BitVec.ofNat 64 mbFlagsPtr, 8)] (by decide +kernel)) hr
          (inRegions_head hp), mapped_tLay hr⟩
  · -- the leaf hasher: `Direct`, rows of `8` bytes, the zero state
    refine ⟨uAt 8 8 (by decide) (by decide) (by decide), ?_⟩
    split
    · exact ⟨⟨by decide, holdsAt_take hH0 8 (by decide) (by rw [mHdr_length]; decide)⟩,
        holdsAt_drop hH0 16 200 (by decide) (by rw [mHdr_length]; decide)⟩
    · exact absurd rfl ‹_›
  · -- the nodes' `Vec`
    refine ⟨3, uAt 224 3 (by decide) (by decide) (by decide), ?_, ?_, le_refl _, by decide, by decide, by decide⟩
    · rw [off, ProverAsm.Runtime.add_ofNat_add]; exact uAt (224 + 8) wBase.toNat (by decide) (by decide) (by decide)
    · rw [off, ProverAsm.Runtime.add_ofNat_add]; exact uAt (224 + 16) 3 (by decide) (by decide) (by decide)
  · -- the units' slices
    rw [hl] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨uAtU (16 * 0) (wUptr 0).toNat (by decide) (by decide) (by decide), ?_⟩
      rw [ProverAsm.Runtime.add_ofNat_add]; exact uAtU (16 * 0 + 8) 1 (by decide) (by decide) (by decide)
    · refine ⟨uAtU (16 * 1) (wUptr 1).toNat (by decide) (by decide) (by decide), ?_⟩
      rw [ProverAsm.Runtime.add_ofNat_add]; exact uAtU (16 * 1 + 8) 1 (by decide) (by decide) (by decide)

/-! ## The dispatch's start -/

/-- The start: nothing written, every block at its first step. -/
noncomputable def xW : Conf := (cxW.emptyBuilder, cxW.pcsOf fun _ ↦ false)

theorem G0_W : cxW.G0 = 2 := rfl

/-- **The memory represents the start**, every claim at its first state, from itself. -/
theorem repW : Rep cxW pM wBase wUptr 2 0 dm ArenaM FreeM 0 (dm, l0) xW := by
  have hnbg : ¬ Begun cxW xW.2 := fun ⟨t, ht, h⟩ ↦ h ((atStart_pcsOf (cx := cxW) (fun _ ↦ false) ht).mpr rfl)
  refine ⟨⟨rfl, rfl, fun _ _ _ _ _ ↦ rfl, fun j u hin k hk ↦ ?_⟩, fun q _ _ _ _ ↦ ?_, fun i hi ↦ ?_,
    fun ho ↦ absurd ho not_once, ⟨fun _ _ _ h ↦ by simp [l0] at h, fun t _ ↦ ?_⟩, _, _, _, _,
    (pcsOf_false cxW) ▸ Ctx.run_empty⟩
  · -- the counters `0`
    have hl : Nat.log2 2 = 1 := by decide
    have hj : j ≤ 1 := hl ▸ hin.1
    have hu : u < (2 >>> j + unitSize - 1) / unitSize := hin.2
    have hu0 : u = 0 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [unitSize] at hu <;> omega
    subst hu0
    have e : ∀ j, unitAddr wUptr j 0 = wUptr j := fun j ↦ by simp [unitAddr]
    show dm.get? _ = some (UInt8.ofNat (0 / 256 ^ k))
    rw [e]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [hC0 k (by simpa using hk)]; simp
    · rw [hC1 k (by simpa using hk)]; simp
  · -- outside the builder: the memory itself, the `Once` word `INCOMPLETE`
    by_cases ho : InRange (pM + BitVec.ofNat 64 mbOnce) 4 q
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 4, q = pM + BitVec.ofNat 64 mbOnce + BitVec.ofNat 64 k :=
        ⟨_, ho, eq_add_of_inRange ho⟩
      simp only [Out, ho, hnbg, ↓reduceIte, off_sub _ (show k < 2 ^ 64 by omega)]
      rw [ProverAsm.Runtime.add_ofNat_add, hH0 _ (by rw [mHdr_length]; unfold mbOnce; omega)]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    · simp only [Out, ho, hnbg, and_false, ↓reduceIte]
  · rw [hH0 _ (by rw [mHdr_length]; unfold mbFlagsPtr; omega)]; rfl
  · by_cases h : cxW.G0 ≤ t <;> simp [xW, Ctx.pcsOf, h, AtStart]

/-- **Each block of the window has its `Pre`**: the start's canonical representation, the block's task at its
first step, every task outside the window done. -/
theorem pre_of {f : Nat} (hf : f < 2) : MerklePre cxW pM wBase wUptr 2 0 ArenaM FreeM 2 blkM f (blkM f) dm := by
  have hb : 2 ^ cxW.sh.b = 1 := rfl
  refine ⟨rfl, dm, xW, rep_canon repW, ?_, fun t ht ↦ ?_⟩
  · rw [hb, Nat.div_one]
    exact (atStart_pcsOf (cx := cxW) (fun _ ↦ false) (by rw [G0_W]; exact hf)).mpr rfl
  · rw [hb, Nat.div_one, Nat.div_eq_of_lt hf] at ht
    have h2 : cxW.G0 ≤ t := by rw [G0_W]; omega
    exact .inr (by simp [xW, Ctx.pcsOf, h2])

/-- **A block of one row of the tree fits.** -/
theorem fitsM {k f words : Nat} (hk : k = 0) (hf : f < 2) (hw : words = 1) : MerkleFits pM k f words dm := by
  subst hk hw
  refine ⟨?_, Nat.one_dvd _, ?_, fun ho ↦ absurd ho not_once, fun h ↦ absurd ?_ h⟩
  · rw [inv_rows invM]; rfl
  · rw [inv_leaves invM]; omega
  · exact inv_cut invM

/-! ## `TransformPre` -/

/-- The job's bytes are off the runtime: none of its, apart from its GOT slots and the scratch. -/
theorem jM_offRt {q : BitVec 64} (h : JM q) : OffRt σ 1 scr.tbs scr.off scr.lines q := by
  have hr := jM_in h
  have hb : 104 ≤ q.toNat ∧ q.toNat + 1 ≤ 2 ^ 64 := by
    obtain ⟨r, hm, hq⟩ := hr
    have hl : ∀ r ∈ ownLay, 104 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64 := by decide
    have := (inRange_iff (hl r hm).2).mp hq
    have := hl r hm
    omega
  refine ⟨fun h ↦ h, gotApart_at gotAddr_dm hb.2 (by decide) (Or.inl hb.1), fun i hi hs ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  refine apart (regionsApart_of (scr.regions 1) ownLay (by decide +kernel)) ?_ hr
  rcases hs with hs | hs
  · exact ⟨_, List.mem_cons_self, hs⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hs⟩

/-- **The real Merkle sink's job meets `transform`'s preconditions**, the flags placed in an unmapped gap
(`aM`), `Arena` (the job's `Fresh`) the memory the runtime could hand out, `J` off the window's words; in a
program `exe` whose sink code realizes the claims' steps, call by call (`hreal`, with the aligned words `L` and
`O`). That realization is decision 10's open obligation (the sink's `SinkCodeSteps`, assembled by `AbsorbSegs`):
the witness's window has two tasks, so `stepsRealized_noTasks` does not discharge it. -/
theorem transform_pre_merkle (exe : Executable) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hreal : SinkStepsRealized exe rt Ss aTr.sink jM JM HM 1 2 aTr.firstRow (aTr.blockLog 1) blkM L O
      (Ctx.mStepsL (cstep cxW pM wBase wUptr 2 0 ArenaM (fun _ ↦ aM)) 0) l0
      (jM.Ready aTr.firstRow aTr.windowRows (aTr.blockLog 1) blkM) (MerkleSame pM ArenaM FreeM)) :
    TransformPre exe rt 0 Ss σ 1 0x4000 0x5000 0x6000 scr aTr jM JM HM sTr := by
  have hk := blockLog_aTr
  have hHM : HM dm = [] := by
    unfold HM
    split
    · exact absurd ‹_› not_once
    · rfl
  have hn : aTr.windowRows / 2 ^ aTr.blockLog 1 = 2 := by rw [hk]; rfl
  have hrows : ∀ i, aTr.firstRow + i * 2 ^ aTr.blockLog 1 = i := fun i ↦ by
    rw [hk]; show 0 + i * 1 = i; omega
  refine transform_pre_of exe Ss jM JM HM ⟨invM, fun _ _ _ hd ↦ not_once hd.1, fun i hi ↦ ?_⟩
    (fun p hs hj ↦ apart (regionsApart_of ownLay [(rspOf sTr - BitVec.ofNat 64 0, 0 + 8)] (by decide +kernel))
      (jM_in hj) (inRegions_head hs))
    (fun i hi hj ↦ apart (regionsApart_of ownLay [(0x31000, 16)] (by decide +kernel)) (jM_in hj)
      (inRegions_head (inRange_add hi)))
    (fun i hi ↦ ?_) (fun p hp hj ↦ ?_) ?_ (fun d d' h ↦ ?_)
    ⟨fun b hb ↦ by rw [show sTr.dmem = dm from rfl, hHM] at hb; exact absurd hb List.not_mem_nil,
      fun b hb ↦ by rw [show sTr.dmem = dm from rfl, hHM] at hb; exact absurd hb List.not_mem_nil⟩
    (fun _ _ b hb ↦ by rw [hHM] at hb; exact absurd hb List.not_mem_nil) fun _ h ↦ h
  · -- each block's `Pre`
    have hi' : i < 2 := by rw [hn] at hi; exact hi
    exact pre_of (f := aTr.firstRow + i * 2 ^ aTr.blockLog 1) (by rw [hrows]; exact hi')
  · -- each block fits
    have hi' : i < 2 := by rw [hn] at hi; exact hi
    exact fitsM hk (by rw [hrows]; exact hi') (by rw [hk]; rfl)
  · -- `J` off the panic count and the dispatch's shared memory
    have hr := jM_in hj
    rcases hp with hp | hp | hp
    · exact apart (regionsApart_of ownLay [(TranscriptTier.panicCountAddr, 8)] (by decide +kernel)) hr (inRegions_head hp)
    · exact apart (regionsApart_of ownLay poolLay (by decide +kernel)) hr (poolMem_in hp)
    · rw [DispatchStatics, addr_topology, addr_pool] at hp
      refine apart (regionsApart_of ownLay [(0x2000, 24), (0x3000, 16), (0x6000, 8)] (by decide +kernel)) hr ?_
      rcases hp with hp | hp | hp
      · exact inRegions_head hp
      · exact inRegions_cons_of (inRegions_head hp)
      · exact inRegions_cons_of (inRegions_cons_of (inRegions_head hp))
  · -- the calls are admissible
    rw [hn]
    refine merkle_sinkAdmissible σ 1 scr 0x6000 aTr (aTr.blockLog 1) 0 2 blkM blkM JM HM rsT layoutM
      (fun q hb hf ↦ apart (regionsApart_of bLay _ (by decide +kernel)) (inBuilder_in hb) (free_iff.mp hf))
      (fun q ha hf ↦ arena_none ha (mapped_free hf))
      ⟨by unfold NoWrap; decide, fun i hi ↦ gap_arena (inRange_add (by rw [G0_W] at hi; omega))⟩ rfl hk rfl rfl
      (by decide) (Nat.dvd_zero _) (fun q hq ↦ ⟨hq, fun hr ↦ apart (regionsApart_of ownLay _ (by decide +kernel))
        (jM_in hq) hr⟩) (fun _ ↦ jM_offRt) (fun d q hB _ ↦ ⟨(flagsPtr pM d, flagsLen pM d), ?_, hB.2⟩) (fun i hi ↦ ?_)
      exe rt Ss L O hLa hOa hreal
    · unfold HM
      split
      · exact List.mem_singleton_self _
      · exact absurd hB.1 ‹_›
    · have hc : InRegions [(0x6000, 8)] (0x6000 + BitVec.ofNat 64 i) := inRegions_head (inRange_add hi)
      exact ⟨fun h ↦ apart (regionsApart_of ownLay _ (by decide +kernel)) (hdr_in h) hc,
        fun h ↦ apart (regionsApart_of bLay _ (by decide +kernel)) (inBuilder_in h) hc,
        fun h ↦ arena_none h (mapped_inRange (mapped_of (hold 7 (by decide)) 16 (by decide))
          (inRange_add (show i < 16 by omega)))⟩
  · -- the heap reads the header words the job's bytes hold
    have hw : ∀ o n, (∀ i < n, JM (pM + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
        wordOf d (pM + BitVec.ofNat 64 o) n = wordOf d' (pM + BitVec.ofNat 64 o) n :=
      fun o n hJ ↦ wordOf_congr fun i hi ↦ h _ (.inl (hJ i hi))
    have e1 := hw mbOnce 4 fun i hi ↦ .inl (.inr (inRange_once_F (inRange_add hi)))
    have e2 := hw mbFlagsPtr 8 fun i hi ↦ .inl (.inl (inRange_add hi))
    have e3 := hw mbFlagsLen 8 fun i hi ↦ .inl (.inr (inRange_add (by omega)))
    simp only [HM, flagsPtr, flagsLen, e1, e2, e3]

end ProverAsm.Witness.CommitMerkle

#guard_axioms ProverAsm.Witness.CommitMerkle.transform_pre_merkle
