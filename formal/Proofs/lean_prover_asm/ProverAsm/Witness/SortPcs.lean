module

public import ProverAsm.Contract.Sort.Pcs
public import ProverAsm.Witness.TranscriptTier

/-!
# The `pcs` crate's unstable sorts' preconditions can hold

Check of `formal-statements`' section 3 on the contracts of `ProverAsm.Contract.Sort.Pcs`, at `S = 65536` bytes of
stack (more than `quicksort<usize>`'s `384` bytes a level at the limit `127`), on one memory `dm` of disjoint segments
(`segs`): the stack and the return address below RSP `0x6FFFFFF8`; `21` zero `usize`s at `vU` and one at `aU`; `21`
zero `(usize, F192)`s at `vE` and one at `aE`; each runtime GOT slot in its own 8 bytes from `0x2000` (`labelsS`),
holding its function's address `0x1800`. The runtime owns nothing and no block is live.

- `ipnsortUsize_pre`, `ipnsortUsizeE_pre`: `SortPre` from `21` elements, as `IpnsortUsizeSpec` and `IpnsortUsizeESpec`
  ask;
- `quicksortUsize_pre`, `quicksortUsizeE_pre`: `QuicksortPre` at the limit `126` (the `ipnsort`s' largest) with an
  ancestor pivot, apart from the slice;
- `median3Usize_pre`, `median3UsizeE_pre`: `Median3Pre` on three runs of `7`;
- `smallSortUsizeE_pre`: `small_sort_general`'s `UnstableSpec` entry, `21 ≤ 32` elements.
-/

@[expose] public section

namespace ProverAsm.Witness.SortPcs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Witness.TranscriptTier XmssAsm.Witness
open ProverAsm.Runtime.Witness (trivialRuntime trivial_inv)
open LeanVM.Protocol.KeccakHash

set_option maxRecDepth 100000

/-- The stack. -/
abbrev S : Nat := 65536

/-- RSP at entry, 8 above a multiple of 16. -/
abbrev rspN : Nat := 0x6FFFFFF8

/-- The `usize` slice, its ancestor pivot, the `(usize, F192)` slice, its ancestor pivot. -/
abbrev vU : Nat := 0x10000000
abbrev aU : Nat := 0x10001000
abbrev vE : Nat := 0x10002000
abbrev aE : Nat := 0x10003000

/-- The `21` elements. -/
abbrev xsU : List Nat := List.replicate 21 0
abbrev xsE : List (Nat × LeanVM.Parameters.E) := List.replicate 21 (0, 0)

/-- Every label at `0x1800`; runtime symbol `i`'s GOT slot at `0x2000 + 8 i`. -/
instance labelsS : Kraken.Labels :=
  ⟨fun l ↦ some (if l ∈ gotLabels then Int64.ofNat (0x2000 + 8 * gotLabels.idxOf l) else 0x1800)⟩

/-- The GOT slots' segments: each holds `0x1800`. -/
def gotSegs : List (BitVec 64 × List UInt8) :=
  (List.range 13).map fun i ↦ (BitVec.ofNat 64 (0x2000 + 8 * i), wordBytes 0x1800)

/-- The segments: the stack and the return address, the two slices and their ancestor pivots, the GOT slots. -/
def segs : List (BitVec 64 × List UInt8) :=
  [ (BitVec.ofNat 64 (rspN - S), List.replicate (S + 8) 0),
    (BitVec.ofNat 64 vU, List.replicate (8 * 21) 0), (BitVec.ofNat 64 aU, List.replicate 8 0),
    (BitVec.ofNat 64 vE, List.replicate (32 * 21) 0), (BitVec.ofNat 64 aE, List.replicate 32 0) ] ++ gotSegs

theorem segs_ok : segsOk (segs.map fun s ↦ (s.1.toNat, s.2.length)) = true := by
  simp only [segs, gotSegs, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.length_replicate, NativeRustc.length_wordBytes]
  decide +kernel

/-- The memory. Irreducible: `holds` is the one place that opens it. -/
@[irreducible] def dm : DataMem := storeAll ∅ segs

theorem holds {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ segs) : HoldsAt dm a bs := by
  unfold dm
  exact holdsAt_storeAll ∅ segs segs_ok _ h

/-- The runtime owns nothing; no block is live. -/
def σ0 : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- An entry state on `dm`: RSP `rspN`, the arguments in RDI, RSI, RDX, RCX. -/
def mk (rdi rsi rdx rcx : Nat) : MachineData where
  regs := { rsp := UInt64.ofNat rspN, rdi := UInt64.ofNat rdi, rsi := UInt64.ofNat rsi,
            rdx := UInt64.ofNat rdx, rcx := UInt64.ofNat rcx }
  dmem := dm

theorem mk_rsp (a b c e : Nat) : rspOf (mk a b c e) = BitVec.ofNat 64 rspN := rfl

/-! ## The runtime -/

theorem gotAddr_eqS {l : Label} (hl : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * runtimeSyms.idxOf l) :=
  (by decide +kernel : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * runtimeSyms.idxOf l)) l hl

theorem gotAddrS {l : Label} (hl : l ∈ runtimeSyms) :
    ∃ i < 13, gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * i) :=
  ⟨runtimeSyms.idxOf l, List.idxOf_lt_length_of_mem hl, gotAddr_eqS hl⟩

theorem toNat_slot {i : Nat} (hi : i < 13) : (BitVec.ofNat 64 (0x2000 + 8 * i)).toNat = 0x2000 + 8 * i :=
  Nat.mod_eq_of_lt (by omega)

/-- A GOT slot is below `0x2068`. -/
theorem gotIn {l : Label} (hl : l ∈ runtimeSyms) : (gotAddr l).toNat + 8 ≤ 0x2068 ∧ 0x2000 ≤ (gotAddr l).toNat := by
  obtain ⟨i, hi, he⟩ := gotAddrS hl
  rw [he, toNat_slot hi]
  omega

/-- **The runtime's GOT slots**: each its own 8 bytes, holding its function's address. -/
theorem gotSlotsS : GotSlots σ0 dm := by
  refine ⟨fun l hl ↦ ⟨?_, ?_, fun _ _ h ↦ h⟩, fun _ hb ↦ by simp [σ0] at hb,
    gotPairwise_of (base := 0x2000) fun l hl ↦ by
      rw [gotAddr_eqS hl]
      exact toNat_slot (List.idxOf_lt_length_of_mem hl)⟩
  · obtain ⟨i, hi, he⟩ := gotAddrS hl
    have hv : (Kraken.Labels.label! l).toBitVec.toNat = 0x1800 :=
      (by decide +kernel : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0x1800) l hl
    rw [hv, he]
    exact wordAt8 (w := 0x1800) (holds (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  · obtain ⟨i, hi, he⟩ := gotAddrS hl
    rw [he]
    unfold NoWrap
    rw [toNat_slot hi]
    omega

/-- **A call into the runtime** from any entry state on `dm`. -/
theorem rtPre {a b c e : Nat} : RtPre trivialRuntime S σ0 (mk a b c e) := by
  have hstack : HoldsAt dm (BitVec.ofNat 64 (rspN - S)) (List.replicate (S + 8) 0) := holds (by simp [segs])
  refine ⟨⟨by rw [mk_rsp]; decide, by rw [mk_rsp]; decide, ?_⟩, trivial_inv,
    ⟨fun _ hb ↦ by simp [σ0] at hb, List.Pairwise.nil, fun _ hb ↦ by simp [σ0] at hb⟩, fun _ _ h ↦ h, gotSlotsS,
    fun l hl i hi h ↦ ?_⟩
  · rw [mk_rsp, show BitVec.ofNat 64 rspN - BitVec.ofNat 64 S = BitVec.ofNat 64 (rspN - S) by decide]
    exact mapped_of hstack (by simp)
  · have := gotIn hl
    simp only [scratchRet, InRange, mk_rsp, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, rspN, S] at h
    omega

/-- Regions between `0x10000000` and `0x20000000`, pairwise apart, are `Regions`. -/
theorem regions {a b c e : Nat} (rs : List (BitVec 64 × Nat))
    (hin : ∀ r ∈ rs, 0x10000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20000000)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : Regions σ0 (mk a b c e) S rs := by
  refine ⟨fun r hr ↦ ⟨⟨?_, ?_⟩, fun _ _ h ↦ h, fun l hl i hi h ↦ ?_⟩, hp⟩ <;> have := hin r hr
  · unfold NoWrap; omega
  · rw [mk_rsp]
    unfold Apart
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, rspN, S]
    omega
  · have := gotIn hl
    simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega

/-! ## The elements -/

/-- `k` zero bytes inside a segment of zeros. -/
theorem zeros_at {a b : BitVec 64} {N j k : Nat} (h : HoldsAt dm a (List.replicate N 0)) (hjk : j + k ≤ N)
    (hb : b = off a j) : BytesAt dm b (List.replicate k 0) := fun i hi ↦ by
  simp only [List.length_replicate] at hi
  have := h (j + i) (by simp only [List.length_replicate]; omega)
  simp only [List.getElem_replicate] at this ⊢
  rw [hb, ← this, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem wordBytes_zero : wordBytes (0 : Nat).toUInt64 = List.replicate 8 0 := by decide

theorem toBytes_zero : (0 : LeanVM.Parameters.E).toBytes = List.replicate 24 0 := by decide

/-- The `usize`s at `vU`. -/
theorem elemsU : ElemsAt UsizeAt 8 dm (BitVec.ofNat 64 vU) xsU := fun i hi ↦ by
  simp only [List.length_replicate] at hi
  simp only [List.getElem_replicate]
  have h := holds (a := BitVec.ofNat 64 vU) (bs := List.replicate (8 * 21) 0) (by simp [segs])
  exact ⟨by decide, wordBytes_zero ▸ zeros_at h (by omega) rfl⟩

/-- The pairs at `vE`. -/
theorem elemsE : ElemsAt UsizeEAt 32 dm (BitVec.ofNat 64 vE) xsE := fun i hi ↦ by
  simp only [List.length_replicate] at hi
  simp only [List.getElem_replicate]
  have h := holds (a := BitVec.ofNat 64 vE) (bs := List.replicate (32 * 21) 0) (by simp [segs])
  exact ⟨⟨by decide, wordBytes_zero ▸ zeros_at h (by omega) rfl⟩,
    toBytes_zero ▸ zeros_at h (j := 32 * i + 8) (by omega) (by simp only [off, ← BitVec.ofNat_add, Nat.add_assoc])⟩

/-- The ancestor pivots. -/
theorem ancU : UsizeAt dm (BitVec.ofNat 64 aU) 0 :=
  ⟨by decide, wordBytes_zero ▸
    zeros_at (holds (a := BitVec.ofNat 64 aU) (bs := List.replicate 8 0) (by simp [segs])) (j := 0) (by omega)
      (by simp [off])⟩

theorem ancE : UsizeEAt dm (BitVec.ofNat 64 aE) (0, 0) := by
  have h := holds (a := BitVec.ofNat 64 aE) (bs := List.replicate 32 0) (by simp [segs])
  exact ⟨⟨by decide, wordBytes_zero ▸ zeros_at h (j := 0) (by omega) (by simp [off])⟩,
    toBytes_zero ▸ zeros_at h (j := 8) (by omega) rfl⟩

/-! ## The preconditions -/

/-- **`ipnsort<usize>`'s precondition holds**: `21` `usize`s. -/
theorem ipnsortUsize_pre : SortPre trivialRuntime S σ0 UsizeAt 8 21 xsU (mk vU 21 0 0) :=
  ⟨rtPre, elemsU, rfl, by decide, by decide, by decide,
    regions _ (by decide) (List.pairwise_singleton _ _), rfl, by rw [mk_rsp]; decide⟩

/-- **`ipnsort<(usize, F192)>`'s precondition holds**: `21` pairs. -/
theorem ipnsortUsizeE_pre : SortPre trivialRuntime S σ0 UsizeEAt 32 21 xsE (mk vE 21 0 0) :=
  ⟨rtPre, elemsE, rfl, by decide, by decide, by decide,
    regions _ (by decide) (List.pairwise_singleton _ _), rfl, by rw [mk_rsp]; decide⟩

/-- **`quicksort<usize>`'s precondition holds**: `21` `usize`s, the ancestor pivot at `aU`, the limit `126`. -/
theorem quicksortUsize_pre : QuicksortPre trivialRuntime S σ0 UsizeAt 8 (· ≤ ·) 127 xsU (mk vU 21 aU 126) :=
  ⟨⟨rtPre, elemsU, rfl, by decide, by decide, by decide,
      regions _ (by decide) (List.pairwise_singleton _ _), rfl, by rw [mk_rsp]; decide⟩,
    .inr ⟨0, ancU, fun _ _ ↦ Nat.zero_le _⟩,
    fun _ ↦ regions _ (by decide) (by simp only [List.pairwise_cons]; unfold Apart; decide), by decide⟩

/-- **`quicksort<(usize, F192)>`'s precondition holds**: `21` pairs, the ancestor pivot at `aE`, the limit `126`. -/
theorem quicksortUsizeE_pre :
    QuicksortPre trivialRuntime S σ0 UsizeEAt 32 (fun x y ↦ x.1 ≤ y.1) 127 xsE (mk vE 21 aE 126) :=
  ⟨⟨rtPre, elemsE, rfl, by decide, by decide, by decide,
      regions _ (by decide) (List.pairwise_singleton _ _), rfl, by rw [mk_rsp]; decide⟩,
    .inr ⟨(0, 0), ancE, fun _ _ ↦ Nat.zero_le _⟩,
    fun _ ↦ regions _ (by decide) (by simp only [List.pairwise_cons]; unfold Apart; decide), by decide⟩

/-- **`median3_rec<usize>`'s precondition holds**: runs of `7` at the `usize`s `0`, `7` and `14`. -/
theorem median3Usize_pre :
    Median3Pre trivialRuntime S σ0 UsizeAt 8 xsU (BitVec.ofNat 64 vU) (mk vU (vU + 56) (vU + 112) 7) :=
  ⟨rtPre, elemsU, by decide, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨7, by decide, by decide⟩
      · exact ⟨14, by decide, by decide⟩,
    by decide, regions _ (by decide) (List.pairwise_singleton _ _), rfl⟩

/-- **`median3_rec<(usize, F192)>`'s precondition holds**: runs of `7` at the pairs `0`, `7` and `14`. -/
theorem median3UsizeE_pre :
    Median3Pre trivialRuntime S σ0 UsizeEAt 32 xsE (BitVec.ofNat 64 vE) (mk vE (vE + 224) (vE + 448) 7) :=
  ⟨rtPre, elemsE, by decide, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨7, by decide, by decide⟩
      · exact ⟨14, by decide, by decide⟩,
    by decide, regions _ (by decide) (List.pairwise_singleton _ _), rfl⟩

/-- **`small_sort_general<(usize, F192)>`'s precondition holds**: `21` pairs, at most `32`. -/
theorem smallSortUsizeE_pre :
    SortPre trivialRuntime S σ0 UsizeEAt 32 0 xsE (mk vE 21 0 0) ∧ xsE.length ≤ 32 :=
  ⟨⟨rtPre, elemsE, rfl, by decide, by decide, by decide,
      regions _ (by decide) (List.pairwise_singleton _ _), rfl, by rw [mk_rsp]; decide⟩, by decide⟩

end ProverAsm.Witness.SortPcs

end
