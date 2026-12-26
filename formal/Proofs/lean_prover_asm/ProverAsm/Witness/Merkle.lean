module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Witness.TranscriptTier

/-!
# `MerkleBuilder::new`'s precondition can hold

Check of `formal-statements`' section 3 on `ProverAsm.Contract.Commit.Merkle.NewPre`, at the stack `new`'s proof
needs (`newS`: its frame of 608 bytes and a runtime stack of 8 KiB, more than `keccak_f`'s 280), on one memory
`dmN` of disjoint segments (`segsN`): the stack and the return address below RSP `0x6FFFFFF8`, the result's 328
bytes at `0x10000000` below the stack, `keccak_f`'s round constants at `0x1000`, and each runtime GOT slot in its
own 8 bytes from `0x2000` (`labelsN`), holding its function's address `0x1800`. The runtime owns nothing and no
block is live. `new_pre`: the entry state `mN` of `new(1, 1, 1, 1)` meets `NewPre`.
-/

@[expose] public section

namespace ProverAsm.Witness.Merkle

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Witness.TranscriptTier XmssAsm.Witness
open ProverAsm.Runtime.Witness (trivialRuntime trivial_inv)
open LeanVM.Protocol.KeccakHash

set_option maxRecDepth 100000

/-- The stack `new` runs on: its frame (608 bytes) and a runtime stack of 8 KiB. -/
abbrev newS : Nat := 608 + 8192

/-- RSP at entry, 8 above a multiple of 16. -/
abbrev rspN : Nat := 0x6FFFFFF8

/-- The result's address, below the stack. -/
abbrev resN : Nat := 0x10000000

/-- The round constants at `0x1000`, every other label at `0x1800`; runtime symbol `i`'s GOT slot at
`0x2000 + 8 i`. -/
instance labelsN : Kraken.Labels :=
  ⟨fun l ↦ some (if l ∈ gotLabels then Int64.ofNat (0x2000 + 8 * gotLabels.idxOf l)
    else if l = ProverAsm.Statement.Keccak.rcLabel then 0x1000 else 0x1800)⟩

/-- The GOT slots' segments: each holds `0x1800`. -/
def gotSegs : List (BitVec 64 × List UInt8) :=
  (List.range 13).map fun i ↦ (BitVec.ofNat 64 (0x2000 + 8 * i), wordBytes 0x1800)

/-- The segments: the stack and the return address, the result, the round constants, the GOT slots. -/
def segsN : List (BitVec 64 × List UInt8) :=
  [ (BitVec.ofNat 64 (rspN - newS), List.replicate newS 0),
    (BitVec.ofNat 64 rspN, wordBytes 0x12345678),
    (BitVec.ofNat 64 resN, List.replicate builderBytes 0),
    (0x1000#64, ProverAsm.Statement.Keccak.rcBytes) ] ++ gotSegs

theorem segsN_ok : segsOk (segsN.map fun s ↦ (s.1.toNat, s.2.length)) = true := by decide +kernel

/-- The memory. Irreducible: `holdsN` is the one place that opens it. -/
@[irreducible] def dmN : DataMem := storeAll ∅ segsN

theorem holdsN {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ segsN) : HoldsAt dmN a bs := by
  unfold dmN
  exact holdsAt_storeAll ∅ segsN segsN_ok _ h

/-- `new(1, 1, 1, 1)`'s entry: the result at RDI. -/
def mN : MachineData :=
  { regs := { rsp := UInt64.ofNat rspN, rdi := UInt64.ofNat resN, rsi := 1, rdx := 1, rcx := 1, r8 := 1 },
    dmem := dmN }

theorem mN_rsp : rspOf mN = BitVec.ofNat 64 rspN := rfl
theorem mN_rdi : reg mN .rdi = BitVec.ofNat 64 resN := rfl

theorem rcAddrN : (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec = 0x1000#64 := by decide +kernel

theorem gotAddr_eqN {l : Label} (hl : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * runtimeSyms.idxOf l) :=
  (by decide +kernel : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * runtimeSyms.idxOf l)) l hl

/-- Runtime symbol `l`'s slot: `0x2000` plus 8 times its index. -/
theorem gotAddrN {l : Label} (hl : l ∈ runtimeSyms) :
    ∃ i < 13, gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * i) :=
  ⟨runtimeSyms.idxOf l, List.idxOf_lt_length_of_mem hl, gotAddr_eqN hl⟩

theorem toNat_slot {i : Nat} (hi : i < 13) : (BitVec.ofNat 64 (0x2000 + 8 * i)).toNat = 0x2000 + 8 * i :=
  Nat.mod_eq_of_lt (by omega)

/-- **The runtime's GOT slots**: each its own 8 bytes, holding its function's address. -/
theorem gotSlotsN : GotSlots ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ dmN := by
  refine ⟨fun l hl ↦ ⟨?_, ?_, fun _ _ h ↦ h⟩, fun _ hb ↦ by simp at hb,
    gotPairwise_of (base := 0x2000) fun l hl ↦ by
      rw [gotAddr_eqN hl]
      exact toNat_slot (List.idxOf_lt_length_of_mem hl)⟩
  · obtain ⟨i, hi, he⟩ := gotAddrN hl
    have hv : (Kraken.Labels.label! l).toBitVec.toNat = 0x1800 :=
      (by decide +kernel : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0x1800) l hl
    rw [hv, he]
    exact wordAt8 (w := 0x1800) (holdsN (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  · obtain ⟨i, hi, he⟩ := gotAddrN hl
    rw [he]
    unfold NoWrap
    rw [toNat_slot hi]
    omega

/-- **`new(1, 1, 1, 1)`'s precondition holds**, at the stack `newS`. -/
theorem new_pre : NewPre trivialRuntime newS ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ 1 1 1 1 mN := by
  have hstack : HoldsAt dmN (BitVec.ofNat 64 (rspN - newS)) (List.replicate newS 0) := holdsN (by simp [segsN])
  have hret : HoldsAt dmN (BitVec.ofNat 64 rspN) (wordBytes 0x12345678) := holdsN (by simp [segsN])
  have hres : HoldsAt dmN (BitVec.ofNat 64 resN) (List.replicate builderBytes 0) := holdsN (by simp [segsN])
  have hrc : HoldsAt dmN 0x1000#64 ProverAsm.Statement.Keccak.rcBytes := holdsN (by simp [segsN])
  have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide
  -- a GOT slot is off the stack and apart from a region below `0x2068` or above it
  have hgot : ∀ l ∈ runtimeSyms, (gotAddr l).toNat + 8 ≤ 0x2068 ∧ 0x2000 ≤ (gotAddr l).toNat := fun l hl ↦ by
    obtain ⟨i, hi, he⟩ := gotAddrN hl
    rw [he, toNat_slot hi]
    omega
  have gapart : ∀ (a : BitVec 64) (n : Nat), (0x2068 ≤ a.toNat ∨ a.toNat + n ≤ 0x2000) → a.toNat + n ≤ 2 ^ 64 →
      GotApart a n := fun a n h hn l hl i hi hr ↦ by
    have := hgot l hl
    simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hr
    omega
  refine ⟨⟨⟨by rw [mN_rsp]; decide, by rw [mN_rsp]; decide, fun i hi ↦ ?_⟩, trivial_inv,
      ⟨fun _ hb ↦ by simp at hb, List.Pairwise.nil, fun _ hb ↦ by simp at hb⟩, fun _ _ h ↦ h, gotSlotsN,
      fun l hl i hi h ↦ ?_⟩,
    rfl, by rw [mN_rsp]; rfl, by rw [mN_rdi]; exact mapped_of hres (by simp), ?_, ⟨fun r hr ↦ ?_, ?_⟩,
    rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩
  · -- the stack and the return address are data memory
    show (dmN.get? (BitVec.ofNat 64 rspN - BitVec.ofNat 64 newS + BitVec.ofNat 64 i)).isSome
    by_cases h : i < newS
    · rw [show BitVec.ofNat 64 rspN - BitVec.ofNat 64 newS + BitVec.ofNat 64 i =
          BitVec.ofNat 64 (rspN - newS) + BitVec.ofNat 64 i by simp only [rspN, newS] at hi ⊢; bv_omega,
        hstack i (by simpa using h)]
      rfl
    · rw [show BitVec.ofNat 64 rspN - BitVec.ofNat 64 newS + BitVec.ofNat 64 i =
          BitVec.ofNat 64 rspN + BitVec.ofNat 64 (i - newS) by simp only [rspN, newS] at hi h ⊢; bv_omega,
        hret _ (by rw [NativeRustc.length_wordBytes]; omega)]
      rfl
  · have := hgot l hl
    simp only [scratchRet, InRange, mN_rsp, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, rspN, newS] at h
    omega
  · intro t ht
    simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht
    subst ht
    refine ⟨⟨rcAddrN ▸ hrc, by rw [rcAddrN]; decide⟩, rcAddrN ▸ mapped_of hrc (Nat.le_refl _), ?_, ?_⟩
    · rw [rcAddrN, hrcl]; unfold NoWrap; decide
    · rw [rcAddrN, hrcl, stackOf, mN_rsp]; unfold Apart; decide
  · simp only [tableRegions, ProverAsm.Statement.Keccak.keccakFTables, List.map_cons, List.map_nil, rcAddrN,
      mN_rdi, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨by unfold NoWrap; decide, by rw [mN_rsp]; unfold Apart; decide⟩, fun _ _ h ↦ h,
        gapart _ _ (by decide) (by decide)⟩
    · exact ⟨⟨by rw [hrcl]; unfold NoWrap; decide, by rw [hrcl, mN_rsp]; unfold Apart; decide⟩, fun _ _ h ↦ h,
        gapart _ _ (by rw [hrcl]; decide) (by rw [hrcl]; decide)⟩
  · simp only [tableRegions, ProverAsm.Statement.Keccak.keccakFTables, List.map_cons, List.map_nil, rcAddrN,
      mN_rdi, hrcl]
    unfold Apart
    decide

end ProverAsm.Witness.Merkle

end
