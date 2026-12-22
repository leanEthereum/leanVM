module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Witness.TranscriptTier

/-!
# `MerkleBuilder::new`'s precondition can hold

Check of `formal-statements`' section 3 on `ProverAsm.Contract.Commit.Merkle.NewPre`: on the transcript
witness's memory and labels (`ProverAsm.Witness.TranscriptTier`: a stack of 4096 bytes below RSP `0x6FFFFFF8`,
`keccak_f`'s round constants at `0x1000`, every GOT slot at `0x1528`, a runtime that owns nothing), the entry
state `mN` of `new(1, 1, 1, 1)`, its result in the stack's lowest 328 bytes, meets `NewPre` with a stack of
16 bytes (`new_pre`).
-/

@[expose] public section

namespace ProverAsm.Witness.Merkle

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Witness.TranscriptTier XmssAsm.Witness
open ProverAsm.Runtime.Witness (trivialRuntime)

set_option maxRecDepth 100000

/-- The result's address: the stack's lowest byte, `4096` below RSP. -/
abbrev resA : Nat := rsp0 - stackBytes

/-- `new(1, 1, 1, 1)`'s entry: the result at RDI. -/
def mN : MachineData :=
  { regs := { rsp := 0x6FFFFFF8, rdi := UInt64.ofNat resA, rsi := 1, rdx := 1, rcx := 1, r8 := 1 }, dmem := dm }

theorem mN_rsp : rspOf mN = 0x6FFFFFF8#64 := rfl
theorem mN_rdi : reg mN .rdi = BitVec.ofNat 64 resA := rfl

/-- The `n` bytes from `a`, above the GOT slots at `0x1528` and not wrapping around, hold none of them. -/
theorem gotApart_above {a : BitVec 64} {n : Nat} (h1 : 0x1530 ≤ a.toNat) (h2 : a.toNat + n ≤ 2 ^ 64) :
    GotApart a n := by
  intro l _ i hi hr
  rw [show gotAddr l = 0x1528#64 from rfl] at hr
  simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hr
  omega

/-- **`new(1, 1, 1, 1)`'s precondition holds.** -/
theorem new_pre : NewPre trivialRuntime 16 σ1 1 1 1 1 mN := by
  refine ⟨rtPre _ rfl rfl (by decide), rfl, by rw [mN_rsp]; rfl, ?_, ?_, ⟨fun r hr => ?_, ?_⟩,
    rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩
  · rw [mN_rdi]
    exact mapped_of (holdsIdx 0 rfl) (by simp [builderBytes, stackBytes])
  · intro t ht
    simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht
    subst ht
    have ha : (label ProverAsm.Statement.Keccak.rcLabel).toBitVec = 0x1000#64 := by decide +kernel
    have hh : HoldsAt dm 0x1000#64 ProverAsm.Statement.Keccak.rcBytes := holdsIdx 2 rfl
    refine ⟨ha ▸ hh, ⟨ha ▸ mapped_of hh (Nat.le_refl _), ?_, ?_⟩, by rw [ha]; decide⟩
    · rw [ha]
      unfold NoWrap
      decide
    · rw [ha, stackOf, mN_rsp]
      unfold Apart
      decide
  · have ha : (label ProverAsm.Statement.Keccak.rcLabel).toBitVec = 0x1000#64 := by decide +kernel
    simp only [tableRegions, ProverAsm.Statement.Keccak.keccakFTables, List.map_cons, List.map_nil, ha,
      mN_rdi, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨⟨?_, ?_⟩, fun _ _ h => h, gotApart_above (by decide) (by decide)⟩
      · unfold NoWrap; decide
      · rw [mN_rsp]; unfold Apart; decide
    · refine ⟨⟨?_, ?_⟩, fun _ _ h => h, ?_⟩
      · unfold NoWrap; decide
      · rw [mN_rsp]; unfold Apart; decide
      · intro l _ i hi hr
        rw [show gotAddr l = 0x1528#64 from rfl] at hr
        have hl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide
        simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hl] at hr
        omega
  · have ha : (label ProverAsm.Statement.Keccak.rcLabel).toBitVec = 0x1000#64 := by decide +kernel
    simp only [tableRegions, ProverAsm.Statement.Keccak.keccakFTables, List.map_cons, List.map_nil, ha, mN_rdi]
    unfold Apart
    decide

end ProverAsm.Witness.Merkle

end
