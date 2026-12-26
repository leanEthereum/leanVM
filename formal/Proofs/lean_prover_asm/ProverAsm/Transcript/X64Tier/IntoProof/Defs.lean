module

public import ProverAsm.Transcript.X64Tier.IntoProof.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `into_proof`: the invariants of its cuts

`Out` is the function's outer memory: the runtime's memory at the entry, the callees' scratch stack
below the frame, and the state's blocks. `HeapAt freed d a bytes σ' hp`: the runtime is at `σ'` in
`d`, its live blocks mapped and its GOT slots in place, owning only what it owned, what was unmapped, the proof's old block and
the blocks freed so far (`freed`), and only those may be unmapped (`keep`); the `Vec<u8>` at `a` holds `bytes` in the block `hp`, which is
the old one or one handed out of those bytes (`origin`); the live blocks are the entry's but the
proof's old one and `freed`, and `hp`'s.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-! ## Words -/

/-- Little-endian bytes as a sum. -/
theorem natOfBytes_range (f : Nat → UInt8) (n : Nat) :
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, natOfBytes_append_single, ih,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, List.length_map,
      List.length_range, Nat.mul_comm (256 ^ n)]

/-- An 8-byte load is the word there. -/
theorem load_toNat [Kraken.Labels] (env : Env) (r off : Nat) :
    (env.load r off 8).toNat = wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8 := by
  unfold Env.load wordOf
  have hlt := ofBytes_nonneg_lt ((List.range 8).map fun i ↦
    (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0)
  rw [ofBytes_natCast] at hlt ⊢
  simp only [List.length_map, List.length_range] at hlt
  rw [BitVec.toNat_ofInt, Int.toNat_emod (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  rw [Nat.mod_eq_of_lt (by omega), natOfBytes_range]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-! ## The invariants -/

section
variable (rt : Runtime) (S : Nat) (σ0 : RtState) (h : PsHeap) (m0 : MachineData)

/-- The function's outer memory: the runtime's at the entry, the callees' scratch stack below the
frame, the state's blocks. -/
def Out (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) S a ∨ InRegions h.blocks a

/-- The heap part of every cut: the outer memory and what was not data memory. -/
def Hp : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a => Out S σ0 h m0 a ∨ Unm m0 a

/-- The runtime's memory after a call that may give back a block of the state: its memory at the
entry and the state's blocks, where the runtime may have unmapped its own pages. -/
def RtR : BitVec 64 → Prop := fun p => σ0.own p ∨ InRegions h.blocks p

/-- Where the runtime's memory and the proof's new blocks come from: the runtime's memory at the
entry, what was not data memory, the proof's old block, the blocks freed. -/
def OwnSrc (freed : List Region) (p : BitVec 64) : Prop :=
  σ0.own p ∨ Unm m0 p ∨ InRegions (h.proof.block 1) p ∨ InRegions freed p

/-- **The heap**: the runtime at `σ'` in `d`, its GOT slots in place, its threads the entry's, the
`Vec<u8>` at `a` holding `bytes` in `hp`. -/
structure HeapAt [Kraken.Labels] (freed : List Region) (d : DataMem) (a : BitVec 64)
    (bytes : List UInt8) (σ' : RtState) (hp : VecHdr) : Prop where
  inv : rt.Inv σ' d
  apart : LiveApart σ' d
  got : GotSlots σ' d
  threads : SameThreads σ0 σ'
  own : ∀ p, σ'.own p → OwnSrc σ0 h m0 freed p
  keep : KeptOff (OwnSrc σ0 h m0 freed) m0.dmem d
  vec : BytesVecAt σ' d a hp bytes
  swap : LiveSwap σ0 σ' (h.proof.block 1 ++ freed) (hp.block 1)
  origin : ∀ b ∈ hp.block 1, ∀ i < b.2, OwnSrc σ0 h m0 [] (b.1 + BitVec.ofNat 64 i)

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
