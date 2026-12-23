module

public import ProverAsm.Commit.X64.Ood.Store
public import ProverAsm.Keccak.X64.HashMany.TlOut

/-!
# The point's `Vec<F192>` as bytes

`sample_vec` leaves the challenges in a `Vec<F192>` stated limb by limb (`VecEAt`, `F192At`); `mle_eval_par` takes
the point as bytes (`BytesAt` of `E.toBytes`) and `OodPost` states the claim's point as `VecAt` and `BytesAt`.
`vecEAt_bytes` turns the one into the others.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters

@[expose] public section

/-- A word's 8 little-endian bytes, as `leBytes` and as `wordBytes`. -/
theorem leBytes_lane (w : UInt64) : ProverAsm.Statement.leBytes 8 w.toNat = LeanVM.Protocol.KeccakHash.wordBytes w := by
  apply List.ext_getElem (by simp [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes])
  intro i h1 h2
  simp only [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map,
    List.getElem_range]
  simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range] at h1
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [this, Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  omega

/-- A word stated by `NatAt` is a `usize`. -/
theorem usizeAt_of_natAt {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat}
    (h : ProverAsm.Statement.NatAt R d a 8 v) : UsizeAt d a v := by
  have hv : v < 2 ^ 64 := h.1
  refine ⟨hv, ?_⟩
  have := h.2.1
  rwa [show v = v.toUInt64.toNat from (UInt64.toNat_ofNat_of_lt' hv).symm, leBytes_lane] at this

/-- An `F192` stated limb by limb is its 24 bytes. -/
theorem F192At.bytes {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : E}
    (h : ProverAsm.Statement.F192At R d a x) : BytesAt d a x.toBytes := by
  obtain ⟨h0, h1, h2⟩ := h
  have hk : ∀ {b : BitVec 64} {y : K}, ProverAsm.Statement.KAt R d b y → BytesAt d b y.toBytes := fun hy => by
    have := (usizeAt_of_natAt hy).2
    rw [Nat.toUInt64_eq, UInt64.ofNat_toNat] at this
    exact this
  have e0 := hk h0
  have e1 := hk h1
  have e2 := hk h2
  have hl : ∀ y : K, y.toBytes.length = 8 := fun y => by
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  refine ProverAsm.Transcript.X64Tier.BytesAt.append (ProverAsm.Transcript.X64Tier.BytesAt.append e0 ?_) ?_
  · rw [hl]; exact e1
  · rw [List.length_append, hl, hl, show (8 + 8 : Nat) = 16 from rfl]; exact e2

/-- **A `Vec<F192>` stated element by element**: its header as `usize`s, the buffer nonzero, 8-byte aligned and not
wrapping around, holding the elements' bytes. -/
theorem vecEAt_bytes {d : DataMem} {a : BitVec 64} {xs : List E}
    (h : ProverAsm.Statement.VecEAt (fun _ ↦ True) d a xs) :
    ∃ cap ptr, UsizeAt d a cap ∧ UsizeAt d (off a 8) ptr ∧ UsizeAt d (off a 16) xs.length ∧ xs.length ≤ cap ∧
      cap < 2 ^ 63 ∧ ptr ≠ 0 ∧ ptr % 8 = 0 ∧ ptr + 24 * xs.length ≤ 2 ^ 64 ∧
      BytesAt d (BitVec.ofNat 64 ptr) (xs.flatMap E.toBytes) := by
  obtain ⟨cap, ptr, hc, hp, hl, hle, h63, hp0, hpa, hnw, hel⟩ := h
  refine ⟨cap, ptr, usizeAt_of_natAt hc, usizeAt_of_natAt hp, usizeAt_of_natAt hl, hle, h63, hp0, hpa, hnw,
    ProverAsm.Keccak.X64.HashMany.bytesAt_flatMap (c := 24) (fun x => by
      simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]) xs _ fun j hj => ?_⟩
  have := F192At.bytes (hel j hj)
  rwa [BitVec.ofNat_add] at this

end

end ProverAsm.Commit.X64.Ood
