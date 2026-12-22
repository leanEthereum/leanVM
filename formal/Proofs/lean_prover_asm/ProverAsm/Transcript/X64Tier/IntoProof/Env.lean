module

public import ProverAsm.Transcript.X64Tier.IntoProof.Facts

/-!
# `into_proof`: the cuts' regions against the entry's layout

Every cut's regions 0 to 3 are the frame (base ghost 17), `ps` (ghost 4), `out` (ghost 5) and
`free`'s slot (ghost 18). At a cut (`At2`), ghost 17 is RSP at the entry less 80 and ghosts 4 and 5
are RSI and RDI there (`Fixed`). Their bytes are the function's own memory (`Ours`), not the outer
memory (`not_out_ours`); the slot's are neither (`Ctx.got_not_src`). A region whose bytes are a
source (`OwnSrc`) or in the state's blocks is apart from them (`apart_by`).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Two ranges every byte of one of which has `X` and none of the other: apart. -/
theorem apart_by (X : BitVec 64 → Prop) {b c : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h1 : ∀ i < n, X (b + BitVec.ofNat 64 i))
    (h2 : ∀ j < m, ¬X (c + BitVec.ofNat 64 j)) : Apart b n c m := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨ha1, ha2⟩, ha3, ha4⟩ := common_of_not_apart hn hm hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha1 ha2
  obtain ⟨j, hj, hj'⟩ := addr_of_range ha3 ha4
  exact h2 j hj (hj' ▸ h1 i hi)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- The frame's 88 bytes, from RSP at the entry less 80, are the function's own. -/
theorem Ctx.ours_frame {i : Nat} (hi : i < 88) :
    Ours S m0 (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i) := by
  have hn : intoProofStack S = 80 + S := by unfold intoProofStack; omega
  obtain ⟨h1, h2, -⟩ := hc.stack
  have hnw := hc.stackNw
  unfold NoWrap at hnw
  refine .inl ?_
  rw [inRange_iff hnw]
  have e1 : (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)).toNat =
      (rspOf m0).toNat - intoProofStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : intoProofStack S < 2 ^ 64)]
    omega
  have e2 : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 80 + i := by
    have : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [toNat_add_ofNat _ _ (by omega), this]
  rw [e1, e2]
  omega

omit [Kraken.Labels] hc in
theorem ours_ps {i : Nat} (hi : i < psSize) : Ours S m0 (reg m0 .rsi + BitVec.ofNat 64 i) :=
  .inr (.inr (inRange_self_add _ hi (by unfold psSize at hi; omega)))

omit [Kraken.Labels] hc in
theorem ours_out {i : Nat} (hi : i < vecSize) : Ours S m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
  .inr (.inl (inRange_self_add _ hi (by unfold vecSize at hi; omega)))

/-- The function's own memory is not the outer memory. -/
theorem Ctx.not_out_ours {p : BitVec 64} (hp : Ours S m0 p) (hp' : ¬InRange
    (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) S p) : ¬Out S σ0 h m0 p := by
  rintro (h1 | h1 | h1)
  · exact hc.ours_not_own hp h1
  · exact hp' h1
  · exact hc.ours_not_blocks hp h1

/-- `free`'s slot is not a source, nor a block's. -/
theorem Ctx.got_not_src {freed : List Region} (hf : ∀ r ∈ freed, r ∈ h.blocks) {i : Nat}
    (hi : i < 8) : ¬OwnSrc σ0 h m0 freed (gotAddr freeSym + BitVec.ofNat 64 i) ∧
      ¬InRegions h.blocks (gotAddr freeSym + BitVec.ofNat 64 i) := by
  obtain ⟨hb, hnw, hst, har⟩ := hc.got.1 freeSym (List.mem_singleton_self _)
  have hin : InRange (gotAddr freeSym) 8 (gotAddr freeSym + BitVec.ofNat 64 i) :=
    inRange_self_add _ hi (by omega)
  have hnb : ¬InRegions h.blocks (gotAddr freeSym + BitVec.ofNat 64 i) := fun ⟨r, hr, h2⟩ =>
    apart_not_both hnw (hc.blockNw hr) (har r (by simp [hr])) hin h2
  refine ⟨?_, hnb⟩
  rintro (h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩)
  · exact hc.gotOwn _ ⟨_, List.mem_singleton_self _, hin⟩ h1
  · have := hc.got.mapped (List.mem_singleton_self _) i hi
    unfold Unm at h1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this
  · exact hnb ⟨r, by simp [PsHeap.blocks, hr], h1⟩
  · exact hnb ⟨r, hf r hr, h1⟩

/-- `free`'s slot is not the outer memory. -/
theorem Ctx.got_not_out {i : Nat} (hi : i < 8) : ¬Out S σ0 h m0 (gotAddr freeSym + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, hst, -⟩ := hc.got.1 freeSym (List.mem_singleton_self _)
  have hin : InRange (gotAddr freeSym) 8 (gotAddr freeSym + BitVec.ofNat 64 i) :=
    inRange_self_add _ hi (by omega)
  obtain ⟨hns, hnb⟩ := hc.got_not_src (freed := []) (by simp) hi
  have hn : intoProofStack S = 80 + S := by unfold intoProofStack; omega
  rintro (h1 | h1 | h1)
  · exact hns (.inl h1)
  · have hsn := hc.stackNw
    refine apart_not_both hnw hsn hst hin ?_
    unfold NoWrap at hsn
    rw [inRange_iff hsn]
    rw [inRange_iff (by omega)] at h1
    omega
  · exact hnb h1

/-- The bytes of a block of the state are no byte of the function's own memory. -/
theorem Ctx.block_not_ours {b : Region} (hb : b ∈ h.blocks) {i : Nat} (hi : i < b.2) :
    ¬Ours S m0 (b.1 + BitVec.ofNat 64 i) := fun ho =>
  hc.ours_not_blocks ho ⟨b, hb, inRange_self_add _ hi (by have := hc.blockNw hb; unfold NoWrap at this; omega)⟩

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
