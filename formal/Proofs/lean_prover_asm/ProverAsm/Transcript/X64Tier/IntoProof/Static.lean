module

public import ProverAsm.Transcript.X64Tier.IntoProof.Defs
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.X64.GotSlots
public import NativeProver.Transcript.Bytes

/-!
# `into_proof`: what the entry gives

`Ctx` is `into_proof`'s entry: `IntoProofPre` at `m0`. From it, the layout as
`toNat` intervals: the stack (`n = intoProofStack S` bytes below RSP and the return address), `ps`'s
288 bytes and `out`'s 24 are data memory, do not wrap, are not the runtime's, and are apart from
each other and from the state's blocks (`ours_not_src`: no byte of theirs is where the runtime's
memory or the proof's new blocks come from).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Ranges -/

/-- A byte of two apart ranges that do not wrap is a contradiction. -/
theorem apart_not_both {a b p : BitVec 64} {n m : Nat} (hna : NoWrap a n) (hnb : NoWrap b m)
    (hap : Apart a n b m) (h1 : InRange a n p) (h2 : InRange b m p) : False := by
  rw [inRange_iff hna] at h1
  rw [inRange_iff hnb] at h2
  unfold Apart at hap
  omega

/-- A byte of a region of a disjoint list, as a region of the list. -/
theorem Disjoint.noWrap_of_mem {rs : List Region} (hd : Disjoint rs) {r : Region} (hr : r ∈ rs) :
    NoWrap r.1 r.2 := hd.1 r hr

/-- A byte of the regions `rs`, all apart from `(a, n)`, is not in `(a, n)`. -/
theorem not_inRegions_of_apart {rs : List Region} {a p : BitVec 64} {n : Nat} (hna : NoWrap a n)
    (hnw : ∀ r ∈ rs, NoWrap r.1 r.2) (hap : ∀ r ∈ rs, Apart a n r.1 r.2) (h1 : InRange a n p) :
    ¬InRegions rs p := fun ⟨r, hr, h2⟩ => apart_not_both hna (hnw r hr) (hap r hr) h1 h2

/-- The bytes `i < n` of a range that does not wrap are in it. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hnw : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## The entry -/

/-- **`into_proof`'s entry.** -/
def Ctx [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (sponge : Sponge)
    (proof : List UInt8) (O : List (List UInt8)) (h : PsHeap) (m0 : MachineData) : Prop :=
  IntoProofPre rt S σ0 sponge proof O h m0

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

theorem Ctx.df : m0.df = false := hc.1.1

theorem Ctx.rtPre : RtPre rt (intoProofStack S) σ0 m0 := hc.1.2.2.1

theorem Ctx.stack : StackOk m0 (intoProofStack S) := hc.rtPre.1

theorem Ctx.psAt : ProverStateAt σ0 m0.dmem (reg m0 .rsi) sponge proof O h := hc.1.2.2.2.1

theorem Ctx.disj : Disjoint (stackRegion m0 (intoProofStack S) :: (reg m0 .rdi, vecSize) ::
    (reg m0 .rsi, psSize) :: h.blocks) := hc.1.2.2.2.2.1

theorem Ctx.notOwned : NotOwned σ0 [(reg m0 .rsi, psSize), (reg m0 .rdi, vecSize)] :=
  hc.1.2.2.2.2.2.1

theorem Ctx.outMapped : Mapped m0.dmem (reg m0 .rdi) vecSize := hc.2.1

theorem Ctx.liveApart : LiveApart σ0 m0.dmem := hc.rtPre.2.2.1

theorem Ctx.gotSlots : GotSlots σ0 m0.dmem := hc.rtPre.2.2.2.2.1

theorem Ctx.liveMapped : ∀ b ∈ σ0.live, Mapped m0.dmem b.1 b.2 := fun b hb =>
  (hc.liveApart.2.2 b hb).1

/-- The state's blocks are live. -/
theorem Ctx.blocksLive : ∀ b ∈ h.blocks, b ∈ σ0.live := fun b hb => by
  obtain ⟨-, hpv, -, hob, hlen, hsl, -⟩ := hc.psAt
  simp only [PsHeap.blocks, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact (hpv.2.1 b hb).1
  · exact (hob b hb).1
  · obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ((hsl i (hlen ▸ hi) hi).2.1 b hb).1

theorem Ctx.nonNull : ∀ b ∈ h.blocks, b.1 ≠ 0 := fun b hb =>
  (hc.liveApart.2.2 b (hc.blocksLive b hb)).2.2.1

omit [Kraken.Labels] hc in
/-- A `Vec`'s block, of elements of `size > 0` bytes, has bytes. -/
theorem vecBlock_pos {hv : VecHdr} {size : Nat} (hs : 0 < size) {c : Region} (hc : c ∈ hv.block size) :
    0 < c.2 := by
  unfold VecHdr.block at hc
  split at hc
  · cases hc
  · rename_i hne
    rw [List.mem_singleton] at hc
    subst hc
    have : hv.cap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    exact Nat.mul_pos hs (Nat.pos_of_ne_zero this)

omit [Kraken.Labels] hc in
/-- The state's blocks have bytes. -/
theorem blockPos : ∀ b ∈ h.blocks, 0 < b.2 := fun b hb => by
  simp only [PsHeap.blocks, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact vecBlock_pos (by decide) hb
  · exact vecBlock_pos (by decide) hb
  · obtain ⟨v, -, hb⟩ := List.mem_flatMap.mp hb
    exact vecBlock_pos (by decide) hb

/-- **`free`'s GOT slot, as the loader's**, from `RtPre`'s: apart from the stack, the result, the
state and its blocks. -/
theorem Ctx.gotAt_own : GotAt m0 (intoProofStack S)
    ((reg m0 .rdi, vecSize) :: (reg m0 .rsi, psSize) :: h.blocks) [freeSym] ∧
    ∀ l ∈ [freeSym], ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) :=
  hc.rtPre.gotAt (by decide) fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hc.disj.1 _ (by simp), show 0 < vecSize by decide, hc.2.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hc.disj.1 _ (by simp), show 0 < psSize by decide, hc.1.2.2.2.2.2.2⟩
    · exact ⟨hc.disj.1 _ (by simp [hx]), blockPos x hx, hc.gotSlots.2.1 x (hc.blocksLive x hx)⟩

theorem Ctx.got : GotAt m0 (intoProofStack S)
    ((reg m0 .rdi, vecSize) :: (reg m0 .rsi, psSize) :: h.blocks) [freeSym] := hc.gotAt_own.1

theorem Ctx.gotOwn : NotOwned σ0 [(gotAddr freeSym, 8)] := by
  rintro p ⟨r, hr, hin⟩
  rw [List.mem_singleton] at hr
  subst hr
  have e : p = gotAddr freeSym + BitVec.ofNat 64 (p - gotAddr freeSym).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [e]
  exact hc.gotAt_own.2 _ (List.mem_singleton_self _) _ hin

/-- The stack region does not wrap. -/
theorem Ctx.stackNw : NoWrap (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) (intoProofStack S + 8) := by
  obtain ⟨h1, h2, -⟩ := hc.stack
  unfold NoWrap
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : intoProofStack S < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

theorem Ctx.outNw : NoWrap (reg m0 .rdi) vecSize := hc.disj.1 (reg m0 .rdi, vecSize) (by simp)

theorem Ctx.psNw : NoWrap (reg m0 .rsi) psSize := hc.disj.1 (reg m0 .rsi, psSize) (by simp)

theorem Ctx.blockNw {b : Region} (hb : b ∈ h.blocks) : NoWrap b.1 b.2 := hc.disj.1 b (by simp [hb])

/-- The stack, `out` and `ps` pairwise apart, and each apart from the blocks. -/
theorem Ctx.aparts :
    Apart (stackRegion m0 (intoProofStack S)).1 (stackRegion m0 (intoProofStack S)).2
        (reg m0 .rdi) vecSize ∧
      Apart (stackRegion m0 (intoProofStack S)).1 (stackRegion m0 (intoProofStack S)).2
        (reg m0 .rsi) psSize ∧
      (∀ b ∈ h.blocks, Apart (stackRegion m0 (intoProofStack S)).1
        (stackRegion m0 (intoProofStack S)).2 b.1 b.2) ∧
      Apart (reg m0 .rdi) vecSize (reg m0 .rsi) psSize ∧
      (∀ b ∈ h.blocks, Apart (reg m0 .rdi) vecSize b.1 b.2) ∧
      (∀ b ∈ h.blocks, Apart (reg m0 .rsi) psSize b.1 b.2) ∧
      h.blocks.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  have hp := hc.disj.2
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
  exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2.1.1, hp.2.1.2, hp.2.2.1, hp.2.2.2⟩

/-- `ps`'s 288 bytes are data memory. -/
theorem Ctx.psMapped : Mapped m0.dmem (reg m0 .rsi) psSize := by
  have hps := hc.psAt
  obtain ⟨bytes, hsb, hb⟩ := hps.1
  have hc1 := hps.2.1.1.1.1
  have hp1 := hps.2.1.1.2.1.1
  have hl1 := hps.2.1.1.2.2.1.1
  have hoc := hps.2.2.1.1.1
  have hop := hps.2.2.1.2.1.1
  have hol := hps.2.2.1.2.2.1.1
  have hlen := NativeProver.Transcript.length_stateBytes hsb
  intro i hi
  have hsh : ∀ (o j : Nat), j < 8 → (d : DataMem) →
      Mapped d (reg m0 .rsi + BitVec.ofNat 64 o) 8 →
      (d.get? (reg m0 .rsi + BitVec.ofNat 64 (o + j))).isSome := by
    intro o j hj d hm
    have := hm j hj
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc]
  by_cases h240 : i < 240
  · have := hb i (by rw [hlen]; exact h240)
    rw [this]
    rfl
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 48, i = 240 + j := ⟨i - 240, by simp [psSize] at hi; omega, by omega⟩
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
        (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48)) with h | h | h | h | h | h
    · simpa using hsh 240 j h _ hc1
    · have := hsh 248 (j - 8) (by omega) _ (by simpa [BitVec.add_assoc, proofOff, openingsOff] using hp1)
      rwa [show 248 + (j - 8) = 240 + j by omega] at this
    · have := hsh 256 (j - 16) (by omega) _ (by simpa [BitVec.add_assoc, proofOff, openingsOff] using hl1)
      rwa [show 256 + (j - 16) = 240 + j by omega] at this
    · have := hsh 264 (j - 24) (by omega) _ (by simpa [openingsOff] using hoc)
      rwa [show 264 + (j - 24) = 240 + j by omega] at this
    · have := hsh 272 (j - 32) (by omega) _ (by simpa [BitVec.add_assoc, proofOff, openingsOff] using hop)
      rwa [show 272 + (j - 32) = 240 + j by omega] at this
    · have := hsh 280 (j - 40) (by omega) _ (by simpa [BitVec.add_assoc, proofOff, openingsOff] using hol)
      rwa [show 280 + (j - 40) = 240 + j by omega] at this

/-- A byte of the stack, `out` or `ps`: the function's own memory. -/
def Ours (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) (intoProofStack S + 8) p ∨
    InRange (reg m0 .rdi) vecSize p ∨ InRange (reg m0 .rsi) psSize p

/-- The function's own memory holds no byte of the runtime's GOT slots. -/
theorem Ctx.got_not_ours {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬Ours S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  rintro (h1 | h1 | h1)
  · exact hc.rtPre.2.2.2.2.2 l hl i hi h1
  · exact hc.2.2 l hl i hi h1
  · exact hc.1.2.2.2.2.2.2 l hl i hi h1

/-- **The function's own memory is not where the runtime's memory or the proof's new blocks come
from**, nor a block's. -/
theorem Ctx.ours_not_blocks {p : BitVec 64} (hp : Ours S m0 p) : ¬InRegions h.blocks p := by
  obtain ⟨a1, a2, a3, -, a5, a6, -⟩ := hc.aparts
  have hnw : ∀ r ∈ h.blocks, NoWrap r.1 r.2 := fun r hr => hc.blockNw hr
  rcases hp with hp | hp | hp
  · exact not_inRegions_of_apart hc.stackNw hnw a3 hp
  · exact not_inRegions_of_apart hc.outNw hnw a5 hp
  · exact not_inRegions_of_apart hc.psNw hnw a6 hp

theorem Ctx.ours_mapped {p : BitVec 64} (hp : Ours S m0 p) : ¬Unm m0 p := by
  unfold Unm
  intro hu
  rw [Option.isNone_iff_eq_none] at hu
  have hmap : (m0.dmem.get? p).isSome := by
    rcases hp with hp | hp | hp
    · have hnw := hc.stackNw
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hp
      have := hc.stack.2.2 (p.toNat - (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)).toNat)
        (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 (intoProofStack S) + BitVec.ofNat 64
        (p.toNat - (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)).toNat) = p by
          apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    · have hnw := hc.outNw
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hp
      have := hc.outMapped (p.toNat - (reg m0 .rdi).toNat) (by omega)
      rwa [show reg m0 .rdi + BitVec.ofNat 64 (p.toNat - (reg m0 .rdi).toNat) = p by
          apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    · have hnw := hc.psNw
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hp
      have := hc.psMapped (p.toNat - (reg m0 .rsi).toNat) (by omega)
      rwa [show reg m0 .rsi + BitVec.ofNat 64 (p.toNat - (reg m0 .rsi).toNat) = p by
          apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  rw [hu] at hmap
  cases hmap

theorem Ctx.ours_not_own {p : BitVec 64} (hp : Ours S m0 p) : ¬σ0.own p := by
  rcases hp with hp | hp | hp
  · exact hc.rtPre.2.2.2.1 p hp
  · exact hc.notOwned p ⟨(reg m0 .rdi, vecSize), by simp, hp⟩
  · exact hc.notOwned p ⟨(reg m0 .rsi, psSize), by simp, hp⟩

/-- **The function's own memory is no source**, for freed blocks among the state's. -/
theorem Ctx.ours_not_src {freed : List Region} (hf : ∀ r ∈ freed, r ∈ h.blocks) {p : BitVec 64}
    (hp : Ours S m0 p) : ¬OwnSrc σ0 h m0 freed p := by
  rintro (h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩)
  · exact hc.ours_not_own hp h1
  · exact hc.ours_mapped hp h1
  · exact hc.ours_not_blocks hp ⟨r, by simp [PsHeap.blocks, hr], h1⟩
  · exact hc.ours_not_blocks hp ⟨r, hf r hr, h1⟩

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
