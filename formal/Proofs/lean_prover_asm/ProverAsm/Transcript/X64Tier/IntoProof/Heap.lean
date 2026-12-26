module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.IntoProof.Static
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Transcript.X64Tier.Grown
import Elf.X64.Sym.Cfg.RtPost

/-!
# `into_proof`: the heap across the function's steps

`HeapAt` (`Defs.lean`) across a step that leaves its bytes alone (`HeapAt.transport`), the byte
the loop appends (`HeapAt.push`), a call of `do_reserve_and_handle` (`HeapAt.reserve`) and a call
of `free` (`HeapAt.free`).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Ranges and blocks -/

theorem inRange_self_add (a : BitVec 64) {n j : Nat} (hj : j < n) (hj' : j < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj']
  exact hj

theorem block_eq {hv : VecHdr} {size : Nat} (hc : hv.cap ≠ 0) :
    hv.block size = [(hv.ptr, size * hv.cap.toNat)] := by
  unfold VecHdr.block
  exact ite_eq_right hc

theorem block_nil {hv : VecHdr} {size : Nat} (hc : hv.cap = 0) : hv.block size = [] := by
  unfold VecHdr.block
  exact ite_eq_left hc

theorem cap_ne_of_lt {hv : VecHdr} {n : Nat} (h : n < hv.cap.toNat) : hv.cap ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

/-- A byte of a `Vec<u8>`'s contents is a byte of its block. -/
theorem inBlock_of_lt {hv : VecHdr} {i : Nat} (h : i < hv.cap.toNat) :
    InRegions (hv.block 1) (hv.ptr + BitVec.ofNat 64 i) := by
  rw [block_eq (cap_ne_of_lt h)]
  exact ⟨_, List.mem_singleton_self _, inRange_self_add _ (by simpa using h) (by omega)⟩

/-- A word of 24 bytes' header. -/
theorem inHdr (a : BitVec 64) {o i : Nat} (h : o + i < 24) :
    InRange a 24 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_self_add _ h (by omega)

/-! ## A `Vec<u8>` across memory that agrees on its bytes -/

theorem BytesVecAt.transport {σ : RtState} {d d' : DataMem} {a : BitVec 64} {hv : VecHdr}
    {bytes : List UInt8} (hb : BytesVecAt σ d a hv bytes)
    (he : ∀ p, InRange a 24 p ∨ InRegions (hv.block 1) p → d'.get? p = d.get? p) :
    BytesVecAt σ d' a hv bytes := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hl, hby⟩ := hb
  have hw : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => he _ (.inl (inHdr a (by omega)))
  refine ⟨⟨?_, WordAt.of_agree h2 (hw 8 (by omega)), WordAt.of_agree h3 (hw 16 (by omega)), h4⟩,
    fun b hb => ⟨(hl b hb).1, fun i hi => ?_, (hl b hb).2.2⟩, fun i hi => ?_⟩
  · exact WordAt.of_agree h1 fun i hi => by
      have := hw 0 (by omega) i hi
      simpa using this
  · have hnw := (hl b hb).2.2
    unfold NoWrap at hnw
    rw [he _ (.inr ⟨b, hb, inRange_self_add _ hi (by omega)⟩)]
    exact (hl b hb).2.1 i hi
  · rw [he _ (.inr (inBlock_of_lt (by omega)))]
    exact hby i hi

/-! ## Lists of blocks -/

/-- A byte of a block of positive size: its first. -/
theorem inRegions_first {rs : List Region} {b : Region} (hb : b ∈ rs) (hn : 0 < b.2) :
    InRegions rs (b.1 + BitVec.ofNat 64 0) :=
  ⟨b, hb, inRange_self_add _ hn (by omega)⟩

/-! ## The heap -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {h : PsHeap} {m0 : MachineData}
  {freed : List Region} {d d' : DataMem} {a : BitVec 64} {bytes : List UInt8} {σ' : RtState}
  {hp : VecHdr}

/-- **The heap across memory that agrees on the runtime's memory, the header, the block and the
runtime's GOT slots.** -/
theorem HeapAt.transport (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) (hk : Kept d d')
    (he : ∀ p, σ'.own p ∨ InRange a 24 p ∨ InRegions (hp.block 1) p → d'.get? p = d.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8,
      d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    HeapAt rt σ0 h m0 freed d' a bytes σ' hp :=
  { hH with
    inv := rt.inv_frame σ' d d' hH.inv fun p hp => he p (.inl hp)
    apart := LibcWitness.LiveApart.kept hH.apart hk
    got := LibcWitness.GotSlots.frame hH.got hg
    keep := fun p hn hm => hk p (hH.keep p hn hm)
    vec := BytesVecAt.transport hH.vec fun p hp => he p (.inr hp) }

/-- The block's bytes are not the runtime's: it is live. -/
theorem HeapAt.block_not_own (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {p : BitVec 64}
    (hp' : InRegions (hp.block 1) p) : ¬σ'.own p := by
  obtain ⟨b, hb, hin⟩ := hp'
  have hnw := (hH.vec.2.1 b hb).2.2
  have hlive := (hH.vec.2.1 b hb).1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  have := hH.apart.1 b hlive (p.toNat - b.1.toNat) (by omega)
  rwa [show b.1 + BitVec.ofNat 64 (p.toNat - b.1.toNat) = p by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- A byte that is not data memory is a source: the runtime may have unmapped only those. -/
theorem HeapAt.src (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {p : BitVec 64} (hn : (d.get? p).isNone) :
    OwnSrc σ0 h m0 freed p := by
  refine Classical.byContradiction fun hs => ?_
  cases h0 : m0.dmem.get? p with
  | none => exact hs (.inr (.inl (by unfold Unm; rw [h0]; rfl)))
  | some _ =>
    have := hH.keep p hs (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

omit [Kraken.Labels] in
/-- A source, the freed blocks among the state's: what the function may release or no data memory at the entry. -/
theorem src_rt (hf : ∀ r ∈ freed, r ∈ h.blocks) {p : BitVec 64} (hs : OwnSrc σ0 h m0 freed p) :
    RtR σ0 h p ∨ Unm m0 p := by
  rcases hs with h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩
  · exact .inl (.inl h1)
  · exact .inr h1
  · exact .inl (.inr ⟨r, by simp [PsHeap.blocks, hr], h1⟩)
  · exact .inl (.inr ⟨r, hf r hr, h1⟩)

/-- What is kept, as the contract states it. -/
theorem HeapAt.keep_rt (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) (hf : ∀ r ∈ freed, r ∈ h.blocks) :
    KeptOff (RtR σ0 h) m0.dmem d := fun p hn hm =>
  hH.keep p (fun hs => (src_rt hf hs).elim hn fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm) hm

/-- A byte the block's origin excludes is not the block's. -/
theorem HeapAt.not_block (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {p : BitVec 64}
    (hn : ¬OwnSrc σ0 h m0 [] p) : ¬InRegions (hp.block 1) p := by
  rintro ⟨b, hb, hin⟩
  have hnw := (hH.vec.2.1 b hb).2.2
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  have := hH.origin b hb (p.toNat - b.1.toNat) (by omega)
  rw [show b.1 + BitVec.ofNat 64 (p.toNat - b.1.toNat) = p by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  exact hn this

/-- A byte that is no source is neither the runtime's nor the block's. -/
theorem HeapAt.not_src (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {p : BitVec 64}
    (hn : ¬OwnSrc σ0 h m0 freed p) (hn' : ¬OwnSrc σ0 h m0 [] p) :
    ¬σ'.own p ∧ ¬InRegions (hp.block 1) p :=
  ⟨fun ho => hn (hH.own p ho), hH.not_block hn'⟩

omit [Kraken.Labels] in
/-- A byte of blocks that do not wrap, at its offset in one. -/
theorem inRegions_cases {bs : List Region} {p : BitVec 64} (hin : InRegions bs p)
    (hnw : ∀ c ∈ bs, NoWrap c.1 c.2) : ∃ c ∈ bs, ∃ j < c.2, p = c.1 + BitVec.ofNat 64 j := by
  obtain ⟨c, hc, hr⟩ := hin
  have hn := hnw c hc
  unfold NoWrap at hn
  rw [inRange_iff hn] at hr
  exact ⟨c, hc, p.toNat - c.1.toNat, by omega, by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩

theorem HeapAt.blockNw (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) :
    ∀ c ∈ hp.block 1, NoWrap c.1 c.2 := fun c hc => (hH.vec.2.1 c hc).2.2

theorem HeapAt.blockLive (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) :
    ∀ c ∈ hp.block 1, c ∈ σ'.live := fun c hc => (hH.vec.2.1 c hc).1

omit [Kraken.Labels] in
theorem block_pos {hv : VecHdr} {c : Region} (hc : c ∈ hv.block 1) : 0 < c.2 := by
  unfold VecHdr.block at hc
  split at hc
  · cases hc
  · rename_i hne
    rw [List.mem_singleton] at hc
    subst hc
    have : hv.cap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp only
    omega

/-- **A byte appended**: the byte `b` at the end of the contents, in room the block has, the length
`len + 1`, the rest of the runtime's memory, the first 16 bytes of the header and the block as
they were. -/
theorem HeapAt.push (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {b : UInt8}
    (hroom : bytes.length < hp.cap.toNat) (hk : Kept d d')
    (hb : d'.get? (hp.ptr + BitVec.ofNat 64 bytes.length) = some b)
    (hw : WordAt d' (a + 16#64) 8 (bytes ++ [b]).length)
    (he : ∀ p, σ'.own p ∨ InRange a 16 p ∨
      (InRegions (hp.block 1) p ∧ p ≠ hp.ptr + BitVec.ofNat 64 bytes.length) →
      d'.get? p = d.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8,
      d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    HeapAt rt σ0 h m0 freed d' a (bytes ++ [b]) σ' hp := by
  obtain ⟨⟨h1, h2, -, -⟩, hl, hby⟩ := hH.vec
  have hw16 : ∀ o, o + 8 ≤ 16 → ∀ i < 8, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi => he _ (.inr (.inl (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_self_add _ (by omega) (by omega))))
  refine { hH with
    inv := rt.inv_frame σ' d d' hH.inv fun p hp => he p (.inl hp)
    apart := LibcWitness.LiveApart.kept hH.apart hk
    got := LibcWitness.GotSlots.frame hH.got hg
    keep := fun p hn hm => hk p (hH.keep p hn hm)
    vec := ⟨⟨WordAt.of_agree h1 fun i hi => by simpa using hw16 0 (by omega) i hi,
      WordAt.of_agree h2 (hw16 8 (by omega)), hw, by simp; omega⟩,
      fun c hc => ⟨(hl c hc).1, (hl c hc).2.1.of_kept hk, (hl c hc).2.2⟩, fun i hi => ?_⟩ }
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < bytes.length
  · rw [List.getElem_append_left hil, he _ (.inr (.inr ⟨inBlock_of_lt (by omega), fun heq => by
      have h3 : BitVec.ofNat 64 i = BitVec.ofNat 64 bytes.length := by simpa using heq
      have h4 := congrArg BitVec.toNat h3
      have hlt : hp.cap.toNat < 2 ^ 64 := hp.cap.isLt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h4
      omega⟩))]
    exact hby i hil
  · have hi' : i = bytes.length := by omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simpa using hb

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  {freed : List Region} {m1 m2 : MachineData} {a : BitVec 64} {bytes : List UInt8}
  {σ' σ'' : RtState} {hp hp' : VecHdr}

/-- A block handed out after the entry is no block live at the entry but the proof's old one. -/
theorem HeapAt.fresh_not_live (hc : Ctx rt S σ0 sponge proof O h m0)
    (hH : HeapAt rt σ0 h m0 freed m1.dmem a bytes σ' hp) {b : Region} (hb : b ∈ hp.block 1)
    (hl : b ∈ σ0.live) (hno : b ∉ h.proof.block 1) : False := by
  have hpos := block_pos hb
  have hnw := hH.blockNw b hb
  rcases hH.origin b hb 0 hpos with h1 | h1 | h1 | h1
  · exact hc.rtPre.2.2.1.1 b hl 0 hpos h1
  · have := hc.liveMapped b hl 0 hpos
    unfold Unm at h1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this
  · obtain ⟨o, ho, hin⟩ := h1
    have hol : o ∈ σ0.live := (hc.psAt.2.1.2.1 o ho).1
    have hon := (hc.psAt.2.1.2.1 o ho).2.2
    have hne : b ≠ o := fun he => hno (he ▸ ho)
    rcases pairwise_mem hc.rtPre.2.2.1.2.1 hl hol hne with hap | hap
    · exact apart_not_both hnw hon hap (inRange_self_add _ hpos (by omega)) hin
    · exact apart_not_both hon hnw hap hin (inRange_self_add _ hpos (by omega))
  · obtain ⟨_, hr, _⟩ := h1
    cases hr

/-- **Across `do_reserve_and_handle`**: its post (`ReservePost`) keeps the heap, the `Vec` in
the block it returns. -/
theorem HeapAt.reserve (hc : Ctx rt S σ0 sponge proof O h m0)
    (hH : HeapAt rt σ0 h m0 [] m1.dmem a bytes σ' hp) {S' : Nat}
    (hR : RtPostRel rt S' σ' σ'' (fun p ↦ InRange a 16 p ∨ InRegions (hp.block 1) p) (InRegions (hp.block 1)) m1 m2)
    (hv : BytesVecAt σ'' m2.dmem a hp' bytes) (hsw : LiveSwap σ' σ'' (hp.block 1) (hp'.block 1))
    (hmv : Moved S' σ' σ'' m1 m2 (hp.block 1) (hp'.block 1)) (hno : NotOwned σ'' [(a, 16)]) :
    HeapAt rt σ0 h m0 [] m2.dmem a bytes σ'' hp' := by
  have horig : ∀ p, InRegions (hp.block 1) p → OwnSrc σ0 h m0 [] p := by
    intro p hin
    obtain ⟨c, hc', j, hj, rfl⟩ := inRegions_cases hin hH.blockNw
    exact hH.origin c hc' j hj
  refine ⟨hR.2.1, hR.2.2.1, hR.got,
    ⟨hR.threads.1.trans hH.threads.1, hR.threads.2.trans hH.threads.2⟩,
    fun p ho => ?_, fun p hn hs => hR.1.2 p (fun h1 => hn (h1.elim (hH.own p) (horig p))) (hH.keep p hn hs), hv, fun b => ?_, ?_⟩
  · rcases hR.2.2.2.2.1 p ho with h1 | h1 | h1 | h1
    · exact hH.own p h1
    · exact hH.src h1
    · exact absurd ho (hno p ⟨(a, 16), List.mem_singleton_self _, h1⟩)
    · exact horig p h1
  · rw [hsw b, hH.swap b]
    simp only [List.append_nil]
    constructor
    · rintro (⟨h1 | h1, h2⟩ | h1)
      · exact .inl h1
      · exact absurd h1 h2
      · exact .inr h1
    · rintro (⟨h1, h2⟩ | h1)
      · exact .inl ⟨.inl ⟨h1, h2⟩, fun h3 => hH.fresh_not_live hc h3 h1 h2⟩
      · exact .inr h1
  · rcases hmv with heq | hhd
    · rw [heq]
      exact hH.origin
    · intro b hb i hi
      rcases (hhd b hb).2.2 i hi |>.1 with h1 | h1 | h1
      · exact hH.own _ h1
      · exact hH.src h1
      · exact horig _ h1

/-- **Across `free` of a block `blk` of the state**: the heap, `blk` among the freed blocks. The
`Vec`'s header and block are not on the scratch stack nor in `blk`, and are data memory. -/
theorem HeapAt.free (hH : HeapAt rt σ0 h m0 freed m1.dmem a bytes σ' hp)
    {S' : Nat} {blk : Region} (hpos : 0 < blk.2)
    (hR : RtPostFree rt S' σ' σ'' (InRange blk.1 blk.2) m1 m2) (hlive : σ''.live = σ'.live.erase blk)
    (hnb : blk ∉ hp.block 1)
    (hsafe : ∀ p, InRange a 24 p ∨ InRegions (hp.block 1) p →
      ¬scratch m1 S' p ∧ ¬InRange blk.1 blk.2 p ∧ ¬σ'.own p ∧ (m1.dmem.get? p).isSome) :
    HeapAt rt σ0 h m0 (freed ++ [blk]) m2.dmem a bytes σ'' hp := by
  have hmem : ∀ b, b ∈ σ''.live ↔ b ∈ σ'.live ∧ b ≠ blk := fun b => by
    rw [hlive]
    exact mem_erase_iff_of_apart hH.apart.2.1 hpos
  have hsame : ∀ p, InRange a 24 p ∨ InRegions (hp.block 1) p → m2.dmem.get? p = m1.dmem.get? p := by
    intro p hp1
    obtain ⟨h1, h2, h3, h4⟩ := hsafe p hp1
    refine hR.2.2.2.1 p ?_
    rintro (h5 | h5 | h5 | h5)
    · exact h3 h5
    · exact h1 h5
    · exact h2 h5
    · rw [Option.isNone_iff_eq_none.mp h5] at h4
      cases h4
  have hwk : ∀ p, OwnSrc σ0 h m0 freed p → OwnSrc σ0 h m0 (freed ++ [blk]) p := fun p hs => by
    rcases hs with h2 | h2 | h2 | ⟨r, hr, h2⟩
    · exact .inl h2
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl h2))
    · exact .inr (.inr (.inr ⟨r, List.mem_append_left _ hr, h2⟩))
  have hv := BytesVecAt.transport hH.vec hsame
  refine ⟨hR.2.1, hR.2.2.1, hR.got,
    ⟨hR.threads.1.trans hH.threads.1, hR.threads.2.trans hH.threads.2⟩,
    fun p ho => ?_, fun p hn hs => hR.1.2 p (fun h1 => hn (h1.elim (fun h2 => hwk p (hH.own p h2))
      fun h2 => .inr (.inr (.inr ⟨blk, by simp, h2⟩)))) (hH.keep p (fun h1 => hn (hwk p h1)) hs), ⟨hv.1, fun c hc => ⟨(hmem c).mpr
      ⟨hH.blockLive c hc, fun he => hnb (he ▸ hc)⟩, hv.2.1 c hc |>.2⟩, hv.2.2⟩, fun b => ?_,
    hH.origin⟩
  · rcases hR.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact hwk p (hH.own p h1)
    · exact hwk p (hH.src h1)
    · exact .inr (.inr (.inr ⟨blk, by simp, h1⟩))
  · rw [hmem b, hH.swap b]
    simp only [List.mem_append, List.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
      · exact .inl ⟨h1, by tauto⟩
      · exact .inr h1
    · rintro (⟨h1, h2, h3, h4⟩ | h1)
      · exact ⟨.inl ⟨h1, by tauto⟩, h4⟩
      · exact ⟨.inr h1, fun he => hnb (he ▸ h1)⟩

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
