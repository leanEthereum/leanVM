module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Elf.X64.Sym.Cfg.At
public import NativeRustcProverX64.Transcript.Proof.ObserveInv
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Transcript.X64Tier.Grown

/-!
# What the tier's transcript proofs share

The proofs of `observe` and `add_scalar` (`Observe.lean`, `AddScalar.lean`) on the x86v3clmul
tier, by the cuts of `Elf.X64.Sym.Cfg`, share:

- addresses: a byte of a region apart from another is outside it (`not_inRange_of_apart`), a range
  of a cut's region as `InLim` (`inLim_of_inRange_off`, `inLim_of_mem`, `inLim_cons`);
- bytes kept where a run does not write (`BytesAt.keep`, `FsAt.keep`), and a `ProverState`, its
  blocks still live (`ProverStateAt.keepL`);
- the state's tag and count, as the environment loads them (`load_tag`, `load_count`);
- the sponge: `observe` with four scalars waiting is `observe` of the `duplexed` sponge
  (`observed_duplexed`), and the state's bytes after the scalar and its tag are stored at lane
  `4 c` and the count incremented are `observed` (`stateBytes_stored`), by the transcript crate's
  `stored_bytes` and `stateBytes_absorb` (`NativeRustcProverX64.Transcript.Observe`).
-/

namespace ProverAsm.Transcript.X64Tier

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open NativeRustcProverX64.Transcript NativeRustcProverX64.Transcript.Observe NativeProver.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-! ## Addresses -/

/-- A byte of `n` bytes apart from `m` bytes at `b` is not one of them. -/
theorem not_inRange_of_apart {a b : BitVec 64} {n m i : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hi : i < n) : ¬InRange b m (a + BitVec.ofNat 64 i) := by
  unfold Apart NoWrap at *
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_ofNat a i (by omega)]
  omega

/-- A byte of the `n` bytes at offset `o` of region `r`, within its first `hi` bytes, is in the
range `(r, 0, hi)`. -/
theorem inLim_of_inRange_off [Kraken.Labels] {env : Env} {r hi o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hnw : NoWrap b hi) (hle : o + n ≤ hi) {a : BitVec 64}
    (h : InRange (b + BitVec.ofNat 64 o) n a) : InLim env [(r, 0, hi)] a := by
  unfold NoWrap at hnw
  unfold InRange at h
  rw [BitVec.toNat_sub, toNat_add_ofNat b o (by omega)] at h
  refine ⟨_, List.mem_singleton_self _, b, sz, hb, ?_, ?_⟩ <;> simp only <;> omega

/-- A range of the list. -/
theorem inLim_of_mem [Kraken.Labels] {env : Env} {lim : List (Nat × Nat × Nat)}
    {q : Nat × Nat × Nat} (hq : q ∈ lim) {a : BitVec 64} (h : InLim env [q] a) :
    InLim env lim a := by
  obtain ⟨q', hq', h⟩ := h
  rw [List.mem_singleton] at hq'
  exact ⟨q, hq, hq' ▸ h⟩

/-- The first range, or the others. -/
theorem inLim_cons [Kraken.Labels] {env : Env} {q : Nat × Nat × Nat} {lim : List (Nat × Nat × Nat)}
    {a : BitVec 64} (h : InLim env (q :: lim) a) : InLim env [q] a ∨ InLim env lim a := by
  obtain ⟨q', hq', h⟩ := h
  rcases List.mem_cons.mp hq' with rfl | hq'
  · exact .inl ⟨_, List.mem_singleton_self _, h⟩
  · exact .inr ⟨q', hq', h⟩

/-- A wider range. -/
theorem InRange.mono {b a : BitVec 64} {n m : Nat} (h : InRange b n a) (hnm : n ≤ m) :
    InRange b m a := by
  unfold InRange at *
  omega

/-- A byte apart from a region's bytes is in none of its ranges. -/
theorem not_inLim_of_apart [Kraken.Labels] {env : Env} {r hi : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hhi : hi ≤ sz) (hnwb : NoWrap b sz) {a : BitVec 64}
    {n : Nat} (hap : Apart a n b sz) (hnw : NoWrap a n) {i : Nat} (hin : i < n) :
    ¬InLim env [(r, 0, hi)] (a + BitVec.ofNat 64 i) := fun h =>
  not_inRange_of_apart hap hnw hnwb hin
    (InRange.mono (inLim_single hb (by unfold NoWrap at *; omega) h) hhi)

/-- Four regions that do not wrap around and are pairwise apart. -/
theorem disjoint4_iff {a b c d : BitVec 64} {na nb nc nd : Nat} :
    Disjoint [(a, na), (b, nb), (c, nc), (d, nd)] ↔
      (NoWrap a na ∧ NoWrap b nb ∧ NoWrap c nc ∧ NoWrap d nd) ∧ Apart a na b nb ∧ Apart a na c nc ∧
        Apart a na d nd ∧ Apart b nb c nc ∧ Apart b nb d nd ∧ Apart c nc d nd := by
  simp [ProverAsm.Statement.TranscriptTier.Disjoint, and_assoc]

/-- Byte by byte apart: no byte of `n > 0` bytes at `a` is one of the `m > 0` bytes at `b`. -/
theorem apart_of_bytes {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m) (ha : NoWrap a n)
    (h : ∀ i < n, ¬InRange b m (a + BitVec.ofNat 64 i)) : Apart a n b m := by
  unfold Apart NoWrap at *
  unfold InRange at h
  by_contra hc
  by_cases hab : b.toNat ≤ a.toNat
  · have := h 0 hn
    rw [BitVec.toNat_sub, toNat_add_ofNat a 0 (by omega)] at this
    omega
  · have := h (b.toNat - a.toNat) (by omega)
    rw [BitVec.toNat_sub, toNat_add_ofNat a _ (by omega)] at this
    omega

/-- The head of disjoint regions is apart from each of the others. -/
theorem Disjoint.head_apart {a : Region} {rs : List Region} (h : Disjoint (a :: rs)) :
    ∀ r ∈ rs, Apart a.1 a.2 r.1 r.2 :=
  fun r hr => (List.pairwise_cons.mp h.2).1 r hr

/-- A region of disjoint regions does not wrap around. -/
theorem Disjoint.noWrap {rs : List Region} (h : Disjoint rs) : ∀ r ∈ rs, NoWrap r.1 r.2 := h.1

/-- Disjoint regions after the head: the first part's apart from the second's. -/
theorem Disjoint.append_apart {a : Region} {l1 l2 : List Region} (h : Disjoint (a :: (l1 ++ l2))) :
    ∀ r ∈ l1, ∀ q ∈ l2, Apart r.1 r.2 q.1 q.2 :=
  List.pairwise_append.mp (List.pairwise_cons.mp h.2).2 |>.2.2

/-- A region that does not wrap and is apart from each of disjoint regions, put in front. -/
theorem Disjoint.cons {a : Region} {rs : List Region} (hnw : NoWrap a.1 a.2)
    (ha : ∀ r ∈ rs, Apart a.1 a.2 r.1 r.2) (h : Disjoint rs) : Disjoint (a :: rs) :=
  ⟨fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hnw) (h.1 r), List.Pairwise.cons ha h.2⟩

/-- Some of disjoint regions, in order, are disjoint. -/
theorem Disjoint.sublist {rs rs' : List Region} (hs : List.Sublist rs rs') (h : Disjoint rs') : Disjoint rs :=
  ⟨fun r hr => h.1 r (hs.subset hr), h.2.sublist hs⟩

/-- A byte of `n` bytes from offset `o` within `m` bytes at `b` is one of them. -/
theorem InRange.of_off {b p : BitVec 64} {o n m : Nat} (h : InRange (b + BitVec.ofNat 64 o) n p)
    (hle : o + n ≤ m) (hnw : NoWrap b m) : InRange b m p := by
  unfold InRange NoWrap at *
  rw [BitVec.toNat_sub, toNat_add_ofNat b o (by omega)] at h
  rw [BitVec.toNat_sub]
  omega

/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_add (b : BitVec 64) {j n : Nat} (h : j < n) : InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A byte at offset `j` of `m` bytes, outside the `n` bytes from offset `o`, is not one of
them. -/
theorem not_inRange_off {b : BitVec 64} {o n j m : Nat} (hnw : NoWrap b m) (hj : j < m)
    (ho : o + n ≤ m) (h : j < o ∨ o + n ≤ j) : ¬InRange (b + BitVec.ofNat 64 o) n (b + BitVec.ofNat 64 j) := by
  unfold InRange NoWrap at *
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  rw [BitVec.toNat_sub, toNat_add_ofNat b j (by omega), toNat_add_ofNat b o (by omega)]
  omega

/-! ## Bytes kept -/

/-- Bytes where memory did not change. -/
theorem BytesAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) (hs : SameOutside d d' R)
    (hR : ∀ i < bs.length, ¬R (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs :=
  fun i hi => (hs _ (hR i hi)).trans (h i hi)

/-- A state where memory did not change. -/
theorem FsAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {s : Sponge}
    (h : FsAt d a s) (hs : SameOutside d d' R) (hR : ∀ i < stateSize, ¬R (a + BitVec.ofNat 64 i)) :
    FsAt d' a s := by
  obtain ⟨B, hB, hat⟩ := h
  exact ⟨B, hB, BytesAt.keep hat hs fun i hi => hR i (by rw [length_stateBytes hB] at hi; exact hi)⟩

/-- A word where memory did not change. -/
theorem WordAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n v : Nat}
    (h : ProverAsm.Runtime.WordAt d a n v) (hs : SameOutside d d' R)
    (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : ProverAsm.Runtime.WordAt d' a n v := by
  refine ⟨fun i hi => by rw [hs _ (hR i hi)]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold ProverAsm.Runtime.wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [hs _ (hR i (List.mem_range.mp hi))]

/-- A `Vec`'s header where memory did not change. -/
theorem VecHdrAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {hv : VecHdr}
    {len : Nat} (h : VecHdrAt d a hv len) (hs : SameOutside d d' R)
    (hR : ∀ i < vecSize, ¬R (a + BitVec.ofNat 64 i)) : VecHdrAt d' a hv len := by
  obtain ⟨h0, h8, h16, hle⟩ := h
  have hvs : vecSize = 24 := rfl
  refine ⟨WordAt.keep h0 hs fun i hi => hR i (by omega), WordAt.keep h8 hs fun i hi => ?_,
    WordAt.keep h16 hs fun i hi => ?_, hle⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hR _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    exact hR _ (by omega)

/-- A `Vec<u8>` where memory did not change: its header and its bytes. -/
theorem BytesVecAt.keep {σ : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {hv : VecHdr} {bytes : List UInt8} (h : BytesVecAt σ d a hv bytes)
    (hk : Kept d d') (hs : SameOutside d d' R) (hhdr : ∀ i < vecSize, ¬R (a + BitVec.ofNat 64 i))
    (hb : ∀ i < bytes.length, ¬R (hv.ptr + BitVec.ofNat 64 i)) : BytesVecAt σ d' a hv bytes :=
  ⟨VecHdrAt.keep h.1 hs hhdr, fun b hb' => ⟨(h.2.1 b hb').1, fun i hi => hk _ ((h.2.1 b hb').2.1 i hi),
    (h.2.1 b hb').2.2⟩, BytesAt.keep h.2.2 hs hb⟩

/-- Live blocks stay mapped. -/
theorem BlocksLive.keep {σ : ProverAsm.Runtime.RtState} {d d' : DataMem} {bs : List Region}
    (h : BlocksLive σ d bs) (hk : Kept d d') : BlocksLive σ d' bs :=
  fun b hb => ⟨(h b hb).1, fun i hi => hk _ ((h b hb).2.1 i hi), (h b hb).2.2⟩

/-- Blocks that a run does not write are still live and mapped. -/
theorem BlocksLive.keep_rt {σ : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {bs : List Region} (h : BlocksLive σ d bs) (hs : SameOutside d d' R)
    (hR : ∀ b ∈ bs, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) : BlocksLive σ d' bs :=
  fun b hb => ⟨(h b hb).1, fun i hi => by rw [hs _ (hR b hb i hi)]; exact (h b hb).2.1 i hi, (h b hb).2.2⟩

/-- A byte `Vec` whose header and block a run does not write. -/
theorem BytesVecAt.keep_rt {σ : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {hv : VecHdr} {bytes : List UInt8} (h : BytesVecAt σ d a hv bytes)
    (hs : SameOutside d d' R) (hhdr : ∀ i < vecSize, ¬R (a + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ hv.block 1, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) : BytesVecAt σ d' a hv bytes :=
  ⟨VecHdrAt.keep h.1 hs hhdr, BlocksLive.keep_rt h.2.1 hs hb, BytesAt.keep h.2.2 hs fun i hi => by
    have hle := h.1.2.2.2
    exact hb (hv.ptr, 1 * hv.cap.toNat)
      (by simp only [VecHdr.block]; rw [ite_eq_right (fun h0 => by rw [h0] at hle; exact absurd (Nat.lt_of_lt_of_le hi hle) (Nat.not_lt_zero _))]; exact List.mem_singleton_self _)
      i (by simp only; omega)⟩

/-- The bytes of a state are mapped. -/
theorem FsAt.mapped {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) :
    Mapped d a stateSize := by
  obtain ⟨B, hB, hat⟩ := h
  intro i hi
  rw [hat i (by rw [length_stateBytes hB]; exact hi)]
  rfl

/-- Bytes are mapped. -/
theorem BytesAt.mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := by
  intro i hi
  rw [h i hi]
  rfl

/-- Bytes in memory, two pieces. -/
theorem BytesAt.append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by simp at hi; omega)
    rwa [addr_add, Nat.add_sub_cancel' (by omega)] at this

/-- The bytes of a suffix. -/
theorem BytesAt.drop {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (o : Nat) :
    BytesAt d (a + BitVec.ofNat 64 o) (bs.drop o) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [addr_add, h (o + i) (by omega), List.getElem_drop]

/-- A `Vec`'s header is data memory. -/
theorem VecHdrAt.mapped {d : DataMem} {a : BitVec 64} {hv : VecHdr} {len : Nat} (h : VecHdrAt d a hv len) :
    Mapped d a vecSize := by
  obtain ⟨⟨h0, -⟩, ⟨h8, -⟩, ⟨h16, -⟩, -⟩ := h
  intro i hi
  simp only [vecSize] at hi
  by_cases i0 : i < 8
  · exact h0 i i0
  by_cases i1 : i < 16
  · have := h8 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, show 8 + (i - 8) = i by omega] at this
  · have := h16 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, show 16 + (i - 16) = i by omega] at this

/-- **A `ProverState` is data memory**: the structure and its blocks. -/
theorem ProverStateAt.mapped {σ : ProverAsm.Runtime.RtState} {d : DataMem} {a : BitVec 64} {sp : Sponge}
    {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) : ∀ r ∈ (a, psSize) :: h.blocks, Mapped d r.1 r.2 := by
  obtain ⟨hfs, hpr, hoh, hol, hsl, hslots, -⟩ := hP
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro i hi
    simp only [psSize] at hi
    by_cases i0 : i < stateSize
    · exact FsAt.mapped hfs i i0
    by_cases i1 : i < proofOff + vecSize
    · have := VecHdrAt.mapped hpr.1 (i - proofOff) (by simp only [stateSize, proofOff, vecSize] at *; omega)
      rwa [addr_add, show proofOff + (i - proofOff) = i by simp only [stateSize, proofOff] at *; omega] at this
    · have := VecHdrAt.mapped hoh (i - openingsOff) (by simp only [proofOff, openingsOff, vecSize] at *; omega)
      rwa [addr_add, show openingsOff + (i - openingsOff) = i by
        simp only [stateSize, proofOff, openingsOff, vecSize] at *; omega] at this
  · unfold PsHeap.blocks at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact (hpr.2.1 r hr).2.1
      · exact (hol r hr).2.1
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ((hslots i (hsl ▸ hi) hi).2.1 r hr).2.1

/-- **A `ProverState`'s blocks are live.** -/
theorem ProverStateAt.live {σ : ProverAsm.Runtime.RtState} {d : DataMem} {a : BitVec 64} {sp : Sponge}
    {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) : ∀ r ∈ h.blocks, r ∈ σ.live := by
  obtain ⟨-, hpr, -, hol, hsl, hslots, -⟩ := hP
  intro r hr
  unfold PsHeap.blocks at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hpr.2.1 r hr).1
    · exact (hol r hr).1
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ((hslots i (hsl ▸ hi) hi).2.1 r hr).1

/-- `ProverStateAt.keepF` from the unwritten bytes alone: that they are still mapped follows from `hs`. -/
theorem ProverStateAt.keepF_rt {σ σ' : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) (hl : ∀ b ∈ h.blocks, b ∈ σ.live → b ∈ σ'.live)
    (hs : SameOutside d d' R) (hR : ∀ p, InRegions ((a, psSize) :: h.blocks) p → ¬R p) :
    ProverStateAt σ' d' a sp proof openings h := by
  obtain ⟨hfs, hpr, hoh, hol, hsl, hslots, hdis⟩ := hP
  have hps : ∀ i < psSize, ¬R (a + BitVec.ofNat 64 i) := fun i hi =>
    hR _ ⟨_, List.mem_cons_self, inRange_add _ hi⟩
  have hblk : ∀ b ∈ h.blocks, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i) := fun b hb i hi =>
    hR _ ⟨b, List.mem_cons_of_mem _ hb, inRange_add _ hi⟩
  have hlive : ∀ {bs}, bs ⊆ h.blocks → BlocksLive σ d bs → BlocksLive σ' d' bs := fun hsub h =>
    BlocksLive.keep_rt (fun b hb => ⟨hl _ (hsub hb) (h b hb).1, (h b hb).2⟩) hs fun b hb => hblk b (hsub hb)
  have hcap : ∀ {hv : VecHdr} {n i : Nat}, i < n → n ≤ hv.cap.toNat → hv.cap ≠ 0 := fun hi hn h0 => by
    rw [h0] at hn
    exact absurd (Nat.lt_of_lt_of_le hi hn) (Nat.not_lt_zero _)
  have hvec : ∀ x hv bytes, BytesVecAt σ d x hv bytes → (∀ i < vecSize, ¬R (x + BitVec.ofNat 64 i)) →
      hv.block 1 ⊆ h.blocks → BytesVecAt σ' d' x hv bytes := by
    intro x hv bytes ⟨hh, hlv, hby⟩ hx hsub
    refine ⟨VecHdrAt.keep hh hs hx, hlive hsub hlv, BytesAt.keep hby hs fun i hi => ?_⟩
    have hne := hcap hi hh.2.2.2
    exact hblk (hv.ptr, 1 * hv.cap.toNat) (hsub (by simp [VecHdr.block]; exact hne)) i
      (by have := hh.2.2.2; omega)
  refine ⟨FsAt.keep hfs hs fun i hi => hps i (by simp only [stateSize, psSize] at hi ⊢; omega),
    hvec _ _ _ hpr (fun i hi => by
        rw [addr_add]; exact hps _ (by simp only [vecSize, proofOff, psSize] at hi ⊢; omega))
      (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)),
    VecHdrAt.keep hoh hs (fun i hi => by
      rw [addr_add]; exact hps _ (by simp only [vecSize, openingsOff, psSize] at hi ⊢; omega)),
    hlive (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)) hol, hsl,
    fun i hi hi' => hvec _ _ _ (hslots i hi hi') (fun j hj => ?_)
      (fun b hb => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hb⟩)), hdis⟩
  have hne := hcap hi hoh.2.2.2
  rw [addr_add]
  exact hblk (h.openings.ptr, vecSize * h.openings.cap.toNat)
    (List.mem_append_left _ (List.mem_append_right _ (by simp [VecHdr.block]; exact hne)))
    _ (by have := hoh.2.2.2; simp only [vecSize] at hj ⊢; omega)

/-- **A `ProverState` across a step** that keeps its blocks live (`hl`) and memory and changes no
byte of the state or of its blocks. -/
theorem ProverStateAt.keepF {σ σ' : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) (hl : ∀ b ∈ h.blocks, b ∈ σ.live → b ∈ σ'.live)
    (_ : Kept d d') (hs : SameOutside d d' R) (hR : ∀ p, InRegions ((a, psSize) :: h.blocks) p → ¬R p) :
    ProverStateAt σ' d' a sp proof openings h :=
  ProverStateAt.keepF_rt hP hl hs hR

/-- `ProverStateAt.keepL` from the unwritten bytes alone: that they are still mapped follows from `hs`. -/
theorem ProverStateAt.keepL_rt {σ σ' : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) (hl : ProverAsm.Runtime.KeepsLive σ σ')
    (hs : SameOutside d d' R) (hR : ∀ p, InRegions ((a, psSize) :: h.blocks) p → ¬R p) :
    ProverStateAt σ' d' a sp proof openings h :=
  ProverStateAt.keepF_rt hP (fun b _ => hl b) hs hR

/-- **A `ProverState` across a step** that keeps the live blocks (`ProverStateAt.keepF`). -/
theorem ProverStateAt.keepL {σ σ' : ProverAsm.Runtime.RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) (hl : ProverAsm.Runtime.KeepsLive σ σ') (_ : Kept d d')
    (hs : SameOutside d d' R) (hR : ∀ p, InRegions ((a, psSize) :: h.blocks) p → ¬R p) :
    ProverStateAt σ' d' a sp proof openings h :=
  ProverStateAt.keepL_rt hP hl hs hR

/-! ## Words -/

/-- `Nat.ofBytes` of `n` bytes is their little-endian sum. -/
theorem ofBytes_range (f : Nat → UInt8) : ∀ n,
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i => (f i).toNat * 256 ^ i).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map,
      List.sum_cons]
    show Nat.ofBytes ((List.range n).map (f ∘ Nat.succ)) * 256 + (f 0).toNat = _
    rw [ofBytes_range (f ∘ Nat.succ) n, Nat.pow_zero, Nat.mul_one, Nat.add_comm, Nat.add_left_cancel_iff,
      ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.pow_succ]
    ring

/-- **A word the environment loads**: its value is the word of its 8 bytes (`wordOf`). -/
theorem load_toNat_wordOf [Kraken.Labels] (env : Env) (r off : Nat) :
    (env.load r off 8).toNat = ProverAsm.Runtime.wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8 := by
  unfold Env.load ProverAsm.Runtime.wordOf
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, ofBytes_range]
  have hlt : ((List.range 8).map fun i =>
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0).toNat * 256 ^ i).sum < 2 ^ 64 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have := fun i => ((env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0).toNat_lt
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    have h4 := this 4; have h5 := this 5; have h6 := this 6; have h7 := this 7
    omega
  rw [Nat.mod_eq_of_lt hlt]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [addr_add]

/-- A word in memory, as the environment loads it. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : ProverAsm.Runtime.WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [load_toNat_wordOf, h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← h.2, ← load_toNat_wordOf]
  exact BitVec.isLt _

/-- **The word of the bytes of a value** is the value. -/
theorem wordAt_of_bytes [Kraken.Labels] {d : DataMem} {a w : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf w i)) :
    ProverAsm.Runtime.WordAt d a 8 w.toNat := by
  refine ⟨fun i hi => by rw [h i hi]; rfl, ?_⟩
  let env : Env := Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]
  have hb : env.base 0 = a := rfl
  have := load_toNat_wordOf env 0 0
  rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  show ProverAsm.Runtime.wordOf env.mem0 a 8 = _
  rw [← this]
  unfold Env.load
  congr 1
  rw [← ofInt_ofBytes_byteOf w]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [hb, Nat.zero_add]
  show (d.get? (a + BitVec.ofNat 64 i)).getD 0 = _
  rw [h i (List.mem_range.mp hi)]
  rfl

/-! ## The state's tag and count -/

/-- The tag of a state with no challenge waiting, as the environment loads it: zero. -/
theorem load_tag [Kraken.Labels] {env : Env} {r : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r) s) (hg : s.ground = none) : env.load r 0 8 = 0 := by
  obtain ⟨B, hB, hat⟩ := h
  have h8 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 0) (B.take 8) := fun i hi => by
    rw [List.length_take] at hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hat i (by omega),
      List.getElem_take]
  rw [take_tag hB hg] at h8
  exact load_word h8

/-- The count of a state `o` bytes into region `r`, as the environment loads it: the number of
waiting scalars. -/
theorem load_count_at [Kraken.Labels] {env : Env} {r o : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r + BitVec.ofNat 64 o) s) :
    env.load r (o + 232) 8 = BitVec.ofNat 64 s.pending.length := by
  obtain ⟨B, hB, hat⟩ := h
  have := BytesAt.drop hat 232
  rw [drop_count hB, addr_add] at this
  rw [load_word this]
  rfl

/-- The count of a state, as the environment loads it: the number of waiting scalars. -/
theorem load_count [Kraken.Labels] {env : Env} {r : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r) s) : env.load r 232 8 = BitVec.ofNat 64 s.pending.length :=
  load_count_at (o := 0) (by rw [BitVec.add_zero]; exact h)

/-- At most four scalars wait. -/
theorem FsAt.count_le {d : DataMem} {a : BitVec 64} {s : Sponge} (_h : FsAt d a s) :
    s.pending.length ≤ 4 := by
  obtain ⟨B, hB, -⟩ := _h
  exact hB.1

/-- A count below four, times four, is a lane index below 22. -/
theorem shl_two {v : BitVec 64} (hv : v.toNat < 4) :
    (v <<< 2).ult (BitVec.ofNat 64 22) = true ∧ v <<< 2 = BitVec.ofNat 64 (4 * v.toNat) := by
  rcases (by bv_omega : v = 0#64 ∨ v = 1#64 ∨ v = 2#64 ∨ v = 3#64) with rfl | rfl | rfl | rfl <;>
    decide

/-! ## The sponge -/

/-- **`observe` with four scalars waiting** absorbs into the `duplexed` sponge. -/
theorem observed_duplexed {s : Sponge} (h : s.pending.length = 4) (x : E) :
    observed (duplexed s) x = observed s x := by
  simp [observed, absorb, duplexed, duplex, h, rateScalars]

/-- **The state's bytes after a scalar is stored** past `c < 4` waiting ones (`stored`: its limbs
`x0`, `x1`, `x2` and the tag at lane `4 c`, the count `c + 1`): the bytes of the sponge that
`observe`d it. -/
theorem stateBytes_stored [Kraken.Labels] {env : Env} {d : DataMem} {a : BitVec 64}
    {B : List UInt8} {s : Sponge} {x : E} {c : Nat} {count x0 x1 x2 : Sym}
    (hs : StateBytes B s) (hc : s.pending.length = c) (hc4 : c < 4)
    (hmem : ∀ j < 240, (d.get? (a + BitVec.ofNat 64 j)).getD 0 =
      ((stored count x0 x1 x2 c j).map fun vt => byteOf (vt.1.eval env) vt.2).getD (B.getD j 0))
    (hcount : count.eval env = (c + 1).toUInt64.toBitVec)
    (h0 : ∀ t < 8, byteOf (x0.eval env) t = x.toBytes.getD t 0)
    (h1 : ∀ t < 8, byteOf (x1.eval env) t = x.toBytes.getD (8 + t) 0)
    (h2 : ∀ t < 8, byteOf (x2.eval env) t = x.toBytes.getD (16 + t) 0) :
    StateBytes (bytesOf d a 240) (observed s x) := by
  rw [stored_bytes (length_stateBytes hs) (length_toBytes x) hc4 hmem hcount h0 h1 h2,
    ← absorbBytes_room _ _ (by omega), ← hc]
  exact stateBytes_absorb hs x dsObserve

/-- A byte of a word the environment loads from bytes in memory. -/
theorem byteOf_load_bytes [Kraken.Labels] {env : Env} {r o t : Nat} {bs : List UInt8}
    (h : BytesAt env.mem0 (env.base r) bs) (ht : t < 8) (hlen : o + t < bs.length) :
    byteOf (env.load r o 8) t = bs.getD (o + t) 0 := by
  rw [byteOf_load ht (by omega), h (o + t) hlen, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen]

/-- **The state after the scalar's store**, the state `o` bytes into region `r`: the walk stored
the limbs `x0`, `x1`, `x2` and the tag at lane `4 c` and incremented the count (`stored`); the state
is the sponge's that `observe`d the scalar. -/
theorem fsAt_stored_at [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hsz : o + stateSize ≤ sz) {s : Sponge} {x : E} {c : Nat} (hfs : FsAt env.mem0 (b + BitVec.ofNat 64 o) s)
    (hc : s.pending.length = c) (hc4 : c < 4) {x0 x1 x2 : Sym}
    (hfw : ∀ j < 240, findWrite r (o + j) S.mem =
      stored (.bin .add .W64 (.load r (o + 232) 8) (.lit 1)) x0 x1 x2 c j)
    (h0 : ∀ t < 8, byteOf (x0.eval env) t = x.toBytes.getD t 0)
    (h1 : ∀ t < 8, byteOf (x1.eval env) t = x.toBytes.getD (8 + t) 0)
    (h2 : ∀ t < 8, byteOf (x2.eval env) t = x.toBytes.getD (16 + t) 0) :
    FsAt m.dmem (b + BitVec.ofNat 64 o) (observed s x) := by
  have hSS : stateSize = 240 := rfl
  obtain ⟨B, hB, hat⟩ := hfs
  have hbase : env.base r = b := Env.base_eq hb
  have hBl := length_stateBytes hB
  refine ⟨bytesOf m.dmem (b + BitVec.ofNat 64 o) 240,
    stateBytes_stored (count := .bin .add .W64 (.load r (o + 232) 8) (.lit 1))
    hB hc hc4 (fun j hj => ?_) ?_ h0 h1 h2, bytesAt_bytesOf fun i hi => ?_⟩
  · rw [addr_add, hm.mem r b sz hb (o + j) (by omega), getD_memByte, hfw j hj, ← addr_add, hat j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_count_at (s := s) (by rw [hbase]; exact ⟨B, hB, hat⟩), hc]
    show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1)
    rw [BitVec.ofNat_add]
  · rw [addr_add]
    exact hm.kept_ro hwf _ (hwf.mapped r b sz hb (o + i) (by omega))

/-- **The state after the scalar's store**: the walk stored the limbs `x0`, `x1`, `x2` and the tag
at lane `4 c` of the state at region 1 and incremented its count (`stored`); the state is the
sponge's that `observe`d the scalar. -/
theorem fsAt_stored [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {b : BitVec 64} {sz : Nat} (hb : env.regions[1]? = some (b, sz))
    (hsz : stateSize ≤ sz) {s : Sponge} {x : E} {c : Nat} (hfs : FsAt env.mem0 b s)
    (hc : s.pending.length = c) (hc4 : c < 4) {x0 x1 x2 : Sym}
    (hfw : ∀ j < 240, findWrite 1 j S.mem =
      stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) x0 x1 x2 c j)
    (h0 : ∀ t < 8, byteOf (x0.eval env) t = x.toBytes.getD t 0)
    (h1 : ∀ t < 8, byteOf (x1.eval env) t = x.toBytes.getD (8 + t) 0)
    (h2 : ∀ t < 8, byteOf (x2.eval env) t = x.toBytes.getD (16 + t) 0) :
    FsAt m.dmem b (observed s x) := by
  have h := fsAt_stored_at (o := 0) hm hwf hb (by omega) (by rw [BitVec.add_zero]; exact hfs) hc hc4
    (fun j hj => by rw [Nat.zero_add]; exact hfw j hj) h0 h1 h2
  rwa [BitVec.add_zero] at h

/-! ## A call on a `ProverState` -/

/-- A call of a `ProverState` method: the runtime and the stack its callees take, the runtime's
state, the sponge, the proof's bytes, the openings and their heap, the entry state. Each method's
`Call` extends it with its argument. -/
structure PsCall where
  rt : ProverAsm.Runtime.Runtime
  S : Nat
  σ : ProverAsm.Runtime.RtState
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  h : PsHeap
  m0 : MachineData

namespace PsCall

/-- The `ProverState`'s address. -/
abbrev ps (c : PsCall) : BitVec 64 := reg c.m0 .rdi

/-- The proof's block at the entry. -/
abbrev old (c : PsCall) : List Region := c.h.proof.block 1

end PsCall

section
open ProverAsm.Runtime

/-- The blocks of the openings: their `Vec`'s and each opening's. -/
abbrev PsCall.oblocks (c : PsCall) : List Region :=
  c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)

/-- The openings of the `ProverState`, as at the entry: their `Vec`, its block, each opening's
`Vec<u8>`. -/
@[expose] def OpenAt (c : PsCall) (σ : RtState) (d : DataMem) : Prop :=
  VecHdrAt d (c.ps + BitVec.ofNat 64 openingsOff) c.h.openings c.openings.length ∧
    BlocksLive σ d (c.h.openings.block vecSize) ∧
    ∀ i (hi : i < c.openings.length) (hs : i < c.h.slots.length),
      BytesVecAt σ d (c.h.openings.ptr + BitVec.ofNat 64 (vecSize * i)) c.h.slots[i] c.openings[i]

/-- A block of a `Vec` with a byte is its only block. -/
theorem VecHdr.block_of_lt {hv : VecHdr} {size n : Nat} (h : n < hv.cap.toNat) :
    hv.block size = [(hv.ptr, size * hv.cap.toNat)] := by
  have : hv.cap ≠ 0 := fun h0 => by rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
  simp only [VecHdr.block, ite_eq_right this]

/-- `OpenAt.keep` from the unwritten bytes alone: that they are still mapped follows from `hs`. -/
theorem OpenAt.keep_rt {c : PsCall} {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : OpenAt c σ d) (hs : SameOutside d d' R)
    (hR : ∀ a, R a → ¬InRange (c.ps + BitVec.ofNat 64 openingsOff) vecSize a ∧
      ∀ b ∈ c.oblocks, ¬InRange b.1 b.2 a) : OpenAt c σ d' := by
  obtain ⟨ho, hob, hsl⟩ := h
  have hVS : vecSize = 24 := rfl
  refine ⟨VecHdrAt.keep ho hs fun i hi hr =>
    (hR _ hr).1 (inRange_add (c.ps + BitVec.ofNat 64 openingsOff) hi),
    BlocksLive.keep_rt hob hs fun b hb i hi hr =>
      (hR _ hr).2 b (List.mem_append_left _ hb) (inRange_add b.1 hi), fun i hi hsi => ?_⟩
  have hle := ho.2.2.2
  have hob' := VecHdr.block_of_lt (size := vecSize) (show i < c.h.openings.cap.toNat by omega)
  have hsi' := hsl i hi hsi
  refine BytesVecAt.keep_rt hsi' hs (fun j hj hr => ?_) fun b hb i hi hr =>
    (hR _ hr).2 b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hb⟩)) (inRange_add b.1 hi)
  · rw [addr_add] at hr
    refine (hR _ hr).2 (c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)
      (List.mem_append_left _ (by rw [hob']; exact List.mem_singleton_self _))
      (inRange_add c.h.openings.ptr (n := vecSize * c.h.openings.cap.toNat) ?_)
    rw [hVS] at hj ⊢
    omega

/-- **The openings where memory did not change**: outside their header and blocks. -/
theorem OpenAt.keep {c : PsCall} {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : OpenAt c σ d) (_ : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ a, R a → ¬InRange (c.ps + BitVec.ofNat 64 openingsOff) vecSize a ∧
      ∀ b ∈ c.oblocks, ¬InRange b.1 b.2 a) : OpenAt c σ d' :=
  OpenAt.keep_rt h hs hR

/-- The openings, their blocks still live. -/
theorem OpenAt.relive {c : PsCall} {σ σ' : RtState} {d : DataMem} (h : OpenAt c σ d)
    (hl : ∀ b ∈ c.oblocks, b ∈ σ'.live) : OpenAt c σ' d :=
  ⟨h.1, fun b hb => ⟨hl b (List.mem_append_left _ hb), (h.2.1 b hb).2⟩, fun i hi hsi =>
    ⟨(h.2.2 i hi hsi).1, fun b hb => ⟨hl b (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, List.getElem_mem _, hb⟩)), ((h.2.2 i hi hsi).2.1 b hb).2⟩, (h.2.2 i hi hsi).2.2⟩⟩

/-- `BytesVecAt.keep_proof` from the unwritten bytes alone: that they are still mapped follows from `hs`. -/
theorem BytesVecAt.keep_proof_rt {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {hv : VecHdr} {bytes : List UInt8} (h : BytesVecAt σ d a hv bytes)
    (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange a vecSize p ∧ ∀ b ∈ hv.block 1, ¬InRange b.1 b.2 p) :
    BytesVecAt σ d' a hv bytes :=
  BytesVecAt.keep_rt h hs (fun _ hi hr => (hR _ hr).1 (inRange_add a hi)) fun b hb _ hi hr =>
    (hR _ hr).2 b hb (inRange_add b.1 hi)

/-- **The proof's `Vec` where memory did not change**: outside its header and its block. -/
theorem BytesVecAt.keep_proof {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {hv : VecHdr} {bytes : List UInt8} (h : BytesVecAt σ d a hv bytes)
    (_ : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange a vecSize p ∧ ∀ b ∈ hv.block 1, ¬InRange b.1 b.2 p) :
    BytesVecAt σ d' a hv bytes :=
  BytesVecAt.keep_proof_rt h hs hR

/-- Bytes inside a wider range. -/
theorem inRange_sub {a b p : BitVec 64} {n m : Nat} (h : InRange a n p) (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ b.toNat + m) : InRange b m p := by
  unfold InRange at *
  rw [BitVec.toNat_sub] at *
  have := a.isLt
  have := b.isLt
  have := p.isLt
  omega

/-- A byte unmapped after a run that kept memory mapped was unmapped before. -/
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64} (h : (d'.get? p).isNone) :
    (d.get? p).isNone := by
  cases h' : d.get? p with
  | none => rfl
  | some v =>
    have := hk p (by rw [h']; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)

/-- A block of a `Vec` with elements of `size > 0` bytes has bytes. -/
theorem VecHdr.pos_of_mem {hv : VecHdr} {size : Nat} {b : Region} (h : b ∈ hv.block size)
    (hs : 0 < size) : 0 < b.2 := by
  unfold VecHdr.block at h
  split at h
  · cases h
  · rename_i h0
    rw [List.mem_singleton] at h
    subst h
    have : hv.cap.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by simpa using h'))
    exact Nat.mul_pos hs (Nat.pos_of_ne_zero this)

/-- A `Vec`'s blocks, at most one, are pairwise anything. -/
theorem VecHdr.block_pairwise (hv : VecHdr) (size : Nat) (R : Region → Region → Prop) :
    (hv.block size).Pairwise R := by
  unfold VecHdr.block
  split <;> simp

/-- The openings' blocks have bytes. -/
theorem PsCall.oblock_pos {c : PsCall} {q : Region} (hq : q ∈ c.oblocks) : 0 < q.2 := by
  rcases List.mem_append.mp hq with hq | hq
  · exact VecHdr.pos_of_mem hq (by decide)
  · obtain ⟨v, -, hq⟩ := List.mem_flatMap.mp hq
    exact VecHdr.pos_of_mem hq (by decide)

/-- **The old block swapped for a new one** among disjoint regions: the new apart from the head
and the rest. -/
theorem disj_swap {a : Region} {old new rest : List Region}
    (h : Statement.TranscriptTier.Disjoint (a :: (old ++ rest)))
    (hnew : new.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) (hnw : ∀ b ∈ new, NoWrap b.1 b.2)
    (ha : ∀ b ∈ new, Apart a.1 a.2 b.1 b.2) (hr : ∀ b ∈ new, ∀ q ∈ rest, Apart b.1 b.2 q.1 q.2) :
    Statement.TranscriptTier.Disjoint (a :: (new ++ rest)) := by
  obtain ⟨hnw0, hp⟩ := h
  refine ⟨fun r hr' => ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append] at hr'
    rcases hr' with rfl | hr' | hr'
    · exact hnw0 _ (List.mem_cons_self ..)
    · exact hnw _ hr'
    · exact hnw0 _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr'))
  · rw [List.pairwise_cons, List.pairwise_append] at hp ⊢
    obtain ⟨hpa, -, hpr, -⟩ := hp
    refine ⟨fun r hr' => ?_, hnew, hpr, hr⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact ha r hr'
    · exact hpa r (List.mem_append_right _ hr')

/-- **Clear of the runtime**: the region does not wrap around, is mapped at the entry, holds none
of the runtime's bytes, and is apart from the proof's old block. -/
@[expose] def Clear (c : PsCall) (q : Region) : Prop :=
  NoWrap q.1 q.2 ∧ Mapped c.m0.dmem q.1 q.2 ∧ (∀ i < q.2, ¬c.σ.own (q.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ c.old, Apart q.1 q.2 r.1 r.2

/-- The openings' blocks, live, mapped and not wrapping around. -/
theorem OpenAt.live {c : PsCall} {σ : RtState} {d : DataMem} (h : OpenAt c σ d)
    (hlen : c.h.slots.length = c.openings.length) :
    ∀ b ∈ c.oblocks, b ∈ σ.live ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.1 b hb
  · obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (h.2.2 i (hlen ▸ hi) hi).2.1 b hb

/-- A `Vec<u8>`, its block still live. -/
theorem BytesVecAt.relive {σ σ' : RtState} {d : DataMem} {a : BitVec 64} {hv : VecHdr}
    {bytes : List UInt8} (h : BytesVecAt σ d a hv bytes) (hl : ∀ b ∈ hv.block 1, b ∈ σ'.live) :
    BytesVecAt σ' d a hv bytes :=
  ⟨h.1, fun b hb => ⟨hl b hb, (h.2.1 b hb).2⟩, h.2.2⟩

/-- `ProverStateAt.keep_fs` from the unwritten bytes alone: that they are still mapped follows from `hs`. -/
theorem ProverStateAt.keep_fs_rt {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {s s' : Sponge} {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap}
    (hps : ProverStateAt σ d a s proof O h) (hfs' : FsAt d' a s')
    (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange (a + BitVec.ofNat 64 proofOff) (psSize - proofOff) p ∧
      ¬InRegions h.blocks p)
    (hl : ∀ b ∈ h.blocks, b ∈ σ'.live) : ProverStateAt σ' d' a s' proof O h := by
  obtain ⟨-, hpf, ho, hob, hlen, hsl, hdj⟩ := hps
  have hblk : ∀ {b : Region} {p}, b ∈ h.blocks → InRange b.1 b.2 p → ¬R p :=
    fun hb hp hr => (hR _ hr).2 ⟨_, hb, hp⟩
  have hVS : vecSize = 24 := rfl
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hoff : ∀ {i : Nat}, i < vecSize →
      ¬R (a + BitVec.ofNat 64 openingsOff + BitVec.ofNat 64 i) := fun {i} hi hr => (hR _ hr).1 (by
    rw [addr_add, show openingsOff + i = proofOff + (24 + i) by omega, ← addr_add]
    exact inRange_add _ (by omega))
  have hle := ho.2.2.2
  refine ⟨hfs',
    BytesVecAt.keep_proof_rt (BytesVecAt.relive hpf fun b hb => hl b
      (List.mem_append_left _ (List.mem_append_left _ hb))) hs fun p hr =>
      ⟨fun hp => (hR _ hr).1 (InRange.mono hp (by omega)), fun b hb hp =>
        hblk (List.mem_append_left _ (List.mem_append_left _ hb)) hp hr⟩,
    VecHdrAt.keep ho hs fun i hi => hoff hi,
    fun b hb => ⟨hl b (List.mem_append_left _ (List.mem_append_right _ hb)),
      fun i hi => by
        rw [hs _ (hblk (List.mem_append_left _ (List.mem_append_right _ hb)) (inRange_add b.1 hi))]
        exact (hob b hb).2.1 i hi, (hob b hb).2.2⟩, hlen, fun i hi hsi => ?_, hdj⟩
  have hob' := VecHdr.block_of_lt (size := vecSize) (show i < h.openings.cap.toNat by omega)
  have hsi' := hsl i hi hsi
  have hsb : h.slots[i].block 1 ⊆ h.blocks := fun b hb =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hb⟩)
  refine BytesVecAt.keep_rt (BytesVecAt.relive hsi' fun b hb => hl b (hsb hb)) hs
    (fun j hj hr => ?_) fun b hb i hi hr => hblk (hsb hb) (inRange_add b.1 hi) hr
  · rw [addr_add] at hr
    refine hblk (b := (h.openings.ptr, vecSize * h.openings.cap.toNat))
      (List.mem_append_left _
        (List.mem_append_right _ (by rw [hob']; exact List.mem_singleton_self _)))
      (inRange_add h.openings.ptr ?_) hr
    rw [hVS] at hj ⊢
    omega

/-- **A `ProverState` whose sponge's state changed**: a state of `s'` at `a`, memory unchanged
outside the state's `stateSize` bytes and the `ProverState`'s blocks, these still live in the
runtime's new state. -/
theorem ProverStateAt.keep_fs {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {s s' : Sponge} {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap}
    (hps : ProverStateAt σ d a s proof O h) (hfs' : FsAt d' a s') (_ : Kept d d')
    (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange (a + BitVec.ofNat 64 proofOff) (psSize - proofOff) p ∧
      ¬InRegions h.blocks p)
    (hl : ∀ b ∈ h.blocks, b ∈ σ'.live) : ProverStateAt σ' d' a s' proof O h :=
  ProverStateAt.keep_fs_rt hps hfs' hs hR hl


/-- `ProverStateAt.keep` from the unwritten bytes alone: that they are still mapped follows from `hs`. -/
theorem ProverStateAt.keep_rt {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {s : Sponge} {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap}
    (hps : ProverStateAt σ d a s proof O h) (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange a psSize p ∧ ¬InRegions h.blocks p)
    (hl : ∀ b ∈ h.blocks, b ∈ σ'.live) : ProverStateAt σ' d' a s proof O h := by
  have hnw : NoWrap a psSize := hps.2.2.2.2.2.2.1 _ List.mem_cons_self
  exact ProverStateAt.keep_fs_rt hps (FsAt.keep hps.1 hs fun i hi hr => (hR _ hr).1 (inRange_add a (by
    simp only [stateSize, psSize] at hi ⊢; omega))) hs
    (fun p hr => ⟨fun hp => (hR _ hr).1 (InRange.of_off hp (by decide) hnw), (hR _ hr).2⟩) hl

/-- **A `ProverState` where memory did not change**: outside its `psSize` bytes and its blocks,
these still live in the runtime's new state. -/
theorem ProverStateAt.keep {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {s : Sponge} {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap}
    (hps : ProverStateAt σ d a s proof O h) (_ : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange a psSize p ∧ ¬InRegions h.blocks p)
    (hl : ∀ b ∈ h.blocks, b ∈ σ'.live) : ProverStateAt σ' d' a s proof O h :=
  ProverStateAt.keep_rt hps hs hR hl
end

end

end ProverAsm.Transcript.X64Tier
