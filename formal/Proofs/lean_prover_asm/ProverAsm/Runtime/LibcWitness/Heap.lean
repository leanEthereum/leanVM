module

public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.Bytes

/-!
# The witness's runtime

`wrt`: the runtime of the witness's C library. Its invariant (`HeapInv`) says that the bump word
at `bumpAddr` holds `h`, a multiple of 16 in the heap; the runtime owns the bump word, every heap
byte from `h` on (all of them mapped), the header of every live block (the 8 bytes below it,
holding its size; each block lies below `h`), and the reserved bytes (`ExtInv`): `TOPOLOGY`
(uninitialized, or one performance worker and no efficiency worker), `POOL`, and while `POOL` is
not initialized the pool's area (`areaW`, the `Pool` and its one worker), all mapped. It reads memory only where the runtime owns it, so it survives every write elsewhere.

An allocation of `n` bytes at `h` hands out `q = h + 16`, its header at `h + 8`, and moves the
bump word up to `h + 16 + n` rounded up to 16 (`bumpNext`): `grant σ q n` is the state after, the
block no longer the runtime's and now live.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

@[expose] public section

/-- The bump word's address. -/
abbrev bumpW : BitVec 64 := BitVec.ofNat 64 bumpAddr

/-- `TOPOLOGY`'s, `POOL`'s and the pool's area's addresses in the witness host. -/
abbrev topoW : BitVec 64 := 0x8000#64
abbrev poolW : BitVec 64 := 0x8800#64
abbrev areaW : BitVec 64 := 0x9000#64

/-- `GLOBAL_PANIC_COUNT`'s address in the witness host, outside the runtime's memory. -/
abbrev panicW : BitVec 64 := 0x9800#64

/-- The runtime's GOT slots' address in the witness host, outside the runtime's memory. -/
abbrev gotW : BitVec 64 := 0xA000#64

/-- The pool's area: the `Pool` (`poolBytes`) and its one worker (`workerBytes`). -/
abbrev areaBytes : Nat := 664

/-- The reserved bytes: `TOPOLOGY`, `POOL` and the pool's area, all below the heap. -/
def Rsv (p : BitVec 64) : Prop := p.toNat < 0x9298

/-- A word of 4 bytes that is not `0`: a `Once` not complete. -/
def Uninit (d : DataMem) (a : BitVec 64) : Prop := ∃ s, WordAt d a 4 s ∧ s ≠ 0

/-- The runtime's bytes outside the heap. -/
structure ExtInv (σ : RtState) (d : DataMem) : Prop where
  topo : ∀ i < 24, σ.own (topoW + BitVec.ofNat 64 i) ∧ (d.get? (topoW + BitVec.ofNat 64 i)).isSome
  topoVal : Uninit d (topoW + 16#64) ∨ (WordAt d topoW 8 1 ∧ WordAt d (topoW + 8#64) 8 0)
  pool : ∀ i < 16, σ.own (poolW + BitVec.ofNat 64 i) ∧ (d.get? (poolW + BitVec.ofNat 64 i)).isSome
  area : Uninit d (poolW + 8#64) →
    ∀ i < areaBytes, σ.own (areaW + BitVec.ofNat 64 i) ∧ (d.get? (areaW + BitVec.ofNat 64 i)).isSome

theorem uninit_congr {d d' : DataMem} {a : BitVec 64}
    (he : ∀ i < 4, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (h : Uninit d' a) : Uninit d a := by
  obtain ⟨s, hs, hs0⟩ := h
  exact ⟨s, hs.of_agree fun i hi => (he i hi).symm, hs0⟩

theorem toNat_rsv {b : BitVec 64} {i : Nat} (hb : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ hb

/-- **The reserved bytes survive** a change that keeps the runtime owning them and their
contents. -/
theorem ExtInv.mono {σ σ' : RtState} {d d' : DataMem} (h : ExtInv σ d)
    (hown : ∀ p, Rsv p → σ.own p → σ'.own p) (he : ∀ p, Rsv p → d'.get? p = d.get? p) :
    ExtInv σ' d' := by
  have rt : ∀ i < 24, Rsv (topoW + BitVec.ofNat 64 i) := fun i hi => by
    unfold Rsv; rw [toNat_rsv (by simp; omega)]; simp; omega
  have rp : ∀ i < 16, Rsv (poolW + BitVec.ofNat 64 i) := fun i hi => by
    unfold Rsv; rw [toNat_rsv (by simp; omega)]; simp; omega
  have ra : ∀ i < areaBytes, Rsv (areaW + BitVec.ofNat 64 i) := fun i hi => by
    have hi' : i < 664 := hi
    unfold Rsv; rw [toNat_rsv (by simp; omega)]; simp; omega
  have rt16 : ∀ i < 4, topoW + 16#64 + BitVec.ofNat 64 i = topoW + BitVec.ofNat 64 (16 + i) :=
    fun i _ => addr_add _ 16 i
  have rp8 : ∀ i < 4, poolW + 8#64 + BitVec.ofNat 64 i = poolW + BitVec.ofNat 64 (8 + i) :=
    fun i _ => addr_add _ 8 i
  have rt8 : ∀ i < 8, topoW + 8#64 + BitVec.ofNat 64 i = topoW + BitVec.ofNat 64 (8 + i) :=
    fun i _ => addr_add _ 8 i
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, fun hu i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := h.topo i hi
    exact ⟨hown _ (rt i hi) h1, by rw [he _ (rt i hi)]; exact h2⟩
  · rcases h.topoVal with hu | ⟨h1, h2⟩
    · obtain ⟨s, hs, hs0⟩ := hu
      exact .inl ⟨s, hs.of_agree fun i hi => by rw [rt16 i hi, he _ (rt _ (by omega))], hs0⟩
    · exact .inr ⟨h1.of_agree fun i hi => he _ (rt i (by omega)),
        h2.of_agree fun i hi => by rw [rt8 i hi, he _ (rt _ (by omega))]⟩
  · obtain ⟨h1, h2⟩ := h.pool i hi
    exact ⟨hown _ (rp i hi) h1, by rw [he _ (rp i hi)]; exact h2⟩
  · obtain ⟨h1, h2⟩ := h.area (uninit_congr (fun i hi => by rw [rp8 i hi, he _ (rp _ (by omega))]) hu) i hi
    exact ⟨hown _ (ra i hi) h1, by rw [he _ (ra i hi)]; exact h2⟩

/-- The reserved bytes survive every write outside the runtime's memory. -/
theorem ExtInv.frame {σ : RtState} {d d' : DataMem} (h : ExtInv σ d)
    (he : ∀ p, σ.own p → d'.get? p = d.get? p) : ExtInv σ d' := by
  have rt16 : ∀ i < 4, topoW + 16#64 + BitVec.ofNat 64 i = topoW + BitVec.ofNat 64 (16 + i) :=
    fun i _ => addr_add _ 16 i
  have rp8 : ∀ i < 4, poolW + 8#64 + BitVec.ofNat 64 i = poolW + BitVec.ofNat 64 (8 + i) :=
    fun i _ => addr_add _ 8 i
  have rt8 : ∀ i < 8, topoW + 8#64 + BitVec.ofNat 64 i = topoW + BitVec.ofNat 64 (8 + i) :=
    fun i _ => addr_add _ 8 i
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, fun hu i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := h.topo i hi
    exact ⟨h1, by rw [he _ h1]; exact h2⟩
  · rcases h.topoVal with hu | ⟨h1, h2⟩
    · obtain ⟨s, hs, hs0⟩ := hu
      exact .inl ⟨s, hs.of_agree fun i hi => by rw [rt16 i hi, he _ (h.topo _ (by omega)).1], hs0⟩
    · exact .inr ⟨h1.of_agree fun i hi => he _ (h.topo i (by omega)).1,
        h2.of_agree fun i hi => by rw [rt8 i hi, he _ (h.topo _ (by omega)).1]⟩
  · obtain ⟨h1, h2⟩ := h.pool i hi
    exact ⟨h1, by rw [he _ h1]; exact h2⟩
  · obtain ⟨h1, h2⟩ := h.area (uninit_congr (fun i hi => by
      rw [rp8 i hi, he _ (h.pool _ (by omega)).1]) hu) i hi
    exact ⟨h1, by rw [he _ h1]; exact h2⟩

/-- The heap's state at bump value `h`. -/
structure HeapInv (σ : RtState) (d : DataMem) (h : Nat) : Prop where
  bump : WordAt d bumpW 8 h
  lo : heapStart ≤ h
  hi : h ≤ heapEnd
  al : h % 16 = 0
  ownBump : ∀ i < 8, σ.own (bumpW + BitVec.ofNat 64 i)
  free : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < heapEnd → σ.own p ∧ (d.get? p).isSome
  live : ∀ b ∈ σ.live, heapStart + 16 ≤ b.1.toNat ∧ b.1.toNat ≤ h ∧
    WordAt d (b.1 - 8#64) 8 b.2 ∧ ∀ i < 8, σ.own (b.1 - 8#64 + BitVec.ofNat 64 i)
  ext : ExtInv σ d

theorem HeapInv.frame {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (he : ∀ p, σ.own p → d'.get? p = d.get? p) : HeapInv σ d' h where
  bump := hi.bump.of_agree fun i hi' => he _ (hi.ownBump i hi')
  lo := hi.lo
  hi := hi.hi
  al := hi.al
  ownBump := hi.ownBump
  free p h1 h2 := by
    obtain ⟨ho, hm⟩ := hi.free p h1 h2
    exact ⟨ho, by rw [he p ho]; exact hm⟩
  live b hb := by
    obtain ⟨h1, h2, h3, h4⟩ := hi.live b hb
    exact ⟨h1, h2, h3.of_agree fun i hi' => he _ (h4 i hi'), h4⟩
  ext := hi.ext.frame he

/-- **The witness's runtime.** -/
def wrt : Runtime where
  Inv σ d := ∃ h, HeapInv σ d h
  inv_frame _ _ _ := fun ⟨h, hi⟩ he => ⟨h, hi.frame he⟩

/-- The state after handing out the `n` bytes at `q`. -/
def grant (σ : RtState) (q : BitVec 64) (n : Nat) : RtState :=
  ⟨fun p => σ.own p ∧ ¬ InRange q n p, (q, n) :: σ.live⟩

/-- The bump value after an allocation of `n` bytes at `h`. -/
def bumpNext (h n : Nat) : Nat := (h + 16 + n + 15) / 16 * 16

/-! ## Bytes and words -/

theorem byteOf_eq (x : BitVec 64) (i : Nat) : byteOf x i = UInt8.ofNat (x.toNat / 256 ^ i) := by
  rw [byteOf, Nat.pow_mul]

/-- The 8 bytes of a value written little-endian are its word. -/
theorem wordAt_of_byteOf {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (byteOf x))) : WordAt d a 8 x.toNat :=
  wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi => by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, byteOf_eq]

/-- An environment's load of 8 bytes that hold the word `v`. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- Two intervals that do not wrap and share no address are apart, the second nonempty and the
first's start apart from it even when it is empty. -/
theorem apart_of_disjoint {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn' : 0 < n') (h : ∀ i < max n 1, ∀ j < n', a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    Apart a n b n' := by
  unfold NoWrap at ha hb
  have := hb
  unfold Apart
  apply Classical.byContradiction
  intro hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h (b.toNat - a.toNat) (by omega) 0 hn'
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 (by omega) (a.toNat - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

end

end ProverAsm.Runtime.LibcWitness
