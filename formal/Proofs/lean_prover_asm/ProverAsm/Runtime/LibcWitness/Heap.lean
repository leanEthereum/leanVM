module

public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.Bytes

/-!
# The witness's runtime

`wrt`: the runtime of the witness's C library. Its invariant (`HeapInv`) says that the bump word
at `bumpAddr` holds `h`, a multiple of 16 in the heap; the runtime owns the bump word, every heap
byte from `h` on (all of them mapped), the header of every live block (the 8 bytes below it,
holding its size; each block lies below `h`). It reads memory only where the runtime owns it, so it
survives every write elsewhere.
`TOPOLOGY` and `POOL` are the program's statics, not the runtime's.

An allocation of `n` bytes at `h` hands out `q = h + 16`, its header at `h + 8`, and moves the
bump word up to `h + 16 + n` rounded up to 16 (`bumpNext`): `grant σ q n` is the state after, the
block no longer the runtime's and now live.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

@[expose] public section

/-- The bump word's address. -/
abbrev bumpW : BitVec 64 := BitVec.ofNat 64 bumpAddr

/-- `TOPOLOGY`'s and `POOL`'s addresses in the witness host. -/
abbrev topoW : BitVec 64 := 0x8000#64
abbrev poolW : BitVec 64 := 0x8800#64

/-- `GLOBAL_PANIC_COUNT`'s address in the witness host, outside the runtime's memory. -/
abbrev panicW : BitVec 64 := 0x9800#64

/-- The runtime's GOT slots' address in the witness host, outside the runtime's memory. -/
abbrev gotW : BitVec 64 := 0xA000#64

theorem toNat_rsv {b : BitVec 64} {i : Nat} (hb : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ hb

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
