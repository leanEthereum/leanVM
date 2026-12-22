module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Elf.X64.Sym.Cfg.At
public import NativeRustcProverX64.Transcript.Proof.ObserveInv

/-!
# What the tier's transcript proofs share

The proofs of `observe` and `add_scalar` (`Observe.lean`, `AddScalar.lean`) on the x86v3clmul
tier, by the cuts of `Elf.X64.Sym.Cfg`, share:

- addresses: a byte of a region apart from another is outside it (`not_inRange_of_apart`), a range
  of a cut's region as `InLim` (`inLim_of_inRange_off`, `inLim_of_mem`, `inLim_cons`);
- bytes kept where a run does not write (`BytesAt.keep`, `FsAt.keep`);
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

/-- The bytes of a suffix. -/
theorem BytesAt.drop {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (o : Nat) :
    BytesAt d (a + BitVec.ofNat 64 o) (bs.drop o) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [addr_add, h (o + i) (by omega), List.getElem_drop]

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

/-- The count of a state, as the environment loads it: the number of waiting scalars. -/
theorem load_count [Kraken.Labels] {env : Env} {r : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r) s) : env.load r 232 8 = BitVec.ofNat 64 s.pending.length := by
  obtain ⟨B, hB, hat⟩ := h
  have := BytesAt.drop hat 232
  rw [drop_count hB] at this
  rw [load_word this]
  rfl

/-- At most four scalars wait. -/
theorem FsAt.count_le {d : DataMem} {a : BitVec 64} {s : Sponge} (_h : FsAt d a s) :
    s.pending.length ≤ 4 := by
  obtain ⟨B, hB, -⟩ := _h
  exact hB.1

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

end

end ProverAsm.Transcript.X64Tier
