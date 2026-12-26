module

public import ProverAsm.Transcript.X64Tier.SampleVec.Exec
public import ProverAsm.Transcript.X64Tier.Common
public import ProverX64V3Clmul.Runtime.Common
public import NativeProver.Transcript.Bytes
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `sample_vec`'s facts at its cuts

- The sponges: `sampledN_succ` (one challenge more), `tagOf` (the ground's tag word),
  `sampled_none` (with no ground challenge, `sample` is `duplex`'s).
- Bytes: `F192At.of_bytes` (an `F192`'s 24 bytes are its limbs, `F192At`), `copy24` (24 bytes a walk
  copied by three loads and stores), `fsAt_cleared` (the state with its tag cleared).
- `Out`: the runtime's memory and the callees' stack below the frame. `Mal`: what `malloc` did and
  memory since (`W`). `Solid`, `buf_apart`, `mal_same`: the block is apart from every range of the
  precondition, which stays as at the entry outside `W`.
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (sampledN)

/-! ## The sponges -/

section

@[expose] public section

/-- The ground's tag word of a sponge: `1` when a challenge waits. -/
def tagOf (s : Sponge) : BitVec 64 := if s.ground.isSome then 1#64 else 0#64

end

public section

/-- **One challenge more**: the first `n + 1` are the first `n` and the one their sponge draws. -/
theorem sampledN_succ (sp : Sponge) (n : Nat) :
    sampledN sp (n + 1) =
      ((sampledN sp n).1 ++ [(sampled (sampledN sp n).2).1], (sampled (sampledN sp n).2).2) := by
  induction n generalizing sp with
  | zero => rfl
  | succ n ih =>
    show ((sampled sp).1 :: (sampledN (sampled sp).2 (n + 1)).1,
      (sampledN (sampled sp).2 (n + 1)).2) = _
    rw [ih]
    rfl

theorem length_sampledN (sp : Sponge) (n : Nat) : (sampledN sp n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sampledN_succ, List.length_append, ih, List.length_singleton]

/-- With no challenge waiting, `sample` is `duplex`'s challenge and sponge. -/
theorem sampled_none {s : Sponge} (hg : s.ground = none) :
    sampled s = (challengeOf (duplexed s).state, duplexed s) := by
  simp [sampled, squeeze, hg, duplexed]

/-- `sample` leaves no challenge waiting. -/
theorem sampled_ground (s : Sponge) : (sampled s).2.ground = none := by
  cases hg : s.ground <;> simp [sampled, squeeze, hg, duplex]

/-! ## Bytes -/

/-- A word's 8 little-endian bytes, as `leBytes` and as `wordBytes`. -/
theorem leBytes_wordBytes (w : UInt64) : ProverAsm.Statement.leBytes 8 w.toNat = wordBytes w := by
  apply List.ext_getElem (by simp [ProverAsm.Statement.leBytes, wordBytes])
  intro i h1 h2
  simp only [ProverAsm.Statement.leBytes, wordBytes, List.getElem_map, List.getElem_range]
  simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range] at h1
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [this, Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  omega

/-- The bytes of a prefix. -/
theorem BytesAt.take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat) :
    BytesAt d a (bs.take n) := fun i hi ↦ by
  rw [List.length_take] at hi
  rw [List.getElem_take]
  exact h i (by omega)

/-- A `K`'s 8 bytes are its word (`KAt`). -/
theorem kAt_of_bytes {d : DataMem} {a : BitVec 64} {y : K} (h : BytesAt d a y.toBytes) :
    ProverAsm.Statement.KAt (fun _ ↦ True) d a y :=
  ⟨by have := y.lane.toNat_lt; simpa using this, by rw [leBytes_wordBytes]; exact h,
    fun _ _ ↦ trivial⟩

/-- **An `F192`'s 24 bytes are its limbs** (`F192At`), the converse of `Ood`'s `F192At.bytes`. -/
theorem F192At.of_bytes {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) :
    ProverAsm.Statement.F192At (fun _ ↦ True) d a x := by
  have hl : ∀ y : K, y.toBytes.length = 8 := fun y ↦ by simp [K.toBytes, wordBytes]
  have hx : x.toBytes = x.c0.toBytes ++ (x.c1.toBytes ++ x.c2.toBytes) := by
    simp [E.toBytes, E.limb]
  rw [hx] at h
  refine ⟨kAt_of_bytes ?_, kAt_of_bytes ?_, kAt_of_bytes ?_⟩
  · have := BytesAt.take h 8
    rwa [List.take_left' (hl _)] at this
  · have := BytesAt.take (BytesAt.drop h 8) 8
    rwa [List.drop_left' (hl _), List.take_left' (hl _)] at this
  · have := BytesAt.drop h 16
    rwa [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, List.drop_left' (hl _),
      List.drop_left' (hl _), show (8 + 8 : Nat) = 16 from rfl] at this

/-- **24 bytes a walk copied** into region `r` by three 8-byte loads from `o'` of region `r'` and
stores. -/
theorem copy24 [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hsz : 24 ≤ sz)
    {r' o' : Nat} {bs : List UInt8} (hlen : bs.length = 24)
    (hsrc : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs)
    (hw : ∀ j < 24, findWrite r j S.mem = some (.load r' (o' + 8 * (j / 8)) 8, j % 8)) :
    BytesAt m.dmem b bs := by
  intro j hj
  have hj24 : j < 24 := hlen ▸ hj
  rw [hm.mem r b sz hb j (by omega)]
  unfold memByte
  rw [hw j hj24]
  simp only [Sym.eval]
  rw [byteOf_load (Nat.mod_lt _ (by decide)) le_rfl,
    show o' + 8 * (j / 8) + j % 8 = o' + j by omega, ← addr_add, hsrc j hj]
  rfl

/-- The 8 bytes of the word `0`. -/
theorem byteOf_zero_bytes : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = wordBytes 0 := by
  decide

/-- **The state with its tag cleared**: the 8 bytes `0` at `a`, the next 232 as they were, are a
state of the sponge with no challenge waiting, the one `sample` leaves when one waited. -/
theorem fsAt_cleared {d d' : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s)
    (h0 : BytesAt d' a ((List.range 8).map (byteOf (BitVec.ofNat 64 0))))
    (hs : ∀ j < 232, d'.get? (a + BitVec.ofNat 64 (8 + j)) = d.get? (a + BitVec.ofNat 64 (8 + j))) :
    ∃ B, StateBytes B s ∧ BytesAt d a B ∧ BytesAt d' a (wordBytes 0 ++ B.drop 8) := by
  obtain ⟨B, hB, hat⟩ := h
  have hBl := NativeProver.Transcript.length_stateBytes hB
  refine ⟨B, hB, hat, BytesAt.append (by rw [← byteOf_zero_bytes]; exact h0) fun j hj ↦ ?_⟩
  rw [List.length_drop, hBl] at hj
  rw [show (wordBytes 0).length = 8 by simp [wordBytes], addr_add, hs j (by simp [stateSize] at hj; omega),
    hat (8 + j) (by rw [hBl]; simp [stateSize] at hj ⊢; omega), List.getElem_drop]

/-- **The tag word of a state**: `tagOf` of its sponge. -/
theorem load_tagOf [Kraken.Labels] {env : Env} {r : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r) s) : env.load r 0 8 = tagOf s := by
  obtain ⟨B, hB, hat⟩ := h
  have h8 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 0) (B.take 8) := fun i hi ↦ by
    rw [List.length_take] at hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hat i (by omega),
      List.getElem_take]
  cases hg : s.ground with
  | none =>
    rw [NativeProver.Transcript.take_tag hB hg] at h8
    rw [NativeRustcProverX64.Transcript.load_word h8]
    simp [tagOf, hg]
  | some c =>
    rw [(NativeProver.Transcript.stateBytes_ground hB hg).1] at h8
    rw [NativeRustcProverX64.Transcript.load_word h8]
    simp [tagOf, hg]

end

end

/-! ## The function's memory -/

@[expose] public section

/-- The number of challenges, RDX at the entry. -/
abbrev nOf (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- The function's frame below the entry's RSP. -/
abbrev Frame (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 frameSize) frameSize

/-- The callees' stack: the `N - 112` bytes below the frame. -/
abbrev Below (N : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 N) (N - frameSize)

/-- The outer memory: the runtime's, and the callees' stack. -/
def Out (N : Nat) (σ : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ.own a ∨ Below N m0 a

/-- What the function writes after `malloc`'s return: the frame, the callees' stack, `out`, the
transcript's state, the block. -/
def W (N : Nat) (m0 : MachineData) (buf : BitVec 64) (a : BitVec 64) : Prop :=
  Frame m0 a ∨ Below N m0 a ∨ InRange (reg m0 .rdi) 24 a ∨ InRange (reg m0 .rsi) stateSize a ∨
    InRange buf (24 * nOf m0) a

/-- The base of `malloc`'s GOT slot, ghost 18. -/
def Labs [Kraken.Labels] (g : Nat → BitVec 64) : Prop := g 18 = gotAddr "malloc"

/-- What `malloc` did, called from `m1` with RSP the frame's base, returning `buf` in `m2`, and
memory since at `d` (`W`). -/
def Mal [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (m0 : MachineData)
    (buf : BitVec 64) (d : MachineData) : Prop :=
  0 < nOf m0 ∧ nOf m0 < 384307168202282326 ∧
    ∃ (m1 m2 : MachineData) (σ' : RtState),
      reg m1 .rdi = BitVec.ofNat 64 (24 * nOf m0) ∧
      rspOf m1 = rspOf m0 - BitVec.ofNat 64 frameSize ∧ SameOutside m0.dmem m1.dmem (Frame m0) ∧
      KeptRel (rtRel σ.own) m0.dmem m1.dmem ∧
      Allocated rt Sm σ σ' m1 m2 buf (24 * nOf m0) (MallocAligned (24 * nOf m0)) ∧
      Kept m2.dmem d.dmem ∧ SameOutside m2.dmem d.dmem (W N m0 buf) ∧ d.df = false

/-- A range the precondition gives: data memory at the entry, not wrapping, not the runtime's. -/
def Solid (σ : RtState) (m0 : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap a n ∧ ∀ i < n, (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧
    ¬ σ.own (a + BitVec.ofNat 64 i)

end

public section

variable [Kraken.Labels] {rt : Runtime} {Sm N : Nat} {σ : RtState} {m0 : MachineData}

/-- **Memory since `malloc` after a step** that keeps mapped memory and the direction flag and
writes only in `W`. -/
theorem Mal.step {buf : BitVec 64} {d d' : MachineData} (h : Mal rt Sm N σ m0 buf d)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {V : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem V) (hV : ∀ a, V a → W N m0 buf a) :
    Mal rt Sm N σ m0 buf d' := by
  obtain ⟨h1, h2, m1, m2, σ', h3, h4, h5, h6, h7, hk2, hs2, hdf2⟩ := h
  exact ⟨h1, h2, m1, m2, σ', h3, h4, h5, h6, h7, hk2.trans hk,
    (hs2.trans hs).mono fun a h ↦ h.elim id (hV a), hdf.trans hdf2⟩

/-- After `malloc`, the direction flag is clear. -/
theorem Mal.df {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d) :
    d.df = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hmal
  exact h

omit [Kraken.Labels] in
/-- **A byte mapped at `malloc`'s call and not the runtime's is no byte of the block.** -/
theorem handed_ne {S : Nat} {σ σ' : RtState} {m1 m2 : MachineData} {buf : BitVec 64} {n : Nat}
    (hh : Handed S σ σ' (fun _ ↦ False) m1 m2 buf n) {q : BitVec 64}
    (hmap : (m1.dmem.get? q).isSome) (hown : ¬ σ.own q) {i : Nat} (hi : i < n) :
    buf + BitVec.ofNat 64 i ≠ q := by
  rintro rfl
  rcases (hh.2.2 i hi).1 with h | h | h
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact h

omit [Kraken.Labels] in
/-- Ranges that share no byte and do not wrap are apart. -/
theorem apart_of_ne {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    (h : ∀ i < n, ∀ j < n', a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b n' := by
  unfold NoWrap at ha
  unfold Apart
  have := b.isLt
  by_contra hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h (b.toNat - a.toNat) (by omega) 0 (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 (by omega) (a.toNat - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- What `malloc` handed out: the block, live, not wrapping, data memory at `d`, its bytes the
runtime's or not data memory at the entry. -/
theorem Mal.handed {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d)
    (hne : buf ≠ 0) :
    NoWrap buf (24 * nOf m0) ∧ Mapped d.dmem buf (24 * nOf m0) ∧
      ∀ i < 24 * nOf m0, σ.own (buf + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (buf + BitVec.ofNat 64 i) = none := by
  obtain ⟨-, -, m1, m2, σ', -, -, -, hk01, ⟨-, hc, -⟩, hk2, -, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
  · exact absurd h0 hne
  refine ⟨hh.2.1, hh.1.of_kept hk2, fun i hi ↦ ?_⟩
  rcases (hh.2.2 i hi).1 with h | h | h
  · exact .inl h
  · rcases hk01.isNoneRt h with ho | hn
    · exact .inl ho
    · exact .inr (Option.isNone_iff_eq_none.mp hn)
  · exact h.elim

/-- **The block is apart from every solid range.** -/
theorem buf_apart {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d)
    (hne : buf ≠ 0) {a : BitVec 64} {n : Nat} (hs : Solid σ m0 a n) :
    Apart buf (24 * nOf m0) a n := by
  have hn := hmal.1
  obtain ⟨hnw, -, hb⟩ := hmal.handed hne
  refine apart_of_ne (by omega) hs.1 hnw fun i hi j hj he ↦ ?_
  rcases hb i hi with h | h
  · rw [he] at h
    exact (hs.2.2 j hj).2 h
  · have := (hs.2.2 j hj).1
    rw [← he, h] at this
    exact absurd this (by decide)

omit [Kraken.Labels] in
/-- `malloc`'s scratch stack, below the frame, is on the callees' stack. -/
theorem scratch_below {m1 : MachineData} (hr1 : rspOf m1 = rspOf m0 - BitVec.ofNat 64 frameSize)
    (hSm : Sm + frameSize ≤ N) (hN : N ≤ (rspOf m0).toNat) {a : BitVec 64}
    (h : scratch m1 Sm a) : Below N m0 a := by
  unfold scratch InRange at h
  unfold Below InRange
  rw [hr1] at h
  obtain ⟨k, rfl⟩ : ∃ k, N = frameSize + Sm + k := ⟨N - frameSize - Sm, by omega⟩
  have e : a - (rspOf m0 - BitVec.ofNat 64 (frameSize + Sm + k)) =
      a - (rspOf m0 - BitVec.ofNat 64 frameSize - BitVec.ofNat 64 Sm) + BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    ring
  have := (rspOf m0).isLt
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A byte outside what the function writes keeps its value** since the entry: not the
runtime's, data memory at the entry, not on the callees' stack nor in `W`. -/
theorem Mal.same {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d)
    (hSm : Sm + frameSize ≤ N) (hN : N ≤ (rspOf m0).toNat) {a : BitVec 64}
    (hown : ¬ σ.own a) (hmap : (m0.dmem.get? a).isSome) (hW : ¬ W N m0 buf a) :
    d.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨-, -, m1, m2, σ', -, hr1, hso1, hk1, ⟨hpost, -⟩, -, hso2, -⟩ := hmal
  have hF : ¬ Frame m0 a := fun h ↦ hW (.inl h)
  rw [hso2 _ hW, hpost.2.2.2.1 _ fun h ↦ ?_, hso1 _ hF]
  rcases h with h | h | h | h
  · exact hown h
  · exact hW (.inr (.inl (scratch_below hr1 hSm hN h)))
  · exact h
  · rcases hk1.isNoneRt h with ho | hn
    · exact (hown ho).elim
    · rw [Option.isNone_iff_eq_none] at hn
      rw [hn] at hmap
      exact absurd hmap (by decide)

end

end ProverAsm.Transcript.X64Tier.SampleVec
