module

public import ProverX64V3Clmul.BitFold.Call
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `BitFold::new`, x86v3clmul: what the cuts carry

- `RtNow c σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, the function's live blocks
  `blocks` before the caller's, each handed out from the entry;
- `TabsAt c T j d`: tables `0` to `j - 1` in the tables' block `T`, as `bitFoldNew` has them;
- `NibsAt c N e d`: nibble entries `0` to `e - 1` in the nibble block `N`;
- `Rows c`: `n_chunks` is one of `chunkCounts`, eight weights to a byte.

A leaf or a call writes some bytes `R` (`SameOutside`); if none of them is the runtime's or a GOT
slot's (`Safe`), `RtNow` holds after it (`RtNow.keep`), and bytes outside `R` keep their values
(`bytesAt_keep`). The frame, the result and the live blocks are such bytes (`safe_frame`,
`safe_out`, `safe_live`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters

@[expose] public section

/-- A row is `n_chunks` bytes, one of `chunkCounts`, eight weights each. -/
def Rows (c : Call) : Prop := c.len = 8 * c.nc ∧ c.nc ∈ chunkCounts

/-- The runtime at `σ'` in `d`: its state, its memory heapish, the function's live blocks `blocks`
before the caller's, each handed out from the entry. -/
structure RtNow [Kraken.Labels] (c : Call) (σ' : RtState) (blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop where
  at' : RtAt c.rt σ' d.dmem
  own : ∀ p, σ'.own p → Heapish c p
  threads : SameThreads c.σ σ'
  live : σ'.live = blocks ++ c.σ.live
  handed : ∀ b ∈ blocks, Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b.1 b.2

/-- Tables `0` to `j - 1` in the tables' block `T`, as `bitFoldNew` has them. -/
def TabsAt (c : Call) (T : BitVec 64) (j : Nat) (d : DataMem) : Prop :=
  ∀ j' < j, ∀ v < 259, BytesAt d (off T (tableBytes * j' + 24 * v)) (E.toBytes (c.bf.tables j' v))

/-- Nibble entries `0` to `e - 1` in the nibble block `N`, as `bitFoldNew` has them. -/
def NibsAt (c : Call) (N : BitVec 64) (e : Nat) (d : DataMem) : Prop :=
  ∀ e' < e, ∀ h < 2, ∀ i < 32, d.get? (off N (entryBytes * e' + 32 * h + i)) = some (c.bf.nibbles e' h i)

/-- A byte of the runtime's GOT slots. -/
def GotByte [Kraken.Labels] (a : BitVec 64) : Prop :=
  ∃ l ∈ runtimeSyms, ∃ i < 8, a = gotAddr l + BitVec.ofNat 64 i

/-- A byte the function may write with the runtime at `σ'`: none of the runtime's, no GOT slot's. -/
def Safe [Kraken.Labels] (σ' : RtState) (a : BitVec 64) : Prop := ¬σ'.own a ∧ ¬GotByte a

end

public section

/-! ## Keeping bytes -/

theorem bytesAt_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hR : ∀ i < bs.length, ¬R (a + BitVec.ofNat 64 i)) : BytesAt d' a bs := fun i hi =>
  (hs _ (hR i hi)).trans (h i hi)

theorem mapped_kept {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) : Mapped d' a n := fun i hi => hk _ (h i hi)

theorem digitSum_lt (f : Nat → Nat) (hf : ∀ i, f i < 256) : ∀ n,
    ((List.range n).map fun i ↦ f i * 256 ^ i).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := digitSum_lt f hf n
    have := hf n
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    nlinarith

theorem digitSum_digit (f : Nat → Nat) (hf : ∀ i, f i < 256) : ∀ n j, j < n →
    ((List.range n).map fun i ↦ f i * 256 ^ i).sum / 256 ^ j % 256 = f j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    have hlt := digitSum_lt f hf n
    have hfn := hf n
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases Nat.lt_or_ge j n with hj | hj
    · have ih := digitSum_digit f hf n j hj
      have hp : 256 ^ n = 256 ^ j * (256 * 256 ^ (n - j - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm (f n) (256 ^ j), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ ((Nat.pow_pos (by decide))), Nat.add_mod,
        show f n * (256 * 256 ^ (n - j - 1)) = 256 * (256 ^ (n - j - 1) * f n) by ring,
        Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, ih]
    · have hjn : j = n := by omega
      subst hjn
      rw [Nat.add_mul_div_right _ _ ((Nat.pow_pos (by decide))),
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hfn]

/-- **The bytes of a word in memory**: an 8-byte `WordAt` of `x` holds `x`'s bytes. -/
theorem bytes_of_wordAt {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  intro i hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  have hw := h.2
  unfold wordOf at hw
  have hd := digitSum_digit (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun _ ↦ UInt8.toNat_lt _) 8 i hi
  rw [hw, hb] at hd
  simp only [Option.getD_some] at hd
  rw [hb, Sym.byteOf, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', Nat.pow_mul, ← hd]

variable [Kraken.Labels]

/-- **The runtime after writes it allows**: none of the bytes written is the runtime's or a GOT
slot's. -/
theorem RtNow.keep {c : Call} {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : RtNow c σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → Safe σ' a) : RtNow c σ' bl d' := by
  obtain ⟨⟨hinv, ⟨hla1, hla2, hla3⟩, ⟨hg1, hg2⟩⟩, hown, hth, hlive, hhand⟩ := h
  refine ⟨⟨c.rt.inv_frame σ' _ _ hinv fun p hp => hs p fun hr => (hR p hr).1 hp,
    ⟨hla1, hla2, fun b hb => ⟨mapped_kept hk (hla3 b hb).1, (hla3 b hb).2⟩⟩,
    ⟨fun l hl => ⟨⟨mapped_kept hk (hg1 l hl).1.1, ?_⟩, (hg1 l hl).2⟩, hg2⟩⟩, hown, hth, hlive,
    fun b hb => ⟨mapped_kept hk (hhand b hb).1, (hhand b hb).2⟩⟩
  rw [← (hg1 l hl).1.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [hs _ fun hr => (hR _ hr).2 ⟨l, hl, i, by simpa using hi, rfl⟩]

/-- A byte of a live block is safe. -/
theorem safe_live {rt : Runtime} {σ' : RtState} {d : DataMem} (hat : RtAt rt σ' d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ'.live) {i : Nat} (hi : i < b.2) : Safe σ' (b.1 + BitVec.ofNat 64 i) := by
  refine ⟨hat.2.1.1 b hb i hi, fun ⟨l, hl, j, hj, he⟩ => ?_⟩
  have hga := hat.2.2.2.1 b hb l hl j hj
  rw [← he] at hga
  exact hga (inRange_of_lt _ hi)

omit [Kraken.Labels] in
/-- A byte of a clean region is none of the runtime's while its memory is heapish. -/
theorem not_own_clean {c : Call} {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat} (hi : i < n) :
    ¬σ'.own (b + BitVec.ofNat 64 i) := fun h => by
  rcases hown _ h with h | h
  · exact hc.2.2 i hi (.inl h)
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- The frame's bytes are safe. -/
theorem safe_frame {c : Call} (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {i : Nat} (hi : i < frameSize + 8) : Safe σ' (c.base + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.frame_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  have hnw := (he.got.1 l hl).2.1
  unfold NoWrap at hnw
  refine he.gotOff l hl j hj ?_
  rw [← he']
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), h4]
  omega

/-- The result's bytes are safe. -/
theorem safe_out {c : Call} (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {i : Nat} (hi : i < outBytes) : Safe σ' (c.out + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.out_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  refine he.outGot l hl j hj ?_
  rw [← he']
  exact inRange_of_lt _ hi

end

end ProverX64V3Clmul.BitFold
