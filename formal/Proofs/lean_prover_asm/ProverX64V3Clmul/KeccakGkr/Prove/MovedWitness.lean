module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoop

/-!
# `MovedAt` holds at the code's values (x86-64)

`movedAt_witness`: a memory and `open`'s moved arguments at which `MovedAt c a 512 360` holds, with
the values the code builds: `sums` a `Vec<[F192; 2]>` of `n` entries, capacity `n`, in a block of
`48 n` bytes (`vec![[F192::ZERO; 2]; n]`, directives `886`–`890`); `eq`, `committed_weights` and
`block_weights` `Vec<F192>`s of capacity their length, each in its own block. A layout that
misplaces a field or sizes a block too small (`24` bytes an entry of `sums`) makes `MovedAt`
unsatisfiable, and the proofs that take it vacuous: then this module fails to build.

The memory maps every byte (`fullMem`): the four `Vec`s' words in the frame (`wWord`), zero
elsewhere, so the entries are zero; the blocks lie from `2^62` up, the frame below `2^61`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement (VecEAt VecAt SliceAt ElemsAt KAt F192At NatAt BytesIn at' leBytes)
open ProverAsm.Statement.TranscriptTier (InRegions)

@[expose] public section

/-! ## The memory -/

/-- A memory of which every byte is mapped, `v p` at `p`. -/
def fullMem (v : BitVec 64 → UInt8) : DataMem :=
  writeBytes ∅ 0 (fun i ↦ v (BitVec.ofNat 64 i)) (2 ^ 64)

theorem get?_fullMem (v : BitVec 64 → UInt8) (p : BitVec 64) :
    (fullMem v).get? p = some (v p) := by
  have hlt : (p - 0).toNat < 2 ^ 64 := (p - 0).isLt
  rw [fullMem, get?_writeBytes _ _ _ _ _ (Nat.le_refl _), ite_eq_left hlt]
  simp

/-- The blocks' buffers: `sums`', `eq`'s, `committed_weights`', `block_weights`'. -/
def wPs : Nat := 2 ^ 62
def wPe : Nat := 2 ^ 62 + 2 ^ 60
def wPc : Nat := 2 ^ 62 + 2 ^ 61
def wPb : Nat := 2 ^ 63

/-- The frame's words by their index `o / 8` from the frame's base: `sums`' capacity, buffer and
length (`360`), `committed_weights`' (`384`), `block_weights`' (`408`), `eq`'s (`512`). -/
def wWord (n ne nc nb k : Nat) : Nat :=
  if k = 45 ∨ k = 47 then n else if k = 46 then wPs else
  if k = 48 ∨ k = 50 then nc else if k = 49 then wPc else
  if k = 51 ∨ k = 53 then nb else if k = 52 then wPb else
  if k = 64 ∨ k = 66 then ne else if k = 65 then wPe else 0

/-- The witness's byte at frame offset `o`: a frame word's byte in the first `536`, else zero. -/
def wOff (n ne nc nb o : Nat) : UInt8 :=
  if o < 536 then UInt8.ofNat (wWord n ne nc nb (o / 8) / 256 ^ (o % 8) % 256) else 0

/-- The witness's byte at `p`, by its offset from the frame's base. -/
def wByte (c : Call) (n ne nc nb : Nat) (p : BitVec 64) : UInt8 :=
  wOff n ne nc nb (p - c.base).toNat

/-- `open`'s moved arguments: the zero entries, each `Vec` in its block of capacity its length. -/
def wMoved (n ne nc nb : Nat) : OpenMoved where
  eq := Array.replicate ne 0
  ai := ⟨Array.replicate (2 * n) 0, Array.replicate nc 0, Array.replicate nb 0⟩
  eb := (BitVec.ofNat 64 wPe, ne)
  sb := (BitVec.ofNat 64 wPs, n)
  cb := (BitVec.ofNat 64 wPc, nc)
  bb := (BitVec.ofNat 64 wPb, nb)

/-! ## The frame's words -/

section

variable {c : Call} {n ne nc nb : Nat}

theorem at'_fa (e k : Nat) : at' (fa c e) k = fa c (e + k) := by
  rw [at', fa, fa, BitVec.ofNat_add, BitVec.add_assoc]

theorem fa_sub_base (q : Nat) (hq : q < 2 ^ 64) : (fa c q - c.base).toNat = q := by
  rw [fa, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]

theorem inRange_fa {e s o : Nat} (ho : o < s) (he : e + s < 2 ^ 64) :
    InRange (fa c e) s (fa c (e + o)) := by
  have h : fa c (e + o) - fa c e = BitVec.ofNat 64 o := by
    rw [fa, fa, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm (c.base + _),
      BitVec.add_sub_cancel]
  unfold InRange
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ho

theorem wByte_fa {q : Nat} (hq : q < 2 ^ 64) :
    wByte c n ne nc nb (fa c q) = wOff n ne nc nb q := by
  rw [wByte, fa_sub_base q hq]

/-- A frame word: its `8` bytes, in `R`, hold `wWord (q / 8)`. -/
theorem natAt_word {R : BitVec 64 → Prop} {q v : Nat} (h8 : q % 8 = 0) (hq : q + 8 ≤ 536)
    (he : wWord n ne nc nb (q / 8) = v) (hv : v < 256 ^ 8) (hR : ∀ j < 8, R (fa c (q + j))) :
    NatAt R (fullMem (wByte c n ne nc nb)) (fa c q) 8 v := by
  subst he
  refine ⟨hv, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [leBytes, List.length_map, List.length_range] at hj
    have hp : fa c q + BitVec.ofNat 64 j = fa c (q + j) := (at'_fa q j)
    rw [hp, get?_fullMem, wByte_fa (by omega), wOff, ite_eq_left (show q + j < 536 by omega),
      show (q + j) / 8 = q / 8 by omega, show (q + j) % 8 = j by omega]
    simp [leBytes]
  · simp only [leBytes, List.length_map, List.length_range] at hj
    rw [at'_fa]
    exact hR j hj

/-- A frame word as a `WordAt`. -/
theorem wordAt_word {q v : Nat} (h8 : q % 8 = 0) (hq : q + 8 ≤ 536)
    (he : wWord n ne nc nb (q / 8) = v) (hv : v < 256 ^ 8) :
    WordAt (fullMem (wByte c n ne nc nb)) (fa c q) 8 v :=
  wordAt_of_natAt (natAt_word (R := fun _ ↦ True) h8 hq he hv fun _ _ ↦ trivial)

/-! ## The blocks -/

variable (hb : c.base.toNat < 2 ^ 61)
include hb

/-- A byte from `2^62` up is zero. -/
theorem wByte_blk {x : Nat} (hx : 2 ^ 62 ≤ x) (hx' : x < 2 ^ 64) :
    wByte c n ne nc nb (BitVec.ofNat 64 x) = 0 := by
  have hle : c.base ≤ BitVec.ofNat 64 x := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']; omega
  have hsub : (BitVec.ofNat 64 x - c.base).toNat = x - c.base.toNat := by
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']
  rw [wByte, hsub, wOff, ite_eq_right_iff]
  intro h
  omega

/-- A zero `F64` from `2^62` up. -/
theorem natAt_blk {R : BitVec 64 → Prop} {x : Nat} (hx : 2 ^ 62 ≤ x) (hx' : x + 8 ≤ 2 ^ 64)
    (hR : ∀ j < 8, R (BitVec.ofNat 64 (x + j))) :
    NatAt R (fullMem (wByte c n ne nc nb)) (BitVec.ofNat 64 x) 8 0 := by
  refine ⟨by decide, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [leBytes, List.length_map, List.length_range] at hj
    rw [← BitVec.ofNat_add, get?_fullMem, wByte_blk hb (by omega) (by omega)]
    simp only [leBytes, Nat.zero_div, Nat.zero_mod, List.getElem_map]
    rfl
  · simp only [leBytes, List.length_map, List.length_range] at hj
    rw [at', ← BitVec.ofNat_add]
    exact hR j hj

/-- A zero `F192` from `2^62` up. -/
theorem f192At_blk {R : BitVec 64 → Prop} {x : Nat} (hx : 2 ^ 62 ≤ x) (hx' : x + 24 ≤ 2 ^ 64)
    (hR : ∀ j < 24, R (BitVec.ofNat 64 (x + j))) :
    F192At R (fullMem (wByte c n ne nc nb)) (BitVec.ofNat 64 x) 0 := by
  refine ⟨natAt_blk hb hx (by omega) fun j hj ↦ hR j (by omega), ?_, ?_⟩
  · rw [at', ← BitVec.ofNat_add]
    exact natAt_blk hb (by omega) (by omega) fun j hj ↦ by
      rw [Nat.add_assoc]; exact hR (8 + j) (by omega)
  · rw [at', ← BitVec.ofNat_add]
    exact natAt_blk hb (by omega) (by omega) fun j hj ↦ by
      rw [Nat.add_assoc]; exact hR (16 + j) (by omega)

/-- `len` zero `F192`s from `B`, `2^62` or above, a multiple of `8`. -/
theorem sliceAt_blk {R : BitVec 64 → Prop} {B len : Nat} (hB : 2 ^ 62 ≤ B) (h8 : B % 8 = 0)
    (hl : B + 24 * len ≤ 2 ^ 64) (hR : ∀ t < 24 * len, R (BitVec.ofNat 64 (B + t))) :
    SliceAt 24 8 (F192At R) (fullMem (wByte c n ne nc nb)) B (List.replicate len 0) := by
  refine ⟨by omega, h8, by simpa using hl, fun i hi ↦ ?_⟩
  simp only [List.length_replicate] at hi
  rw [List.getElem_replicate]
  exact f192At_blk hb (by omega) (by nlinarith) fun j hj ↦ by
    rw [Nat.add_assoc]; exact hR (24 * i + j) (by nlinarith)

omit hb in
/-- A byte of a block from `B` of `s` bytes. -/
theorem inRegions_blk {B s t : Nat} (hB : B + s ≤ 2 ^ 64) (ht : t < s) :
    InRegions [(BitVec.ofNat 64 B, s)] (BitVec.ofNat 64 (B + t)) := by
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  unfold InRange
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact ht

end

/-! ## The witness -/

/-- **`MovedAt` holds at the code's values**: `sums` of `n` entries (`2 n` `F192`s), capacity `n`,
in its block of `48 n` bytes; `eq`, `committed_weights`, `block_weights` of `ne`, `nc`, `nb`
entries, capacity the same, in blocks of `24` bytes an entry; for any frame below `2^61`. -/
theorem movedAt_witness (c : Call) (hb : c.base.toNat < 2 ^ 61) {n ne nc nb : Nat}
    (hn : n ≤ 2 ^ 40) (hne : ne ≤ 2 ^ 40) (hnc : nc ≤ 2 ^ 40) (hnb : nb ≤ 2 ^ 40) :
    (wMoved n ne nc nb).sb = (BitVec.ofNat 64 wPs, n) ∧
      pairBlock (wMoved n ne nc nb).sb = (BitVec.ofNat 64 wPs, 48 * n) ∧
      (wMoved n ne nc nb).ai.sums.size = 2 * n ∧
      MovedAt c (wMoved n ne nc nb) 512 360 (fullMem (wByte c n ne nc nb)) := by
  have h40 : (2 : Nat) ^ 40 < 256 ^ 8 := by decide
  have hw8 : ∀ k, wWord n ne nc nb k < 256 ^ 8 := by
    intro k; unfold wWord wPs wPc wPb wPe; split_ifs <;> omega
  have hof : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x hx ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have hPs : wPs < 2 ^ 64 := by unfold wPs; decide
  have hPe : wPe < 2 ^ 64 := by unfold wPe; decide
  have hPc : wPc < 2 ^ 64 := by unfold wPc; decide
  have hPb : wPb < 2 ^ 64 := by unfold wPb; decide
  -- a `Vec<F192>` of `len` zeros from `B`, its header at frame byte `e`, in its block
  have vec : ∀ {R : BitVec 64 → Prop} (e B len : Nat), e % 8 = 0 → e + 24 ≤ 536 →
      wWord n ne nc nb (e / 8) = len → wWord n ne nc nb (e / 8 + 1) = B →
      wWord n ne nc nb (e / 8 + 2) = len → len < 2 ^ 63 → 2 ^ 62 ≤ B → B % 8 = 0 →
      B + 24 * len ≤ 2 ^ 64 →
      (∀ o < 24, R (fa c (e + o))) → (∀ t < 24 * len, R (BitVec.ofNat 64 (B + t))) →
      VecEAt R (fullMem (wByte c n ne nc nb)) (fa c e) (List.replicate len 0) := by
    intro R e B len h8 he h0 h1 h2 hlen hB hB8 hl hRf hRb
    refine ⟨len, B, ?_, ?_, ?_, by simp, ?_, sliceAt_blk hb hB hB8 hl hRb⟩
    · exact natAt_word h8 (by omega) h0 (h0 ▸ hw8 (e / 8)) fun j hj ↦ hRf j (by omega)
    · rw [at'_fa]
      exact natAt_word (by omega) (by omega) (by rw [← h1]; congr 1; omega) (h1 ▸ hw8 (e / 8 + 1))
        fun j hj ↦ by rw [Nat.add_assoc]; exact hRf (8 + j) (by omega)
    · rw [at'_fa, List.length_replicate]
      exact natAt_word (by omega) (by omega) (by rw [← h2]; congr 1; omega) (h2 ▸ hw8 (e / 8 + 2))
        fun j hj ↦ by rw [Nat.add_assoc]; exact hRf (16 + j) (by omega)
    · exact hlen
  -- a frame word as a `WordAt`
  have word : ∀ q v, q % 8 = 0 → q + 8 ≤ 536 → wWord n ne nc nb (q / 8) = v →
      WordAt (fullMem (wByte c n ne nc nb)) (fa c q) 8 v := fun q v h8 hq hv ↦
    wordAt_word h8 hq hv (hv ▸ hw8 (q / 8))
  -- the frame's bytes in a header's range
  have hdr : ∀ {e s o : Nat}, o < s → e + s ≤ 536 → InRange (fa c e) s (fa c (e + o)) :=
    fun ho hs ↦ inRange_fa ho (by omega)
  refine ⟨rfl, rfl, by simp [wMoved], ?_⟩
  simp only [MovedAt, wMoved, Array.toList_replicate]
  refine ⟨vec 512 wPe ne (by decide) (by decide) (by simp [wWord]) (by simp [wWord])
      (by simp [wWord]) (by omega) (by unfold wPe; decide) (by unfold wPe; decide)
      (by unfold wPe; omega)
      (fun o ho ↦ .inl (hdr ho (by decide)))
      (fun t ht ↦ .inr (by simpa [vecBlock] using inRegions_blk (by unfold wPe; omega) ht)),
    word 512 ne (by decide) (by decide) (by simp [wWord]),
    word (512 + 8) (BitVec.ofNat 64 wPe).toNat (by decide) (by decide)
      (by rw [hof _ hPe]; simp [wWord]),
    ⟨n, wPs, ?_, ?_, ?_, by simp only [List.length_replicate]; omega,
      by simp only [List.length_replicate]; omega, by omega, ?_⟩,
    word 360 n (by decide) (by decide) (by simp [wWord]),
    word (360 + 8) (BitVec.ofNat 64 wPs).toNat (by decide) (by decide)
      (by rw [hof _ hPs]; simp [wWord]),
    vec (360 + 24) wPc nc (by decide) (by decide) (by simp [wWord]) (by simp [wWord])
      (by simp [wWord]) (by omega) (by unfold wPc; decide) (by unfold wPc; decide)
      (by unfold wPc; omega)
      (fun o ho ↦ .inl (by rw [Nat.add_assoc]; exact hdr (by omega) (by decide)))
      (fun t ht ↦ .inr (by simpa [vecBlock] using inRegions_blk (by unfold wPc; omega) ht)),
    word (360 + 24) nc (by decide) (by decide) (by simp [wWord]),
    word (360 + 32) (BitVec.ofNat 64 wPc).toNat (by decide) (by decide)
      (by rw [hof _ hPc]; simp [wWord]),
    vec (360 + 48) wPb nb (by decide) (by decide) (by simp [wWord]) (by simp [wWord])
      (by simp [wWord]) (by omega) (by unfold wPb; decide) (by unfold wPb; decide)
      (by unfold wPb; omega)
      (fun o ho ↦ .inl (by rw [Nat.add_assoc]; exact hdr (by omega) (by decide)))
      (fun t ht ↦ .inr (by simpa [vecBlock] using inRegions_blk (by unfold wPb; omega) ht)),
    word (360 + 48) nb (by decide) (by decide) (by simp [wWord]),
    word (360 + 56) (BitVec.ofNat 64 wPb).toNat (by decide) (by decide)
      (by rw [hof _ hPb]; simp [wWord])⟩
  -- `sums`: the header at `360`, `2 n` zero `F192`s in the block of `48 n` bytes
  · exact natAt_word (by decide) (by decide) (by simp [wWord]) (by omega)
      fun j hj ↦ .inl (hdr (by omega) (by decide))
  · rw [at'_fa]
    exact natAt_word (by decide) (by decide) (by simp [wWord]) (by unfold wPs; decide)
      fun j hj ↦ .inl (by rw [Nat.add_assoc]; exact hdr (by omega) (by decide))
  · rw [at'_fa, List.length_replicate, show 2 * n / 2 = n by omega]
    exact natAt_word (by decide) (by decide) (by simp [wWord]) (by omega)
      fun j hj ↦ .inl (by rw [Nat.add_assoc]; exact hdr (by omega) (by decide))
  · exact sliceAt_blk hb (by unfold wPs; decide) (by unfold wPs; decide) (by unfold wPs; omega)
      fun t ht ↦ .inr (by
        simpa [pairBlock] using inRegions_blk (s := 48 * n) (by unfold wPs; omega) (by omega))

end

end ProverX64V3Clmul.KeccakGkr.Prove
