module

public import X86.Pilot.SOCS0Post

/-!
# `stack_open::commit`: the `ProverData` through later steps

`PDB`: the bytes of a `ProverData`'s blocks (codeword, levels' headers, each level's nodes). A step whose writes miss
the 64 bytes at `o` and `PDB`, keeping data memory and the registry's entries there, keeps `PDAt` and `PDB`
(`PDAt.keep`).
-/

namespace X86.Pilot.SOCFresh

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.StackOpenPs
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.WhirCommit (Args Blk LevelAt)

@[expose] public section

/-- The bytes of the blocks of a `ProverData` at `o`. -/
def PDB (a : Args) (d : DataMem) (o q : BitVec 64) : Prop :=
  InRange (word d (at' o 8)) (8 * a.cwCap) q ∨ InRange (word d (at' o 32)) (24 * (word d (at' o 24)).toNat) q ∨
    ∃ k ≤ a.ld, InRange (word d (at' (word d (at' o 32)) (24 * k + 8))) (32 * 2 ^ (a.ld - k)) q

theorem cwLen_le (a : Args) : a.cwLen ≤ a.cwCap := by
  unfold Args.cwCap
  omega

theorem cwCap_pos (a : Args) (h : 0 < a.cwLen) : 0 < a.cwCap := by
  unfold Args.cwCap
  omega

/-- A byte at `p + o + j` of a range `(p, n)` with `o + j < n`. -/
theorem inR2 {p : BitVec 64} {o j n : Nat} (h : o + j < n) :
    InRange p n (p + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inR h

theorem inR0 {p : BitVec 64} {n : Nat} (h : 0 < n) : InRange p n p := by
  have := inR (a := p) h
  rwa [BitVec.add_zero] at this

/-- `p + (q - p) = q`. -/
theorem add_sub_q (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- A byte of a fresh block: not data memory at `d0`, data memory at `d`, outside the registry. -/
theorem blk_byte {d0 d : DataMem} {p : BitVec 64} {n : Nat} (h : Blk d0 d p n) {q : BitVec 64} (hq : InRange p n q) :
    d0.get? q = none ∧ (d.get? q).isSome ∧ ¬InRange base size q := by
  have hq' : (q - p).toNat < n := hq
  have e := add_sub_q p q
  refine ⟨by rw [← e]; exact h.fresh _ hq', by rw [← e]; exact h.map _ hq', fun hb => ?_⟩
  rw [← e] at hb
  exact not_inRange_of_apart h.rg h.nw base_nw hq' hb

omit [XHost] in
/-- A byte of a `ProverData`'s blocks: fresh since `d0`. -/
theorem pdb_byte {a : Args} {d0 d : DataMem} {o : BitVec 64} (h : PDAt a d0 d o) {q : BitVec 64}
    (hq : PDB a d o q) : d0.get? q = none ∧ (d.get? q).isSome ∧ ¬InRange base size q := by
  rcases hq with hq | hq | ⟨k, hk, hq⟩
  · exact blk_byte h.cwB hq
  · exact blk_byte h.lvB hq
  · exact blk_byte (h.lv k hk).blk (by simpa only [at'] using hq)

omit [XHost] in
/-- **The `ProverData` kept.** -/
theorem PDAt.keep {a : Args} {d0 d d' : DataMem} {o : BitVec 64} (h : PDAt a d0 d o) (hpos : 0 < a.cwLen)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (ho : ∀ q, X q → ¬InRange o 64 q)
    (hb : ∀ q, X q → ¬PDB a d o q) (hl : ∀ q, PDB a d o q → live d' q = live d q) (hk : Kept d d') :
    PDAt a d0 d' o ∧ ∀ q, PDB a d' o q ↔ PDB a d o q := by
  have hw : ∀ off, off + 8 ≤ 64 → word d' (at' o off) = word d (at' o off) := fun off hoff =>
    hf.word fun j hj hx => ho _ hx (inR2 (by omega))
  have hwb : ∀ {p : BitVec 64} {n : Nat}, (∀ q, InRange p n q → PDB a d o q) → ∀ off, off + 8 ≤ n →
      word d' (at' p off) = word d (at' p off) := fun hin off hoff =>
    hf.word fun j hj hx => hb _ hx (hin _ (inR2 (by omega)))
  have hblk : ∀ {p : BitVec 64} {n : Nat}, 0 < n → (∀ q, InRange p n q → PDB a d o q) → Blk d0 d p n →
      Blk d0 d' p n := fun hn hin hB =>
    ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, (hl _ (hin _ (inR0 hn))).trans hB.lv⟩
  obtain ⟨rcap, rlen, rnlv, rrw, rlw, rcwB, rcw, rlcap, rlvB, rlv⟩ := h
  have e8 := hw 8 (by decide)
  have e24 := hw 24 (by decide)
  have e32 := hw 32 (by decide)
  have hcw : ∀ q, InRange (word d (at' o 8)) (8 * a.cwCap) q → PDB a d o q := fun q hq => .inl hq
  have hlvs : ∀ q, InRange (word d (at' o 32)) (24 * (word d (at' o 24)).toNat) q → PDB a d o q :=
    fun q hq => .inr (.inl hq)
  have hlk : ∀ k ≤ a.ld, ∀ q, InRange (word d (at' (word d (at' o 32)) (24 * k + 8))) (32 * 2 ^ (a.ld - k)) q →
      PDB a d o q := fun k hk q hq => .inr (.inr ⟨k, hk, hq⟩)
  have elw : ∀ k ≤ a.ld, ∀ off, off < 24 → off % 8 = 0 →
      word d' (at' (word d (at' o 32)) (24 * k + off)) = word d (at' (word d (at' o 32)) (24 * k + off)) :=
    fun k hk off h1 h2 => hwb hlvs _ (by
      have : k + 1 ≤ (word d (at' o 24)).toNat := by omega
      omega)
  have e0 := hw 0 (by decide)
  simp only [at', BitVec.add_zero] at e0
  refine ⟨⟨by rw [e0]; exact rcap, by rw [hw 16 (by decide)]; exact rlen,
    by rw [hw 40 (by decide)]; exact rnlv, by rw [hw 48 (by decide)]; exact rrw, by rw [hw 56 (by decide)]; exact rlw,
    by rw [e8]; exact hblk (by have := cwCap_pos a hpos; omega) hcw rcwB,
    fun i hi => by rw [e8, hwb hcw _ (by have := cwLen_le a; omega)]; exact rcw i hi,
    by rw [e24]; exact rlcap, by rw [e32, e24]; exact hblk (by omega) hlvs rlvB, fun k hk => ?_⟩, fun q => ?_⟩
  · obtain ⟨l1, l2, l3, l4⟩ := rlv k hk
    have e0 := elw k hk 0 (by decide) (by decide)
    have e16 := elw k hk 16 (by decide) (by decide)
    have ep := elw k hk 8 (by decide) (by decide)
    simp only [at', Nat.add_zero] at e0 e16 ep
    have b3 := hblk (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (hlk k hk) l3
    simp only [at'] at b3
    refine ⟨?_, ?_, ?_, fun t ht j hj => ?_⟩
    · simp only [at'] at e32 ⊢; rw [e32, e0]; exact l1
    · simp only [at'] at e32 ⊢; rw [e32, e16]; exact l2
    · simp only [at'] at e32 ⊢; rw [e32, ep]; exact b3
    have := hwb (hlk k hk) (32 * t + 8 * j) (by
      have : t + 1 ≤ 2 ^ (a.ld - k) := ht
      omega)
    simp only [at'] at e32 this ⊢
    rw [e32, ep, this]
    exact l4 t ht j hj
  · unfold PDB
    rw [e8, e24, e32]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨k, hk, hq⟩ => ⟨k, hk, ?_⟩, fun ⟨k, hk, hq⟩ => ⟨k, hk, ?_⟩⟩)
    · rwa [elw k hk 8 (by decide) (by decide)] at hq
    · rwa [elw k hk 8 (by decide) (by decide)]

end

end

end X86.Pilot.SOCFresh
