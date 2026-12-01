module

public import X86.Pilot.EqSumsJoin2
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Sym

/-!
# `multilinear::eq_sums`: the blocks through a change

`Tabs.keepX`, `Ab.keepX`, `Slots.keepX`, `Sb.keepX`: `lo` and `hi`, the slots' block, the slots' vectors and the sums'
block through a change `X` that misses them, keeps data memory and the registry at data memory.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop}

omit [XHostV] in
theorem Bk.liveX {p : BitVec 64} {n : Nat} (hb : Bk m d p n) (hn : 0 < n)
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : live d' p = live d p :=
  hl p (by have := hb.fresh.2.2.1 0 hn; rwa [add0] at this)

omit [XHostV] in
theorem Tabs.keepX {lo hi : BitVec 64} (ht : Tabs m d lo hi) (hf : SameOutside d d' X) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) (hxl : ∀ i < 16 * 2 ^ lb m, ¬X (lo + BitVec.ofNat 64 i))
    (hxh : ∀ i < 16 * 2 ^ nh m, ¬X (hi + BitVec.ofNat 64 i)) : Tabs m d' lo hi := by
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  exact ⟨ht.lB.keep hk (ht.lB.liveX (hpos _) hl), ht.hB.keep hk (ht.hB.liveX (hpos _) hl), ht.lh,
    tbl_keep hf hxl ht.lT, tbl_keep hf hxh ht.hT⟩

omit [XHostV] in
theorem Ab.keepX {lo hi a : BitVec 64} (h : Ab m d lo hi a) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : Ab m d' lo hi a :=
  ⟨h.blk.keep hk (h.blk.liveX (by have := bk_pos m; omega) hl), h.apLo, h.apHi⟩

omit [XHostV] in
theorem Slots.keepX {lo hi a : BitVec 64} {ps : Nat → BitVec 64} {b0 : Nat} (h : Slots m d lo hi a ps b0)
    (hf : SameOutside d d' X) (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (hxa : ∀ i < 24 * bk m, ¬X (a + BitVec.ofNat 64 i))
    (hxs : ∀ b, b0 ≤ b → b < bk m → ∀ i < 16 * cN m, ¬X (ps b + BitVec.ofNat 64 i)) (hc0 : 0 < cN m) :
    Slots m d' lo hi a ps b0 := by
  have hw : ∀ b o, b < bk m → o + 8 ≤ 24 → word d' (sa a b + n64 o) = word d (sa a b + n64 o) := fun b o hb ho => by
    unfold sa n64
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_keep hf hxa (by omega)
  refine ⟨fun b hb => ?_, fun b hb => (hw b 8 hb (by decide)).trans (h.ptr b hb),
    fun b hb => (hw b 16 hb (by decide)).trans (h.len b hb),
    fun b h1 h2 => (h.blk b h1 h2).keep hk ((h.blk b h1 h2).liveX (by omega) hl),
    fun b h1 h2 t ht => (w128_keep hf (hxs b h1 h2) (by omega)).trans (h.val b h1 h2 t ht), h.ap, h.apLo, h.apHi,
    h.apA⟩
  have := hw b 0 hb (by decide)
  rw [n64, add0] at this
  exact this.trans (h.cap b hb)

omit [XHostV] [AllocModel] in
theorem Caps.keepX {a : BitVec 64} (h : Caps m d a) (hf : SameOutside d d' X)
    (hxa : ∀ i < 24 * bk m, ¬X (a + BitVec.ofNat 64 i)) : Caps m d' a := fun b hb =>
  (word_keep hf hxa (o := 24 * b) (by omega)).trans (h b hb)

omit [XHostV] in
theorem Sb.keepX {lo hi a s : BitVec 64} {ps : Nat → BitVec 64} {b0 : Nat} (h : Sb m d lo hi a s ps b0)
    (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) (hc0 : 0 < cN m) :
    Sb m d' lo hi a s ps b0 :=
  ⟨h.blk.keep hk (h.blk.liveX (by omega) hl), h.apLo, h.apHi, h.apA, h.apS⟩

omit [XHostV] in
/-- A block's bytes outside a fresh block, `Lw` and the registry. -/
theorem Bk.notNew {D : Nat} (hs : Stk (fr D) m) {q p : BitVec 64} {k n : Nat} (hq : Bk m d q k)
    (hF : Fresh d d' p n) : ∀ i < k, ¬(InRange p n (q + BitVec.ofNat 64 i) ∨ Lw D m (q + BitVec.ofNat 64 i) ∨
      InRange base size (q + BitVec.ofNat 64 i)) := fun i hi h => by
  rcases h with h | h
  · have e := EqTab.fresh_none hF h
    have := hq.fresh.2.2.1 i hi
    rw [e] at this
    exact absurd this (by decide)
  · exact hq.notCh hs hi (h.elim .inl (.inr ∘ .inl))

omit [XHostV] in
/-- An address that was data memory is not a fresh block's base. -/
theorem ne_of_fresh {q p : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hn : 0 < n) (hq : (d.get? q).isSome) :
    q ≠ p := fun e => by
  have := hF.2.1 0 hn
  rw [add0, ← e] at this
  rw [this] at hq
  exact absurd hq (by decide)

end

end

end X86.Pilot.EqSums
