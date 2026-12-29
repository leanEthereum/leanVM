module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SearchKit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Plug

/-!
# `Form::add_scaled`: the leaf's insertion, its facts

The key `m` goes in at the edge `i` of the leaf `a` (`vac`). With room (`ks.length < 11`), the keys from
`i` on move a slot on (`memmove`), then their values, then the key's slot takes the clone and `E::ZERO`
and the length grows. In between, the leaf in memory is `Gap`: each key `j` at its slot, one on if it
moved. Memory is as at `vac` (`d0`, where the world holds) but for the leaf's keys and values and the
stack (`Fit`).

- `bytesAt_copied`, `usizesAt_copied`, `esAt_copied`: `memmove`'s copy holds the words it copied.
- `world_not_got`, `world_apart_std`: a byte of `self` or the world's blocks is no GOT slot's, and no
  byte of a `Std0` cut's first six regions.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk usizeAt_congr usizesAt_congr esAt_congr wordAt_congr
  entries_mk weave_length blocks_mk size_le)

set_option Elab.async false

@[expose] public section

/-! ## A leaf's slots -/

/-- Key `kv`'s header at slot `j` of the node at `a`, its buffer holding the monomial. -/
def KeyAt (d : DataMem) (a : BitVec 64) (j : Nat) (kv : KV) : Prop :=
  UsizesAt d (off a (8 + 24 * j)) kv.1 kv.2.1

/-- Key `kv`'s value at slot `j` of the node at `a`. -/
def ValAt (d : DataMem) (a : BitVec 64) (j : Nat) (kv : KV) : Prop :=
  EsAt d (off a (272 + 24 * j)) [kv.2.2]

/-- Key `j`'s slot, one on from `i` if moved. -/
def slot (mv : Bool) (i j : Nat) : Nat := if mv && decide (i ≤ j) then j + 1 else j

/-- **The leaf's keys with a gap at `i`**: key `j` at its slot, the keys (`mk`) and values (`mv`) from `i`
on a slot on. -/
def Gap (d : DataMem) (a : BitVec 64) (ks : List KV) (i : Nat) (mk mv : Bool) : Prop :=
  ∀ j (hj : j < ks.length), KeyAt d a (slot mk i j) ks[j] ∧ ValAt d a (slot mv i j) ks[j]

/-! ## Copies -/

/-- **Bytes copied**: `bs` at `o` past the source are at `o` past the destination. -/
theorem bytesAt_copied {d d' : DataMem} {s t : BitVec 64} {n o : Nat} {bs : List UInt8}
    (hc : BytesAt d' t (NativeRustcX64.bytesOf d s n)) (hb : BytesAt d (off s o) bs) (h : o + bs.length ≤ n) :
    BytesAt d' (off t o) bs := by
  intro i hi
  have := hc (o + i) (by simp [NativeRustcX64.bytesOf]; omega)
  rw [off, addr_add, this]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  have h2 := hb i hi
  rw [off, addr_add] at h2
  rw [h2]
  rfl

theorem usizeAt_copied {d d' : DataMem} {s t : BitVec 64} {n o v : Nat}
    (hc : BytesAt d' t (NativeRustcX64.bytesOf d s n)) (hb : UsizeAt d (off s o) v) (h : o + 8 ≤ n) :
    UsizeAt d' (off t o) v :=
  ⟨hb.1, bytesAt_copied hc hb.2 (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using h)⟩

/-- **A `Vec<usize>`'s header copied**, its buffer's words kept. -/
theorem usizesAt_copied {d d' : DataMem} {s t : BitVec 64} {n o : Nat} {b : Buf} {xs : List Nat}
    (hc : BytesAt d' t (NativeRustcX64.bytesOf d s n)) (hb : UsizesAt d (off s o) b xs) (h : o + 24 ≤ n)
    (hw : ∀ j (hj : j < xs.length), UsizeAt d' (off b.ptr (8 * j)) xs[j]) : UsizesAt d' (off t o) b xs := by
  obtain ⟨⟨h0, h8, h16, hl⟩, -⟩ := hb
  rw [off_add] at h8 h16
  refine ⟨⟨usizeAt_copied hc h0 (by omega), ?_, ?_, hl⟩, hw⟩
  · rw [off_add]; exact usizeAt_copied hc h8 (by omega)
  · rw [off_add]; exact usizeAt_copied hc h16 (by omega)

/-- **A value copied.** -/
theorem esAt_copied {d d' : DataMem} {s t : BitVec 64} {n o : Nat} {x : E}
    (hc : BytesAt d' t (NativeRustcX64.bytesOf d s n)) (hb : EsAt d (off s o) [x]) (h : o + 24 ≤ n)
    (hnw : NoWrap (off t o) 24) : EsAt d' (off t o) [x] :=
  ⟨by simpa using hnw, bytesAt_copied hc hb.2 (by rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length]; simpa using h)⟩


/-! ## The gap -/

/-- A leaf in memory has no gap. -/
theorem gap_leaf {d : DataMem} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    (hn : NodeAt d 0 par (.mk a ks [])) (i : Nat) : Gap d a ks i false false := by
  rw [NodeAt.eq_def] at hn
  intro j hj
  simp only [slot, Bool.false_and]
  exact hn.2.2.2.1 j hj

/-- No gap past the last key. -/
theorem gap_end {d : DataMem} {a : BitVec 64} {ks : List KV} {mk mv : Bool}
    (h : Gap d a ks ks.length false false) : Gap d a ks ks.length mk mv := by
  intro j hj
  have hs : ∀ b, slot b ks.length j = j := fun b => by simp [slot]; omega
  have := h j hj
  simp only [hs] at this ⊢
  exact this


/-- A byte of one of the keys' buffers' words. -/
def InBufs (ks : List KV) (p : BitVec 64) : Prop :=
  ∃ j, ∃ hj : j < ks.length, InRange ks[j].1.ptr (8 * ks[j].2.1.length) p

theorem not_inRange_slot {a : BitVec 64} {o n x w : Nat} (hx : x + w ≤ 2 ^ 64) (hon : o + n ≤ 2 ^ 64)
    (h : x + w ≤ o ∨ o + n ≤ x) : ∀ t < w, ¬InRange (off a o) n (off a x + BitVec.ofNat 64 t) := fun t ht => by
  rw [off, addr_add]
  exact Clone.not_inRange_off (by omega) hon (by omega)

/-- **The gap kept** by memory that changes only at the slots no key uses and off the node and the
buffers. -/
theorem gap_frame {d d' : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} {mk mv : Bool}
    (hg : Gap d a ks i mk mv) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ j (hj : j < ks.length), (∀ t < 24, ¬R (off a (8 + 24 * slot mk i j) + BitVec.ofNat 64 t)) ∧
      (∀ t < 24, ¬R (off a (272 + 24 * slot mv i j) + BitVec.ofNat 64 t)) ∧
      ∀ u < 8 * ks[j].2.1.length, ¬R (ks[j].1.ptr + BitVec.ofNat 64 u)) :
    Gap d' a ks i mk mv := fun j hj => by
  obtain ⟨hk, hv⟩ := hg j hj
  obtain ⟨h1, h2, h3⟩ := hR j hj
  exact ⟨usizesAt_congr hs hk h1 h3, esAt_congr hs hv h2⟩

theorem slot_lt {mv : Bool} {i j L : Nat} (hj : j < L) : slot mv i j < L + 1 := by
  unfold slot; split <;> omega

theorem slot_false (i j : Nat) : slot false i j = j := by simp [slot]

theorem slot_true {i j : Nat} (h : i ≤ j) : slot true i j = j + 1 := by simp [slot, h]

theorem slot_true' {i j : Nat} (h : j < i) : slot true i j = j := by
  simp [slot, show ¬i ≤ j by omega]

/-- **A `memmove` of the keys from `i` on a slot on.** -/
theorem gap_keys {d d' : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} (hL : ks.length ≤ 10)
    (hi : i ≤ ks.length) (hg : Gap d a ks i false false)
    (hc : BytesAt d' (off a (32 + 24 * i)) (NativeRustcX64.bytesOf d (off a (8 + 24 * i)) (24 * (ks.length - i))))
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → InRange (off a (32 + 24 * i)) (24 * (ks.length - i)) p ∨ ¬(InRange a 544 p ∨ InBufs ks p))
    (hbuf : ∀ p, InBufs ks p → ¬InRange a 544 p) :
    Gap d' a ks i true false := by
  have hnode : ∀ x t, x + t < 544 → InRange a 544 (off a x + BitVec.ofNat 64 t) := fun x t h => by
    rw [off, addr_add]; exact Clone.inRange_add h
  have hbufR : ∀ j (hj : j < ks.length), ∀ u < 8 * ks[j].2.1.length, ¬R (ks[j].1.ptr + BitVec.ofNat 64 u) :=
    fun j hj u hu hr => by
      have hb : InBufs ks (ks[j].1.ptr + BitVec.ofNat 64 u) := ⟨j, hj, Clone.inRange_add hu⟩
      rcases hR _ hr with h | h
      · exact hbuf _ hb (Clone.inRange_sub h (by omega) (by omega))
      · exact h (.inr hb)
  -- a byte of the node off the copy's destination is kept
  have hkeep : ∀ x t, x + t < 544 → (x + t < 32 + 24 * i ∨ 32 + 24 * ks.length ≤ x + t) →
      ¬R (off a x + BitVec.ofNat 64 t) := fun x t h1 h2 hr => by
    rcases hR _ hr with h | h
    · rw [off, addr_add] at h
      exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
    · exact h (.inl (hnode _ _ h1))
  intro j hj
  obtain ⟨hk, hv⟩ := hg j hj
  rw [slot_false] at hk hv
  rw [slot_false]
  refine ⟨?_, esAt_congr hs hv fun t ht => hkeep _ _ (by omega) (.inr (by omega))⟩
  by_cases hij : i ≤ j
  · rw [slot_true hij]
    have hk' : UsizesAt d (off (off a (8 + 24 * i)) (24 * (j - i))) ks[j].1 ks[j].2.1 := by
      rw [off_add, show 8 + 24 * i + 24 * (j - i) = 8 + 24 * j by omega]; exact hk
    have := usizesAt_copied hc hk' (by omega) fun u hu => usizeAt_congr hs (hk.2 u hu) fun t ht => by
      rw [off, addr_add]; exact hbufR j hj _ (by omega)
    rw [off_add, show 32 + 24 * i + 24 * (j - i) = 8 + 24 * (j + 1) by omega] at this
    exact this
  · rw [slot_true' (by omega)]
    exact usizesAt_congr hs hk (fun t ht => hkeep _ _ (by omega) (.inl (by omega))) (hbufR j hj)

/-- **A `memmove` of the values from `i` on a slot on.** -/
theorem gap_vals {d d' : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} (hL : ks.length ≤ 10)
    (hi : i ≤ ks.length) (hnw : NoWrap a 544) (hg : Gap d a ks i true false)
    (hc : BytesAt d' (off a (296 + 24 * i)) (NativeRustcX64.bytesOf d (off a (272 + 24 * i)) (24 * (ks.length - i))))
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → InRange (off a (296 + 24 * i)) (24 * (ks.length - i)) p ∨ ¬(InRange a 544 p ∨ InBufs ks p))
    (hbuf : ∀ p, InBufs ks p → ¬InRange a 544 p) :
    Gap d' a ks i true true := by
  have hnode : ∀ x t, x + t < 544 → InRange a 544 (off a x + BitVec.ofNat 64 t) := fun x t h => by
    rw [off, addr_add]; exact Clone.inRange_add h
  have hbufR : ∀ j (hj : j < ks.length), ∀ u < 8 * ks[j].2.1.length, ¬R (ks[j].1.ptr + BitVec.ofNat 64 u) :=
    fun j hj u hu hr => by
      have hb : InBufs ks (ks[j].1.ptr + BitVec.ofNat 64 u) := ⟨j, hj, Clone.inRange_add hu⟩
      rcases hR _ hr with h | h
      · exact hbuf _ hb (Clone.inRange_sub h (by omega) (by omega))
      · exact h (.inr hb)
  have hkeep : ∀ x t, x + t < 544 → (x + t < 296 + 24 * i ∨ 296 + 24 * ks.length ≤ x + t) →
      ¬R (off a x + BitVec.ofNat 64 t) := fun x t h1 h2 hr => by
    rcases hR _ hr with h | h
    · rw [off, addr_add] at h
      exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
    · exact h (.inl (hnode _ _ h1))
  intro j hj
  obtain ⟨hk, hv⟩ := hg j hj
  rw [slot_false] at hv
  by_cases hij : i ≤ j
  · rw [slot_true hij] at hk ⊢
    refine ⟨usizesAt_congr hs hk (fun t ht => hkeep _ _ (by omega) (.inl (by omega))) (hbufR j hj), ?_⟩
    have hv' : EsAt d (off (off a (272 + 24 * i)) (24 * (j - i))) [ks[j].2.2] := by
      rw [off_add, show 272 + 24 * i + 24 * (j - i) = 272 + 24 * j by omega]; exact hv
    show EsAt d' (off a (272 + 24 * (j + 1))) [ks[j].2.2]
    rw [show 272 + 24 * (j + 1) = 296 + 24 * i + 24 * (j - i) by omega, ← off_add]
    refine esAt_copied hc hv' (by omega) ?_
    rw [off_add]; unfold NoWrap at hnw ⊢; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [slot_true' (by omega)] at hk ⊢
    exact ⟨usizesAt_congr hs hk (fun t ht => hkeep _ _ (by omega) (.inl (by omega))) (hbufR j hj),
      esAt_congr hs hv fun t ht => hkeep _ _ (by omega) (.inl (by omega))⟩

/-- **The key in the gap**: the keys with `kv` at `i`, each at its slot. -/
theorem gap_insert {d : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} (hi : i ≤ ks.length) {kv : KV}
    (hg : Gap d a ks i true true) (hk : KeyAt d a i kv) (hv : ValAt d a i kv) :
    ∀ j (hj : j < (ks.insertIdx i kv).length), KeyAt d a j (ks.insertIdx i kv)[j] ∧
      ValAt d a j (ks.insertIdx i kv)[j] := by
  intro j hj
  rw [List.length_insertIdx_of_le_length hi] at hj
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · rw [List.getElem_insertIdx_of_lt h]
    have := hg j (by omega)
    rw [slot_true' h] at this
    exact this
  · rw [List.getElem_insertIdx_self]; exact ⟨hk, hv⟩
  · rw [List.getElem_insertIdx_of_gt h]
    have := hg (j - 1) (by omega)
    rw [slot_true (by omega), show j - 1 + 1 = j by omega] at this
    exact this

/-- A node's parent link: none at the root, else the parent and the edge's index. -/
def ParAt (d : DataMem) (a : BitVec 64) : Option (BitVec 64 × Nat) → Prop
  | none => UsizeAt d a 0
  | some (p, j) => UsizeAt d a p.toNat ∧ WordAt d (off a 536) 2 j

/-- **A leaf from its words**: its length, its parent's link and each key at its slot. -/
theorem nodeAt_leaf_of {d : DataMem} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    (hL : ks.length ≤ 11) (hlen : WordAt d (off a 538) 2 ks.length) (hpar : ParAt d a par)
    (hk : ∀ j (hj : j < ks.length), KeyAt d a j ks[j] ∧ ValAt d a j ks[j]) : NodeAt d 0 par (.mk a ks []) := by
  rw [NodeAt.eq_def]
  refine ⟨hL, hlen, ?_, hk, fun _ => rfl, fun h => absurd h (by omega)⟩
  cases par with
  | none => exact hpar
  | some q => exact hpar

/-- A node's parent link. -/
theorem nodeAt_par {d : DataMem} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    {es : List Node} {h : Nat} (hn : NodeAt d h par (.mk a ks es)) : ParAt d a par := by
  rw [NodeAt.eq_def] at hn
  cases par with
  | none => exact hn.2.2.1
  | some q => exact hn.2.2.1

/-- A parent link kept by memory that agrees on its bytes. -/
theorem parAt_congr {d d' : DataMem} {a : BitVec 64} {par : Option (BitVec 64 × Nat)} (h : ParAt d a par)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ t < 8, ¬R (a + BitVec.ofNat 64 t))
    (hR' : ∀ t < 2, ¬R (off a 536 + BitVec.ofNat 64 t)) : ParAt d' a par := by
  cases par with
  | none => exact usizeAt_congr hs h hR
  | some q => exact ⟨usizeAt_congr hs h.1 hR, wordAt_congr hs h.2 hR'⟩


/-! ## A tree's entries are few -/

/-- The bytes of the blocks, as numbers. -/
def blkSet (bs : List (BitVec 64 × Nat)) : Finset Nat :=
  bs.foldr (fun b U => Finset.Ico b.1.toNat (b.1.toNat + b.2) ∪ U) ∅

theorem mem_blkSet {x : Nat} : ∀ {bs : List (BitVec 64 × Nat)},
    x ∈ blkSet bs ↔ ∃ c ∈ bs, c.1.toNat ≤ x ∧ x < c.1.toNat + c.2
  | [] => by simp [blkSet]
  | b :: bs => by
    simp only [blkSet, List.foldr_cons, Finset.mem_union, Finset.mem_Ico, List.mem_cons]
    rw [show List.foldr (fun b U => Finset.Ico b.1.toNat (b.1.toNat + b.2) ∪ U) ∅ bs = blkSet bs from rfl,
      mem_blkSet]
    constructor
    · rintro (h | ⟨c, hc, h⟩)
      · exact ⟨b, .inl rfl, h⟩
      · exact ⟨c, .inr hc, h⟩
    · rintro ⟨c, rfl | hc, h⟩
      · exact .inl h
      · exact .inr ⟨c, hc, h⟩

theorem blkSet_card : ∀ (bs : List (BitVec 64 × Nat)), bs.Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) →
    (blkSet bs).card = (bs.map (·.2)).sum
  | [], _ => rfl
  | b :: bs, hp => by
    rw [List.pairwise_cons] at hp
    have hd : Disjoint (Finset.Ico b.1.toNat (b.1.toNat + b.2)) (blkSet bs) := by
      rw [Finset.disjoint_left]
      intro x hx hU
      obtain ⟨c, hc, h1, h2⟩ := mem_blkSet.mp hU
      have := hp.1 c hc
      simp only [Finset.mem_Ico] at hx
      unfold Apart at this
      omega
    show (Finset.Ico b.1.toNat (b.1.toNat + b.2) ∪ blkSet bs).card = _
    rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, blkSet_card bs hp.2]
    simp

theorem sum_map_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

theorem sum_map_mul {α : Type} (c : Nat) (f : α → Nat) :
    ∀ (l : List α), (l.map fun x => c * f x).sum = c * (l.map f).sum
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_mul c f l]; ring

/-- **Blocks pairwise apart, none wrapping, have at most `2^64` bytes.** -/
theorem blocks_sum_le {bs : List (BitVec 64 × Nat)} (hp : bs.Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2))
    (hnw : ∀ b ∈ bs, NoWrap b.1 b.2) : (bs.map (·.2)).sum ≤ 2 ^ 64 := by
  rw [← blkSet_card bs hp]
  have : blkSet bs ⊆ Finset.range (2 ^ 64) := by
    intro x hx
    induction bs with
    | nil => simp [blkSet] at hx
    | cons b bs ih =>
      simp only [blkSet, List.foldr_cons, Finset.mem_union, Finset.mem_Ico] at hx
      rcases hx with hx | hx
      · have := hnw b List.mem_cons_self; unfold NoWrap at this; simp; omega
      · exact ih (List.pairwise_cons.mp hp).2 (fun c hc => hnw c (List.mem_cons_of_mem _ hc)) hx
  simpa using Finset.card_le_card this

/-- **A tree's entries, by its nodes' bytes**: `544` times the entries at most eleven times the blocks'
bytes. -/
theorem entries_le_blocks {d : DataMem} : ∀ {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node},
    NodeAt d h par n → 544 * n.entries.length ≤ 11 * (n.blocks.map (·.2)).sum
  | h, par, .mk a ks es, hn => by
    rw [NodeAt.eq_def] at hn
    obtain ⟨hl, -, -, -, h0, hpos⟩ := hn
    have hch : ∀ c ∈ es, 544 * c.entries.length ≤ 11 * (c.blocks.map (·.2)).sum := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hp : 0 < h := by
        rcases Nat.eq_zero_or_pos h with rfl | hp
        · simp [h0 rfl] at hj
        · exact hp
      exact entries_le_blocks ((hpos hp).2 j hj).2
    rw [entries_mk, weave_length, blocks_mk]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.length_map,
      List.map_flatten, List.map_map]
    have hsz := (size_le es).1
    have hsum : 544 * (es.map (fun c => c.entries.length)).sum ≤
        11 * ((es.map (fun c => (c.blocks.map (·.2)).sum))).sum := by
      rw [← sum_map_mul, ← sum_map_mul]
      exact sum_map_le fun c hc => hch c hc
    have hf : ((es.map Node.blocks).map (List.map (·.2))).flatten.sum =
        (es.map fun c => (c.blocks.map (·.2)).sum).sum := by
      rw [List.sum_flatten, List.map_map, List.map_map]; rfl
    have hk : 544 * ks.length ≤ 11 * Node.size es := by omega
    simp only [List.map_map, Function.comp_def] at hf hsum ⊢
    rw [hf]
    omega
termination_by _ _ n => n
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [Node.mk.sizeOf_spec]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
  {d d' : MachineData}

/-- A GOT slot's byte is the function's to read. -/
theorem got_mine_rt (hpre : AddScaledPre rt S σ0 f g tf tg m0) {l : Label} (hm : l ∈ runtimeSyms)
    {i : Nat} (hi : i < 8) : Mine (xs0 m0 tf) σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, hga, -⟩ := pre_parts hpre
  refine ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi, fun ha => ?_⟩
  obtain ⟨r, hr, j, hj, he⟩ := InRegions.cases ha
  rcases List.mem_cons.mp hr with rfl | hr
  · exact blk_not_got hga (by norm_num) hj hm hi he.symm
  · obtain ⟨-, -, hnw, -, hga', -⟩ := blk_ok hpre (List.mem_append_left _ hr)
    exact blk_not_got hga' (by unfold NoWrap at hnw; omega) hj hm hi he.symm

/-- **A byte of `self` or of the world's blocks is no GOT slot's.** -/
theorem worldM_not_got (hpre : AddScaledPre rt S σ0 f g tf tg m0) {bl : List (BitVec 64 × Nat)}
    (hW : WorldM rt σ0 m0 tf σ bl d) {a : BitVec 64} (ha : InRange (reg m0 .rdi) 24 a ∨ InRegions bl a)
    {l : Label} (hm : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) : a ≠ gotAddr l + BitVec.ofNat 64 t := by
  rintro rfl
  have hM := got_mine_rt hpre hm ht
  rcases ha with ha | ha
  · exact hM.2.2.2 ⟨_, List.mem_cons_self, ha⟩
  obtain ⟨b, hb, i, hi, he⟩ := InRegions.cases ha
  rcases hW.2.2.2.1 b hb with hbt | hnb
  · exact hM.2.2.2 ⟨b, List.mem_cons_of_mem _ hbt, he ▸ Clone.inRange_add hi⟩
  · rw [he] at hM
    rcases (hnb.2.2 i hi).1 with h | h
    · exact hM.2.1 h
    · exact hM.not_unm h

/-- **A byte of `self` or of the world's blocks is no GOT slot's.** -/
theorem world_not_got (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hW : World rt σ0 m0 tf σ fc n xs d)
    {a : BitVec 64} (ha : InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks n ++ xs) a) {l : Label}
    (hm : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) : a ≠ gotAddr l + BitVec.ofNat 64 t :=
  worldM_not_got hpre (world_m hW) ha hm ht

/-- **A byte of the world's blocks (`WorldM`'s) is in none of a `Std0` cut's first six regions.** -/
theorem worldM_not_std (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d)
        {D : MachineData}
    {r : Nat} (hr : r < 6) {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g' D).regions[r]? = some (b, sz)) {j : Nat}
    (hj : j < sz) : ¬InRegions bl (b + BitVec.ofNat 64 j) := fun hin => by
  have hC := ctx hpre hS
  rcases Nat.lt_or_ge r 5 with h5 | h5
  · rcases (std_cut hpre hA hc).cases h5 hb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
    · exact (worldM_byte hpre hS hk0 hW (.inr hin)).2.2 (frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2)
    · have hM := hmine j hj
      obtain ⟨b', hb', i, hi, he⟩ := InRegions.cases hin
      rcases hW.2.2.2.1 b' hb' with hbt | hnb
      · exact hM.2.2.2 ⟨b', List.mem_cons_of_mem _ hbt, he ▸ Clone.inRange_add hi⟩
      · rw [he] at hM
        rcases (hnb.2.2 i hi).1 with h | h
        · exact hM.2.1 h
        · exact hM.not_unm h
  · obtain rfl : r = 5 := by omega
    rw [self_region hA hc, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact worldM_not_self hpre hS hW hin (Clone.inRange_add hj)

/-- **A byte of the world's blocks is in none of a `Std0` cut's first six regions.** -/
theorem world_not_std (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hW : World rt σ0 m0 tf σ fc n xs d) {D : MachineData} {r : Nat}
        (hr : r < 6)
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g' D).regions[r]? = some (b, sz)) {j : Nat} (hj : j < sz) :
    ¬InRegions (formBlocks n ++ xs) (b + BitVec.ofNat 64 j) :=
  worldM_not_std hpre hS hA hc hk0 (world_m hW) hr hb hj

/-- **Ranges of the world's blocks (`WorldM`'s), new at a cut and written**: born, apart from each other, from the
frame, the GOT slots and `self`. -/
theorem fresh_worldM_rw (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d) {B : Cut2} (hc : Std0 B = true)
        {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    (hreg : ∀ r, 6 ≤ r → ∀ b sz, (B.regions gB)[r]? = some (b, sz) → r ∈ B.born ∧ 0 < sz ∧
      ∃ t ∈ bl, ∃ o, o + sz ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o)
    (happ : ∀ r r2, 6 ≤ r → 6 ≤ r2 → r ≠ r2 → ∀ b sz b2 sz2, (B.regions gB)[r]? = some (b, sz) →
      (B.regions gB)[r2]? = some (b2, sz2) → Apart b sz b2 sz2) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  have hC := ctx hpre hS
  intro r hr b sz hb
  obtain ⟨hborn, hn, t, ht, o, hos, rfl⟩ := hreg r hr b sz hb
  have hnw := worldM_nowrap hpre hW ht
  unfold NoWrap at hnw
  have hbyte : ∀ i < sz, InRegions bl (t.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi => ⟨t, ht, by rw [addr_add]; exact Clone.inRange_add (by omega)⟩
  have hby := fun i (hi : i < sz) => worldM_byte hpre hS hk0 hW (.inr (hbyte i hi))
  refine ⟨fun i hi => (hby i hi).1, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd hborn h, fun _ i hi => ?_⟩
  · rcases Nat.lt_or_ge r2 6 with h6 | h6
    · have hb2' := hb2
      rw [Cut.regions_get, rs_get hc h6] at hb2
      have hgotb : ∀ l ∈ syms, b2 = gotAddr l → n2 = 8 → Apart (t.1 + BitVec.ofNat 64 o) sz b2 n2 := by
        rintro l hl rfl rfl
        refine apart_of_sep (Q := fun a => ∀ t' < 8, a ≠ gotAddr l + BitVec.ofNat 64 t') hn (by omega)
          (fun i hi => fun t' ht' => worldM_not_got hpre hW (.inr (hbyte i hi)) (syms_runtime hl) ht')
          fun j hj h => h j hj rfl
      match r2, h6 with
      | 0, _ =>
        simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        refine apart_of_sep (Q := fun a => ¬scratchRet m0 S a) hn (by omega) (fun i hi => (hby i hi).2.2)
          fun j hj h => h ?_
        rw [h17]
        exact frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2
      | 1, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        exact hgotb "malloc" (by simp [syms]) (hb2.1.symm.trans hgot.1) hb2.2.symm
      | 2, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        exact hgotb "memcpy" (by simp [syms]) (hb2.1.symm.trans hgot.2.1) hb2.2.symm
      | 3, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        exact hgotb "free" (by simp [syms]) (hb2.1.symm.trans hgot.2.2.1) hb2.2.symm
      | 4, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        exact hgotb "memmove" (by simp [syms]) (hb2.1.symm.trans hgot.2.2.2) hb2.2.symm
      | 5, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        refine apart_of_sep (Q := fun a => ¬InRange (reg m0 .rdi) 24 a) hn (by omega)
          (fun i hi => worldM_not_self hpre hS hW (hbyte i hi)) fun j hj h => h ?_
        rw [h5]
        exact Clone.inRange_add hj
    · exact happ r r2 hr h6 (Ne.symm hne) _ _ _ _ hb hb2
  · rw [addr_add]
    rcases hW.2.2.2.1 t ht with htf | hnb
    · exact .inl (.inr (.inr ⟨t, List.mem_cons_of_mem _ htf, Clone.inRange_add (by omega)⟩))
    · rcases (hnb.2.2 (o + i) (by omega)).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **Ranges of the world's blocks, new at a cut and written**: born, apart from each other, from the
frame, the GOT slots and `self`. -/
theorem fresh_world_rw (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hW : World rt σ0 m0 tf σ fc n xs d) {B : Cut2} (hc : Std0 B = true) {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    (hreg : ∀ r, 6 ≤ r → ∀ b sz, (B.regions gB)[r]? = some (b, sz) → r ∈ B.born ∧ 0 < sz ∧
      ∃ t ∈ formBlocks n ++ xs, ∃ o, o + sz ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o)
    (happ : ∀ r r2, 6 ≤ r → 6 ≤ r2 → r ≠ r2 → ∀ b sz b2 sz2, (B.regions gB)[r]? = some (b, sz) →
      (B.regions gB)[r2]? = some (b2, sz2) → Apart b sz b2 sz2) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 :=
  fresh_worldM_rw hpre hS hk0 (world_m hW) hc h17 h5 hgot hreg happ

/-- `self`'s length word: its bytes `16` to `23`. -/
def LenByte (m0 : MachineData) (p : BitVec 64) : Prop :=
  ∃ i, 16 ≤ i ∧ i < 24 ∧ p = reg m0 .rdi + BitVec.ofNat 64 i

/-- **The world with a subtree replaced**: memory that changes only in the subtree's blocks, on the stack
and in `self`'s length, holding a new subtree at the same address (its blocks the old one's and the spare
ones), the tree's entries the new form's, a longer one, occupied when the old tree was. -/
theorem world_plug (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {T : Node} (hW : World rt σ0 m0 tf σ fc (some T) xs d) {cx : Path} {nd nd' : Node}
    (hT : plug cx nd = T) (hok : PathOk cx) {h : Nat}
    (hH : UsizeAt d.dmem (off (reg m0 .rdi) 8) (h + cx.length))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRegions nd.blocks p ∨ scratchRet m0 S p ∨ LenByte m0 p)
    (hn' : NodeAt d'.dmem h (parOf cx) nd') (ha : nd'.addr = nd.addr)
    {xs' : List (BitVec 64 × Nat)} (hbl : (nd'.blocks ++ xs').Perm (nd.blocks ++ xs))
    {fc' : FormRs} (hfc : (plug cx nd').entries = fc'.terms) (hso : fc'.Sorted)
    (hlen : UsizeAt d'.dmem (off (reg m0 .rdi) 16) fc'.terms.length)
    (hlen' : fc.terms.length ≤ fc'.terms.length)
    (hocc : Occupied (some (plug cx nd)) → Occupied (some (plug cx nd'))) :
    World rt σ0 m0 tf σ fc' (some (plug cx nd')) xs' d' := by
  have hC := ctx hpre hS
  subst hT
  obtain ⟨Rb, hRb⟩ := blocks_plug_perm cx hok
  -- the new tree's blocks and the spare ones: the old ones, rearranged
  have hperm : (formBlocks (some (plug cx nd')) ++ xs').Perm (formBlocks (some (plug cx nd)) ++ xs) := by
    show ((plug cx nd').blocks ++ xs').Perm ((plug cx nd).blocks ++ xs)
    refine (((hRb nd').append_right xs').trans ?_).trans ((hRb nd).append_right xs).symm
    rw [List.append_assoc, List.append_assoc]
    refine (List.perm_append_comm_assoc _ _ _).symm.trans ?_
    refine (List.Perm.append_left Rb ?_).trans (List.perm_append_comm_assoc _ _ _)
    exact hbl
  have hby := fun a ha => world_byte hpre hS hk0 hW (a := a) ha
  have hselfok : ∀ p, InRange (reg m0 .rdi) 24 p → ¬σ.own p ∧ ¬scratchRet m0 S p := fun p hp => by
    obtain ⟨hm, ho, hsr⟩ := hC.xs p ⟨_, List.mem_cons_self, hp⟩
    refine ⟨fun h => (hW.1.2 p h).elim ho fun h => ?_, hsr⟩
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  have hin : ∀ p, InRegions nd.blocks p → InRegions (formBlocks (some (plug cx nd)) ++ xs) p :=
    fun p ⟨b, hb, hr⟩ => ⟨b, List.mem_append_left _ ((hRb nd).mem_iff.mpr (List.mem_append_left _ hb)), hr⟩
  -- what a byte `R` holds is not
  have hRnot : ∀ p, R p → ¬σ.own p ∧ (∀ i < 16, p ≠ reg m0 .rdi + BitVec.ofNat 64 i) ∧
      (InRegions nd.blocks p ∨ ¬InRegions (formBlocks (some (plug cx nd)) ++ xs) p) ∧
      ∀ l ∈ runtimeSyms, ∀ t < 8, p ≠ gotAddr l + BitVec.ofNat 64 t := by
    intro p hp
    rcases hR p hp with h1 | h1 | ⟨j, hj1, hj2, rfl⟩
    · exact ⟨(hby p (.inr (hin p h1))).2.1, fun i hi he => world_not_self hpre hS hW (hin p h1)
        (he ▸ Clone.inRange_add (by omega)), .inl h1, fun l hl t ht => world_not_got hpre hW (.inr (hin p h1)) hl ht⟩
    · refine ⟨fun ho => (stack_ok hC h1).2 ((hW.1.2 p ho).elim id fun h => ?_), fun i hi he =>
        (hselfok p (he ▸ Clone.inRange_add (by omega))).2 h1, .inr fun hw => (hby p (.inr hw)).2.2 h1,
        fun l hl t ht he => hC.pre.2.2.2.2.2 l hl t ht (he ▸ h1)⟩
      have := (stack_ok hC h1).1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · have hsr : InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 j) := Clone.inRange_add hj2
      refine ⟨(hselfok _ hsr).1, fun i hi he => ?_, .inr fun hw => world_not_self hpre hS hW hw hsr,
        fun l hl t ht => world_not_got hpre hW (.inl hsr) hl ht⟩
      have := congrArg (fun x => (x - reg m0 .rdi).toNat) he
      simp only [add_ofNat_sub] at this
      omega
  have hs16 : ∀ o, o + 8 ≤ 16 → ∀ i < 8, ¬R (off (reg m0 .rdi) o + BitVec.ofNat 64 i) := fun o ho i hi hr =>
    (hRnot _ hr).2.1 (o + i) (by omega) (by rw [off, addr_add])
  obtain ⟨hrt, -, ⟨H0, hroot, hH0, -, hT0, -⟩, -, hsw, hnew, hpw, hht⟩ := id hW
  have hH0e : H0 = h + cx.length := usizeAt_same hH0 hH
  subst hH0e
  have hbo : BlocksOk (plug cx nd).blocks :=
    ⟨(List.pairwise_append.mp hpw).1, fun b hb => world_nowrap hpre hW (List.mem_append_left _ hb)⟩
  have hHk : HeightsAt d.dmem (reg m0 .rdi) 1 0 → HeightsAt d'.dmem (reg m0 .rdi) 1 0 := ?_
  have hh : HoleKept d d' := HoleKept.of_sameOutside hs fun p hp => by
    rcases hR p hp with h1 | h1 | ⟨j, hj1, hj2, rfl⟩
    · exact (hby p (.inr (hin p h1))).1
    · exact hk0.getRt (stack_ok hC h1).2 (stack_ok hC h1).1
    · exact (hby _ (.inl (Clone.inRange_add hj2))).1
  refine ⟨hrt.frame hs hk hh (fun p hp => (hRnot p hp).1) (fun l hl t ht hp => (hRnot _ hp).2.2.2 l hl t ht rfl),
    hdf, ⟨h + cx.length, ?_, usizeAt_congr hs hH (hs16 8 (by omega)), hlen,
      nodeAt_plug cx hok hT0 hbo hn' ha hs fun p hp => (hRnot p hp).2.2.1.imp_right fun h1 ⟨b, hb, hr⟩ =>
        h1 ⟨b, List.mem_append_left _ hb, hr⟩, hfc⟩, hso,
    ?_, fun b hb => (hnew b (hperm.mem_iff.mp hb)).imp id fun h => h.kept hk,
    (hperm.pairwise_iff fun {_ _} h => apart_symm h).mpr hpw, fun h0 => (hht.1 h0).imp hHk fun h12 => by omega,
    fun h0 => (hht.2.1 h0).imp hHk (Or.imp (fun h12 => by omega) fun h => nomatch h),
    fun ho => hocc (hht.2.2 ho)⟩
  · rw [addr_plug cx nd nd' ha]
    exact usizeAt_congr hs hroot fun i hi => by simpa [off] using hs16 0 (by omega) i hi
  · obtain ⟨rest, h1, h2⟩ := hsw
    exact ⟨rest, h1, h2.trans (hperm.append_right rest).symm⟩
  · intro hh i hi
    obtain ⟨v, hv, hle⟩ := hh i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v, usizeAt_congr hs hv (hs16 8 (by omega)), hle⟩

end


section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
  {d : MachineData}

/-- **A tree's entries, fewer than `2^64 - 1`**: one more fits `self`'s length. -/
theorem world_len_lt (hpre : AddScaledPre rt S σ0 f g tf tg m0) {T : Node}
    (hW : World rt σ0 m0 tf σ fc (some T) xs d) : fc.terms.length + 1 < 2 ^ 64 := by
  obtain ⟨-, -, ⟨H, -, -, -, hT, hTe⟩, -, -, -, hpw, -⟩ := id hW
  have h1 := entries_le_blocks hT
  have h2 := blocks_sum_le (List.pairwise_append.mp hpw).1
    fun b hb => world_nowrap hpre hW (List.mem_append_left _ hb)
  rw [hTe] at h1
  change 544 * fc.terms.length ≤ 11 * ((formBlocks (some T)).map (·.2)).sum at h1
  omega

/-- **A byte of the world's blocks (`WorldM`'s) is outer memory or the heap part**: the entry's tree's or
handed out since. -/
theorem worldM_out {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d) {a : BitVec 64}
    (ha : InRegions bl a) {g' : Nat → BitVec 64} : Out 368 (xs0 m0 tf) σ0 S m0 a ∨ Hp σ0 m0 g' a := by
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  rcases hW.2.2.2.1 b hb with hbt | hnb
  · exact .inl (.inr (.inr ⟨b, List.mem_cons_of_mem _ hbt, Clone.inRange_add hi⟩))
  · exact .inr (hnb.2.2 i hi).1

/-- **A byte of the world's blocks is outer memory or the heap part**: the entry's tree's or handed out
since. -/
theorem world_out (hW : World rt σ0 m0 tf σ fc n xs d) {a : BitVec 64}
    (ha : InRegions (formBlocks n ++ xs) a) {g' : Nat → BitVec 64} :
    Out 368 (xs0 m0 tf) σ0 S m0 a ∨ Hp σ0 m0 g' a :=
  worldM_out (world_m hW) ha

/-- **The leaf's keys' buffers**: bytes of the world's blocks, off the leaf's block. -/
theorem leaf_bufs (hpre : AddScaledPre rt S σ0 f g tf tg m0) {T : Node} (hW : World rt σ0 m0 tf σ fc (some T) xs d)
    {cx : Path} {a : BitVec 64} {ks : List KV} (hT : plug cx (.mk a ks []) = T) (hok : PathOk cx)
    {par : Option (BitVec 64 × Nat)} (hn : NodeAt d.dmem 0 par (.mk a ks [])) {p : BitVec 64}
    (hp : InBufs ks p) : ¬InRange a 544 p ∧ InRegions (formBlocks (some T) ++ xs) p := by
  obtain ⟨j, hj, hr⟩ := hp
  have hk := (gap_leaf hn 0 j hj).1
  rw [slot_false] at hk
  have hcap : ks[j].2.1.length ≤ ks[j].1.cap := hk.1.2.2.2.1
  have hpos : 0 < ks[j].2.1.length := by unfold InRange at hr; omega
  have hr' : InRange ks[j].1.ptr (8 * ks[j].1.cap) p := by unfold InRange at hr ⊢; omega
  -- the key's block, of the leaf's blocks after its own
  have hin : (ks[j].1.ptr, 8 * ks[j].1.cap) ∈ ks.flatMap (·.1.block 8) := by
    refine List.mem_flatMap.mpr ⟨ks[j], List.getElem_mem hj, ?_⟩
    simp [Buf.block, show ks[j].1.cap ≠ 0 by omega]
  have hblk : (ks[j].1.ptr, 8 * ks[j].1.cap) ∈ formBlocks (some T) := by
    show _ ∈ T.blocks
    rw [← hT]
    exact blocks_plug cx _ hok _ (by
      rw [blocks_mk]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hin))
  obtain ⟨Rb, hRb⟩ := blocks_plug_perm cx hok
  have hpw : (Node.mk a ks []).blocks.Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) := by
    have h := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).1
    change T.blocks.Pairwise _ at h
    rw [← hT] at h
    exact (List.pairwise_append.mp (((hRb _).pairwise_iff fun {_ _} h => apart_symm h).mp h)).1
  rw [blocks_mk] at hpw
  have hap := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).1).1 _ hin
  have hna := world_nowrap hpre hW (List.mem_append_left _ (show (a, 544) ∈ formBlocks (some T) by
    show _ ∈ T.blocks
    rw [← hT]
    exact blocks_plug cx _ hok _ (by rw [blocks_mk]; exact List.mem_cons_self)))
  have hnb := world_nowrap hpre hW (List.mem_append_left _ hblk)
  refine ⟨fun ha => ?_, ⟨_, List.mem_append_left _ hblk, hr'⟩⟩
  unfold InRange at ha hr'
  unfold NoWrap at hna hnb
  unfold Apart at hap
  change a.toNat + 544 ≤ _ ∨ _ at hap
  rw [BitVec.toNat_sub] at ha hr'
  dsimp only at hna hnb hap
  omega

omit [Host] in
/-- `Fresh2` across memory that keeps data memory. -/
theorem fresh2_kept {m0 d d' : MachineData} {O : BitVec 64 → Prop} {B : Cut2} {gB : Nat → BitVec 64} {p : Nat}
    (h : Fresh2 m0 d O B gB p) (hk : Kept d.dmem d'.dmem) : Fresh2 m0 d' O B gB p := fun r hr b n hb => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h r hr b n hb
  exact ⟨fun i hi => hk _ (h1 i hi), h2, h3, h4, h5⟩

end

/-! ## The leaf's insertion -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The leaf where the key goes**, at `vac`'s memory `d0`: the search at the leaf `a` (30) with the keys
`ks`, not finding the key, its edge 49, the leaf's length (40). -/
def LeafAt (t : Node) (h k : Nat) (kb : Buf) (m : List Nat) (c : E) (T : Node) (H : Nat) (cx : Path)
    (a : BitVec 64) (ks : List KV) (g' : Nat → BitVec 64) (d0 : MachineData) : Prop :=
  Search rt σ0 m0 f g tf tg t h k kb m c T H cx (.mk a ks []) 0 g' d0 ∧
    findKey m ks = ((g' 49).toNat, false) ∧ (g' 40).toNat = ks.length ∧ g' 56 = g' 30 + 8#64

/-- **The leaf with room, its keys from the edge moving** (`mk`, `mv`: the keys, the values moved): the
memory as at `vac`'s but for the leaf's bytes and the stack; the leaf's keys at their slots, its length
and parent link kept. -/
def Fit (mk mv : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H cx a ks d0, LeafAt rt σ0 m0 f g tf tg t h k kb m c T H cx a ks g' d0 ∧
    ks.length < 11 ∧ KeptRel (rtRel σ0.own) m0.dmem d0.dmem ∧ Kept d0.dmem d.dmem ∧ d.df = false ∧
    SameOutside d0.dmem d.dmem (fun p => InRange a 544 p ∨ scratchRet m0 S p) ∧
    Gap d.dmem a ks (g' 49).toNat mk mv ∧ WordAt d.dmem (off a 538) 2 ks.length ∧ ParAt d.dmem a (parOf cx)

/-- The key's slot (59): `8 + 24 · idx` past the leaf. -/
def SlotW (g' : Nat → BitVec 64) : Prop := g' 59 = g' 56 + (g' 49 + g' 49 * 2#64) * 8#64

/-- `lf1`: the keys moved; `24 · idx` (57) and the values' size (58). -/
def PLf1 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  Fit rt S σ0 m0 f g tf tg true false g' d ∧ SlotW g' ∧ (g' 57).toNat = 24 * (g' 49).toNat ∧
    (g' 58).toNat = 24 * ((g' 40).toNat - (g' 49).toNat)

/-- `lf2`: the values moved too. -/
def PLf2 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  Fit rt S σ0 m0 f g tf tg true true g' d ∧ SlotW g'

/-- `lw`: the gap made; three times the edge (50), the length word (60). -/
def PLw (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  Fit rt S σ0 m0 f g tf tg true true g' d ∧ SlotW g' ∧ g' 50 = g' 49 + g' 49 * 2#64 ∧ g' 60 = g' 30 + 538#64

/-- The middle key's index in the full node, for the edge `i`: `splitpoint`'s `middle_kv_idx`. -/
def midOld (i : Nat) : Nat := if i ≤ 5 then splitIdx i - 1 else splitIdx i

/-- **The full leaf** (`ls0`): its split's middle (63), whether the key goes right (64), the index in the
half (62). -/
def PLs0 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H cx a ks, LeafAt rt σ0 m0 f g tf tg t h k kb m c T H cx a ks g' d ∧ ks.length = 11 ∧
    (g' 63).toNat = midOld (g' 49).toNat ∧ g' 64 = (if (g' 49).toNat ≤ 5 then 0#64 else 1#64) ∧
    (g' 62).toNat = (if (g' 49).toNat ≤ 5 then (g' 49).toNat else (g' 49).toNat - (midOld (g' 49).toNat + 1))

end

/-- The ghosts the leaf's facts read: the search's (22 to 30), the length (40), the edge (49), the keys (56). -/
def LeafG (j : Nat) : Prop := (22 ≤ j ∧ j ≤ 30) ∨ j = 40 ∨ j = 49 ∨ j = 56

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {f g : FormRs}
  {tf tg : Option Node}

theorem leafAt_congr {t : Node} {h k : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {cx : Path}
    {a : BitVec 64} {ks : List KV} {g' g'' : Nat → BitVec 64} {d0 : MachineData}
    (hL : LeafAt rt σ0 m0 f g tf tg t h k kb m c T H cx a ks g' d0) (hg : ∀ j, LeafG j → g'' j = g' j) :
    LeafAt rt σ0 m0 f g tf tg t h k kb m c T H cx a ks g'' d0 := by
  obtain ⟨hs, hf, h40, h56⟩ := hL
  refine ⟨search_congr hs rfl rfl fun j h1 h2 => hg j (by unfold LeafG; omega), ?_, ?_, ?_⟩
  · rw [hg 49 (by unfold LeafG; omega)]; exact hf
  · rw [hg 40 (by unfold LeafG; omega)]; exact h40
  · rw [hg 56 (by unfold LeafG; omega), hg 30 (by unfold LeafG; omega)]; exact h56

/-- **`Fit` with other ghosts** that agree on the ones it reads, in the same memory. -/
theorem fit_congr {mk mv : Bool} {g' g'' : Nat → BitVec 64} {d d' : MachineData}
    (hF : Fit rt S σ0 m0 f g tf tg mk mv g' d) (hg : ∀ j, LeafG j → g'' j = g' j) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : Fit rt S σ0 m0 f g tf tg mk mv g'' d' := by
  obtain ⟨t, h, k, kb, m, c, T, H, cx, a, ks, d0, hL, hl, hk0, hk, hdf0, hs, hgap, hlen, hpar⟩ := hF
  refine ⟨t, h, k, kb, m, c, T, H, cx, a, ks, d0, leafAt_congr hL hg, hl, hk0, by rw [hd]; exact hk,
    by rw [hdf]; exact hdf0, by rw [hd]; exact hs, ?_, by rw [hd]; exact hlen, by rw [hd]; exact hpar⟩
  rw [hd, hg 49 (by unfold LeafG; omega)]
  exact hgap

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
