module

public import X86.Pilot.ToBytesLSlotKit
public import X86.Pilot.ToBytesLDedup

/-!
# `write_phase`'s levels: the collection's and the compaction's kit

`mslot`: `lslot` with the frame's change given by a walk's ranges (`limOk`, missing the words). `mdedup_snoc`: the
dedup of a list with one more element appends it unless its key is the last kept one's. `mshrN`: a shift.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

/-! ## The dedup with one more element -/

theorem mdedup_ne {α β : Type} [DecidableEq β] (f : α → β) (a : α) (l : List α) :
    dedupByKey f (a :: l) ≠ [] := by
  show (match dedupByKey f l with
    | [] => [a]
    | b :: kept => if f a = f b then a :: kept else a :: b :: kept) ≠ []
  cases dedupByKey f l with
  | nil => simp
  | cons b kept => by_cases h : f a = f b <;> simp [h]

/-- The last kept element's key is the last element's. -/
theorem mdedup_last {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ L : List α, (dedupByKey f L).getLast?.map f = L.getLast?.map f
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    have ih := mdedup_last f (b :: rest)
    have hne := mdedup_ne f b rest
    show (match dedupByKey f (b :: rest) with
      | [] => [a]
      | c :: kept => if f a = f c then a :: kept else a :: c :: kept).getLast?.map f = _
    rw [List.getLast?_cons_cons]
    revert ih hne
    cases dedupByKey f (b :: rest) with
    | nil => intro _ h; exact absurd rfl h
    | cons c kept =>
      intro ih _
      by_cases h : f a = f c
      · simp only [h, ↓reduceIte]
        cases kept with
        | nil => simp only [List.getLast?_singleton, Option.map_some] at ih ⊢; rw [h]; exact ih
        | cons e kept => rw [List.getLast?_cons_cons]; exact ih
      · simp only [h, ↓reduceIte]
        rw [List.getLast?_cons_cons]
        exact ih

theorem mdedup_snoc' {α β : Type} [DecidableEq β] (f : α → β) (x : α) :
    ∀ L : List α, dedupByKey f (L ++ [x]) =
      if L.getLast?.map f = some (f x) then dedupByKey f L else dedupByKey f L ++ [x]
  | [] => by simp [dedupByKey]
  | [a] => by
    show (if f a = f x then [a] else [a, x]) = _
    by_cases h : f a = f x <;> simp [h, dedupByKey]
  | a :: b :: rest => by
    have ih := mdedup_snoc' f x (b :: rest)
    have hne := mdedup_ne f b rest
    rw [List.getLast?_cons_cons]
    show (match dedupByKey f (b :: rest ++ [x]) with
      | [] => [a]
      | c :: kept => if f a = f c then a :: kept else a :: c :: kept) = if _ then (match dedupByKey f (b :: rest) with
      | [] => [a]
      | c :: kept => if f a = f c then a :: kept else a :: c :: kept) else (match dedupByKey f (b :: rest) with
      | [] => [a]
      | c :: kept => if f a = f c then a :: kept else a :: c :: kept) ++ [x]
    rw [ih]
    revert hne
    cases dedupByKey f (b :: rest) with
    | nil => intro h; exact absurd rfl h
    | cons c kept =>
      intro _
      by_cases hc : (b :: rest).getLast?.map f = some (f x)
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte, List.cons_append]
        by_cases h : f a = f c <;> simp [h]

/-- **The dedup with one more element.** -/
theorem mdedup_snoc {α β : Type} [DecidableEq β] (f : α → β) (L : List α) (x : α) :
    dedupByKey f (L ++ [x]) =
      if (dedupByKey f L).getLast?.map f = some (f x) then dedupByKey f L else dedupByKey f L ++ [x] := by
  rw [mdedup_snoc', mdedup_last]

/-- The last element by index. -/
theorem mlast_getD {L : List LN} (h : 0 < L.length) :
    L.getLast?.map Prod.fst = some (L.getD (L.length - 1) (0, [])).1 := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem mtake_succ {L : List LN} {r : Nat} (h : r < L.length) : L.take (r + 1) = L.take r ++ [L.getD r (0, [])] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ## A shift -/

theorem mshrN {s n : Nat} (hs : s < 2 ^ 64) (hn : n < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (s >>> n) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 n) = n := by rw [shiftCount_lit]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, h]
  rw [show ∀ (y : BitVec 64) (n : Nat), y.ushiftRight n = y >>> n from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hs)]

theorem mgetD_snoc_lt {L : List LN} {x : LN} {t : Nat} (ht : t < L.length) :
    (L ++ [x]).getD t (0, []) = L.getD t (0, []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

theorem mgetD_snoc_eq (L : List LN) (x : LN) : (L ++ [x]).getD L.length (0, []) = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The row `w` of `nodes`, as the binary computes it. -/
theorem mrow (nb : BitVec 64) (w : Nat) :
    BinOp.apply .add .W64 nb (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 w)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) =
      nb + BitVec.ofNat 64 (40 * w) := by
  rw [mulN, addN, mulN]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 2
  omega

theorem mr8 (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 i - 1) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add]
  exact (BitVec.sub_add_cancel _ _).trans (BitVec.add_sub_cancel _ _).symm

theorem msub1 {i : Nat} (hi : 1 ≤ i) : BitVec.ofNat 64 i - 1 = BitVec.ofNat 64 (i - 1) := by
  have := subN (a := i) (b := 1) hi
  simp only [BinOp.apply, low_W64, ext_W64] at this
  exact this

theorem mes_getD {m : MachineData} {p l i : Nat} (hi : i < dN m p) :
    (esOf m p l).getD i (0, []) = nodeOf m p l (dAt m p i) := by
  have ht : i < (esOf m p l).length := by simp only [esOf, List.length_map]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  simp only [esOf, List.getElem_map, dAt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (dIdx m p).length from hi), Option.getD_some]

/-- A byte a walk writes, in a frame range of `lim0` or in region `r`'s range. -/
theorem mlimX [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {B0 : BitVec 64} {s0 : Nat} (h0 : R[0]? = some (B0, s0)) {r : Nat} {b : BitVec 64} {s : Nat}
    (hr : R[r]? = some (b, s)) {lim0 : List (Nat × Nat × Nat)} (hl0 : ∀ e ∈ lim0, e.1 = 0) {lo hi : Nat}
    {x : BitVec 64} (hx : ∃ e ∈ lim0 ++ [(r, lo, hi)], ∃ b' sz, (Env.ofMachine d R vars ret).regions[e.1]? =
      some (b', sz) ∧ b'.toNat + e.2.1 ≤ x.toNat ∧ x.toNat < b'.toNat + e.2.2) :
    (∃ e ∈ lim0, B0.toNat + e.2.1 ≤ x.toNat ∧ x.toNat < B0.toNat + e.2.2) ∨
      (b.toNat + lo ≤ x.toNat ∧ x.toNat < b.toNat + hi) := by
  obtain ⟨e, he, b', sz, hb, h1, h2⟩ := hx
  simp only [Env.ofMachine_regions] at hb
  rcases List.mem_append.mp he with he | he
  · rw [hl0 e he, h0] at hb
    cases hb
    exact .inl ⟨e, he, h1, h2⟩
  · rw [List.mem_singleton] at he
    subst he
    rw [hr] at hb
    cases hb
    exact .inr ⟨h1, h2⟩

section
variable [AllocModel]

/-- **Writes into the frame's ranges `lim` and `nodes`.** -/
theorem mslot {m d d' : MachineData} (hwin : Win G m) {ws : List (Nat × BitVec 64)} {bs : List UInt8}
    (hM : Mid G ws m bs d) {lim : List (Nat × Nat × Nat)} (hl : limOk lim = true)
    (hav : wordsAvoid ws 0 288 lim = true) {nb : BitVec 64} {n : Nat}
    (hb : Buf m d.dmem nb n) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ x, X x →
      (∃ p ∈ lim, (B G m).toNat + p.2.1 ≤ x.toNat ∧ x.toNat < (B G m).toNat + p.2.2) ∨ InRange nb n x)
    (hk' : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {p : Nat} {c q : BitVec 64} {dl : List Nat}
    (hdv : DV m p c q dl d.dmem) (hap : c.toNat ≠ 0 → Apart nb n q (c.toNat * 8)) :
    Mid G ws m bs d' ∧ Buf m d'.dmem nb n ∧ DV m p c q dl d'.dmem := by
  obtain ⟨hB, hWc, hE, -, hV⟩ := gT hwin
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at fG
  have hnw := hb.nw
  have hv := hM.vec
  have hd := hv.hdr
  have hsN := hd.sNw
  unfold NoWrap at hsN
  -- a frame byte of the change
  have hFw : ∀ x, (∃ p ∈ lim, (B G m).toNat + p.2.1 ≤ x.toNat ∧ x.toNat < (B G m).toNat + p.2.2) →
      InRange (Wc G m) (stack + G.c + 256) x ∧ (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧
        ¬InRange base size x := fun x ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, l1, l2, l3⟩ := limOk_mem hl hp
    exact inWinT hwin (by omega) (by omega) (by omega)
  have hXV : ∀ x, X x → ¬InRange (V G m) 24 x := fun x hx hxV => by
    rcases hX x hx with h | h
    · exact (hFw x h).2.2.1 hxV
    · obtain ⟨j, hj, rfl⟩ := of_inRange h
      rw [inRange_iff (by omega)] at hxV
      have hm := hdr_mapped hwin ((nb + BitVec.ofNat 64 j).toNat - (V G m).toNat) (by omega)
      rw [show V G m + BitVec.ofNat 64 ((nb + BitVec.ofNat 64 j).toNat - (V G m).toNat) = nb + BitVec.ofNat 64 j
        from BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega), hb.fresh j hj] at hm
      exact absurd hm (by decide)
  have hXG : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rcases hX _ hx with h | h
    · exact (hFw _ h).2.2.2 (lin_self base_nw hi)
    · exact lnot_in hb.reg hnw base_nw h (lin_self base_nw hi)
  have hlv : ∀ a, live d'.dmem a = live d.dmem a := fun a => by
    rw [live_congr (d := d.dmem) (d' := d'.dmem) fun i hi => hf _ (hXG i hi)]
  have hcf : CallFrame m (B G m) ws d' := hM.cf.keep hf (fun w hw j hj hx => by
    have hpa := List.all_eq_true.mp hav w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
    obtain ⟨hps, hpl⟩ := hpa
    rw [← add_ofNat_add] at hx
    have e : (B G m + BitVec.ofNat 64 (w.1 + j)).toNat = (B G m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hB, hE, hps, hj])
    rcases hX _ hx with h | h
    · obtain ⟨p, hp, h1, h2⟩ := h
      have hq' := List.all_eq_true.mp hpl p hp
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq'
      have hp0 := (limOk_mem hl hp).1
      rw [e] at h1 h2
      omega
    · exact fresh_not hb.fresh (fM0 _ (by omega_only [hps, hj])) h) hdf hk'
  have hv' : VecOk G m d'.dmem bs := by
    refine lvec_keep hv hf hXV (fun h0 x hx hxP => ?_) fun _ => hlv _
    rcases hX x hx with h | h
    · exact fresh_not hv.fresh (hFw x h).2.1 hxP
    · obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
      simp only [Nat.mul_one] at o4
      exact lnot_in (hb.out h0) hnw o4 h hxP
  have hfr : SameOutside m.dmem d'.dmem (Xf G m) := (hM.fr.trans hf).mono fun x hx => hx.elim id fun hx => by
    rcases hX x hx with h | h
    · exact .inl (hFw x h).1
    · exact .inr (.inr (none_of_in hb.fresh h))
  refine ⟨Mid.ofLv ⟨hcf, hv', hfr⟩ hM fun q _ => hlv q, ?_, ?_⟩
  · refine ⟨hb.nz, by rw [hlv]; exact hb.lv, fun i hi => ?_, hnw, hb.reg, hb.fresh, fun h0 => ?_⟩
    · cases h : d'.dmem.get? (nb + BitVec.ofNat 64 i) with
      | some _ => rfl
      | none => exact absurd (hk' _ (hb.map i hi)) (by rw [h]; decide)
    · have hw : ∀ o, o + 8 ≤ 24 →
          word d'.dmem (V G m + BitVec.ofNat 64 o) = word d.dmem (V G m + BitVec.ofNat 64 o) :=
        fun o ho => hf.word fun j hj hx => hXV _ hx (by rw [← add_ofNat_add]; exact lin_self (lvNw hwin) (by omega))
      have hc0 : capW d'.dmem (V G m) = capW d.dmem (V G m) := by
        have := hw 0 (by decide)
        rw [BitVec.add_zero] at this
        unfold capW
        rw [this]
      have hp0 : ptrW d'.dmem (V G m) = ptrW d.dmem (V G m) := hw 8 (by decide)
      rw [hc0] at h0 ⊢
      rw [hp0]
      exact hb.out h0
  · refine hdv.lchg hwin hf (fun h0 i hi hx => ?_) hXV fun _ => hlv _
    have hq := hdv.buf h0
    rcases hX _ hx with h | h
    · have := (hFw _ h).2.1
      rw [hq.fresh i hi] at this
      exact absurd this (by decide)
    · exact lnot_in (hap h0).symm hq.nw hnw (lin_self hq.nw hi) h

omit [AllocModel] in
/-- A node off the change. -/
theorem NodeAt.mkeep {d d' : DataMem} {a : BitVec 64} {v : LN} (hn : NodeAt d a v) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (ha : ∀ i < 40, ¬X (a + BitVec.ofNat 64 i)) : NodeAt d' a v :=
  ⟨by rw [hf.word fun i hi => ha i (by omega)]; exact hn.key,
    by rw [bytesOf_congr hf fun i hi => by rw [← add_ofNat_add]; exact ha _ (by omega)]; exact hn.sib⟩

/-- **A node pushed** at slot `L.length`, the others kept. -/
theorem mnb_push {m : MachineData} {nb : BitVec 64} {n : Nat} {L : List LN} {x : LN} {d d' : DataMem}
    (hnb : NB m nb n L n [] d) (hL : L.length < n) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ t < n, t ≠ L.length → ∀ j < 40, ¬X (nb + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 j))
    (hb' : Buf m d' nb (40 * n)) (hx : NodeAt d' (nb + BitVec.ofNat 64 (40 * L.length)) x) :
    NB m nb n (L ++ [x]) n [] d' := by
  refine ⟨hb', by simp only [List.length_append, List.length_singleton]; omega, Nat.le_refl _, fun t ht => ?_,
    fun t h1 h2 => absurd h2 (by omega)⟩
  rw [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_or_ge t L.length with h | h
  · rw [mgetD_snoc_lt h]
    exact (hnb.el t h).mkeep hf (hX t (by omega) (by omega))
  · obtain rfl : t = L.length := by omega
    rw [mgetD_snoc_eq]
    exact hx

end

end

end X86.Pilot.ToBytes
