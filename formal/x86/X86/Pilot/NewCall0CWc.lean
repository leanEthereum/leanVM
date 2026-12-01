module

public import X86.Pilot.NewCall0CModel
public import X86.Pilot.RVKcCallsB

/-!
# `replay_whir`'s model reads only what it is given

`SEq z z'`: two streams with the same base, length and `checked`, their scalars' words equal. `WEq P P'`: two inputs
of `replay_whir` with such streams, the same `log_n` and rate, at an admitted shape the same query counts, the same
openings' count and, per opening, its paths' pointer, count and the words `merkle_paths` reads (leaf words, siblings,
leaf index). `WEq.rw`: the same result.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Model.Sponge X86.Pilot.NewCall0CModel
open X86.Pilot.SkipScalars (elemAt)

@[expose] public section

/-- **Two streams that read alike**. -/
structure SEq (z z' : RVKc.Strm) : Prop where
  b : z'.b = z.b
  L : z'.L = z.L
  chk : z'.chk = z.chk
  el : ∀ i < z.L, word z'.d (elemAt z.b i) = word z.d (elemAt z.b i) ∧
    word z'.d (elemAt z.b i + BitVec.ofNat 64 8) = word z.d (elemAt z.b i + BitVec.ofNat 64 8)

theorem bindC {a : RV2.Res} {f g : WS → RV2.Res} (h : ∀ y, f y = g y) : a.bind f = a.bind g := by
  cases a with
  | error => rfl
  | ok y => exact h y

theorem bindK {a : RVKc.Res} {f g : RVKc.TS → RVKc.Res} (h : ∀ y, f y = g y) : a.bind f = a.bind g := by
  cases a with
  | error => rfl
  | ok y => exact h y

section
variable {z z' : RVKc.Strm}

theorem SEq.c0 (h : SEq z z') {i : Nat} (hi : i < z.L) : RVKc.c0 z' i = RVKc.c0 z i := by
  unfold RVKc.c0
  rw [h.b]
  exact (h.el i hi).1

theorem SEq.c1 (h : SEq z z') {i : Nat} (hi : i < z.L) : RVKc.c1 z' i = RVKc.c1 z i := by
  unfold RVKc.c1
  rw [h.b]
  exact (h.el i hi).2

theorem SEq.ns (h : SEq z z') (x : RVKc.TS) : RVKc.nextScalar z' x = RVKc.nextScalar z x := by
  unfold RVKc.nextScalar
  rw [h.L]
  by_cases hx : x.2 < z.L
  · rw [h.c0 hx, h.c1 hx]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx)]

theorem SEq.sk (h : SEq z z') (c : Nat) (x : RVKc.TS) : RVKc.skipScalars z' c x = RVKc.skipScalars z c x := by
  unfold RVKc.skipScalars
  rw [h.L, h.b]
  by_cases hx : c ≤ z.L - x.2
  · rw [ReplaySc.absN_congr c fun j hj => h.el _ (by omega)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx)]

theorem SEq.gc (h : SEq z z') (bits : Nat) (x : RVKc.TS) : RVKc.grindCheck z' bits x = RVKc.grindCheck z bits x := by
  unfold RVKc.grindCheck
  rw [h.L, h.chk]
  by_cases hx : x.2 < z.L
  · rw [h.c0 hx, h.c1 hx]
  · have hx' : z.L ≤ x.2 := by omega
    by_cases hb : bits = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hb),
        ite_eq_left_of_eq_true _ _ (eq_true hx'), ite_eq_left_of_eq_true _ _ (eq_true hx')]

theorem SEq.rsIter (h : SEq z z') (c : Nat) (r : ReplaySc.RS) :
    ∀ t, RVKc.rsIter z' c t r = RVKc.rsIter z c t r
  | 0 => rfl
  | t + 1 => by
    show ReplaySc.stepRS z'.d z'.b z'.L (c - 1) (RVKc.rsIter z' c t r) =
      ReplaySc.stepRS z.d z.b z.L (c - 1) (RVKc.rsIter z c t r)
    rw [SEq.rsIter h c r t, h.b, h.L]
    exact RVKc.stepRS_congr h.el _

theorem SEq.rs (h : SEq z z') (c t : Nat) (x : RVKc.TS) :
    RVKc.replaySumcheck z' c t x = RVKc.replaySumcheck z c t x := by
  unfold RVKc.replaySumcheck
  simp only [h.rsIter]

end

/-- **Two inputs of `replay_whir` that read alike**. -/
structure WEq (P P' : RV2.WP) : Prop where
  z : SEq P.z P'.z
  n : P'.n = P.n
  r : P'.r = P.r
  shp : 1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30 → P'.ql = P.ql ∧ ∀ l < P.ql, P'.qc l = P.qc l
  oc : P'.oc = P.oc
  pp : ∀ o < P.oc, P'.pp o = P.pp o ∧ P'.pl o = P.pl o ∧ ∀ j < P.pl o, ∀ t ∈ [16, 40, 48],
    word P'.z.d (P.pp o + BitVec.ofNat 64 (56 * j + t)) = word P.z.d (P.pp o + BitVec.ofNat 64 (56 * j + t))

section
variable {P P' : RV2.WP}

theorem WEq.skS (h : WEq P P') (c : Nat) (x : WS) : RV2.skS P' c x = RV2.skS P c x := by
  unfold RV2.skS RV2.lift
  rw [h.z.sk]

theorem WEq.gr (h : WEq P P') (c : Nat) (x : WS) : RV2.gr P' c x = RV2.gr P c x := by
  unfold RV2.gr RV2.lift
  rw [h.z.gc]

theorem WEq.ns (h : WEq P P') (x : WS) : RV2.ns P' x = RV2.ns P x := by
  unfold RV2.ns RV2.lift
  rw [h.z.ns]

theorem WEq.rs (h : WEq P P') (c t : Nat) (x : WS) : RV2.rs P' c t x = RV2.rs P c t x := by
  unfold RV2.rs RV2.lift
  rw [h.z.rs]

theorem WEq.mu (h : WEq P P') (l : Nat) : P'.mu l = P.mu l := by
  unfold RV2.WP.mu
  rw [h.n]

theorem WEq.k (h : WEq P P') (l : Nat) : P'.k l = P.k l := by
  unfold RV2.WP.k
  rw [h.mu, h.r]

theorem WEq.R (h : WEq P P') : P'.R = P.R := by
  unfold RV2.WP.R
  rw [h.n]

theorem WEq.sq (h : WEq P P') (hs : 1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30) {l : Nat} (hl : l < P.ql) (x : WS) :
    RV2.sq P' l x = RV2.sq P l x := by
  unfold RV2.sq RV2.WP.bl
  rw [h.k, (h.shp hs).2 l hl]

theorem all_rc {f g : Nat → Bool} {n : Nat} (hf : ∀ j < n, f j = g j) :
    (List.range n).all f = (List.range n).all g := by
  simp only [List.all_eq]
  congr 1
  exact propext ⟨fun H j hj => (hf j (List.mem_range.mp hj)) ▸ H j hj,
    fun H j hj => (hf j (List.mem_range.mp hj)).symm ▸ H j hj⟩

theorem WEq.merk (h : WEq P P') (l : Nat) (qs : List (BitVec 64)) (x : WS) :
    RV2.merk P' l qs x = RV2.merk P l qs x := by
  unfold RV2.merk
  rw [h.oc, h.k]
  by_cases ho : x.2.2 < P.oc
  · obtain ⟨e1, e2, e3⟩ := h.pp _ ho
    have es : ∀ a b : BitVec 64, (List.range (P'.pl x.2.2)).all (P'.shapeAt x.2.2 a b) =
        (List.range (P.pl x.2.2)).all (P.shapeAt x.2.2 a b) := fun a b => by
      rw [e2]
      exact all_rc fun j hj => by
        unfold RV2.WP.shapeAt
        rw [e1, e3 j hj 16 (by simp), e3 j hj 40 (by simp)]
    have ep : (List.range (P'.pl x.2.2)).all (P'.posAt x.2.2 qs) =
        (List.range (P.pl x.2.2)).all (P.posAt x.2.2 qs) := by
      rw [e2]
      exact all_rc fun j hj => by
        unfold RV2.WP.posAt
        rw [e1, e3 j hj 48 (by simp)]
    rw [es, ep, e2]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), ite_eq_left_of_eq_true _ _ (eq_true ho)]

theorem WEq.folds (h : WEq P P') {Kn Kn' : WS → RV2.Res} (hK : ∀ x, Kn' x = Kn x) :
    ∀ j x, RV2.folds P' Kn' j x = RV2.folds P Kn j x
  | 0, x => hK x
  | j + 1, x => by
    show (RV2.skS P' 4 x).bind _ = (RV2.skS P 4 x).bind _
    rw [h.skS]
    refine bindC fun y => ?_
    show (RV2.gr P' 7 y).bind _ = (RV2.gr P 7 y).bind _
    rw [h.gr]
    exact bindC fun y => WEq.folds h hK j _

theorem WEq.mid (h : WEq P P') (hs : 1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30) {l : Nat} (hl : l < P.ql)
    {Kn Kn' : WS → RV2.Res} (hK : ∀ x, Kn' x = Kn x) (x : WS) : RV2.mid P' l Kn' x = RV2.mid P l Kn x := by
  unfold RV2.mid
  rw [h.skS]
  refine bindC fun y => ?_
  unfold RV2.md2
  rw [h.gr]
  refine bindC fun y => ?_
  unfold RV2.md3
  rw [h.mu, h.ns]
  refine bindC fun y => ?_
  unfold RV2.md4
  rw [h.gr]
  refine bindC fun y => ?_
  unfold RV2.md5
  rw [h.sq hs hl, h.merk]
  exact bindC hK

theorem WEq.fin (h : WEq P P') (hs : 1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30) {l : Nat} (hl : l < P.ql)
    (x : WS) : RV2.fin P' l x = RV2.fin P l x := by
  unfold RV2.fin
  rw [h.mu, h.skS]
  refine bindC fun y => ?_
  unfold RV2.fn2
  rw [h.gr]
  refine bindC fun y => ?_
  unfold RV2.fn3
  rw [h.sq hs hl, h.merk]
  refine bindC fun y => ?_
  unfold RV2.fn4
  rw [h.mu, h.rs]

theorem WEq.levels (h : WEq P P') (hs : 1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30) :
    ∀ t l x, l + t ≤ P.ql → RV2.levels P' t l x = RV2.levels P t l x
  | 0, _, _, _ => rfl
  | t + 1, l, x, hl => by
    show RV2.folds P' (RV2.aft P' (RV2.levels P' t) l) _ x = RV2.folds P (RV2.aft P (RV2.levels P t) l) _ x
    refine h.folds (fun y => ?_) _ x
    unfold RV2.aft
    rw [h.R]
    by_cases hR : l = P.R
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR), ite_eq_left_of_eq_true _ _ (eq_true hR)]
      exact h.fin hs (by omega) y
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR), ite_eq_right_of_eq_false _ _ (eq_false hR)]
      exact h.mid hs (by omega) (fun y => WEq.levels h hs t (l + 1) y (by omega)) y

/-- **`replay_whir` on inputs that read alike**. -/
theorem WEq.rw (h : WEq P P') (x : WS) : RV2.replayWhir P' x = RV2.replayWhir P x := by
  unfold RV2.replayWhir
  rw [h.r, h.n]
  by_cases hs : 1 ≤ P.r ∧ P.r ≤ 4 ∧ 16 ≤ P.n ∧ P.n ≤ 30
  · rw [(h.shp hs).1, h.R]
    by_cases hq : P.ql = P.R + 1
    · simp only [hs, hq, and_self, not_true_eq_false, ne_eq, ↓reduceIte]
      exact h.levels hs _ _ _ (by omega)
    · simp only [hs, hq, and_self, not_true_eq_false, ne_eq, not_false_eq_true, ↓reduceIte]
  · simp only [hs, not_false_eq_true, ↓reduceIte]

end


section
variable [XHostV] (P : CP) (n r : Nat)

theorem wpC_oc : (wpC P n r).oc = NewCall0CModel.oc P := rfl

theorem wpC_hd (o : Nat) : (wpC P n r).hd o = NewCall0CModel.ob P + BitVec.ofNat 64 (24 * o) := rfl

theorem wpC_pp (o : Nat) : (wpC P n r).pp o = NewCall0CModel.pp P o := by
  show word P.z.d (NewCall0CModel.ob P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 8) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem wpC_pl (o : Nat) : (wpC P n r).pl o = NewCall0CModel.pl P o := by
  show (word P.z.d (NewCall0CModel.ob P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 16)).toNat = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

end

end

end X86.Pilot.NewCall0CCuts
