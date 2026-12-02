module

public import X86Bridge.PinChildTailKec

/-!
# C7's pieces: `sample_queries` and `merkle_paths`

`WsqModel.queries` (the model's `sample_queries` at `block_length = 2 ^ k`) and `Replay.sampleQueries` agree
(`sq_agr`): the same samples, the queries the model's words (`chunk_toNat`, `k ≤ 64`); formal's loop is the recursion
`sqF`. `RV2.merk` (the model's `merkle_paths`, reading the opening at the offset in memory) and `Replay.merklePaths`
agree (`merk_agr`) where the proof record's openings in memory are `O` (`ORel`, read at the offsets `RV2.WP` reads).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP opt)

/-! ## `sample_queries` -/

/-- `sample_queries`' loop: `f` iterations from `res`. -/
def sqF (d c : ℕ) : ℕ → List ℕ → ReplayM (List ℕ)
  | 0, res => pure res
  | f + 1, res =>
    if res.length < c then do
      let w ← sample
      sqF d c f (res ++ (List.range (min (128 / d) (c - res.length))).map fun i => eToNat w >>> (i * d) % 2 ^ d)
    else sqF d c f res

theorem forIn_sqF (d c : ℕ) : ∀ (l : List ℕ) (res : List ℕ),
    forIn l res (fun _ r => if r.length < c then do
        let w ← sample
        pure (ForInStep.yield (r ++ (List.range (min (128 / d) (c - r.length))).map fun i =>
          eToNat w >>> (i * d) % 2 ^ d))
      else pure (ForInStep.yield r)) = sqF d c l.length res
  | [], _ => rfl
  | a :: l, res => by
    rw [List.forIn_cons, List.length_cons, sqF]
    by_cases h : res.length < c
    · simp only [h, ↓reduceIte, bind_assoc, pure_bind, forIn_sqF d c l]
    · simp only [h, ↓reduceIte, pure_bind, forIn_sqF d c l]

theorem sampleQueries_eq (k c : ℕ) : LeanVM.FvEntry.Replay.sampleQueries (2 ^ k) c = sqF k c c [] := by
  unfold LeanVM.FvEntry.Replay.sampleQueries
  rw [log2Strict_two_pow]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', forIn_sqF, List.length_range', bind_pure]
  simp [Std.Legacy.Range.size]

theorem sqF_full (d c : ℕ) : ∀ (f : ℕ) (res : List ℕ), c ≤ res.length → sqF d c f res = pure res
  | 0, _, _ => rfl
  | f + 1, res, h => by
    rw [sqF, ite_eq_right (by omega), sqF_full d c f res h]

theorem chunk_toNat {k : ℕ} (hk : k ≤ 64) (v : BitVec 64 × BitVec 64) (i : ℕ) :
    (X86.Pilot.WsqModel.chunk (2 ^ k) k v i).toNat = (v.1.toNat + 2 ^ 64 * v.2.toNat) >>> (i * k) % 2 ^ k := by
  have h1 : 2 ^ k - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    have := Nat.two_pow_pos k
    omega
  unfold X86.Pilot.WsqModel.chunk
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

theorem round_toNat {k : ℕ} (hk : k ≤ 64) (c len : ℕ) (v : BitVec 64 × BitVec 64) :
    (X86.Pilot.WsqModel.round (2 ^ k) k c len v).map BitVec.toNat =
      (List.range (min (128 / k) (c - len))).map fun i => eToNat (eOf v.1 v.2) >>> (i * k) % 2 ^ k := by
  unfold X86.Pilot.WsqModel.round
  rw [List.map_map]
  exact List.map_congr_left fun i _ => chunk_toNat hk v i

/-- **`sample_queries`' loop**: `f` iterations from the queries `acc`. -/
theorem go_agr {S : List E} {O : List (List Opening)} {k c : ℕ} (hk : k ≤ 64) :
    ∀ (f : ℕ) (acc : List (BitVec 64)) (x : WS) (t : Transcript), RRel S O x t →
      (x.1.ground = none ∨ (acc.length < c ∧ 0 < f)) →
      Agr (fun r q => q.1 = r.1.map BitVec.toNat ∧ RRel S O (r.2, x.2) q.2 ∧ r.2.ground = none)
        (some (X86.Pilot.WsqModel.go (2 ^ k) k c f x.1 acc)) ((sqF k c f (acc.map BitVec.toNat)).run t)
  | 0, acc, x, t, h, hg => by
    have hg' : x.1.ground = none := hg.elim id fun h' => absurd h'.2 (Nat.lt_irrefl 0)
    exact ⟨rfl, h, hg'⟩
  | f + 1, acc, x, t, h, hg => by
    rw [X86.Pilot.WsqModel.go, sqF, List.length_map]
    by_cases hc : acc.length < c
    · simp only [hc, ↓reduceIte, StateT.run_bind]
      obtain ⟨q, hq, hv, hr, hgr, -⟩ := agr_some_inv (smp_agr h)
      rw [hq, ok_bind, hv, ← round_toNat hk, ← List.map_append]
      exact go_agr hk f _ ((X86.Model.Sponge.sample x.1).1, x.2) q.2 hr (.inl hgr)
    · simp only [hc, ↓reduceIte]
      rw [sqF_full k c f _ (by rw [List.length_map]; omega), StateT.run_pure]
      exact ⟨rfl, h, hg.elim id fun h' => absurd h'.1 hc⟩

/-- **`sample_queries(2 ^ k, c)`**, `c > 0`: the same samples, the model's queries' values. -/
theorem sq_agr {S : List E} {O : List (List Opening)} {k c : ℕ} (hk : k ≤ 64) (hc : 0 < c) {x : WS}
    {t : Transcript} (h : RRel S O x t) :
    Agr (fun r q => q.1 = r.1.map BitVec.toNat ∧ RRel S O r.2 q.2 ∧ r.2.1.ground = none)
      (some ((X86.Pilot.WsqModel.queries (2 ^ k) k c x.1).1, (X86.Pilot.WsqModel.queries (2 ^ k) k c x.1).2, x.2))
      ((LeanVM.FvEntry.Replay.sampleQueries (2 ^ k) c).run t) := by
  obtain ⟨q, hq, a, b, d⟩ := agr_some_inv (go_agr hk c [] x t h (.inr ⟨hc, hc⟩))
  rw [List.map_nil] at hq
  rw [sampleQueries_eq, hq]
  exact ⟨a, b, d⟩

/-! ## `merkle_paths` -/

/-- The proof record's reads, without `derive_config`'s. -/
def wp0 (P : CP) : X86.Pilot.RV2.WP := ⟨P.z, P.pr, 0, 0, 0, 0⟩

/-- **The proof record's openings in memory are `O`**: the count, each phase's path count, each path's leaf length,
sibling count and leaf index (below `2 ^ 64`). -/
structure ORel (P : CP) (O : List (List Opening)) : Prop where
  oc : (wp0 P).oc = O.length
  pl : ∀ o (ho : o < O.length), (wp0 P).pl o = O[o].length
  leaf : ∀ o (ho : o < O.length) j (hj : j < O[o].length),
    X86.word P.z.d ((wp0 P).pp o + BitVec.ofNat 64 (56 * j + 16)) = BitVec.ofNat 64 O[o][j].leaf.length ∧
      O[o][j].leaf.length < 2 ^ 64
  sib : ∀ o (ho : o < O.length) j (hj : j < O[o].length),
    X86.word P.z.d ((wp0 P).pp o + BitVec.ofNat 64 (56 * j + 40)) = BitVec.ofNat 64 O[o][j].path.length ∧
      O[o][j].path.length < 2 ^ 64
  idx : ∀ o (ho : o < O.length) j (hj : j < O[o].length),
    X86.word P.z.d ((wp0 P).pp o + BitVec.ofNat 64 (56 * j + 48)) = BitVec.ofNat 64 O[o][j].leafIndex ∧
      O[o][j].leafIndex < 2 ^ 64

theorem ofNat_beq {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = (a == b) := by
  by_cases e : a = b
  · subst e
    simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => e (by
      have := congrArg BitVec.toNat h'
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    simp [e, this]

theorem all_range {α : Type} {l : List α} (p : α → Bool) (q : ℕ → Bool) (h : ∀ j (hj : j < l.length), q j = p l[j]) :
    (List.range l.length).all q = l.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [← h j hj]
    exact H j hj
  · intro H j hj
    rw [h j hj]
    exact H _ (List.getElem_mem hj)

/-- **`merkle_paths(2 ^ k, queries, leaf_words)`** at level `l` on the opening at the offset. -/
theorem merk_agr {P : CP} {S : List E} {O : List (List Opening)} (hO : ORel P O) (W : X86.Pilot.RV2.WP)
    (hz : W.z = P.z) (hpr : W.pr = P.pr) (l : ℕ) (qs : List (BitVec 64)) {x : WS} {t : Transcript}
    (h : RRel S O x t) (hlw : X86.Pilot.RV2.lw l < 2 ^ 64) (hk : W.k l < 2 ^ 64) :
    Agr (fun y q => RRel S O y q.2 ∧ y.1 = x.1) (opt (X86.Pilot.RV2.merk W l qs x))
      ((merklePaths (2 ^ W.k l) (qs.map BitVec.toNat) (X86.Pilot.RV2.lw l)).run t) := by
  obtain ⟨z, pr, n, r, qp, ql⟩ := W
  subst hz hpr
  unfold merklePaths X86.Pilot.RV2.merk
  rw [log2Strict_two_pow]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, h.openings]
  have hoc : (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).oc = O.length := hO.oc
  by_cases ho : x.2.2 < O.length
  · rw [List.drop_eq_getElem_cons ho, ite_eq_right (by rw [hoc]; exact not_not_intro ho)]
    have hpl : (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pl x.2.2 = O[x.2.2].length := hO.pl _ ho
    have hsh : ((List.range ((⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pl x.2.2)).all
        ((⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).shapeAt x.2.2 (BitVec.ofNat 64 (X86.Pilot.RV2.lw l))
          (BitVec.ofNat 64 ((⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).k l)))) =
        O[x.2.2].all fun path => path.leaf.length == X86.Pilot.RV2.lw l &&
          path.path.length == (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).k l := by
      rw [hpl]
      refine all_range _ _ fun j hj => ?_
      unfold X86.Pilot.RV2.WP.shapeAt
      obtain ⟨e1, b1⟩ := hO.leaf _ ho j hj
      obtain ⟨e2, b2⟩ := hO.sib _ ho j hj
      rw [show (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pp x.2.2 = (wp0 P).pp x.2.2 from rfl, e1, e2,
        ofNat_beq b1 hlw, ofNat_beq b2 hk]
    have hpos : ((⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pl x.2.2 == qs.length &&
        (List.range ((⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pl x.2.2)).all
          ((⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).posAt x.2.2 qs)) =
        (O[x.2.2].map (·.leafIndex) == qs.map BitVec.toNat) := by
      rw [hpl]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
      constructor
      · rintro ⟨hl, H⟩
        refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
        have hj : j < O[x.2.2].length := by simpa using h1
        have := H j hj
        unfold X86.Pilot.RV2.WP.posAt at this
        obtain ⟨e3, b3⟩ := hO.idx _ ho j hj
        rw [show (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pp x.2.2 = (wp0 P).pp x.2.2 from rfl, e3,
          beq_iff_eq, List.getD_eq_getElem _ _ (by omega)] at this
        simp only [List.getElem_map, ← this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b3]
      · intro H
        have hl : O[x.2.2].length = qs.length := by simpa using congrArg List.length H
        refine ⟨hl, fun j hj => ?_⟩
        unfold X86.Pilot.RV2.WP.posAt
        obtain ⟨e3, b3⟩ := hO.idx _ ho j hj
        rw [show (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).pp x.2.2 = (wp0 P).pp x.2.2 from rfl, e3,
          beq_iff_eq, List.getD_eq_getElem _ _ (by omega)]
        have := congrArg (fun L => L[j]?) H
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show j < qs.length by
          omega), Option.map_some, Option.some.injEq] at this
        rw [this]
        simp
    rw [hsh, hpos]
    by_cases c1 : (O[x.2.2].all fun path => path.leaf.length == X86.Pilot.RV2.lw l &&
        path.path.length == (⟨P.z, P.pr, n, r, qp, ql⟩ : X86.Pilot.RV2.WP).k l) = true
    · simp only [c1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : (O[x.2.2].map (·.leafIndex) == qs.map BitVec.toNat) = true
      · simp only [c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨h.sponge, h.off, h.le, h.stream, show x.2.2 + 1 ≤ O.length by omega, rfl⟩, rfl⟩
      · simp only [c2, Bool.not_false, ↓reduceIte]
        trivial
    · simp only [c1, Bool.not_false, ↓reduceIte]
      trivial
  · rw [List.drop_eq_nil_of_le (by omega), ite_eq_left (by rw [hoc]; exact ho)]
    trivial

end X86Bridge.Pin

end
