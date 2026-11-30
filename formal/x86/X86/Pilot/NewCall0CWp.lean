module

public import X86.Pilot.NewCall0CWc
public import X86.Pilot.RV2CallsC

/-!
# `replay_whir`'s model keeps at most four scalars pending

`rw_pend`: from a state with at most four scalars pending and offsets words, so is `replayWhir`'s `Ok` state (the
stream's length and the openings' count words). `rw_err`: its errors are not `Ok`'s word.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Model.Sponge X86.Pilot.NewCall0CModel

@[expose] public section

/-- At most four scalars pending, both offsets words. -/
def P4 (x : WS) : Prop := x.1.pending.length ≤ 4 ∧ x.2.1 < 2 ^ 64 ∧ x.2.2 < 2 ^ 64

/-- A step that keeps `P4`. -/
def K4 (f : WS → RV2.Res) : Prop := ∀ x y, P4 x → f x = .ok y → P4 y

theorem k4_bind {f g : WS → RV2.Res} (hf : K4 f) (hg : K4 g) : K4 fun x => (f x).bind g := by
  intro x y hx h
  change (f x).bind g = Except.ok y at h
  cases e : f x with
  | error => rw [e] at h; cases h
  | ok z => rw [e] at h; exact hg z y (hf x z hx e) h

theorem k4_map {f : WS → WS} {g : WS → RV2.Res} (hf : ∀ x, P4 x → P4 (f x)) (hg : K4 g) : K4 fun x => g (f x) :=
  fun x y hx h => hg _ y (hf x hx) h

theorem k4_lift {f : RVKc.TS → RVKc.Res} (hf : ∀ x y, x.1.pending.length ≤ 4 → x.2 < 2 ^ 64 → f x = .ok y →
    y.1.pending.length ≤ 4 ∧ y.2 < 2 ^ 64) : K4 (RV2.lift f) := by
  intro x y hx h
  unfold RV2.lift at h
  cases e : f (x.1, x.2.1) with
  | error => rw [e] at h; cases h
  | ok z =>
    rw [e] at h
    cases h
    exact ⟨(hf (x.1, x.2.1) z hx.1 hx.2.1 e).1, (hf (x.1, x.2.1) z hx.1 hx.2.1 e).2, hx.2.2⟩

theorem ite_ok {c : Prop} [Decidable c] {v y : RVKc.TS} {e : BitVec 64}
    (h : (if c then .error e else .ok v : RVKc.Res) = .ok y) : y = v := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    injection h with h
    exact h.symm

section
variable {P : RV2.WP} (hL : P.z.L < 2 ^ 64)
include hL

theorem k4_skS (c : Nat) : K4 (RV2.skS P c) :=
  k4_lift fun x y hx ho h => by
    unfold RVKc.skipScalars at h
    split at h
    · cases h
      exact ⟨SkipScalars.absN_len hx c, by show x.2 + c < 2 ^ 64; omega⟩
    · cases h

theorem k4_gr (b : Nat) : K4 (RV2.gr P b) :=
  k4_lift fun x y hx ho h => by
    unfold RVKc.grindCheck at h
    by_cases hb : b = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
      cases h
      exact ⟨hx, ho⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at h
      by_cases hl : P.z.L ≤ x.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h
        cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h
        rw [ite_ok h]
        refine ⟨?_, by show x.2 + 1 < 2 ^ 64; omega⟩
        show (RVGrind.nonceSt _ _ _).pending.length ≤ 4
        simp [RVGrind.nonceSt]

theorem k4_ns : K4 (RV2.ns P) :=
  k4_lift fun x y hx ho h => by
    unfold RVKc.nextScalar at h
    split at h
    · cases h
      exact ⟨NextScalar.absorb_len hx _ _ _, by show x.2 + 1 < 2 ^ 64; omega⟩
    · cases h

theorem k4_rs (c t : Nat) : K4 (RV2.rs P c t) :=
  k4_lift fun x y hx ho h => by
    unfold RVKc.replaySumcheck at h
    split at h
    · cases h
    · cases h
      have := RVKc.rsIter_off P.z c ⟨x.1, x.2, [], false⟩ t
      exact ⟨RVKc.rsIter_pend _ _ (r := ⟨x.1, x.2, [], false⟩) hx t, by dsimp only at this ⊢; omega⟩

end

theorem p4_sks (c : Nat) (x : WS) (hx : P4 x) : P4 (RV2.sks c x) := ⟨skip_len _ hx.1 c, hx.2⟩

theorem p4_smp (x : WS) (hx : P4 x) : P4 (RV2.smp x) := ⟨Nat.le_trans (sample_len _) hx.1, hx.2⟩

theorem p4_sq (P : RV2.WP) (l : Nat) (x : WS) (hx : P4 x) : P4 (RV2.sq P l x).2 :=
  ⟨RV2.go_pend _ _ _ hx.1, hx.2⟩

theorem k4_merk {P : RV2.WP} (hoc : P.oc < 2 ^ 64) (l : Nat) (qs : List (BitVec 64)) : K4 (RV2.merk P l qs) := by
  intro x y hx h
  unfold RV2.merk at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨hx.1, hx.2.1, by show x.2.2 + 1 < 2 ^ 64; omega⟩

section
variable {P : RV2.WP} (hL : P.z.L < 2 ^ 64) (hoc : P.oc < 2 ^ 64)
include hL

theorem k4_folds {Kn : WS → RV2.Res} (hK : K4 Kn) : ∀ j, K4 (RV2.folds P Kn j)
  | 0 => hK
  | j + 1 => k4_bind (k4_skS hL 4) (k4_bind (k4_gr hL 7) (k4_map (p4_sks 2) (k4_folds hK j)))

include hoc

theorem k4_mid (l : Nat) {Kn : WS → RV2.Res} (hK : K4 Kn) : K4 (RV2.mid P l Kn) := by
  refine k4_bind (k4_skS hL _) fun x y hx h => ?_
  unfold RV2.md2 at h
  refine k4_bind (k4_gr hL 15) (fun x y hx h => ?_) x y hx h
  unfold RV2.md3 at h
  refine k4_map (p4_sks _) (k4_bind (k4_ns hL) fun x y hx h => ?_) x y hx h
  unfold RV2.md4 at h
  refine k4_bind (k4_gr hL 17) (fun x y hx h => ?_) x y hx h
  unfold RV2.md5 at h
  exact k4_bind (k4_merk hoc l _) hK _ y (p4_smp _ (p4_sq P l x hx)) h

theorem k4_fin (l : Nat) : K4 (RV2.fin P l) := by
  refine k4_bind (k4_skS hL _) fun x y hx h => ?_
  unfold RV2.fn2 at h
  refine k4_bind (k4_gr hL 17) (fun x y hx h => ?_) x y hx h
  unfold RV2.fn3 at h
  exact k4_bind (k4_merk hoc l _) (k4_rs hL 3 _) _ y (p4_sq P l x hx) h

theorem k4_levels : ∀ t l, K4 (RV2.levels P t l)
  | 0, _ => fun x y hx h => by cases h; exact hx
  | t + 1, l => by
    refine k4_folds hL (Kn := RV2.aft P (RV2.levels P t) l) ?_ _
    unfold RV2.aft
    split
    · exact k4_fin hL hoc l
    · exact k4_mid hL hoc l (k4_levels t (l + 1))

/-- **`replay_whir`'s `Ok` state** has at most four scalars pending and its offsets words. -/
theorem rw_pend : K4 (RV2.replayWhir P) := by
  intro x y hx h
  unfold RV2.replayWhir at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact k4_levels hL hoc _ _ x y hx h

end

/-! ## Its errors are codes -/

/-- Not `Ok`'s word. -/
abbrev NE1 (e : BitVec 64) : Prop := e ≠ 18446744073709551615#64

/-- A step whose errors are not `Ok`'s word. -/
def KE (f : WS → RV2.Res) : Prop := ∀ x e, f x = .error e → NE1 e

theorem ke_bind {f g : WS → RV2.Res} (hf : KE f) (hg : KE g) : KE fun x => (f x).bind g := by
  intro x e h
  change (f x).bind g = Except.error e at h
  cases e' : f x with
  | error a => rw [e'] at h; cases h; exact hf x _ e'
  | ok z => rw [e'] at h; exact hg z e h

theorem ke_map {f : WS → WS} {g : WS → RV2.Res} (hg : KE g) : KE fun x => g (f x) :=
  fun _ e h => hg _ e h

theorem ke_lift {f : RVKc.TS → RVKc.Res} (hf : ∀ x e, f x = .error e → NE1 e) : KE (RV2.lift f) := by
  intro x e h
  unfold RV2.lift at h
  cases e' : f (x.1, x.2.1) with
  | error a => rw [e'] at h; cases h; exact hf _ _ e'
  | ok z => rw [e'] at h; cases h

theorem ite_err {c : Prop} [Decidable c] {v : RVKc.TS} {a e : BitVec 64}
    (h : (if c then .error a else .ok v : RVKc.Res) = .error e) : e = a := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    injection h with h
    exact h.symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    cases h

theorem ke_skS (P : RV2.WP) (c : Nat) : KE (RV2.skS P c) :=
  ke_lift fun x e h => by
    unfold RVKc.skipScalars at h
    split at h
    · cases h
    · cases h
      decide

theorem ke_gr (P : RV2.WP) (b : Nat) : KE (RV2.gr P b) :=
  ke_lift fun x e h => by
    unfold RVKc.grindCheck at h
    by_cases hb : b = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
      cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at h
      by_cases hl : P.z.L ≤ x.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h
        cases h
        decide
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h
        rw [ite_err h]
        decide

theorem ke_ns (P : RV2.WP) : KE (RV2.ns P) :=
  ke_lift fun x e h => by
    unfold RVKc.nextScalar at h
    split at h
    · cases h
    · cases h
      decide

theorem ke_rs (P : RV2.WP) (c t : Nat) : KE (RV2.rs P c t) :=
  ke_lift fun x e h => by
    unfold RVKc.replaySumcheck at h
    split at h
    · cases h
      decide
    · cases h

theorem ke_merk (P : RV2.WP) (l : Nat) (qs : List (BitVec 64)) : KE (RV2.merk P l qs) := by
  intro x e h
  unfold RV2.merk at h
  split at h
  · cases h
    decide
  · split at h
    · cases h
      decide
    · split at h
      · cases h
        decide
      · cases h

theorem ke_folds (P : RV2.WP) {Kn : WS → RV2.Res} (hK : KE Kn) : ∀ j, KE (RV2.folds P Kn j)
  | 0 => hK
  | j + 1 => ke_bind (ke_skS P 4) (ke_bind (ke_gr P 7) (ke_map (ke_folds P hK j)))

theorem ke_mid (P : RV2.WP) (l : Nat) {Kn : WS → RV2.Res} (hK : KE Kn) : KE (RV2.mid P l Kn) := by
  refine ke_bind (ke_skS P _) fun x e h => ?_
  unfold RV2.md2 at h
  refine ke_bind (ke_gr P 15) (fun x e h => ?_) x e h
  unfold RV2.md3 at h
  refine ke_map (ke_bind (ke_ns P) fun x e h => ?_) x e h
  unfold RV2.md4 at h
  refine ke_bind (ke_gr P 17) (fun x e h => ?_) x e h
  unfold RV2.md5 at h
  exact ke_bind (ke_merk P l _) hK _ e h

theorem ke_fin (P : RV2.WP) (l : Nat) : KE (RV2.fin P l) := by
  refine ke_bind (ke_skS P _) fun x e h => ?_
  unfold RV2.fn2 at h
  refine ke_bind (ke_gr P 17) (fun x e h => ?_) x e h
  unfold RV2.fn3 at h
  exact ke_bind (ke_merk P l _) (ke_rs P 3 _) _ e h

theorem ke_levels (P : RV2.WP) : ∀ t l, KE (RV2.levels P t l)
  | 0, _ => fun x e h => by cases h
  | t + 1, l => by
    refine ke_folds P (Kn := RV2.aft P (RV2.levels P t) l) ?_ _
    unfold RV2.aft
    split
    · exact ke_fin P l
    · exact ke_mid P l (ke_levels P t (l + 1))

/-- **`replay_whir`'s errors** are not `Ok`'s word. -/
theorem rw_err (P : RV2.WP) : KE (RV2.replayWhir P) := by
  intro x e h
  unfold RV2.replayWhir at h
  split at h
  · cases h
    decide
  · split at h
    · cases h
      decide
    · exact ke_levels P _ _ x e h

end

end X86.Pilot.NewCall0CCuts
