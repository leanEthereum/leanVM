module

public import X86.Pilot.NewCall0CWp

/-!
# `replay_keccak`'s model: what it reads, what it keeps

`SEq.rk`: on streams that read alike, the same result. `kk_rk`: from at most four scalars pending and an offset word,
so is its `Ok` state (the stream's length a word). `kke_rk`: its errors are not `Ok`'s word.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Model.Sponge X86.Pilot.NewCall0CModel

@[expose] public section

/-! ## Congruence -/

/-- Two shapes over streams that read alike. -/
structure KEq (p p' : RVKc.KP) : Prop where
  z : SEq p.z p'.z
  segs : p'.segs = p.segs
  r1 : p'.r1 = p.r1
  slot : p'.slot = p.slot

section
variable {p p' : RVKc.KP}

theorem KEq.layer (h : KEq p p') (x : RVKc.TS) : RVKc.layer p' x = RVKc.layer p x := by
  unfold RVKc.layer
  rw [h.z.sk]
  refine bindK fun y => ?_
  unfold RVKc.ly2
  rw [h.z.gc]
  refine bindK fun y => ?_
  unfold RVKc.ly3
  rw [h.z.rs, h.r1]
  refine bindK fun y => ?_
  unfold RVKc.ly4
  rw [h.z.rs]
  refine bindK fun y => ?_
  unfold RVKc.ly5
  rw [h.z.sk]
  refine bindK fun y => ?_
  unfold RVKc.ly6
  rw [h.z.gc]

theorem KEq.layers (h : KEq p p') : ∀ n x, RVKc.layers p' n x = RVKc.layers p n x
  | 0, _ => rfl
  | n + 1, x => by
    show (RVKc.layer p' x).bind _ = (RVKc.layer p x).bind _
    rw [h.layer]
    exact bindK fun y => KEq.layers h n y

theorem KEq.tl2 (h : KEq p p') (x : RVKc.TS) : RVKc.tl2 p' x = RVKc.tl2 p x := by
  unfold RVKc.tl2
  rw [h.z.rs]
  refine bindK fun y => ?_
  unfold RVKc.tl3
  rw [h.z.rs, h.slot]
  exact bindK fun y => h.z.sk 64 y

theorem KEq.tl0 (h : KEq p p') (x : RVKc.TS) : RVKc.tl0 p' x = RVKc.tl0 p x := by
  unfold RVKc.tl0
  rw [h.segs]
  by_cases hs : 1 < p.segs
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs), h.z.rs, h.slot]
    refine bindK fun y => ?_
    unfold RVKc.tl1
    rw [h.z.ns]
    exact bindK fun y => h.tl2 y
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact h.tl2 x

theorem KEq.hd1 (h : KEq p p') (sb dep : Nat) (x : RVKc.TS) : RVKc.hd1 p' sb dep x = RVKc.hd1 p sb dep x := by
  have hb : ∀ y, RVKc.body p' dep y = RVKc.body p dep y := fun y => by
    unfold RVKc.body
    rw [h.layers]
    exact bindK fun y => h.tl0 y
  unfold RVKc.hd1
  rw [h.segs]
  by_cases hs : 1 < p.segs
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs), h.z.ns]
    exact bindK hb
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact hb _

end

/-- **`replay_keccak` on streams that read alike**. -/
theorem SEq.rk {z z' : RVKc.Strm} (h : SEq z z') (ls dep la : Nat) (x : RVKc.TS) :
    RVKc.replayKeccak z' ls dep la x = RVKc.replayKeccak z ls dep la x := by
  unfold RVKc.replayKeccak
  by_cases hc : la = ls ∧ 4 ≤ ls
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hn => hn hc)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun hn => hn hc)), h.gc]
    exact bindK fun y => KEq.hd1 (p := RVKc.kpOf z ls dep) (p' := RVKc.kpOf z' ls dep) ⟨h, rfl, rfl, rfl⟩ _ _ y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]

/-! ## Pending scalars and the offset -/

/-- At most four scalars pending, the offset a word. -/
def Q4 (x : RVKc.TS) : Prop := x.1.pending.length ≤ 4 ∧ x.2 < 2 ^ 64

/-- A step that keeps `Q4`. -/
def KK (f : RVKc.TS → RVKc.Res) : Prop := ∀ x y, Q4 x → f x = .ok y → Q4 y

/-- A step whose errors are not `Ok`'s word. -/
def KKE (f : RVKc.TS → RVKc.Res) : Prop := ∀ x e, f x = .error e → NE1 e

theorem kk_bind {f g : RVKc.TS → RVKc.Res} (hf : KK f) (hg : KK g) : KK fun x => (f x).bind g := by
  intro x y hx h
  change (f x).bind g = Except.ok y at h
  cases e : f x with
  | error => rw [e] at h; cases h
  | ok z => rw [e] at h; exact hg z y (hf x z hx e) h

theorem kke_bind {f g : RVKc.TS → RVKc.Res} (hf : KKE f) (hg : KKE g) : KKE fun x => (f x).bind g := by
  intro x e h
  change (f x).bind g = Except.error e at h
  cases e' : f x with
  | error a => rw [e'] at h; cases h; exact hf x _ e'
  | ok z => rw [e'] at h; exact hg z e h

theorem kk_smp : KK fun x => .ok ((sample x.1).1, x.2) := fun x y hx h => by
  cases h
  exact ⟨Nat.le_trans (sample_len _) hx.1, hx.2⟩

theorem kke_ok {f : RVKc.TS → RVKc.TS} : KKE fun x => .ok (f x) := fun _ _ h => by cases h

section
variable {z : RVKc.Strm}

theorem kk_sk (hL : z.L < 2 ^ 64) (c : Nat) : KK (RVKc.skipScalars z c) := fun x y hx h => by
  unfold RVKc.skipScalars at h
  split at h
  · cases h
    exact ⟨SkipScalars.absN_len hx.1 c, by show x.2 + c < 2 ^ 64; have := hx.2; omega⟩
  · cases h

theorem kk_gc (hL : z.L < 2 ^ 64) (b : Nat) : KK (RVKc.grindCheck z b) := fun x y hx h => by
  unfold RVKc.grindCheck at h
  by_cases hb : b = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
    cases h
    exact hx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at h
    by_cases hl : z.L ≤ x.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h
      cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h
      rw [ite_ok h]
      refine ⟨?_, by show x.2 + 1 < 2 ^ 64; omega⟩
      show (RVGrind.nonceSt _ _ _).pending.length ≤ 4
      simp [RVGrind.nonceSt]

theorem kk_ns (hL : z.L < 2 ^ 64) : KK (RVKc.nextScalar z) := fun x y hx h => by
  unfold RVKc.nextScalar at h
  split at h
  · cases h
    exact ⟨NextScalar.absorb_len hx.1 _ _ _, by show x.2 + 1 < 2 ^ 64; omega⟩
  · cases h

theorem kk_rs (hL : z.L < 2 ^ 64) (c t : Nat) : KK (RVKc.replaySumcheck z c t) := fun x y hx h => by
  unfold RVKc.replaySumcheck at h
  split at h
  · cases h
  · cases h
    have := RVKc.rsIter_off z c ⟨x.1, x.2, [], false⟩ t
    have := hx.2
    exact ⟨RVKc.rsIter_pend _ _ (r := ⟨x.1, x.2, [], false⟩) hx.1 t, by dsimp only at *; omega⟩

theorem kke_sk (c : Nat) : KKE (RVKc.skipScalars z c) := fun x e h => by
  unfold RVKc.skipScalars at h
  split at h
  · cases h
  · cases h
    decide

theorem kke_gc (b : Nat) : KKE (RVKc.grindCheck z b) := fun x e h => by
  unfold RVKc.grindCheck at h
  by_cases hb : b = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
    cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at h
    by_cases hl : z.L ≤ x.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h
      cases h
      decide
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h
      rw [ite_err h]
      decide

theorem kke_ns : KKE (RVKc.nextScalar z) := fun x e h => by
  unfold RVKc.nextScalar at h
  split at h
  · cases h
  · cases h
    decide

theorem kke_rs (c t : Nat) : KKE (RVKc.replaySumcheck z c t) := fun x e h => by
  unfold RVKc.replaySumcheck at h
  split at h
  · cases h
    decide
  · cases h

end

section
variable {p : RVKc.KP} (hL : p.z.L < 2 ^ 64)
include hL

theorem kk_layer : KK (RVKc.layer p) := by
  refine kk_bind (kk_sk hL 47) fun x y hx h => ?_
  unfold RVKc.ly2 at h
  refine kk_bind (kk_gc hL _) (fun x y hx h => ?_) x y hx h
  unfold RVKc.ly3 at h
  refine kk_bind (kk_rs hL 3 p.r1) (fun x y hx h => ?_) ((sample x.1).1, x.2) y
    ⟨Nat.le_trans (sample_len _) hx.1, hx.2⟩ h
  unfold RVKc.ly4 at h
  refine kk_bind (kk_rs hL 4 11) (fun x y hx h => ?_) x y hx h
  unfold RVKc.ly5 at h
  refine kk_bind (kk_sk hL 3) (fun x y hx h => ?_) x y hx h
  unfold RVKc.ly6 at h
  exact kk_bind (kk_gc hL _) kk_smp x y hx h

theorem kk_layers : ∀ n, KK (RVKc.layers p n)
  | 0 => fun x y hx h => by cases h; exact hx
  | n + 1 => kk_bind (kk_layer hL) (kk_layers n)

theorem kk_tl2 : KK (RVKc.tl2 p) := by
  refine kk_bind (kk_rs hL 3 4) fun x y hx h => ?_
  unfold RVKc.tl3 at h
  exact kk_bind (kk_rs hL 3 _) (kk_sk hL 64) x y hx h

theorem kk_tl0 : KK (RVKc.tl0 p) := fun x y hx h => by
  unfold RVKc.tl0 at h
  split at h
  · refine kk_bind (kk_rs hL 3 _) (fun x y hx h => ?_) x y hx h
    unfold RVKc.tl1 at h
    exact kk_bind (kk_ns hL) (kk_tl2 hL) x y hx h
  · exact kk_tl2 hL x y hx h

theorem kk_hd1 (sb dep : Nat) : KK (RVKc.hd1 p sb dep) := fun x y hx h => by
  have hb : KK (RVKc.body p dep) := kk_bind (kk_layers hL dep) (kk_tl0 hL)
  have hx' : Q4 ((skip (sb + 5) x.1), x.2) := ⟨skip_len _ hx.1 _, hx.2⟩
  unfold RVKc.hd1 at h
  split at h
  · exact kk_bind (kk_ns hL) hb _ y hx' h
  · exact hb _ y hx' h

end

section
variable {p : RVKc.KP}

theorem kke_layer : KKE (RVKc.layer p) := by
  refine kke_bind (kke_sk 47) fun x e h => ?_
  unfold RVKc.ly2 at h
  refine kke_bind (kke_gc _) (fun x e h => ?_) x e h
  unfold RVKc.ly3 at h
  refine kke_bind (kke_rs 3 p.r1) (fun x e h => ?_) ((sample x.1).1, x.2) e h
  unfold RVKc.ly4 at h
  refine kke_bind (kke_rs 4 11) (fun x e h => ?_) x e h
  unfold RVKc.ly5 at h
  refine kke_bind (kke_sk 3) (fun x e h => ?_) x e h
  unfold RVKc.ly6 at h
  exact kke_bind (kke_gc _) kke_ok x e h

theorem kke_layers : ∀ n, KKE (RVKc.layers p n)
  | 0 => fun _ _ h => by cases h
  | n + 1 => kke_bind kke_layer (kke_layers n)

theorem kke_tl2 : KKE (RVKc.tl2 p) := by
  refine kke_bind (kke_rs 3 4) fun x e h => ?_
  unfold RVKc.tl3 at h
  exact kke_bind (kke_rs 3 _) (kke_sk 64) x e h

theorem kke_tl0 : KKE (RVKc.tl0 p) := fun x e h => by
  unfold RVKc.tl0 at h
  split at h
  · refine kke_bind (kke_rs 3 _) (fun x e h => ?_) x e h
    unfold RVKc.tl1 at h
    exact kke_bind kke_ns kke_tl2 x e h
  · exact kke_tl2 x e h

theorem kke_hd1 (sb dep : Nat) : KKE (RVKc.hd1 p sb dep) := fun x e h => by
  have hb : KKE (RVKc.body p dep) := kke_bind (kke_layers dep) kke_tl0
  unfold RVKc.hd1 at h
  split at h
  · exact kke_bind kke_ns hb _ e h
  · exact hb _ e h

end

/-- **`replay_keccak`'s `Ok` state** has at most four scalars pending and its offset a word. -/
theorem kk_rk {z : RVKc.Strm} (hL : z.L < 2 ^ 64) (ls dep la : Nat) : KK (RVKc.replayKeccak z ls dep la) :=
  fun x y hx h => by
    unfold RVKc.replayKeccak at h
    split at h
    · cases h
    · exact kk_bind (kk_gc hL _) (kk_hd1 (p := RVKc.kpOf z ls dep) hL _ _) x y hx h

/-- **`replay_keccak`'s errors** are not `Ok`'s word. -/
theorem kke_rk {z : RVKc.Strm} (ls dep la : Nat) : KKE (RVKc.replayKeccak z ls dep la) := fun x e h => by
  unfold RVKc.replayKeccak at h
  split at h
  · cases h
    decide
  · exact kke_bind (kke_gc _) (kke_hd1 (p := RVKc.kpOf z ls dep) _ _) x e h

end

end X86.Pilot.NewCall0CCuts
