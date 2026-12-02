module

public import X86Bridge.PinChildReplaySpine

/-!
# The child's replay: `replay_sumcheck` and `samples`

`NewCall0CModel.rsc` (`replay_sumcheck` keeping its challenges, `RVKc.rsIter`'s rounds) and `Replay.replaySumcheck`
agree on related states (`rsc_agr`) where `formal/`'s per-round grind has zero bits (every count the replay calls it
with), the challenges appended to `formal/`'s initial list; `rs_agr` drops them. `smps_agr`: `k` samples.
`replaySumcheck` is the recursion `rsF` (`replaySumcheck_eq`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (skS rsc rs smps)
open X86.Pilot.ReplaySc (RS stepRS)

/-- `n` rounds of `replay_sumcheck` at `c`, the challenges appended to `ch`. -/
def rsF (c : ℕ) (e : Bool) : ℕ → List E → ReplayM (List E)
  | 0, ch => pure ch
  | n + 1, ch => do
    skipScalars (c - 1)
    grindCheck (grindingBits (c - 1 + if e = true then 1 else 0))
    let s ← sample
    rsF c e n (ch ++ [s])

theorem forIn_rsF (c : ℕ) (e : Bool) : ∀ (l : List ℕ) (ch : List E),
    forIn l ch (fun _ r => do
      skipScalars (c - 1)
      grindCheck (grindingBits (c - 1 + if e = true then 1 else 0))
      let s ← sample
      pure (ForInStep.yield (r ++ [s]))) = rsF c e l.length ch
  | [], _ => rfl
  | a :: l, ch => by
    rw [List.forIn_cons, List.length_cons, rsF]
    simp only [bind_assoc, pure_bind, forIn_rsF c e l]

/-- **`replay_sumcheck` is `rsF`.** -/
theorem replaySumcheck_eq (c : ℕ) (e : Bool) (n : ℕ) (ch : List E) : replaySumcheck c e n ch = rsF c e n ch := by
  simp only [replaySumcheck, Std.Legacy.Range.forIn_eq_forIn_range', forIn_rsF, List.length_range', bind_pure]
  simp [Std.Legacy.Range.size]

/-- The challenges' elements. -/
def chsE (l : List (List (BitVec 64))) : List E := l.map fun c => eOf (c.getD 0 0) (c.getD 1 0)

theorem rsIter_succ' (z : X86.Pilot.RVKc.Strm) (c : ℕ) : ∀ (n : ℕ) (r : RS),
    X86.Pilot.RVKc.rsIter z c (n + 1) r = X86.Pilot.RVKc.rsIter z c n (stepRS z.d z.b z.L (c - 1) r)
  | 0, _ => rfl
  | n + 1, r => by
    rw [X86.Pilot.RVKc.rsIter, rsIter_succ' z c n r]
    rfl

theorem rsIter_err (z : X86.Pilot.RVKc.Strm) (c : ℕ) : ∀ (n : ℕ) (r : RS), r.err = true →
    X86.Pilot.RVKc.rsIter z c n r = r
  | 0, _, _ => rfl
  | n + 1, r, h => by
    rw [X86.Pilot.RVKc.rsIter, rsIter_err z c n r h]
    unfold stepRS
    simp only [h, ↓reduceIte]

/-- The model's rounds as an option: `none` on an error. -/
def rsO (z : X86.Pilot.RVKc.Strm) (c n : ℕ) (r : RS) : Option RS :=
  if (X86.Pilot.RVKc.rsIter z c n r).err then none else some (X86.Pilot.RVKc.rsIter z c n r)

theorem rsO_succ (z : X86.Pilot.RVKc.Strm) (c n : ℕ) (oo : ℕ) (r : RS) (hr : r.err = false) :
    rsO z c (n + 1) r = (skS z (c - 1) (r.s, r.off, oo)).bind fun y =>
      rsO z c n ⟨(X86.Model.Sponge.sample y.1).1, y.2.1,
        r.chs ++ [[(X86.Model.Sponge.sample y.1).2.1, (X86.Model.Sponge.sample y.1).2.2]], false⟩ := by
  unfold rsO
  rw [rsIter_succ', skS_eq]
  by_cases hc : c - 1 ≤ z.L - r.off
  · rw [ite_eq_left hc, Option.bind_some]
    unfold stepRS
    simp only [hr, Bool.false_eq_true, ↓reduceIte, hc]
  · rw [ite_eq_right hc, Option.bind_none]
    have e : stepRS z.d z.b z.L (c - 1) r = ⟨X86.Pilot.SkipScalars.absN z.d z.b r.s r.off (z.L - r.off),
        r.off + (z.L - r.off), r.chs, true⟩ := by
      unfold stepRS
      simp only [hr, Bool.false_eq_true, ↓reduceIte, hc]
    rw [e, rsIter_err z c n _ rfl]
    rfl

theorem chsE_snoc (l : List (List (BitVec 64))) (a b : BitVec 64) : chsE (l ++ [[a, b]]) = chsE l ++ [eOf a b] := by
  simp [chsE]

theorem grindCheck_zero_run (t : Transcript) : (grindCheck 0).run t = .ok ((), t) := rfl

/-- **The rounds agree**, `formal/`'s list `ch` the model's challenges after `pre`. -/
theorem rsO_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) {c : ℕ} {e : Bool}
    (hg0 : grindingBits (c - 1 + if e = true then 1 else 0) = 0) (oo : ℕ) (pre : List E) :
    ∀ (n : ℕ) (r : RS) (t : Transcript) (ch : List E), r.err = false → RRel S O (r.s, r.off, oo) t →
      r.s.ground = none → ch = pre ++ chsE r.chs →
      Agr (fun r' q => q.1 = pre ++ chsE r'.chs ∧ RRel S O (r'.s, r'.off, oo) q.2 ∧ r'.s.ground = none)
        (rsO z c n r) ((rsF c e n ch).run t)
  | 0, r, t, ch, hr, h, hg, hch => by
    unfold rsO
    simp only [X86.Pilot.RVKc.rsIter, hr, Bool.false_eq_true, ↓reduceIte, rsF, StateT.run_pure]
    exact ⟨hch, h, hg⟩
  | n + 1, r, t, ch, hr, h, hg, hch => by
    rw [rsO_succ z c n oo r hr]
    simp only [rsF, StateT.run_bind, hg0, grindCheck_zero_run, ok_bind]
    refine (skS_agr hz (c - 1) h hg).bind fun y q ⟨hy, hgy, hye⟩ => ?_
    refine (smp_agr hy).bind (k := fun w => rsO z c n ⟨w.1, w.2.1, r.chs ++ [[(X86.Model.Sponge.sample y.1).2.1,
      (X86.Model.Sponge.sample y.1).2.2]], false⟩) fun w q' ⟨hv, hw, hgw, hwe⟩ => ?_
    subst hwe
    have hw' : RRel S O ((X86.Model.Sponge.sample y.1).1, y.2.1, oo) q'.2 := by
      rw [show oo = y.2.2 by rw [hye]]
      exact hw
    exact rsO_agr hz hg0 oo pre n _ q'.2 _ rfl hw' hgw (by rw [hv, hch, chsE_snoc, List.append_assoc])

theorem Agr.map_left {α β γ : Type} {R : α → β → Prop} {R' : γ → β → Prop} {f : Option α}
    {g : Except ReplayError β} (h : Agr R f g) {k : α → γ} (hk : ∀ a b, R a b → R' (k a) b) :
    Agr R' (f.map k) g := by
  cases f <;> cases g <;> first | exact h.elim | exact hk _ _ h | exact trivial

theorem rsc_eq (z : X86.Pilot.RVKc.Strm) (c n : ℕ) (x : WS) :
    rsc z c n x = (rsO z c n ⟨x.1, x.2.1, [], false⟩).map fun r =>
      (r.chs.map fun l => (l.getD 0 0, l.getD 1 0), (r.s, r.off, x.2.2)) := by
  unfold rsc rsO
  by_cases h : (X86.Pilot.RVKc.rsIter z c n ⟨x.1, x.2.1, [], false⟩).err <;> simp [h]

theorem ptE_chs (l : List (List (BitVec 64))) : ptE (l.map fun l => (l.getD 0 0, l.getD 1 0)) = chsE l := by
  simp only [ptE, chsE, List.map_map]
  rfl

/-- **`replay_sumcheck(c, n)` keeping its challenges**, appended to `formal/`'s `pre`, where its grind has zero
bits. -/
theorem rsc_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript}
    (hz : ZRel z S) (h : RRel S O x t) (hg : x.1.ground = none) {c : ℕ} {e : Bool}
    (hg0 : grindingBits (c - 1 + if e = true then 1 else 0) = 0) (n : ℕ) (pre : List E) :
    Agr (fun r q => q.1 = pre ++ ptE r.1 ∧ RRel S O r.2 q.2 ∧ r.2.1.ground = none ∧ r.2.2.2 = x.2.2)
      (rsc z c n x) ((replaySumcheck c e n pre).run t) := by
  rw [rsc_eq, replaySumcheck_eq]
  exact (rsO_agr hz hg0 x.2.2 pre n ⟨x.1, x.2.1, [], false⟩ t pre rfl h hg (by simp [chsE])).map_left
    fun r q ⟨h1, h2, h3⟩ => ⟨by rw [h1, ptE_chs], h2, h3, rfl⟩

theorem rs_eq (z : X86.Pilot.RVKc.Strm) (c n : ℕ) (x : WS) : rs z c n x = (rsc z c n x).map (·.2) := by
  unfold rs rsc X86.Pilot.NewCall0CModel.opt X86.Pilot.RV2.lift X86.Pilot.RVKc.replaySumcheck
  by_cases h : (X86.Pilot.RVKc.rsIter z c n ⟨x.1, x.2.1, [], false⟩).err <;> simp [h]

/-- **`replay_sumcheck(c, n)`, its challenges dropped.** -/
theorem rs_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript}
    (hz : ZRel z S) (h : RRel S O x t) (hg : x.1.ground = none) {c : ℕ} {e : Bool}
    (hg0 : grindingBits (c - 1 + if e = true then 1 else 0) = 0) (n : ℕ) (pre : List E) :
    Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none ∧ y.2.2 = x.2.2) (rs z c n x)
      ((replaySumcheck c e n pre).run t) := by
  rw [rs_eq]
  exact (rsc_agr hz h hg hg0 n pre).map_left fun _ _ ⟨_, h2, h3, h4⟩ => ⟨h2, h3, h4⟩

/-! ## `samples` -/

theorem samples_eq (k : ℕ) : samples k = repV sample k := by
  rw [samples, mapM_rep, List.length_range]

/-- **`samples(k)`**: the `k` challenges and the state. -/
theorem smps_agr {S : List E} {O : List (List Opening)} : ∀ (k : ℕ) {x : WS} {t : Transcript}, RRel S O x t →
    x.1.ground = none →
    Agr (fun r q => ptE r.1 = q.1 ∧ RRel S O r.2 q.2 ∧ r.2.1.ground = none ∧ r.2.2 = x.2)
      (some (smps k x)) ((samples k).run t)
  | 0, _, _, h, hg => by
    rw [samples_eq]
    exact ⟨rfl, h, hg, rfl⟩
  | k + 1, x, t, h, _ => by
    rw [samples_eq, repV_succ_run, ← samples_eq]
    show Agr _ ((some ((X86.Model.Sponge.sample x.1).1, x.2)).bind fun w =>
      (some (smps k w)).bind fun r => some ((X86.Model.Sponge.sample x.1).2 :: r.1, r.2)) _
    refine (smp_agr h).bind fun w q ⟨hv, hw, hgw, hwe⟩ => ?_
    refine (smps_agr k hw hgw).bind fun r q' ⟨h1, h2, h3, h4⟩ => ?_
    refine ⟨?_, h2, h3, by rw [h4, hwe]⟩
    show eOf _ _ :: ptE r.1 = _
    rw [h1, ← hv]

end X86Bridge.Pin

end
