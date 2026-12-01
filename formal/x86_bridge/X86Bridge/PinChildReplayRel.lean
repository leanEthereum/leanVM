module

public import X86Bridge.HashSponge
public import X86.Pilot.NewCall0CModel
public import LeanVM.FvEntry.Replay

/-!
# The child's replay: the x86 model's state beside `formal/`'s

`NewCall0CModel.rpl` walks `verifier::replay` on the transcript's observable state (`RV2.WS`: the sponge, the stream
offset, the opening offset) over the stream in memory (`RVKc.Strm`); `formal/`'s `Replay.replay` walks it on a
`Replay.Transcript` (the sponge, the scalars left, the offset, the phases left). `ZRel z S`: the stream the model reads
is the list `S`, unchecked. `RRel S O x t`: `t` is the state `x` holds, `S` and `O` the proof's stream and phases.
`Agr R f g`: both fail, or both return and `R` relates the results; `Agr.bind` composes.

Each step of the replay agrees on related states (`ns_agr`, `nsN_agr`, `skS_agr`, `gr_agr`, `smp_agr`, `skip_agr`),
an absorbing step given no grind's challenge waits (`ground = none`, which a sample restores).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf kf)

/-- The x86 replay's state: the sponge, the stream offset, the opening offset. -/
abbrev WS := X86.Pilot.RV2.WS

/-- **The stream the model reads is `S`**, its checks off. -/
structure ZRel (z : X86.Pilot.RVKc.Strm) (S : List E) : Prop where
  len : z.L = S.length
  el : ∀ k (hk : k < S.length), eOf (X86.Pilot.RVKc.c0 z k) (X86.Pilot.RVKc.c1 z k) = S[k]
  chk : z.chk = false

/-- **`t` is the state `x` holds**, `S` the stream, `O` the phases. -/
structure RRel (S : List E) (O : List (List Opening)) (x : WS) (t : Transcript) : Prop where
  sponge : t.sponge = toSponge x.1
  off : t.offset = x.2.1
  le : x.2.1 ≤ S.length
  stream : t.stream = S.drop x.2.1
  ole : x.2.2 ≤ O.length
  openings : t.openings = O.drop x.2.2

/-- **Both fail, or both return and `R` relates the results.** -/
def Agr {α β : Type} (R : α → β → Prop) : Option α → Except ReplayError β → Prop
  | none, .error _ => True
  | some a, .ok b => R a b
  | _, _ => False

theorem Agr.bind {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {f : Option α}
    {g : Except ReplayError β} (h : Agr R f g) {k : α → Option γ} {k' : β → Except ReplayError δ}
    (hk : ∀ a b, R a b → Agr R' (k a) (k' b)) : Agr R' (f.bind k) (g >>= k') := by
  cases f <;> cases g <;> first | exact h.elim | exact hk _ _ h | exact trivial

theorem Agr.mono {α β : Type} {R R' : α → β → Prop} {f : Option α} {g : Except ReplayError β} (h : Agr R f g)
    (hR : ∀ a b, R a b → R' a b) : Agr R' f g := by
  cases f <;> cases g <;> first | exact h.elim | exact hR _ _ h | exact trivial

theorem Agr.with_eq {α β : Type} {R : α → β → Prop} {f : Option α} {g : Except ReplayError β} (h : Agr R f g) :
    Agr (fun a b => R a b ∧ f = some a) f g := by
  cases f <;> cases g <;> first | exact h.elim | exact ⟨h, rfl⟩ | exact trivial

theorem agr_none {α β : Type} {R : α → β → Prop} (e : ReplayError) : Agr R (none : Option α) (.error e : Except _ β) :=
  trivial

theorem agr_some {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Agr R (some a) (.ok b) := h

/-! ## The sponge's ground challenge -/

theorem ground_absorb (s : X86.Model.Sponge.Sponge) (c0 c1 tag : BitVec 64) :
    (X86.Model.Sponge.absorb s c0 c1 tag).ground = s.ground := by
  unfold X86.Model.Sponge.absorb
  by_cases h : s.pending.length = 4 <;> simp only [h, ↓reduceIte, X86.Model.Sponge.duplex]

theorem ground_sample (s : X86.Model.Sponge.Sponge) : (X86.Model.Sponge.sample s).1.ground = none := by
  cases h : s.ground <;> simp only [X86.Model.Sponge.sample, X86.Model.Sponge.duplex, h]

theorem ground_skip (s : X86.Model.Sponge.Sponge) (k : Nat) (hk : 0 < k) :
    (X86.Model.Sponge.skip k s).ground = none := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ground_sample _

theorem toSponge_ground (s : X86.Model.Sponge.Sponge) (h : s.ground = none) : (toSponge s).ground = none := by
  simp [toSponge, h]

/-! ## `formal/`'s steps, run -/

/-- `n` runs of `b`, the values dropped. -/
def repU {α : Type} (b : ReplayM α) : Nat → ReplayM Unit
  | 0 => pure ()
  | n + 1 => b >>= fun _ => repU b n

/-- `n` runs of `b`, the values kept. -/
def repV {α : Type} (b : ReplayM α) : Nat → ReplayM (List α)
  | 0 => pure []
  | n + 1 => b >>= fun a => repV b n >>= fun xs => pure (a :: xs)

theorem forIn_rep {α : Type} (b : ReplayM α) : ∀ l : List Nat,
    forIn l PUnit.unit (fun _ _ => do discard b; pure (ForInStep.yield PUnit.unit)) = repU b l.length
  | [] => rfl
  | a :: l => by
    rw [List.forIn_cons, List.length_cons, repU, ← forIn_rep b l]
    simp only [discard, LawfulFunctor.map_const, Function.comp_apply, bind_assoc, bind_map_left, pure_bind]

theorem range_rep {α : Type} (b : ReplayM α) (c : Nat) :
    forIn [:c] PUnit.unit (fun _ _ => do discard b; pure (ForInStep.yield PUnit.unit)) = repU b c := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_rep, List.length_range']
  simp [Std.Legacy.Range.size]

theorem mapM_rep {α : Type} (b : ReplayM α) : ∀ l : List Nat, l.mapM (fun _ => b) = repV b l.length
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.length_cons, repV, mapM_rep b l]

theorem skipScalars_eq (c : Nat) : skipScalars c = repU nextScalar c := by
  show (do forIn [:c] PUnit.unit (fun _ _ => do discard nextScalar; pure (ForInStep.yield PUnit.unit)); pure ()) = _
  rw [range_rep, bind_pure_unit]

theorem skipSamples_eq (c : Nat) : skipSamples c = repU sample c := by
  show (do forIn [:c] PUnit.unit (fun _ _ => do discard sample; pure (ForInStep.yield PUnit.unit)); pure ()) = _
  rw [range_rep, bind_pure_unit]

theorem nextScalars_eq (n : Nat) : nextScalars n = repV nextScalar n := by
  rw [nextScalars, mapM_rep, List.length_range]

theorem repU_succ_run {α : Type} (b : ReplayM α) (n : Nat) (t : Transcript) :
    (repU b (n + 1)).run t = b.run t >>= fun p => (repU b n).run p.2 := by
  rw [repU, StateT.run_bind]

theorem repV_succ_run {α : Type} (b : ReplayM α) (n : Nat) (t : Transcript) :
    (repV b (n + 1)).run t = b.run t >>= fun p => (repV b n).run p.2 >>= fun q => pure (p.1 :: q.1, q.2) := by
  rw [repV, StateT.run_bind]
  simp only [StateT.run_bind, StateT.run_pure]

theorem require_run (c : Bool) (e : ReplayError) (t : Transcript) :
    (require c e).run t = if c then .ok ((), t) else .error e := by
  cases c <;> rfl

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl

theorem lift_self {ε α : Type} (x : Except ε α) : (monadLift x : Except ε α) = x := rfl

theorem nextScalar_run {t : Transcript} {e : E} {rest : List E} (h : t.stream = e :: rest)
    (hg : t.sponge.ground = none) :
    nextScalar.run t = .ok (e, ⟨Id.run (absorb kf t.sponge e dsObserve), rest, t.offset + 1, t.openings⟩) := by
  simp [nextScalar, next, noGround, require, h, hg, StateT.run_bind, StateT.run_get, StateT.run_set,
    StateT.run_modify]
  rfl

theorem nextScalar_run_nil {t : Transcript} (h : t.stream = []) : nextScalar.run t = .error .streamExhausted := by
  simp [nextScalar, next, h, StateT.run_bind, StateT.run_get]
  rfl

theorem sample_run (t : Transcript) :
    sample.run t =
      .ok ((Id.run (squeeze kf t.sponge)).1, ⟨(Id.run (squeeze kf t.sponge)).2, t.stream, t.offset, t.openings⟩) := by
  simp [sample, StateT.run_bind, StateT.run_get, StateT.run_set]
  rfl

/-! ## The x86 model's steps -/

section
open X86.Pilot.NewCall0CModel (ns skS gr nsN opt)
open X86.Pilot.RVKc (c0 c1)

theorem ns_eq (z : X86.Pilot.RVKc.Strm) (x : WS) :
    ns z x = if x.2.1 < z.L then some (X86.Model.Sponge.absorb x.1 (c0 z x.2.1) (c1 z x.2.1) 1, x.2.1 + 1, x.2.2)
      else none := by
  unfold ns opt X86.Pilot.RV2.lift X86.Pilot.RVKc.nextScalar
  by_cases h : x.2.1 < z.L <;> simp [h]

theorem absorb_rel {S : List E} {z : X86.Pilot.RVKc.Strm} (hz : ZRel z S) {o : Nat} (ho : o < S.length)
    (s : X86.Model.Sponge.Sponge) :
    Id.run (absorb kf (toSponge s) S[o] dsObserve) = toSponge (X86.Model.Sponge.absorb s (c0 z o) (c1 z o) 1) := by
  rw [X86Bridge.Hash.absorb_eq, hz.el o ho]
  rfl

/-- **`next_scalar`**: the scalar at the offset, absorbed. -/
theorem ns_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript}
    (hz : ZRel z S) (h : RRel S O x t) (hg : x.1.ground = none) :
    Agr (fun y b => b.1 = S.getD x.2.1 0 ∧ RRel S O y b.2 ∧ y.1.ground = none ∧ y.2 = (x.2.1 + 1, x.2.2))
      (ns z x) (nextScalar.run t) := by
  rw [ns_eq]
  by_cases ho : x.2.1 < S.length
  · have hg' : t.sponge.ground = none := by rw [h.sponge]; exact toSponge_ground _ hg
    rw [nextScalar_run (h.stream.trans (List.drop_eq_getElem_cons ho)) hg', ite_eq_left (hz.len ▸ ho)]
    refine ⟨by simp [List.getD_eq_getElem?_getD, ho], ⟨?_, ?_, ?_, rfl, h.ole, h.openings⟩, ?_, rfl⟩
    · show Id.run (absorb kf t.sponge S[x.2.1] dsObserve) = _
      rw [h.sponge, absorb_rel hz ho]
    · show t.offset + 1 = x.2.1 + 1
      rw [h.off]
    · show x.2.1 + 1 ≤ S.length
      omega
    · show (X86.Model.Sponge.absorb x.1 _ _ _).ground = none
      rw [ground_absorb, hg]
  · rw [nextScalar_run_nil (h.stream.trans (List.drop_eq_nil_of_le (by omega))), ite_eq_right (hz.len ▸ ho)]
    trivial

theorem Agr.map_right {α β γ : Type} {R : α → β → Prop} {R' : α → γ → Prop} {f : Option α}
    {g : Except ReplayError β} (h : Agr R f g) {k : β → γ} (hk : ∀ a b, R a b → R' a (k b)) :
    Agr R' f (g >>= fun b => pure (k b)) := by
  cases f <;> cases g <;> first | exact h.elim | exact hk _ _ h | exact trivial

theorem absN_succ (d : DataMem) (b : BitVec 64) : ∀ (c : Nat) (s : X86.Model.Sponge.Sponge) (o : Nat),
    X86.Pilot.SkipScalars.absN d b s o (c + 1) = X86.Pilot.SkipScalars.absN d b
      (X86.Model.Sponge.absorb s (X86.word d (X86.Pilot.SkipScalars.elemAt b o))
        (X86.word d (X86.Pilot.SkipScalars.elemAt b o + BitVec.ofNat 64 8)) 1) (o + 1) c
  | 0, _, _ => rfl
  | c + 1, s, o => by
    rw [X86.Pilot.SkipScalars.absN, absN_succ d b c s o, X86.Pilot.SkipScalars.absN,
      show o + (c + 1) = o + 1 + c by omega]

theorem skS_eq (z : X86.Pilot.RVKc.Strm) (c : Nat) (x : WS) :
    skS z c x = if c ≤ z.L - x.2.1 then some (X86.Pilot.SkipScalars.absN z.d z.b x.1 x.2.1 c, x.2.1 + c, x.2.2)
      else none := by
  unfold skS opt X86.Pilot.RV2.lift X86.Pilot.RVKc.skipScalars
  by_cases h : c ≤ z.L - x.2.1 <;> simp [h]

theorem skS_succ (z : X86.Pilot.RVKc.Strm) (c : Nat) (x : WS) : skS z (c + 1) x = (ns z x).bind (skS z c) := by
  rw [skS_eq, ns_eq]
  by_cases h : x.2.1 < z.L
  · rw [ite_eq_left h, Option.bind_some, skS_eq]
    by_cases h2 : c + 1 ≤ z.L - x.2.1
    · rw [ite_eq_left h2, ite_eq_left (show c ≤ z.L - (x.2.1 + 1) by omega), absN_succ,
        show x.2.1 + 1 + c = x.2.1 + (c + 1) by omega]
      rfl
    · rw [ite_eq_right h2, ite_eq_right (show ¬ c ≤ z.L - (x.2.1 + 1) by omega)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ c + 1 ≤ z.L - x.2.1 by omega)]
    rfl

/-- **`skip_scalars(c)`**: `c` scalars absorbed. -/
theorem skS_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) :
    ∀ (c : Nat) {x : WS} {t : Transcript}, RRel S O x t → x.1.ground = none →
      Agr (fun y b => RRel S O y b.2 ∧ y.1.ground = none ∧ y.2 = (x.2.1 + c, x.2.2)) (skS z c x)
        ((skipScalars c).run t)
  | 0, x, _, h, hg => by
    rw [skipScalars_eq]
    exact ⟨h, hg, rfl⟩
  | c + 1, x, t, h, hg => by
    rw [skS_succ, skipScalars_eq, repU_succ_run, ← skipScalars_eq]
    refine (ns_agr hz h hg).bind fun y b ⟨_, hr, hg', hy⟩ => (skS_agr hz c hr hg').mono fun w _ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, ?_⟩
    rw [h3, hy, Nat.add_assoc, Nat.add_comm 1 c]

theorem nsN_succ (z : X86.Pilot.RVKc.Strm) (n : Nat) (x : WS) : nsN z (n + 1) x = (ns z x).bind (nsN z n) := rfl

/-- **`next_scalars(n)`**: the `n` scalars at the offset, absorbed. -/
theorem nsN_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) :
    ∀ (n : Nat) {x : WS} {t : Transcript}, RRel S O x t → x.1.ground = none →
      Agr (fun y b => b.1 = (S.drop x.2.1).take n ∧ RRel S O y b.2 ∧ y.1.ground = none ∧
        y.2 = (x.2.1 + n, x.2.2)) (nsN z n x) ((nextScalars n).run t)
  | 0, x, _, h, hg => by
    rw [nextScalars_eq]
    exact ⟨List.take_zero.symm, h, hg, rfl⟩
  | n + 1, x, t, h, hg => by
    rw [nsN_succ, nextScalars_eq, repV_succ_run, ← nextScalars_eq]
    refine (ns_agr hz h hg).bind fun y b ⟨hv, hr, hg', hy⟩ => ?_
    have ho : x.2.1 < S.length := by have := hr.le; rw [hy] at this; exact this
    refine (nsN_agr hz n hr hg').map_right fun w q ⟨h0, h1, h2, h3⟩ => ⟨?_, h1, h2, ?_⟩
    · rw [List.drop_eq_getElem_cons ho, List.take_succ_cons, hv, h0, hy]
      simp [List.getD_eq_getElem?_getD, ho]
    · rw [h3, hy, Nat.add_assoc, Nat.add_comm 1 n]

/-- **`absorb_nonce` is the x86 model's `nonceSt`**: the statement's sponge after it, its challenge held. -/
theorem nonceSt_eq (s : X86.Model.Sponge.Sponge) (n0 n1 : BitVec 64) :
    toSponge (X86.Pilot.RVGrind.nonceSt s n0 n1) = (Id.run (absorbNonce kf (toSponge s) (eOf n0 n1))).2 := by
  have h1 : Id.run (absorb kf (toSponge s) (eOf n0 n1) dsPowNonce) = toSponge (X86.Model.Sponge.absorb s n0 n1 4) :=
    (X86Bridge.Hash.absorb_eq s n0 n1 4).symm
  have e : (Id.run (absorbNonce kf (toSponge s) (eOf n0 n1))).2 =
      { Id.run (duplex kf (Id.run (absorb kf (toSponge s) (eOf n0 n1) dsPowNonce))) with
        ground := some (challengeOf (Id.run (duplex kf (Id.run (absorb kf (toSponge s) (eOf n0 n1)
          dsPowNonce)))).state) } := rfl
  rw [e, h1, ← X86Bridge.Hash.duplex_eq]
  simp only [toSponge, X86.Pilot.RVGrind.nonceSt, X86.Model.Sponge.duplex, X86Bridge.Hash.challengeOf_eq,
    List.map_nil, Option.map_some]

theorem gr_eq (z : X86.Pilot.RVKc.Strm) (hc : z.chk = false) (b : Nat) (x : WS) :
    gr z b x = if b = 0 then some x else if z.L ≤ x.2.1 then none
      else some (X86.Pilot.RVGrind.nonceSt x.1 (c0 z x.2.1) (c1 z x.2.1), x.2.1 + 1, x.2.2) := by
  unfold gr opt X86.Pilot.RV2.lift X86.Pilot.RVKc.grindCheck
  by_cases h0 : b = 0
  · simp [h0]
  · by_cases h : z.L ≤ x.2.1 <;> simp [h0, h, hc]

theorem grindCheck_run (b : Nat) (t : Transcript) :
    (grindCheck b).run t = if b = 0 then .ok ((), t) else
      match t.stream with
      | [] => .error .streamExhausted
      | e :: rest => if t.sponge.ground.isNone then
          .ok ((), ⟨(Id.run (absorbNonce kf t.sponge e)).2, rest, t.offset + 1, t.openings⟩)
        else .error .groundPending := by
  unfold grindCheck
  by_cases h0 : b = 0
  · simp only [h0, ↓reduceIte]
    rfl
  · simp only [h0, ↓reduceIte]
    cases hs : t.stream with
    | nil => simp [next, hs, StateT.run_bind, StateT.run_get]; rfl
    | cons e rest =>
      cases hg : t.sponge.ground <;>
        simp [next, noGround, require, hs, hg, StateT.run_bind, StateT.run_get, StateT.run_set,
          StateT.run_modify] <;> rfl

/-- **`grind_check(b)`**, unchecked: the nonce read and absorbed, its challenge held. -/
theorem gr_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript}
    (hz : ZRel z S) (h : RRel S O x t) (hg : x.1.ground = none) (b : Nat) :
    Agr (fun y q => RRel S O y q.2 ∧ y.2.2 = x.2.2 ∧ (b = 0 → y = x) ∧
      y.2.1 = x.2.1 + (if b = 0 then 0 else 1)) (gr z b x) ((grindCheck b).run t) := by
  rw [gr_eq z hz.chk, grindCheck_run]
  by_cases h0 : b = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨h, rfl, fun _ => rfl, rfl⟩
  · simp only [h0, ↓reduceIte]
    by_cases ho : x.2.1 < S.length
    · rw [h.stream, List.drop_eq_getElem_cons ho, ite_eq_right (show ¬ z.L ≤ x.2.1 by rw [hz.len]; omega)]
      have hg' : t.sponge.ground = none := by rw [h.sponge]; exact toSponge_ground _ hg
      simp only [hg', Option.isNone_none, ↓reduceIte]
      refine ⟨⟨?_, ?_, ?_, rfl, h.ole, h.openings⟩, rfl, fun h' => h'.elim, rfl⟩
      · show (Id.run (absorbNonce kf t.sponge S[x.2.1])).2 = _
        rw [h.sponge, ← hz.el _ ho, nonceSt_eq]
      · show t.offset + 1 = x.2.1 + 1
        rw [h.off]
      · show x.2.1 + 1 ≤ S.length
        omega
    · rw [h.stream, List.drop_eq_nil_of_le (by omega), ite_eq_left (show z.L ≤ x.2.1 by rw [hz.len]; omega)]
      trivial

/-- **`sample`**: the challenge and the sponge after it. -/
theorem smp_agr {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript} (h : RRel S O x t) :
    Agr (fun y q => q.1 = eOf (X86.Model.Sponge.sample x.1).2.1 (X86.Model.Sponge.sample x.1).2.2 ∧
      RRel S O y q.2 ∧ y.1.ground = none ∧ y = ((X86.Model.Sponge.sample x.1).1, x.2))
      (some ((X86.Model.Sponge.sample x.1).1, x.2)) (sample.run t) := by
  rw [sample_run, h.sponge, X86Bridge.Hash.sample_eq]
  exact ⟨rfl, ⟨rfl, h.off, h.le, h.stream, h.ole, h.openings⟩, ground_sample _, rfl⟩

theorem skip_succ' : ∀ (k : Nat) (s : X86.Model.Sponge.Sponge),
    X86.Model.Sponge.skip (k + 1) s = X86.Model.Sponge.skip k (X86.Model.Sponge.sample s).1
  | 0, _ => rfl
  | k + 1, s => by
    show (X86.Model.Sponge.sample (X86.Model.Sponge.skip (k + 1) s)).1 = _
    rw [skip_succ' k s]
    rfl

/-- **`skip_samples(k)`**: `k` samples, the challenges dropped. -/
theorem skip_agr {S : List E} {O : List (List Opening)} : ∀ (k : Nat) {x : WS} {t : Transcript}, RRel S O x t →
    Agr (fun y q => RRel S O y q.2 ∧ y = (X86.Model.Sponge.skip k x.1, x.2))
      (some (X86.Model.Sponge.skip k x.1, x.2)) ((skipSamples k).run t)
  | 0, _, _, h => by
    rw [skipSamples_eq]
    exact ⟨h, rfl⟩
  | k + 1, x, t, h => by
    rw [skipSamples_eq, repU_succ_run, ← skipSamples_eq, skip_succ']
    show Agr _ ((some ((X86.Model.Sponge.sample x.1).1, x.2)).bind fun y => some (X86.Model.Sponge.skip k y.1, y.2)) _
    refine (smp_agr h).bind fun y q ⟨_, hr, _, hy⟩ => (skip_agr k hr).mono fun w _ ⟨h1, h2⟩ => ⟨h1, ?_⟩
    rw [h2, hy]

end

end X86Bridge.Pin

end
