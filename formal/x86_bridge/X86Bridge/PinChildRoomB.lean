module

public import X86Bridge.PinChildTailWhirL
public import X86Bridge.PinChildHintsChild

/-!
# The sizes of a child `childOf` accepts

`childOf_sizes`: a proof `childOf` accepts has a stream of at most `STREAM_CAP` scalars (`fitsGuestCaps`) and at most
six phases of openings, each of at most 256 paths of at most 128 leaf words and 64 siblings (`PhB`): only
`replay_whir`'s `merkle_paths` reads a phase, one per level of the ladder (at most six), and checks its shape against
the level's query count, leaf width and height, and `finish` asks that none is left (`replay_phases`). `Cons k x`: `x`
reads at most `k` phases, each `PhB`, and changes no other.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open LeanVM.FvEntry.Replay LeanVM.Node

/-- A phase the replay accepts: at most 256 paths, each of at most 128 leaf words and 64 siblings. -/
def PhB (ph : List Opening) : Prop := ph.length ≤ 256 ∧ ∀ p ∈ ph, p.leaf.length ≤ 128 ∧ p.path.length ≤ 64

/-- **A step that reads at most `k` phases**, each `PhB`, and changes no other. -/
def Cons {α : Type} (k : ℕ) (x : ReplayM α) : Prop :=
  ∀ t a t', x.run t = .ok (a, t') → ∃ pre, t.openings = pre ++ t'.openings ∧ pre.length ≤ k ∧ ∀ ph ∈ pre, PhB ph

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by rw [error_bind]; exact fun h' => by cases h')
  | ok a => exact ⟨a, rfl, h⟩

theorem ok_pure_inj {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  cases h
  rfl

theorem cons_of_run {α : Type} {x : ReplayM α} (h : ∀ t a t', x.run t = .ok (a, t') → t'.openings = t.openings) :
    Cons 0 x := fun t a t' e => ⟨[], (h t a t' e).symm, by simp, by simp⟩

theorem Cons.mono {α : Type} {k k' : ℕ} {x : ReplayM α} (h : Cons k x) (hk : k ≤ k') : Cons k' x :=
  fun t a t' e => by
    obtain ⟨pre, h1, h2, h3⟩ := h t a t' e
    exact ⟨pre, h1, by omega, h3⟩

theorem Cons.pure {α : Type} (a : α) : Cons 0 (Pure.pure a : ReplayM α) := cons_of_run fun t b t' e => by
  rw [StateT.run_pure] at e
  cases ok_pure_inj e
  rfl

theorem Cons.bindP {α β : Type} {k1 k2 : ℕ} {x : ReplayM α} {f : α → ReplayM β} (P : α → Prop) (hx : Cons k1 x)
    (hP : ∀ t a t', x.run t = .ok (a, t') → P a) (hf : ∀ a, P a → Cons k2 (f a)) : Cons (k1 + k2) (x >>= f) :=
  fun t b t' e => by
    rw [StateT.run_bind] at e
    obtain ⟨⟨a, t1⟩, h1, h2⟩ := except_bind_ok e
    obtain ⟨pre1, e1, l1, b1⟩ := hx t a t1 h1
    obtain ⟨pre2, e2, l2, b2⟩ := hf a (hP t a t1 h1) t1 b t' h2
    refine ⟨pre1 ++ pre2, by rw [e1, e2, List.append_assoc], by simp; omega, fun ph h => ?_⟩
    rcases List.mem_append.mp h with h | h
    exacts [b1 ph h, b2 ph h]

theorem Cons.bind {α β : Type} {k1 k2 : ℕ} {x : ReplayM α} {f : α → ReplayM β} (hx : Cons k1 x)
    (hf : ∀ a, Cons k2 (f a)) : Cons (k1 + k2) (x >>= f) :=
  Cons.bindP (fun _ => True) hx (fun _ _ _ _ => trivial) fun a _ => hf a

theorem Cons.bind0 {α β : Type} {k : ℕ} {x : ReplayM α} {f : α → ReplayM β} (hx : Cons 0 x)
    (hf : ∀ a, Cons k (f a)) : Cons k (x >>= f) := (Cons.bind hx hf).mono (by omega)

theorem Cons.bindR {α β : Type} {k : ℕ} {x : ReplayM α} {f : α → ReplayM β} (hx : Cons k x)
    (hf : ∀ a, Cons 0 (f a)) : Cons k (x >>= f) := Cons.bind hx hf

theorem Cons.ite {α : Type} {k : ℕ} {c : Prop} [Decidable c] {x y : ReplayM α} (hx : Cons k x) (hy : Cons k y) :
    Cons k (if c then x else y) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact hx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact hy

theorem discard_eq {α : Type} (b : ReplayM α) : discard b = b >>= fun _ => Pure.pure () := by
  simp only [discard, LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind]

theorem Cons.discard {α : Type} {k : ℕ} {b : ReplayM α} (h : Cons k b) : Cons k (discard b) := by
  rw [discard_eq]
  exact Cons.bindR h fun _ => Cons.pure _

theorem Cons.repU {α : Type} {b : ReplayM α} (h : Cons 0 b) : ∀ n, Cons 0 (repU b n)
  | 0 => Cons.pure _
  | n + 1 => Cons.bind0 h fun _ => Cons.repU h n

theorem Cons.repV {α : Type} {b : ReplayM α} (h : Cons 0 b) : ∀ n, Cons 0 (repV b n)
  | 0 => Cons.pure _
  | n + 1 => Cons.bind0 h fun _ => Cons.bind0 (Cons.repV h n) fun _ => Cons.pure _

theorem cons_forIn {α β : Type} {k : ℕ} (f : α → β → ReplayM (ForInStep β)) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ s, Cons k (f x s)) → Cons (l.length * k) (forIn l b f)
  | [], b, _ => by simpa using Cons.pure b
  | x :: l, b, h => by
    rw [List.forIn_cons]
    refine (Cons.bind (k2 := l.length * k) (h x (by simp) b) fun r => ?_).mono
      (by simp only [List.length_cons, Nat.succ_mul]; omega)
    cases r with
    | done b' => exact (Cons.pure b').mono (by omega)
    | yield b' => exact cons_forIn f l b' fun y hy s => h y (by simp [hy]) s

/-! ## The steps that read no phase -/

theorem cons_get : Cons 0 (get : ReplayM Transcript) := cons_of_run fun t a t' e => by
  rw [StateT.run_get] at e
  cases ok_pure_inj e
  rfl

theorem cons_require (c : Bool) (er : ReplayError) : Cons 0 (require c er) := cons_of_run fun t a t' e => by
  rw [require_run] at e
  split at e
  · cases e
    rfl
  · cases e

theorem cons_modify (f : Transcript → Transcript) (hf : ∀ t, (f t).openings = t.openings) :
    Cons 0 (modify f : ReplayM Unit) := cons_of_run fun t a t' e => by
  rw [StateT.run_modify] at e
  cases ok_pure_inj e
  exact hf t

theorem cons_next : Cons 0 next := cons_of_run fun t a t' e => by
  unfold next at e
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at e
  split at e
  · cases e
  · rw [StateT.run_bind, StateT.run_set] at e
    obtain ⟨⟨u, t1⟩, h1, h2⟩ := except_bind_ok e
    cases ok_pure_inj h1
    rw [StateT.run_pure] at h2
    cases ok_pure_inj h2
    rfl

theorem cons_noGround : Cons 0 noGround := by
  unfold noGround
  exact Cons.bind0 cons_get fun _ => cons_require _ _

theorem cons_nextScalar : Cons 0 nextScalar := by
  unfold nextScalar
  exact Cons.bind0 cons_next fun _ => Cons.bind0 cons_noGround fun _ =>
    Cons.bind0 (cons_modify _ fun _ => rfl) fun _ => Cons.pure _

theorem cons_sample : Cons 0 sample := cons_of_run fun t a t' e => by
  rw [sample_run] at e
  cases e
  rfl

theorem cons_grind (b : ℕ) : Cons 0 (grindCheck b) := cons_of_run fun t a t' e => by
  rw [grindCheck_run] at e
  split at e
  · cases e
    rfl
  · split at e
    · cases e
    · split at e
      · exact (congrArg (fun p : Unit × Transcript => p.2.openings) (Except.ok.inj e)).symm
      · cases e

theorem cons_skipScalars (c : ℕ) : Cons 0 (skipScalars c) := by
  rw [skipScalars_eq]
  exact Cons.repU cons_nextScalar c

theorem cons_skipSamples (c : ℕ) : Cons 0 (skipSamples c) := by
  rw [skipSamples_eq]
  exact Cons.repU cons_sample c

theorem cons_nextScalars (c : ℕ) : Cons 0 (nextScalars c) := by
  rw [nextScalars_eq]
  exact Cons.repV cons_nextScalar c

theorem cons_samples (c : ℕ) : Cons 0 (samples c) := by
  rw [samples_eq]
  exact Cons.repV cons_sample c

theorem cons_rsF (c : ℕ) (e : Bool) : ∀ n ch, Cons 0 (rsF c e n ch)
  | 0, _ => Cons.pure _
  | n + 1, _ => Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
      Cons.bind0 cons_sample fun _ => cons_rsF c e n _

theorem cons_sumcheck (c : ℕ) (e : Bool) (n : ℕ) (ch : List E) : Cons 0 (replaySumcheck c e n ch) := by
  rw [replaySumcheck_eq]
  exact cons_rsF c e n ch

theorem cons_gkrStep (step : ℕ) (last : Bool) (pt : List E) : Cons 0 (gkrStep step last pt) :=
  Cons.bind0 (cons_grind _) fun _ => Cons.bind0 cons_sample fun _ => Cons.bind0 (cons_sumcheck _ _ _ _) fun _ =>
    Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
      Cons.bind0 (cons_samples _) fun _ => Cons.pure _

theorem cons_glF : ∀ n layer pt, Cons 0 (glF n layer pt)
  | 0, _, _ => Cons.pure _
  | n + 1, layer, pt => by
    unfold glF
    exact Cons.ite (Cons.bind0 (cons_gkrStep _ _ _) fun _ => cons_glF n _ _) (cons_glF n _ _)

theorem cons_bus (sz : Sizes) : Cons 0 (replayBus sz) := by
  unfold replayBus
  refine Cons.bind0 (cons_require _ _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
    Cons.bind0 (cons_skipSamples _) fun _ => Cons.bind0 (cons_skipScalars _) fun _ => ?_
  rw [gkrLayers_eq, bind_assoc]
  exact Cons.bind0 (cons_glF _ _ _) fun _ => Cons.bind0 (Cons.pure _) fun _ =>
    Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_sumcheck _ _ _ _) fun _ =>
      Cons.bind0 cons_nextScalar fun _ => Cons.pure _

theorem cons_kLayF (ls : ℕ) : Cons 0 (kLayF ls) :=
  Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
    Cons.bind0 (Cons.discard cons_sample) fun _ => Cons.bind0 (Cons.discard (cons_sumcheck _ _ _ _)) fun _ =>
      Cons.bind0 (Cons.discard (cons_sumcheck _ _ _ _)) fun _ => Cons.bind0 (cons_skipScalars _) fun _ =>
        Cons.bind0 (cons_grind _) fun _ => Cons.discard cons_sample

theorem cons_keccak (s l : ℕ) : Cons 0 (replayKeccak s l) := by
  unfold replayKeccak
  rw [keccakLayers_eq]
  exact Cons.bind0 (cons_require _ _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
    Cons.bind0 (cons_skipSamples _) fun _ => Cons.bind0 (Cons.discard cons_nextScalar) fun _ =>
      Cons.bind0 (Cons.repU (cons_kLayF _) _) fun _ => Cons.bind0 (cons_sumcheck _ _ _ _) fun _ =>
        Cons.bind0 (Cons.discard cons_nextScalar) fun _ => Cons.bind0 (cons_sumcheck _ _ _ _) fun _ =>
          Cons.bind0 (cons_sumcheck _ _ _ _) fun _ => cons_skipScalars _

theorem cons_lift {α : Type} (x : Except ReplayError α) : Cons 0 (monadLift x : ReplayM α) :=
  cons_of_run fun t a t' e => by
    rw [StateT.run_monadLift, lift_self] at e
    obtain ⟨b, -, h2⟩ := except_bind_ok e
    cases ok_pure_inj h2
    rfl

theorem cons_hdF (bl : ℕ) : Cons 0 (hdF bl) :=
  Cons.bind0 (cons_nextScalars _) fun _ => Cons.bind0 (cons_require _ _) fun _ =>
    Cons.bind0 (cons_require _ _) fun _ => Cons.bind0 (cons_lift _) fun _ =>
      Cons.bind0 (cons_require _ _) fun _ => Cons.pure _

theorem cons_rootF (sl : ℕ) : Cons 0 (rootF sl) :=
  Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
    Cons.bind0 (cons_skipSamples _) fun _ => Cons.bind0 cons_nextScalar fun _ => Cons.pure _

/-! ## The opening -/

theorem sqF_run (d c : ℕ) : ∀ (f : ℕ) (res : List ℕ), res.length ≤ c → ∀ t a t',
    (sqF d c f res).run t = .ok (a, t') → t'.openings = t.openings ∧ a.length ≤ c
  | 0, res, hr, t, a, t', e => by
    rw [sqF, StateT.run_pure] at e
    cases ok_pure_inj e
    exact ⟨rfl, hr⟩
  | f + 1, res, hr, t, a, t', e => by
    rw [sqF] at e
    split at e
    · rw [StateT.run_bind] at e
      obtain ⟨⟨w, t1⟩, h1, h2⟩ := except_bind_ok e
      have o1 : t1.openings = t.openings := by
        rw [sample_run] at h1
        cases h1
        rfl
      have := sqF_run d c f _ (by simp; omega) t1 a t' h2
      exact ⟨this.1.trans o1, this.2⟩
    · exact sqF_run d c f res hr t a t' e

theorem cons_merkle (K : ℕ) (qs : List ℕ) (lw : ℕ) (hq : qs.length ≤ 256) (hl : lw ≤ 128) (hK : K ≤ 64) :
    Cons 1 (merklePaths (2 ^ K) qs lw) := fun t a t' e => by
  unfold merklePaths at e
  simp only [log2Strict_two_pow, StateT.run_bind, StateT.run_get, pure_bind] at e
  split at e
  · cases e
  · rename_i paths rest ho
    rw [StateT.run_bind, StateT.run_set] at e
    obtain ⟨⟨u, t1⟩, h1, h2⟩ := except_bind_ok e
    cases ok_pure_inj h1
    rw [StateT.run_bind, require_run] at h2
    split at h2
    · rename_i hsh
      rw [ok_bind, require_run] at h2
      split at h2
      · rename_i hpos
        cases h2
        refine ⟨[paths], by rw [ho]; rfl, by simp, fun ph hph => ?_⟩
        rw [List.mem_singleton] at hph
        subst hph
        have hlen := congrArg List.length (beq_iff_eq.mp hpos)
        rw [List.length_map] at hlen
        refine ⟨by omega, fun p hp => ?_⟩
        have := List.all_eq_true.mp hsh p hp
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        omega
      · cases h2
    · rw [error_bind] at h2
      cases h2

theorem cons_foldB : Cons 0 foldB :=
  Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ => cons_skipSamples _

/-- **A level of `replay_whir`** reads one phase. -/
theorem cons_wB (n len : ℕ) (x : Whir.Level × ℕ) (s : ℕ) (hf : x.1.fold ≤ 6) (hq : x.1.queries ≤ 256)
    (hr : x.1.logInvRate ≤ 34) (hn : n ≤ 30) : Cons 1 (wB n len x s) := by
  have hlw : (if x.2 = 0 then 2 ^ x.1.fold else 2 * 2 ^ x.1.fold) ≤ 128 := by
    have : 2 ^ x.1.fold ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hf
    split <;> omega
  have hsq : ∀ K, Cons 0 (Replay.sampleQueries (2 ^ K) x.1.queries) := fun K => by
    rw [sampleQueries_eq]
    exact cons_of_run fun t a t' e => (sqF_run K _ _ [] (by simp) t a t' e).1
  have hsqP : ∀ K (t : Transcript) (a : List ℕ) (t' : Transcript),
      (Replay.sampleQueries (2 ^ K) x.1.queries).run t = .ok (a, t') → a.length ≤ 256 :=
    fun K t a t' e => by
      rw [sampleQueries_eq] at e
      have := (sqF_run K _ _ [] (by simp) t a t' e).2
      omega
  simp only [wB, foldLoop_eq]
  refine Cons.bind0 (Cons.repU cons_foldB _) fun _ => Cons.ite ?_ ?_
  · refine Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ => ?_
    refine (Cons.bindP (k1 := 0) (k2 := 1) _ (hsq _) (hsqP _) fun qs hqs => ?_).mono (by omega)
    exact Cons.bindR (cons_merkle (n - (s + x.1.fold) + x.1.logInvRate) _ _ hqs hlw (by omega)) fun _ =>
      Cons.bind0 (Cons.discard (cons_sumcheck _ _ _ _)) fun _ => Cons.pure _
  · refine Cons.bind0 (cons_skipScalars _) fun _ => Cons.bind0 (cons_grind _) fun _ =>
      Cons.bind0 (cons_skipSamples _) fun _ => Cons.bind0 (Cons.discard cons_nextScalar) fun _ =>
        Cons.bind0 (cons_grind _) fun _ => ?_
    refine (Cons.bindP (k1 := 0) (k2 := 1) _ (hsq _) (hsqP _) fun qs hqs => ?_).mono (by omega)
    exact Cons.bind0 (Cons.discard cons_sample) fun _ =>
      Cons.bindR (cons_merkle (n - (s + x.1.fold) + x.1.logInvRate) _ _ hqs hlw (by omega)) fun _ => Cons.pure _

theorem lvOf_facts : ∀ n, 16 ≤ n → n ≤ 30 → ∀ r, 1 ≤ r → r ≤ 4 → ∀ l, l < X86.Pilot.WdcModel.rounds n + 1 →
    (lvOf r n l).fold ≤ 6 ∧ (lvOf r n l).queries ≤ 256 ∧ (lvOf r n l).logInvRate ≤ 34 := by
  decide

theorem rounds_le : ∀ n, n ≤ 30 → X86.Pilot.WdcModel.rounds n + 1 ≤ 6 := by
  intro n hn
  unfold X86.Pilot.WdcModel.rounds
  omega

/-- **`replay_whir` reads at most six phases.** -/
theorem cons_whir (n r : ℕ) : Cons 6 (replayWhir n r) := by
  unfold LeanVM.FvEntry.Replay.replayWhir
  by_cases hA : Whir.Admissible n r
  · obtain ⟨hn1, hn2, hr1, hr4⟩ := hA
    rw [ladder_all n hn1 hn2 r hr1 hr4]
    simp only [zipIdx_map_range, List.length_map, List.length_range]
    refine Cons.bindR ((cons_forIn (k := 1) (wB n (X86.Pilot.WdcModel.rounds n + 1)) _ 0 fun x hx s => ?_).mono ?_)
      fun _ => Cons.pure _
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range'] at hl
      obtain ⟨f1, f2, f3⟩ := lvOf_facts n hn1 hn2 r hr1 hr4 l (by omega)
      exact cons_wB _ _ _ _ f1 f2 f3 hn2
    · simp only [List.length_map, List.length_range', Nat.mul_one]
      exact rounds_le n hn2
  · have hl : Whir.ladder n r = none := by
      unfold Whir.ladder
      exact ite_eq_right_of_eq_false _ _ (eq_false hA)
    rw [hl]
    exact fun t a t' e => by
      cases e

theorem cons_tail (sz : Sizes) (rate : ℕ) : Cons 6 (tailPreF sz rate) := by
  unfold tailPreF
  refine Cons.bind0 (cons_grind _) fun _ => Cons.bind0 cons_sample fun _ =>
    Cons.bind0 (cons_sumcheck _ _ _ _) fun _ => Cons.bind0 ?_ fun _ => Cons.bind0 cons_sample fun _ =>
      Cons.bind0 cons_get fun _ => Cons.bind0 (cons_keccak _ _) fun _ => Cons.bind0 cons_get fun _ =>
        Cons.bind0 (cons_grind _) fun _ => Cons.bind0 (cons_skipSamples _) fun _ =>
          Cons.bind0 cons_sample fun _ => Cons.bindR (cons_whir _ _) fun _ => Cons.pure _
  exact (cons_forIn _ _ _ fun w _ s => Cons.bind0 (cons_skipScalars _) fun _ => Cons.pure _).mono (by simp)

/-! ## The replay -/

/-- **The phases of a proof the unchecked replay walks**: at most six, each `PhB`. -/
theorem replay_phases {bl : ℕ} {iv pu : Digest} {P : Proof} {su : Summary}
    (h : replayUnchecked bl iv pu P = .ok su) : P.openings.length ≤ 6 ∧ ∀ ph ∈ P.openings, PhB ph := by
  unfold replayUnchecked at h
  rw [StateT.run'_eq] at h
  obtain ⟨⟨s, t5⟩, h0, -⟩ : ∃ p, (replay bl).run
      ⟨⟨LeanVM.Semantics.keccakF1600 (seedInput iv pu), [], none⟩, P.stream, 0, P.openings⟩ = .ok p ∧ p.1 = su := by
    revert h
    cases (replay bl).run _ with
    | error e => exact fun h => by cases h
    | ok p => exact fun h => ⟨p, rfl, by cases h; rfl⟩
  rw [replay_eq] at h0
  simp only [StateT.run_bind] at h0
  obtain ⟨⟨a1, t1⟩, e1, h0⟩ := except_bind_ok h0
  obtain ⟨⟨a2, t2⟩, e2, h0⟩ := except_bind_ok h0
  obtain ⟨⟨a3, t3⟩, e3, h0⟩ := except_bind_ok h0
  obtain ⟨⟨a4, t4⟩, e4, h0⟩ := except_bind_ok h0
  obtain ⟨⟨a5, t5'⟩, e5, -⟩ := except_bind_ok h0
  obtain ⟨p1, o1, l1, -⟩ := cons_hdF bl _ _ _ e1
  obtain ⟨p2, o2, l2, -⟩ := cons_rootF _ _ _ _ e2
  obtain ⟨p3, o3, l3, -⟩ := cons_bus _ _ _ _ e3
  obtain ⟨p4, o4, l4, b4⟩ := cons_tail _ _ _ _ _ e4
  have hf : t4.openings = [] := by
    unfold finish at e5
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at e5
    rw [require_run] at e5
    split at e5
    · rw [ok_bind, require_run] at e5
      split at e5
      · rename_i hh
        exact List.isEmpty_iff.mp hh
      · cases e5
    · rw [error_bind] at e5
      cases e5
  rw [List.length_eq_zero_iff.mp (by omega : p1.length = 0), List.nil_append] at o1
  rw [List.length_eq_zero_iff.mp (by omega : p2.length = 0), List.nil_append] at o2
  rw [List.length_eq_zero_iff.mp (by omega : p3.length = 0), List.nil_append] at o3
  have e : P.openings = p4 := by
    have := o1.trans (o2.trans (o3.trans o4))
    rwa [hf, List.append_nil] at this
  rw [e]
  exact ⟨l4, b4⟩

/-- **`fitsGuestCaps` bounds the stream** by `STREAM_CAP`. -/
theorem caps_stream {bytecode : List K} {P : Proof} (h : fitsGuestCaps bytecode P = true) :
    P.stream.length ≤ 8192 := by
  unfold fitsGuestCaps at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- **The sizes of a child `childOf` accepts**: its stream, its phases. -/
theorem childOf_sizes {bytecode : List K} {table : Array K} {seed : Digest} {cl : AggregateClaims}
    {proof : AggregateProof} {x : Child × Array E × Array E} (h : childOf bytecode table seed (cl, proof) = .ok x) :
    proof.proof.stream.length ≤ 8192 ∧ proof.proof.openings.length ≤ 6 ∧ ∀ ph ∈ proof.proof.openings, PhB ph := by
  obtain ⟨-, su, hsu, -⟩ := childOf_replay h
  exact ⟨caps_stream (childOf_proof h).2, replay_phases hsu⟩

end X86Bridge.Pin

end
