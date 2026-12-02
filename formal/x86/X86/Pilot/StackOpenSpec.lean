module

public import X86.Pilot.StackOpenCuts

/-!
# `stack_open::open`: the contract from its steps

`spec`: given the four steps of `StackOpenCuts` (`HeadOk`, `BasisOk`, `RoundOk`, `LevelOk`), `open` meets `Pre` and
`Post` at any placement, by level 0's rounds (at most six, `At798.lt`) and the levels (`At1554.lt`) as loops
(`loop_up`). The transcript lemmas (`Cont.*`) carry a cut's `Cont` through a move: a step that runs a move from the
memory's prover state to the next keeps `Cont` for the rest.
-/

namespace X86.Pilot.StackOpenSpec

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs
  X86.Pilot.StackOpenCuts

@[expose] public section

/-! ## Runs and `Cont` -/

/-- The least passing nonce is unique. -/
theorem isNonce_unique {t : ProverTr.T} {bits frm n n' : Nat} (h : GrindN.IsNonce t bits frm n)
    (h' : GrindN.IsNonce t bits frm n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd h.2.2.1 (h'.2.2.2 n h.1 hlt)
  · exact heq
  · exact absurd h'.2.2.1 (h.2.2.2 n' h'.1 hgt)

/-- **Runs are deterministic.** -/
theorem Runs.det {α : Type} {P : Mv α} {s : PS} {a a' : α} {s' s'' : PS} (h : Runs P s a s') (h' : Runs P s a' s'') :
    a = a' ∧ s' = s'' := by
  induction h generalizing a' s'' with
  | ret => cases h'; exact ⟨rfl, rfl⟩
  | send hg _ ih => cases h' with | send _ h2 => exact ih h2
  | sampleHeld hg _ ih =>
    cases h' with
    | sampleHeld hg2 h2 => rw [hg] at hg2; cases hg2; exact ih h2
    | sampleNew hg2 _ => rw [hg] at hg2; cases hg2
  | sampleNew hg _ ih =>
    cases h' with
    | sampleHeld hg2 _ => rw [hg] at hg2; cases hg2
    | sampleNew _ h2 => exact ih h2
  | grind0 _ ih =>
    cases h' with
    | grind0 h2 => exact ih h2
    | grindN hb _ _ _ _ => exact absurd hb (Nat.lt_irrefl 0)
  | grindN hb _ _ hn _ ih =>
    cases h' with
    | grind0 _ => exact absurd hb (Nat.lt_irrefl 0)
    | grindN _ _ _ hn2 h2 =>
      have he := isNonce_unique hn hn2
      subst he
      exact ih h2
  | grindS _ _ _ hn _ ih =>
    cases h' with
    | grindS _ _ _ hn2 h2 =>
      have he := X86.Model.KeccakGkr.GrindSample.isNonceS_unique hn hn2
      subst he
      exact ih h2
  | hint _ ih => cases h' with | hint h2 => exact ih h2

/-- A bind's run: the first program's run, then the continuation's. -/
theorem Runs.bind {α β : Type} {P : Mv α} {f : α → Mv β} {s : PS} {b : β} {s'' : PS}
    (h : Runs (P.bind f) s b s'') : ∃ a s', Runs P s a s' ∧ Runs (f a) s' b s'' := by
  induction P generalizing s with
  | ret a => exact ⟨a, s, .ret, h⟩
  | send x k ih =>
    simp only [Mv.bind] at h
    cases h with
    | send hg h =>
      obtain ⟨a, s', h1, h2⟩ := ih h
      exact ⟨a, s', .send hg h1, h2⟩
  | sample k ih =>
    simp only [Mv.bind] at h
    cases h with
    | sampleHeld hg h =>
      obtain ⟨a, s', h1, h2⟩ := ih _ h
      exact ⟨a, s', .sampleHeld hg h1, h2⟩
    | sampleNew hg h =>
      obtain ⟨a, s', h1, h2⟩ := ih _ h
      exact ⟨a, s', .sampleNew hg h1, h2⟩
  | grind b k ih =>
    simp only [Mv.bind] at h
    cases h with
    | grind0 h =>
      obtain ⟨a, s', h1, h2⟩ := ih h
      exact ⟨a, s', .grind0 h1, h2⟩
    | grindN hb hb64 hg hn h =>
      obtain ⟨a, s', h1, h2⟩ := ih h
      exact ⟨a, s', .grindN hb hb64 hg hn h1, h2⟩
  | grindS b k ih =>
    simp only [Mv.bind] at h
    cases h with
    | grindS hb hb64 hg hn h =>
      obtain ⟨a, s', h1, h2⟩ := ih h
      exact ⟨a, s', .grindS hb hb64 hg hn h1, h2⟩
  | hint ps k ih =>
    simp only [Mv.bind] at h
    cases h with
    | hint h =>
      obtain ⟨a, s', h1, h2⟩ := ih h
      exact ⟨a, s', .hint h1, h2⟩

/-- A bind's run from its parts. -/
theorem Runs.bind_of {α β : Type} {P : Mv α} {f : α → Mv β} {s s' s'' : PS} {a : α} {b : β}
    (h1 : Runs P s a s') (h2 : Runs (f a) s' b s'') : Runs (P.bind f) s b s'' := by
  induction h1 with
  | ret => exact h2
  | send hg _ ih => exact .send hg (ih h2)
  | sampleHeld hg _ ih => exact .sampleHeld hg (ih h2)
  | sampleNew hg _ ih => exact .sampleNew hg (ih h2)
  | grind0 _ ih => exact .grind0 (ih h2)
  | grindN hb hb64 hg hn _ ih => exact .grindN hb hb64 hg hn (ih h2)
  | grindS hb hb64 hg hn _ ih => exact .grindS hb hb64 hg hn (ih h2)
  | hint _ ih => exact .hint (ih h2)

/-- **`Cont` through a prefix**: if the rest is `P` then `f`, and `P` runs from `σ` to `σ'` with result `a`, the cut
after it keeps `Cont` for `f a`. -/
theorem Cont.bind {whole : Mv Unit} {s0 : PS} {α : Type} {P : Mv α} {f : α → Mv Unit} {σ σ' : PS} {a : α}
    (hc : Cont whole s0 (P.bind f) σ) (hp : Runs P σ a σ') : Cont whole s0 (f a) σ' := by
  obtain ⟨⟨s', hs'⟩, hall⟩ := hc
  obtain ⟨a1, s1, h1, h2⟩ := Runs.bind hs'
  obtain ⟨rfl, rfl⟩ := Runs.det hp h1
  exact ⟨⟨s', h2⟩, fun s'' h => hall s'' (Runs.bind_of hp h)⟩

/-- A cut's `Cont` for a program equal to the rest. -/
theorem Cont.congr {whole : Mv Unit} {s0 : PS} {P Q : Mv Unit} {σ : PS} (hc : Cont whole s0 P σ) (h : P = Q) :
    Cont whole s0 Q σ := h ▸ hc

/-- **The end**: the rest done, the memory's state is one of `whole`'s ends. -/
theorem Cont.done {whole : Mv Unit} {s0 σ : PS} (hc : Cont whole s0 (.ret ()) σ) : Runs whole s0 () σ :=
  hc.2 σ .ret

/-- The entry's `Cont`. -/
theorem Cont.start {whole : Mv Unit} {s0 : PS} (h : ∃ s', Runs whole s0 () s') : Cont whole s0 whole s0 :=
  ⟨h, fun _ h => h⟩

/-! ## The moves' runs -/

theorem runs_sampleNew {s : PS} (hg : s.ground = none) :
    Runs Mv.sampleE s (sampleT s.t).2 { s with t := (sampleT s.t).1 } := .sampleNew hg .ret

theorem runs_sampleHeld {s : PS} {c0 c1 : BitVec 64} (hg : s.ground = some (c0, c1)) :
    Runs Mv.sampleE s (pair c1 c0) { s with ground := none } := .sampleHeld hg .ret

theorem runs_sendE {s : PS} {x : V} (hg : s.ground = none) : Runs (Mv.sendE x) s () (s.send x) := .send hg .ret

/-- Sends in order: each absorbed and pushed. -/
theorem runs_sendAll : ∀ (xs : List V) {s : PS}, s.ground = none → Runs (Mv.sendAll xs) s () (xs.foldl PS.send s)
  | [], _, _ => .ret
  | _ :: xs, _, hg => .send hg (runs_sendAll xs hg)

theorem runs_grind0 {s : PS} : Runs (Mv.grindE 0) s () s := .grind0 .ret

theorem runs_grindE {s : PS} {bits n : Nat} (hb : 0 < bits) (hb64 : bits < 64) (hg : s.ground = none)
    (hn : GrindN.IsNonce s.t bits 0 n) : Runs (Mv.grindE bits) s () (s.grind n) := .grindN hb hb64 hg hn .ret

/-- `sampleN` with nothing held: the challenges `sampleT` draws in turn. -/
theorem runs_sampleN : ∀ (n : Nat) {s : PS}, s.ground = none →
    ∃ xs s', Runs (Mv.sampleN n) s xs s' ∧ s'.ground = none ∧ xs.length = n
  | 0, s, _ => ⟨[], s, .ret, by assumption, rfl⟩
  | n + 1, s, hg => by
    obtain ⟨xs, s', h, hg', hl⟩ := runs_sampleN n (s := { s with t := (sampleT s.t).1 }) hg
    exact ⟨_ :: xs, s', .sampleNew hg (Runs.bind_of h .ret), hg', by simp [hl]⟩

/-! ## The loops -/

section
variable [XHostV]

/-- **A counted loop**: from each point `n` below `N`, the next point or the goal. -/
theorem loop_up {I : Nat → MachineState → Prop} {Q : MachineState → Prop} {N : Nat}
    (hb : ∀ n st, I n st → n < N)
    (h : ∀ n st, I n st → Eventually stepX (fun st' => I (n + 1) st' ∨ Q st') st) :
    ∀ n st, I n st → Eventually stepX Q st := by
  suffices key : ∀ t n st, N - n = t → I n st → Eventually stepX Q st from fun n st hi => key _ n st rfl hi
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro n st ht hi
    have hn := hb n st hi
    refine Eventually.bind (h n st hi) fun st' hst' => ?_
    rcases hst' with hi' | hq
    · exact ih (N - (n + 1)) (by omega) (n + 1) st' rfl hi'
    · exact .done _ hq

variable [AllocModel]

/-- **`open`'s contract from its steps.** -/
theorem spec {C : Callees} {K k : Nat} (hhead : HeadOk C K k) (hbasis : BasisOk C K k) (hround : RoundOk C K k)
    (hlevel : LevelOk C K k) : Spec (Host.addrOf k) (Pre C K) (Post C K) := by
  intro m hpre
  have hlev : ∀ level st, (∃ p w, At1554 C K k m level p w st) → Eventually stepX (Ret C K m) st :=
    loop_up (I := fun level st => ∃ p w, At1554 C K k m level p w st) (N := (cfgOf m).levels)
      (fun _ _ ⟨_, _, h⟩ => h.lt) fun level st ⟨p, w, h⟩ => hlevel m hpre level p w st h
  have hl := loop_up (I := fun r st => ∃ lr, At798 C K k m r lr st)
    (Q := fun st => ∃ p w, At1554 C K k m 0 p w st) (N := 6) (fun _ _ ⟨_, h⟩ => h.lt)
    (fun r st ⟨lr, h⟩ => hround m hpre r lr st h)
  have hrnd : ∀ r st, (∃ lr, At798 C K k m r lr st) → Eventually stepX (Ret C K m) st :=
    fun r st hi => Eventually.bind (hl r st hi) fun st' h => hlev 0 st' h
  refine Eventually.bind (hhead m hpre) fun st ⟨phi, h281⟩ => ?_
  exact Eventually.bind (hbasis m hpre phi st h281) fun st' h798 => hrnd 0 st' h798

end

end

end X86.Pilot.StackOpenSpec
