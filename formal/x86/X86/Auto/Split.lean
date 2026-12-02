module

public import X86.Sym.Run

/-!
# Splitting a function into independent steps

A large function is proved as a table of cuts (`CutP`: a parameter type, a measure, an invariant over machine
states) and one obligation per cut (`StepOk`): from the cut, the run reaches the return or one of its successor cuts
with a smaller measure. The composition (`spec_of_cuts`) is proved once here, for every table, so a function's
assembly is one application, and each step is a separate theorem that only its source's and targets' invariants
state: different agents prove different steps, none reading another's proof.

A cut's invariant can be revised without touching the steps that do not mention it, and the finished steps that do
are carried over by `StepOk.mono` when the revision goes the right way: a stronger source (`CutP.Imp c' c`) keeps
every step out of it, a weaker target (`CutP.Imp t t'`) every step into it. `scripts/auto/split_fn.py` writes the
table, the obligations, the assembly and the step stubs from a function's interface cuts.
-/

namespace X86.Auto.Split

open X86

@[expose] public section

/-- **A cut**: its parameters (loop counters, the model's state so far), a measure that every step out of it
decreases, its invariant. -/
structure CutP (σ : Type) where
  P : Type
  μ : P → Nat
  inv : P → σ → Prop

variable {σ : Type}

/-- Cut `c` holds at `s` with a measure below `n`. -/
def CutP.Below (c : CutP σ) (n : Nat) (s : σ) : Prop := ∃ p, c.μ p < n ∧ c.inv p s

/-- Cut `c` holds at `s`. -/
def CutP.Hit (c : CutP σ) (s : σ) : Prop := ∃ p, c.inv p s

/-- One of the cuts `ts` holds at `s` with a measure below `n` (a disjunction, in order). -/
def Tgt : List (CutP σ) → Nat → σ → Prop
  | [], _, _ => False
  | t :: ts, n, s => t.Below n s ∨ Tgt ts n s

/-- One of the cuts `ts` holds at `s`. -/
def AnyHit : List (CutP σ) → σ → Prop
  | [], _ => False
  | t :: ts, s => t.Hit s ∨ AnyHit ts s

/-- **A step's obligation**: from cut `c` at `p`, the run reaches `Q` or one of the cuts `ts` with a measure below
`c.μ p`. -/
def StepOk (tr : σ → (σ → Prop) → Prop) (Q : σ → Prop) (c : CutP σ) (ts : List (CutP σ)) : Prop :=
  ∀ p s, c.inv p s → Eventually tr (fun s' => Q s' ∨ Tgt ts (c.μ p) s') s

/-- Every state at `c` is at `d`, with a measure no larger: `c` is a stronger (or equal) version of `d`. -/
def CutP.Imp (c d : CutP σ) : Prop := ∀ p s, c.inv p s → ∃ q, d.inv q s ∧ d.μ q ≤ c.μ p

theorem CutP.Imp.refl (c : CutP σ) : c.Imp c := fun p _ h => ⟨p, h, Nat.le_refl _⟩

theorem CutP.Imp.trans {c d e : CutP σ} (h₁ : c.Imp d) (h₂ : d.Imp e) : c.Imp e := fun p s h => by
  obtain ⟨q, hq, hμ⟩ := h₁ p s h
  obtain ⟨r, hr, hμ'⟩ := h₂ q s hq
  exact ⟨r, hr, Nat.le_trans hμ' hμ⟩

/-- A cut whose invariant is strengthened, parameters and measure kept. -/
theorem CutP.Imp.of_inv {P : Type} {μ : P → Nat} {a b : P → σ → Prop} (h : ∀ p s, a p s → b p s) :
    CutP.Imp ⟨P, μ, a⟩ ⟨P, μ, b⟩ := fun p s hs => ⟨p, h p s hs, Nat.le_refl _⟩

theorem CutP.Below.mono {c : CutP σ} {n n' : Nat} {s : σ} (h : c.Below n s) (hn : n ≤ n') : c.Below n' s := by
  obtain ⟨p, hp, ha⟩ := h
  exact ⟨p, Nat.lt_of_lt_of_le hp hn, ha⟩

theorem CutP.Below.imp {c d : CutP σ} {n : Nat} {s : σ} (h : c.Below n s) (hi : c.Imp d) : d.Below n s := by
  obtain ⟨p, hp, ha⟩ := h
  obtain ⟨q, hq, hμ⟩ := hi p s ha
  exact ⟨q, Nat.lt_of_le_of_lt hμ hp, hq⟩

/-- Two lists of cuts, pointwise `Imp`. -/
def ImpL : List (CutP σ) → List (CutP σ) → Prop
  | [], [] => True
  | t :: ts, t' :: ts' => t.Imp t' ∧ ImpL ts ts'
  | _, _ => False

theorem ImpL.refl : ∀ ts : List (CutP σ), ImpL ts ts
  | [] => trivial
  | t :: ts => ⟨CutP.Imp.refl t, ImpL.refl ts⟩

theorem Tgt.mono : ∀ {ts ts' : List (CutP σ)} {n n' : Nat} {s : σ}, ImpL ts ts' → n ≤ n' → Tgt ts n s →
    Tgt ts' n' s
  | [], [], _, _, _, _, _, h => h.elim
  | _ :: _, _ :: _, _, _, _, hi, hn, .inl h => .inl ((h.imp hi.1).mono hn)
  | _ :: _, _ :: _, _, _, _, hi, hn, .inr h => .inr (Tgt.mono hi.2 hn h)
  | [], _ :: _, _, _, _, hi, _, _ => hi.elim
  | _ :: _, [], _, _, _, hi, _, _ => hi.elim

/-- **A revised step**: a stronger source, weaker targets, a weaker exit. A revision that strengthens cut `c`
keeps every finished step out of `c` (`hc`) and re-opens only the steps into `c`. -/
theorem StepOk.mono {tr : σ → (σ → Prop) → Prop} {Q Q' : σ → Prop} {c c' : CutP σ} {ts ts' : List (CutP σ)}
    (h : StepOk tr Q c ts) (hc : c'.Imp c) (ht : ImpL ts ts') (hQ : ∀ s, Q s → Q' s) : StepOk tr Q' c' ts' :=
  fun p s hs => by
    obtain ⟨q, hq, hμ⟩ := hc p s hs
    exact eventually_weaken _ _ _ _ (fun s' h' => h'.imp (hQ s') (Tgt.mono ht hμ)) (h q s hq)

/-- The `i`th cut of a table's successor list, below `n`. -/
theorem Tgt.of_map {ι : Type} {cs : ι → CutP σ} : ∀ {l : List ι} {n : Nat} {s : σ}, Tgt (l.map cs) n s →
    ∃ i, (cs i).Below n s
  | [], _, _, h => h.elim
  | i :: _, _, _, .inl h => ⟨i, h⟩
  | _ :: _, _, _, .inr h => Tgt.of_map h

theorem AnyHit.of_map {ι : Type} {cs : ι → CutP σ} : ∀ {l : List ι} {s : σ}, AnyHit (l.map cs) s →
    ∃ i, (cs i).Hit s
  | [], _, h => h.elim
  | i :: _, _, .inl h => ⟨i, h⟩
  | _ :: _, _, .inr h => AnyHit.of_map h

/-- **The composition**: in a table of cuts `cs` whose every cut's step holds (successors `succ i`), every cut
reaches `Q`. -/
theorem run_of_steps {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop} {ι : Type} (cs : ι → CutP σ)
    (succ : ι → List ι) (h : ∀ i, StepOk tr Q (cs i) ((succ i).map cs)) {i : ι} {p : (cs i).P} {s : σ}
    (hs : (cs i).inv p s) : Eventually tr Q s := by
  refine Sym.loop (Q := Q) (fun n s => ∃ i, ∃ p : (cs i).P, (cs i).μ p = n ∧ (cs i).inv p s)
    (fun n s ⟨i, p, hn, hs⟩ => ?_) ⟨i, p, rfl, hs⟩
  refine eventually_weaken _ _ _ _ (fun s' h' => ?_) (h i p s hs)
  rcases h' with hq | ht
  · exact .inl hq
  · obtain ⟨j, q, hq, hj⟩ := Tgt.of_map ht
    exact .inr ⟨_, hn ▸ hq, j, q, rfl, hj⟩

/-- A step proved by a table of its own (a phase cut into finer steps): the phase's source enters the table `ds`
(which may depend on the source's parameter), whose steps reach `Q` or the phase's targets below the source's
measure. -/
theorem StepOk.of_table {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop} {c : CutP σ} {ts : List (CutP σ)}
    {ι : Type}
    (ds : c.P → ι → CutP σ) (succ : ι → List ι) (ent : List ι)
    (he : ∀ p s, c.inv p s →
      Eventually tr (fun s' => (Q s' ∨ Tgt ts (c.μ p) s') ∨ AnyHit (ent.map (ds p)) s') s)
    (h : ∀ p i, StepOk tr (fun s' => Q s' ∨ Tgt ts (c.μ p) s') (ds p i) ((succ i).map (ds p))) :
    StepOk tr Q c ts := fun p s hs =>
  eventually_trans _ _ _ _ (he p s hs) fun s' h' => by
    rcases h' with hq | ha
    · exact .done _ hq
    · obtain ⟨i, q, hq⟩ := AnyHit.of_map ha
      exact run_of_steps (ds p) succ (h p) hq

section
variable [XHost0]

/-- A function's return with `Post`, as `Spec` states it. -/
def RetQ (Post : MachineData → MachineData → Prop) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **A function's contract from its cuts**: the entry reaches the return or one of the cuts `ent`, and every
cut's step holds. The table may depend on the entry (`cs m`). -/
theorem spec_of_cuts {entry : Int64} {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {ι : Type} (cs : MachineData → ι → CutP MachineState) (succ : ι → List ι) (ent : List ι)
    (hE : ∀ m, Pre m → Eventually stepX (fun st => RetQ Post m st ∨ AnyHit (ent.map (cs m)) st) ⟨m, entry⟩)
    (h : ∀ m, Pre m → ∀ i, StepOk stepX (RetQ Post m) (cs m i) ((succ i).map (cs m))) :
    Spec entry Pre Post := fun m hm =>
  eventually_trans _ _ _ _ (hE m hm) fun s h' => by
    rcases h' with hq | ha
    · exact .done _ hq
    · obtain ⟨i, p, hp⟩ := AnyHit.of_map ha
      exact run_of_steps (cs m) succ (h m hm) hp

end

/-- Reaching the `j`th target of a step (`Tgt` is a disjunction in the list's order). -/
theorem Tgt.at0 {t : CutP σ} {ts : List (CutP σ)} {n : Nat} {s : σ} (p : t.P) (hp : t.μ p < n) (h : t.inv p s) :
    Tgt (t :: ts) n s := .inl ⟨p, hp, h⟩

theorem Tgt.next {t : CutP σ} {ts : List (CutP σ)} {n : Nat} {s : σ} (h : Tgt ts n s) : Tgt (t :: ts) n s := .inr h

theorem AnyHit.at0 {t : CutP σ} {ts : List (CutP σ)} {s : σ} (p : t.P) (h : t.inv p s) : AnyHit (t :: ts) s :=
  .inl ⟨p, h⟩

theorem AnyHit.next {t : CutP σ} {ts : List (CutP σ)} {s : σ} (h : AnyHit ts s) : AnyHit (t :: ts) s := .inr h

end

end X86.Auto.Split
