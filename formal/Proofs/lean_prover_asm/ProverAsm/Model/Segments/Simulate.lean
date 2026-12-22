module

public import ProverAsm.Model.Segments.Preserve

/-!
# One machine simulating another through the interpreter

Two machines step the interpreter alike when every operation of `Machine` gives the same result on
both and keeps a relation `R` between them (`Simulates`). The simulation may give up on the
simulated machine `N`: an escape `Esc` that every operation of `N` keeps (a segment that gave up,
say). A computation `y` on `N` is then simulated by `x` on `M` (`SimS`): `y` keeps `Esc`, and where
`y` succeeds from `n` related to `m` and does not end in `Esc`, `x` succeeds from `m` with a
related result and machine. `SimS` composes along the monad's structure, which the tactic `sim`
follows, so every piece of the interpreter is simulated by itself, and so is a pass of the loop
(`walkStepM_sim`).

The simulating pass may run from another run and other Keccak steps: one whose step count and
bytecode counts are shifted (`Run.shift`) and whose Keccak steps have a prefix, as the serial run
is against a segment's.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Machine

@[expose] public section

/-- `r` with `d` more steps and the bytecode counts `b` more. -/
abbrev Run.shift (d : Nat) (b : Nat → Nat) (r : Run) : Run :=
  { r with steps := d + r.steps, bytecodeCount := fun i ↦ b i + r.bytecodeCount i }

section Shift

variable {d : Nat} {b : Nat → Nat} {r : Run}

@[simp] theorem Run.shift_pc : (r.shift d b).pc = r.pc := rfl
@[simp] theorem Run.shift_fp : (r.shift d b).fp = r.fp := rfl
@[simp] theorem Run.shift_nextFree : (r.shift d b).nextFree = r.nextFree := rfl
@[simp] theorem Run.shift_streams : (r.shift d b).streams = r.streams := rfl
@[simp] theorem Run.shift_steps : (r.shift d b).steps = d + r.steps := rfl

end Shift

variable {M N : Type}

/-- **`N` is simulated by `M`**: every operation of `N` keeps `Esc`, and on related machines gives
the same result as `M`'s, keeping `R`, unless it ends in `Esc`. -/
structure Simulates [Machine M] [Machine N] (Esc : N → Prop) (R : M → N → Prop) : Prop where
  esc : Preserves Esc
  ensure : ∀ m n c, R m n → Esc (Machine.ensure n c) ∨ R (Machine.ensure m c) (Machine.ensure n c)
  written : ∀ m n c, R m n → Esc (Machine.written n c).2 ∨
    (Machine.written m c).1 = (Machine.written n c).1 ∧
      R (Machine.written m c).2 (Machine.written n c).2
  get : ∀ m n c, R m n → Esc (Machine.get n c).2 ∨
    (Machine.get m c).1 = (Machine.get n c).1 ∧ R (Machine.get m c).2 (Machine.get n c).2
  read : ∀ m n c, R m n → Esc (Machine.read n c).2.2 ∨
    (Machine.read m c).1 = (Machine.read n c).1 ∧ R (Machine.read m c).2.2 (Machine.read n c).2.2
  put : ∀ m n c v n', R m n → Machine.put n c v = .ok n' →
    Esc n' ∨ ∃ m', Machine.put m c v = .ok m' ∧ R m' n'
  bump : ∀ m n c, R m n → Esc (Machine.bump n c).2 ∨ R (Machine.bump m c).2 (Machine.bump n c).2
  derefCell : ∀ m n a b n', R m n → Machine.derefCell n a b = .ok n' →
    Esc n' ∨ ∃ m', Machine.derefCell m a b = .ok m' ∧ R m' n'
  row : ∀ m n t, R m n → Esc (Machine.row n t) ∨ R (Machine.row m t) (Machine.row n t)
  gNote : ∀ m n k, R m n → Esc (Machine.gNote n k) ∨ R (Machine.gNote m k) (Machine.gNote n k)
  gGrow : ∀ m n k, R m n → Esc (Machine.gGrow n k) ∨ R (Machine.gGrow m k) (Machine.gGrow n k)
  gNotePow : ∀ m n k, R m n → Esc (Machine.gPow (Machine.gNote n k) k).2 ∨
    (Machine.gPow (Machine.gNote m k) k).1 = (Machine.gPow (Machine.gNote n k) k).1 ∧
      R (Machine.gPow (Machine.gNote m k) k).2 (Machine.gPow (Machine.gNote n k) k).2
  gGrowPow : ∀ m n k, R m n → Esc (Machine.gPow (Machine.gGrow n k) k).2 ∨
    (Machine.gPow (Machine.gGrow m k) k).1 = (Machine.gPow (Machine.gGrow n k) k).1 ∧
      R (Machine.gPow (Machine.gGrow m k) k).2 (Machine.gPow (Machine.gGrow n k) k).2
  gLogBelow : ∀ m n x b, b ≤ maxIndex → R m n → Esc (Machine.gLogBelow n x b).2 ∨
    (Machine.gLogBelow m x b).1 = (Machine.gLogBelow n x b).1 ∧
      R (Machine.gLogBelow m x b).2 (Machine.gLogBelow n x b).2
  /-- The simulating machine never gives up. -/
  abandoned : ∀ m n, R m n → Machine.abandoned m = false

/-- `H` is kept by every operation on machines related by `R` before and after it, unless the
operation ends in `Esc`. -/
structure KeepsWith [Machine M] [Machine N] (Esc : N → Prop) (R H : M → N → Prop) : Prop where
  ensure : ∀ m n c, R m n → H m n → ¬ Esc (Machine.ensure n c) →
    R (Machine.ensure m c) (Machine.ensure n c) → H (Machine.ensure m c) (Machine.ensure n c)
  written : ∀ m n c, R m n → H m n → ¬ Esc (Machine.written n c).2 →
    R (Machine.written m c).2 (Machine.written n c).2 →
    H (Machine.written m c).2 (Machine.written n c).2
  get : ∀ m n c, R m n → H m n → ¬ Esc (Machine.get n c).2 →
    R (Machine.get m c).2 (Machine.get n c).2 → H (Machine.get m c).2 (Machine.get n c).2
  read : ∀ m n c, R m n → H m n → ¬ Esc (Machine.read n c).2.2 →
    R (Machine.read m c).2.2 (Machine.read n c).2.2 →
    H (Machine.read m c).2.2 (Machine.read n c).2.2
  put : ∀ m n c v m' n', R m n → H m n → Machine.put n c v = .ok n' →
    Machine.put m c v = .ok m' → ¬ Esc n' → R m' n' → H m' n'
  bump : ∀ m n c, R m n → H m n → ¬ Esc (Machine.bump n c).2 →
    R (Machine.bump m c).2 (Machine.bump n c).2 → H (Machine.bump m c).2 (Machine.bump n c).2
  derefCell : ∀ m n a b m' n', R m n → H m n → Machine.derefCell n a b = .ok n' →
    Machine.derefCell m a b = .ok m' → ¬ Esc n' → R m' n' → H m' n'
  row : ∀ m n t, R m n → H m n → ¬ Esc (Machine.row n t) →
    R (Machine.row m t) (Machine.row n t) → H (Machine.row m t) (Machine.row n t)
  gNote : ∀ m n k, R m n → H m n → ¬ Esc (Machine.gNote n k) →
    R (Machine.gNote m k) (Machine.gNote n k) → H (Machine.gNote m k) (Machine.gNote n k)
  gGrow : ∀ m n k, R m n → H m n → ¬ Esc (Machine.gGrow n k) →
    R (Machine.gGrow m k) (Machine.gGrow n k) → H (Machine.gGrow m k) (Machine.gGrow n k)
  gNotePow : ∀ m n k, R m n → H m n → ¬ Esc (Machine.gPow (Machine.gNote n k) k).2 →
    R (Machine.gPow (Machine.gNote m k) k).2 (Machine.gPow (Machine.gNote n k) k).2 →
    H (Machine.gPow (Machine.gNote m k) k).2 (Machine.gPow (Machine.gNote n k) k).2
  gGrowPow : ∀ m n k, R m n → H m n → ¬ Esc (Machine.gPow (Machine.gGrow n k) k).2 →
    R (Machine.gPow (Machine.gGrow m k) k).2 (Machine.gPow (Machine.gGrow n k) k).2 →
    H (Machine.gPow (Machine.gGrow m k) k).2 (Machine.gPow (Machine.gGrow n k) k).2
  gLogBelow : ∀ m n x b, b ≤ maxIndex → R m n → H m n → ¬ Esc (Machine.gLogBelow n x b).2 →
    R (Machine.gLogBelow m x b).2 (Machine.gLogBelow n x b).2 →
    H (Machine.gLogBelow m x b).2 (Machine.gLogBelow n x b).2

/-- **A simulation extended by a relation it keeps.** -/
theorem Simulates.and [Machine M] [Machine N] {Esc : N → Prop} {R H : M → N → Prop}
    (hS : Simulates Esc R) (hH : KeepsWith Esc R H) :
    Simulates Esc (fun m n ↦ R m n ∧ H m n) := by
  have pure2 : ∀ {α : Type} {m : M} {n : N} {n' : N} {a a' : α} {m' : M} {P : Prop},
      (Esc n' ∨ a = a' ∧ R m' n') → (R m n ∧ H m n) → (¬ Esc n' → R m' n' → H m' n') →
      Esc n' ∨ a = a' ∧ (R m' n' ∧ H m' n') := by
    intro _ _ _ n' _ _ _ _ h _ hk
    by_cases he : Esc n'
    · exact .inl he
    · rcases h with h | ⟨h1, h2⟩
      · exact absurd h he
      · exact .inr ⟨h1, h2, hk he h2⟩
  have pure1 : ∀ {m' : M} {n' : N}, (Esc n' ∨ R m' n') → (¬ Esc n' → R m' n' → H m' n') →
      Esc n' ∨ (R m' n' ∧ H m' n') := by
    intro _ n' h hk
    by_cases he : Esc n'
    · exact .inl he
    · rcases h with h | h
      · exact absurd h he
      · exact .inr ⟨h, hk he h⟩
  refine
  { esc := hS.esc
    ensure := fun m n c h ↦ pure1 (hS.ensure m n c h.1) (hH.ensure m n c h.1 h.2)
    written := fun m n c h ↦ pure2 (P := True) (hS.written m n c h.1) h (hH.written m n c h.1 h.2)
    get := fun m n c h ↦ pure2 (P := True) (hS.get m n c h.1) h (hH.get m n c h.1 h.2)
    read := fun m n c h ↦ pure2 (P := True) (hS.read m n c h.1) h (hH.read m n c h.1 h.2)
    put := fun m n c v n' h hy ↦ ?_
    bump := fun m n c h ↦ pure1 (hS.bump m n c h.1) (hH.bump m n c h.1 h.2)
    derefCell := fun m n a b n' h hy ↦ ?_
    row := fun m n t h ↦ pure1 (hS.row m n t h.1) (hH.row m n t h.1 h.2)
    gNote := fun m n k h ↦ pure1 (hS.gNote m n k h.1) (hH.gNote m n k h.1 h.2)
    gGrow := fun m n k h ↦ pure1 (hS.gGrow m n k h.1) (hH.gGrow m n k h.1 h.2)
    gNotePow := fun m n k h ↦ pure2 (P := True) (hS.gNotePow m n k h.1) h
      (hH.gNotePow m n k h.1 h.2)
    gGrowPow := fun m n k h ↦ pure2 (P := True) (hS.gGrowPow m n k h.1) h
      (hH.gGrowPow m n k h.1 h.2)
    gLogBelow := fun m n x b hb h ↦ pure2 (P := True) (hS.gLogBelow m n x b hb h.1) h
      (hH.gLogBelow m n x b hb h.1 h.2)
    abandoned := fun m n h ↦ hS.abandoned m n h.1 }
  · rcases hS.put m n c v n' h.1 hy with he | ⟨m', hm', hr⟩
    · exact .inl he
    · by_cases he : Esc n'
      · exact .inl he
      · exact .inr ⟨m', hm', hr, hH.put m n c v m' n' h.1 h.2 hy hm' he hr⟩
  · rcases hS.derefCell m n a b n' h.1 hy with he | ⟨m', hm', hr⟩
    · exact .inl he
    · by_cases he : Esc n'
      · exact .inl he
      · exact .inr ⟨m', hm', hr, hH.derefCell m n a b m' n' h.1 h.2 hy hm' he hr⟩

/-- **`y` on `N` is simulated by `x` on `M`**, their results related by `Q`: `y` keeps `Esc`, and
from related machines, where `y` succeeds and does not end in `Esc`, `x` succeeds with a related
result and machine. -/
def SimS [Machine M] [Machine N] {α β : Type} (Esc : N → Prop) (R : M → N → Prop)
    (Q : α → β → Prop) (x : MachineM M α) (y : MachineM N β) : Prop :=
  PresS Esc y ∧ ∀ m n b n', R m n → y n = .ok (b, n') →
    Esc n' ∨ ∃ a m', x m = .ok (a, m') ∧ Q a b ∧ R m' n'

namespace SimS

variable [Machine M] [Machine N] {Esc : N → Prop} {R : M → N → Prop} {α β γ δ : Type}
  {Q : α → β → Prop}

theorem pure {a : α} {b : β} (h : Q a b) : SimS Esc R Q (Pure.pure a) (Pure.pure b) := by
  refine ⟨PresS.pure b, fun m n b' n' hmn hy ↦ ?_⟩
  cases hy
  exact .inr ⟨a, m, rfl, h, hmn⟩

theorem throw {x : MachineM M α} (e : Fault) : SimS Esc R Q x (MonadExcept.throw e) :=
  ⟨PresS.throw e, fun _ _ _ _ _ hy ↦ by cases hy⟩

theorem lift {x x' : Except Fault α} (h : x = x') :
    SimS Esc R Eq (MonadLiftT.monadLift x) (MonadLiftT.monadLift x') := by
  subst h
  refine ⟨PresS.lift x, fun m n b n' hmn hy ↦ ?_⟩
  cases x with
  | error => cases hy
  | ok _ => cases hy; exact .inr ⟨_, m, rfl, rfl, hmn⟩

theorem liftM {x x' : Except Fault α} (h : x = x') :
    SimS Esc R Eq (liftM x : MachineM M α) (liftM x' : MachineM N α) :=
  lift h

theorem congr_left {x x' : MachineM M α} {y : MachineM N β} (h : x = x')
    (hs : SimS Esc R Q x' y) : SimS Esc R Q x y := h ▸ hs

theorem bind {Q' : γ → δ → Prop} {x : MachineM M α} {y : MachineM N β}
    {f : α → MachineM M γ} {g : β → MachineM N δ} (hx : SimS Esc R Q x y)
    (hf : ∀ a b, Q a b → SimS Esc R Q' (f a) (g b)) (hQ : ∀ b, ∃ a, Q a b) :
    SimS Esc R Q' (x >>= f) (y >>= g) := by
  refine ⟨PresS.bind hx.1 fun b ↦ ?_, fun m n c n' hmn hy ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hQ b
    exact (hf a b ha).1
  rw [MachineM.bind_apply] at hy
  cases hyn : y n with
  | error => rw [hyn] at hy; cases hy
  | ok p =>
    rw [hyn] at hy
    rcases hx.2 m n p.1 p.2 hmn hyn with he | ⟨a, m1, hxm, hq, hr⟩
    · obtain ⟨a, ha⟩ := hQ p.1
      exact .inl ((hf a p.1 ha).1 p.2 c n' he hy)
    · rcases (hf a p.1 hq).2 m1 p.2 c n' hr hy with he | ⟨a', m', hfm, hq', hr'⟩
      · exact .inl he
      · refine .inr ⟨a', m', ?_, hq', hr'⟩
        rw [MachineM.bind_apply, hxm]
        exact hfm

theorem map {Q' : γ → δ → Prop} {f : α → γ} {g : β → δ} {x : MachineM M α} {y : MachineM N β}
    (hx : SimS Esc R Q x y) (hfg : ∀ a b, Q a b → Q' (f a) (g b)) :
    SimS Esc R Q' (f <$> x) (g <$> y) := by
  refine ⟨PresS.map hx.1, fun m n c n' hmn hy ↦ ?_⟩
  rw [MachineM.map_apply] at hy
  cases hyn : y n with
  | error => rw [hyn] at hy; cases hy
  | ok p =>
    rw [hyn] at hy
    cases hy
    rcases hx.2 m n p.1 p.2 hmn hyn with he | ⟨a, m1, hxm, hq, hr⟩
    · exact .inl he
    · refine .inr ⟨f a, m1, ?_, hfg a p.1 hq, hr⟩
      rw [MachineM.map_apply, hxm]
      rfl

theorem discard {x : MachineM M α} {y : MachineM N β} (hx : SimS Esc R Q x y) :
    SimS Esc R Eq (Functor.discard x) (Functor.discard y) := by
  refine ⟨PresS.discard hx.1, fun m n c n' hmn hy ↦ ?_⟩
  rw [MachineM.discard_apply] at hy
  cases hyn : y n with
  | error => rw [hyn] at hy; cases hy
  | ok p =>
    rw [hyn] at hy
    cases hy
    rcases hx.2 m n p.1 p.2 hmn hyn with he | ⟨a, m1, hxm, hq, hr⟩
    · exact .inl he
    · refine .inr ⟨(), m1, ?_, rfl, hr⟩
      rw [MachineM.discard_apply, hxm]
      rfl

theorem forM {f : γ → MachineM M PUnit} {g : γ → MachineM N PUnit}
    (hfg : ∀ a, SimS Esc R Eq (f a) (g a)) : ∀ l : List γ, SimS Esc R Eq (l.forM f) (l.forM g)
  | [] => pure rfl
  | a :: l => bind (hfg a) (fun _ _ _ ↦ forM hfg l) fun b ↦ ⟨b, rfl⟩

theorem foldlM {f : α → γ → MachineM M α} {g : α → γ → MachineM N α}
    (hfg : ∀ b a, SimS Esc R Eq (f b a) (g b a)) :
    ∀ (l : List γ) (b : α), SimS Esc R Eq (l.foldlM f b) (l.foldlM g b)
  | [], _ => pure rfl
  | a :: l, b => bind (hfg b a) (fun _ _ h ↦ h ▸ foldlM hfg l _) fun b ↦ ⟨b, rfl⟩

theorem mapM {f : γ → MachineM M α} {g : γ → MachineM N α}
    (hfg : ∀ a, SimS Esc R Eq (f a) (g a)) : ∀ l : List γ, SimS Esc R Eq (l.mapM f) (l.mapM g)
  | [] => by
    show SimS Esc R Eq (Pure.pure []) (Pure.pure [])
    exact pure rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons]
    exact bind (hfg a) (fun _ _ h ↦ h ▸ bind (mapM hfg l) (fun _ _ h' ↦ h' ▸ pure rfl)
      fun bs ↦ ⟨bs, rfl⟩) fun b ↦ ⟨b, rfl⟩

omit [Machine M] [Machine N] in
private theorem ok_inj {p : β × N} {b : β} {n' : N}
    (h : (Except.ok p : Except Fault (β × N)) = .ok (b, n')) : p.1 = b ∧ p.2 = n' := by
  cases h; exact ⟨rfl, rfl⟩

/-- A pure operation `op` simulated by `op'`, from the `Simulates` field `h`. -/
private theorem of_pure {op : M → α × M} {op' : N → α × N}
    (hp : PresS Esc (fun n ↦ (.ok (op' n) : Except Fault (α × N))))
    (h : ∀ m n, R m n → Esc (op' n).2 ∨ (op m).1 = (op' n).1 ∧ R (op m).2 (op' n).2) :
    SimS Esc R Eq (fun m ↦ (.ok (op m) : Except Fault (α × M)))
      (fun n ↦ (.ok (op' n) : Except Fault (α × N))) := by
  refine ⟨hp, fun m n b n' hmn hy ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := ok_inj (p := op' n) hy
  rcases h m n hmn with he | ⟨h1, h2⟩
  · exact .inl he
  · exact .inr ⟨_, _, rfl, h1, h2⟩

section Ops

variable (hS : Simulates Esc R)
include hS

theorem ensureS (c : Nat) : SimS Esc R Eq (ensureS c : MachineM M Unit) (ensureS c) :=
  of_pure (PresS.ensureS hS.esc c) fun m n h ↦ (hS.ensure m n c h).imp id fun h' ↦ ⟨rfl, h'⟩
theorem writtenS (c : Nat) : SimS Esc R Eq (writtenS c : MachineM M Bool) (writtenS c) :=
  of_pure (PresS.writtenS hS.esc c) fun m n h ↦ hS.written m n c h
theorem getS (c : Nat) : SimS Esc R Eq (getS c : MachineM M E) (getS c) :=
  of_pure (PresS.getS hS.esc c) fun m n h ↦ hS.get m n c h
theorem readS (c : Nat) : SimS Esc R Eq (readS c : MachineM M E) (readS c) :=
  of_pure (PresS.readS hS.esc c) fun m n h ↦ hS.read m n c h
theorem bumpS (c : Nat) : SimS Esc R Eq (bumpS c : MachineM M Unit) (bumpS c) :=
  of_pure (PresS.bumpS hS.esc c) fun m n h ↦ (hS.bump m n c h).imp id fun h' ↦ ⟨rfl, h'⟩
theorem rowS (t : Nat) : SimS Esc R Eq (rowS t : MachineM M Unit) (rowS t) :=
  of_pure (PresS.rowS hS.esc t) fun m n h ↦ (hS.row m n t h).imp id fun h' ↦ ⟨rfl, h'⟩
theorem gNoteS (k : Nat) : SimS Esc R Eq (gNoteS k : MachineM M Unit) (gNoteS k) :=
  of_pure (PresS.gNoteS hS.esc k) fun m n h ↦ (hS.gNote m n k h).imp id fun h' ↦ ⟨rfl, h'⟩
theorem gGrowS (k : Nat) : SimS Esc R Eq (gGrowS k : MachineM M Unit) (gGrowS k) :=
  of_pure (PresS.gGrowS hS.esc k) fun m n h ↦ (hS.gGrow m n k h).imp id fun h' ↦ ⟨rfl, h'⟩
theorem gNotePowS (k : Nat) : SimS Esc R Eq (gNotePowS k : MachineM M K) (gNotePowS k) :=
  of_pure (PresS.gNotePowS hS.esc k) fun m n h ↦ hS.gNotePow m n k h
theorem gGrowPowS (k : Nat) : SimS Esc R Eq (gGrowPowS k : MachineM M K) (gGrowPowS k) :=
  of_pure (PresS.gGrowPowS hS.esc k) fun m n h ↦ hS.gGrowPow m n k h
theorem gLogBelowS (x : K) {b : Nat} (hb : b ≤ maxIndex) :
    SimS Esc R Eq (gLogBelowS x b : MachineM M (Option Nat)) (gLogBelowS x b) :=
  of_pure (PresS.gLogBelowS hS.esc x b) fun m n h ↦ hS.gLogBelow m n x b hb h

theorem putS (c : Nat) (v : E) : SimS Esc R Eq (putS c v : MachineM M Unit) (putS c v) := by
  refine ⟨PresS.putS hS.esc c v, fun m n b n' hmn hy ↦ ?_⟩
  simp only [Machine.putS] at hy
  rcases hp : Machine.put n c v with _ | n1
  · rw [hp] at hy; cases hy
  · rw [hp] at hy
    obtain ⟨-, rfl⟩ := ok_inj (p := ((), n1)) hy
    rcases hS.put m n c v n1 hmn hp with he | ⟨m1, hm1, hr⟩
    · exact .inl he
    · refine .inr ⟨(), m1, ?_, rfl, hr⟩
      simp only [Machine.putS, hm1]
      rfl

theorem derefCellS (a b : Nat) :
    SimS Esc R Eq (derefCellS a b : MachineM M Unit) (derefCellS a b) := by
  refine ⟨PresS.derefCellS hS.esc a b, fun m n u n' hmn hy ↦ ?_⟩
  simp only [Machine.derefCellS] at hy
  rcases hp : Machine.derefCell n a b with _ | n1
  · rw [hp] at hy; cases hy
  · rw [hp] at hy
    obtain ⟨-, rfl⟩ := ok_inj (p := ((), n1)) hy
    rcases hS.derefCell m n a b n1 hmn hp with he | ⟨m1, hm1, hr⟩
    · exact .inl he
    · refine .inr ⟨(), m1, ?_, rfl, hr⟩
      simp only [Machine.derefCellS, hm1]
      rfl

end Ops

end SimS

/-! ## The interpreter simulates itself -/

/-- The executor's logarithms of addresses are within the table's reach. -/
theorem maxCells_le_maxIndex : maxCells ≤ maxIndex := by decide

section Pieces

variable [Machine M] [Machine N] {Esc : N → Prop} {R : M → N → Prop} (hS : Simulates Esc R)
include hS

/-- One step of `sim`: a primitive, a combinator, a split, or a result's relation. -/
local syntax "sim_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| first
  | (intro _ _ h; subst h)
  | dsimp only [Run.shift_pc, Run.shift_fp, Run.shift_nextFree, Run.shift_streams]
  | split
  | exact fun _ ↦ ⟨_, rfl⟩
  | with_reducible_and_instances exact SimS.ensureS hS _ | with_reducible_and_instances exact SimS.writtenS hS _
  | with_reducible_and_instances exact SimS.getS hS _ | with_reducible_and_instances exact SimS.readS hS _
  | with_reducible_and_instances exact SimS.putS hS _ _ | with_reducible_and_instances exact SimS.bumpS hS _
  | with_reducible_and_instances exact SimS.derefCellS hS _ _ | with_reducible_and_instances exact SimS.rowS hS _
  | with_reducible_and_instances exact SimS.gNoteS hS _ | with_reducible_and_instances exact SimS.gGrowS hS _
  | with_reducible_and_instances exact SimS.gNotePowS hS _ | with_reducible_and_instances exact SimS.gGrowPowS hS _
  | with_reducible_and_instances exact SimS.gLogBelowS hS _ ‹_›
  | with_reducible_and_instances exact SimS.gLogBelowS hS _ maxCells_le_maxIndex
  | with_reducible_and_instances exact SimS.throw _
  | (refine ⟨fun _ _ _ _ h ↦ ?_, fun _ _ _ _ _ h ↦ ?_⟩ <;> (cases h; done))
  | ((with_reducible_and_instances refine SimS.pure ?_); with_reducible rfl)
  | ((with_reducible_and_instances refine SimS.lift ?_); with_reducible rfl)
  | ((with_reducible_and_instances refine SimS.liftM ?_); with_reducible rfl)
  | with_reducible_and_instances apply SimS.bind
  | with_reducible_and_instances apply SimS.map
  | with_reducible_and_instances apply SimS.discard
  | with_reducible_and_instances refine SimS.forM (fun _ ↦ ?_) _
  | with_reducible_and_instances refine SimS.foldlM (fun _ _ ↦ ?_) _ _
  | with_reducible_and_instances refine SimS.mapM (fun _ ↦ ?_) _
  | contradiction
  | (cases ‹some _ = some _›)
  | with_reducible_and_instances exact SimS.pure rfl
  | with_reducible rfl)

/-- Close a goal `SimS Esc R Q x y` by the computations' common structure. -/
local macro "sim" : tactic => `(tactic| repeat' sim_step)

theorem putCountedS_sim (c : Nat) (v : E) :
    SimS Esc R Eq (putCountedS c v : MachineM M Unit) (putCountedS c v) := by
  unfold putCountedS; sim

theorem gLogOrS_sim (x : K) {b : Nat} (f : Fault) (hb : b ≤ maxIndex) :
    SimS Esc R Eq (gLogOrS x b f : MachineM M Nat) (gLogOrS x b f) := by
  unfold gLogOrS; sim

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| first
  | with_reducible_and_instances exact putCountedS_sim hS _ _ | with_reducible_and_instances exact gLogOrS_sim hS _ _ maxCells_le_maxIndex
  | with_reducible_and_instances exact gLogOrS_sim hS _ _ hsz)

theorem heapBaseS_sim (c : Nat) : SimS Esc R Eq (heapBaseS c : MachineM M Nat) (heapBaseS c) := by
  unfold heapBaseS; sim

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| with_reducible_and_instances exact heapBaseS_sim hS _)

theorem bitsBaseS_sim (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    SimS Esc R Eq (bitsBaseS fp d len : MachineM M Nat) (bitsBaseS fp d len) := by
  unfold bitsBaseS; sim

theorem putRunS_sim (b : Nat) (vs : List E) :
    SimS Esc R Eq (putRunS b vs : MachineM M Unit) (putRunS b vs) := by
  unfold putRunS; sim

theorem putEachS_sim (b n : Nat) (f : Nat → E) :
    SimS Esc R Eq (putEachS b n f : MachineM M Unit) (putEachS b n f) := by
  unfold putEachS; sim

theorem log2CeilWordS_sim (b nbits : Nat) :
    SimS Esc R Eq (log2CeilWordS b nbits : MachineM M Nat) (log2CeilWordS b nbits) := by
  unfold log2CeilWordS; sim

/-- An allocation from a shifted run is the shifted allocation. -/
theorem allocateS_sim (d : Nat) (bc : Nat → Nat) (r : Run) (ptr size : Nat) :
    SimS Esc R (fun r0 r1 ↦ r0 = r1.shift d bc)
      (allocateS (r.shift d bc) ptr size : MachineM M Run) (allocateS r ptr size) := by
  unfold allocateS; sim

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| first
  | with_reducible_and_instances exact bitsBaseS_sim hS _ _ _ | with_reducible_and_instances exact putRunS_sim hS _ _
  | with_reducible_and_instances exact putEachS_sim hS _ _ _ | with_reducible_and_instances exact log2CeilWordS_sim hS _ _
  | with_reducible_and_instances exact allocateS_sim hS _ _ _ _ _)

/-- A hint from a shifted run is the shifted hint. -/
theorem runHintS_sim (d : Nat) (bc : Nat → Nat) (r : Run) (h : RHint) (sid : Nat) :
    SimS Esc R (fun r0 r1 ↦ r0 = r1.shift d bc)
      (runHintS (r.shift d bc) h sid : MachineM M Run) (runHintS r h sid) := by
  unfold runHintS; cases h <;> sim

/-- `XOR` and `MUL` from a shifted run. -/
theorem runArithS_sim (d : Nat) (bc : Nat → Nat) (isXor : Bool) (r : Run) (a b c : Nat) :
    SimS Esc R (fun r0 r1 ↦ r0 = r1.shift d bc)
      (runArithS isXor (r.shift d bc) a b c : MachineM M Run) (runArithS isXor r a b c) := by
  unfold runArithS; sim

theorem keccakReadsS_sim : ∀ cs : List Nat,
    SimS Esc R Eq (keccakReadsS cs : MachineM M (List (K × K))) (keccakReadsS cs)
  | [] => SimS.pure rfl
  | c :: cs => by
    unfold keccakReadsS
    have ih := keccakReadsS_sim cs
    repeat' (first | with_reducible_and_instances exact ih | sim_step)

theorem keccakWriteS_sim (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    SimS Esc R Eq (keccakWriteS base flags output : MachineM M Unit)
      (keccakWriteS base flags output) := by
  unfold keccakWriteS; sim

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| first
  | with_reducible_and_instances exact runHintS_sim hS _ _ _ _ _
  | with_reducible_and_instances exact runArithS_sim hS _ _ _ _ _ _ _
  | with_reducible_and_instances exact keccakReadsS_sim hS _
  | with_reducible_and_instances exact keccakWriteS_sim hS _ _ _)

/-- An instruction from a shifted run and Keccak steps with a prefix. -/
theorem runOpS_sim (d : Nat) (bc : Nat → Nat) (pre : Array KeccakState) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex)
    (ks : Array KeccakState) (r : Run) (op : Op) :
    SimS Esc R (fun x y ↦ x = (y.1.shift d bc, pre ++ y.2))
      (runOpS plan (pre ++ ks) (r.shift d bc) op : MachineM M (Run × Array KeccakState))
      (runOpS plan ks r op) := by
  unfold runOpS; cases op <;> sim
  -- `KECCAK` appends its lanes after the prefix.
  exact SimS.pure (Prod.ext rfl Array.append_push.symm)

/-- One step past the checks from a shifted run and Keccak steps with a prefix. -/
theorem stepAtS_sim (d : Nat) (bc : Nat → Nat) (pre : Array KeccakState) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex)
    (ks : Array KeccakState) (r : Run) :
    SimS Esc R (fun x y ↦ x = (y.1.shift d bc, pre ++ y.2))
      (stepAtS plan (pre ++ ks) (r.shift d bc) : MachineM M (Run × Array KeccakState))
      (stepAtS plan ks r) := by
  unfold stepAtS
  -- The hints, each from the shifted run.
  have hfold : ∀ (l : List (RHint × Nat)) (r : Run),
      SimS Esc R (fun r0 r1 ↦ r0 = r1.shift d bc)
        (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) (r.shift d bc) : MachineM M Run)
        (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) r) := by
    intro l
    induction l with
    | nil => intro r; exact SimS.pure rfl
    | cons x l ih =>
      intro r
      rw [List.foldlM_cons, List.foldlM_cons]
      exact SimS.bind (runHintS_sim hS d bc r x.1 x.2) (fun _ _ h ↦ h ▸ ih _) fun b ↦ ⟨_, rfl⟩
  rw [Run.shift_pc]
  refine SimS.bind (hfold _ r) (fun r0 r1 h ↦ ?_) fun b ↦ ⟨_, rfl⟩
  subst h
  refine SimS.bind (SimS.gGrowS hS _) (fun _ _ _ ↦ ?_) fun b ↦ ⟨b, rfl⟩
  -- The bytecode count at `pc`, on the shifted counts.
  refine SimS.congr_left ?_ (runOpS_sim hS d bc pre hsz ks _ _)
  dsimp only [Run.shift]
  refine congrArg (fun r ↦ runOpS plan (pre ++ ks) r plan.prog[r1.pc]!) ?_
  simp only [Run.mk.injEq, true_and]
  funext i
  split <;> omega

/-- **A pass of the loop on `N` is a pass on `M`**, from a run shifted by `d` steps and the
bytecode counts `bc`, with the Keccak steps after `pre`, while `M`'s step limit is not reached:
unless the pass ends in `Esc`. -/
theorem walkStepM_sim {plan : Plan} {ks ks' : Array KeccakState} {m : M} {n n' : N} {r r' : Run}
    {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState} (hsz : plan.prog.size ≤ maxIndex)
    (h : R m n) (hs : walkStepM plan ks n r = .ok (n', r', ks')) (hlim : d + r.steps < maxSteps) :
    Esc n' ∨ ∃ m', walkStepM plan (pre ++ ks) m (r.shift d bc) = .ok (m', r'.shift d bc, pre ++ ks') ∧
      R m' n' := by
  unfold walkStepM at hs
  split at hs
  · cases hs
  rcases hst : stepAtS plan ks r n with e | ⟨⟨r1, ks1⟩, n1⟩
  · rw [hst] at hs; cases hs
  rw [hst] at hs
  cases hs
  rcases (stepAtS_sim hS d bc pre hsz ks r).2 m n _ _ h hst with he | ⟨a, m1, hm1, rfl, hr⟩
  · exact .inl he
  refine .inr ⟨m1, ?_, hr⟩
  unfold walkStepM
  have hc : ¬(maxSteps ≤ (r.shift d bc).steps ∨ Machine.abandoned m = true) := by
    rw [hS.abandoned m n h, Run.shift_steps]
    simp only [Bool.false_eq_true, or_false, Nat.not_le]
    exact hlim
  simp only [hc, ↓reduceIte, hm1]
  rfl

end Pieces

end

end ProverAsm.Model.Execute
