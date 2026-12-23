module

public import ProverAsm.Model.Execute.Rel
import Mathlib.Tactic.SplitIfs

/-!
# Runs that fail alike

`Sim` (`ProverAsm.Model.Execute.Rel`) relates the model's success to the statement's and lets the
two fail with any errors. `SimG` relates the errors too: where the statement fails with `e'`, the
model fails with an `e` related to it (`EF e e'`), or, where the statement's error allows it
(`BE e'`), succeeds in a bad state.

For one instruction or hint (`SimE`), the errors agree in kind: the model's fault has the code the
statement's has (`FaultMatch`, the `FAULT_*` statuses of the C interface, `32` to `41`), unless the
statement read an unwritten cell (`Unwritten`). The model reads such a cell as zero, records it, and
runs on, so past it the model may fail in any way or succeed in a bad state; only there.

The faults of the memory writes are conflicts on both sides (`Mem.put_error`,
`Exec.Mem.put_error`), so `MemFacts.put`, which relates the writes' successes, relates their
errors too (`put_simE`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## The faults' codes -/

/-- A fault's code: the `FAULT_*` status the C interface returns for it (`32` to `41`). -/
def Fault.code : Fault → Nat
  | .conflict .. => 32
  | .wildPointer .. => 33
  | .notInK .. => 34
  | .notAGPower .. => 35
  | .backSolveThroughZero => 36
  | .witness .. => 37
  | .outOfMemory => 38
  | .haltOutsideMain .. => 39
  | .stepLimit => 40
  | .keccakInput => 41

/-- The statement's fault's code, as `Fault.code`; none for an unwritten read, which the model does
not fault on, or an instruction that does not decode. -/
def specCode : Exec.Fault → Option Nat
  | .conflict .. => some 32
  | .wildPointer .. => some 33
  | .notInK .. => some 34
  | .notAGPower .. => some 35
  | .backSolveThroughZero => some 36
  | .witness .. => some 37
  | .outOfMemory => some 38
  | .haltOutsideMain .. => some 39
  | .stepLimit => some 40
  | .keccakInput => some 41
  | .unwrittenRead .. => none
  | .badInstruction => none

/-- The statement's fault is a read of an unwritten cell. -/
def Unwritten (e' : Exec.Fault) : Prop := ∃ c, e' = .unwrittenRead c

/-- The model's fault against the statement's: the same code, or any past an unwritten read. -/
def FaultMatch (e : Fault) (e' : Exec.Fault) : Prop := Unwritten e' ∨ specCode e' = some e.code

theorem faultMatch_unwritten (e : Fault) (c : Nat) : FaultMatch e (.unwrittenRead c) := .inl ⟨c, rfl⟩

/-! ## `SimG` -/

section SimG

variable {ε ε' ε₂ ε₂' α β γ δ : Type}

/-- The model's result `re` against the statement's `se`: the statement's success is the model's,
related by `R`; where the statement fails with `e'`, the model fails with an error `EF`-related to
it, or, where `BE e'`, succeeds in a `bad` state. -/
def SimG (EF : ε → ε' → Prop) (BE : ε' → Prop) (bad : α → Prop) (R : α → β → Prop)
    (re : Except ε α) (se : Except ε' β) : Prop :=
  match se with
  | .ok s' => ∃ x, re = .ok x ∧ R x s'
  | .error e' => (∃ e, re = .error e ∧ EF e e') ∨ (BE e' ∧ ∃ x, re = .ok x ∧ bad x)

/-- One instruction or hint: the faults agree in kind, and the model is bad only past an unwritten
read. -/
abbrev SimE {α β : Type} (bad : α → Prop) (R : α → β → Prop) (re : Except Fault α)
    (se : Except Exec.Fault β) : Prop :=
  SimG FaultMatch Unwritten bad R re se

variable {EF : ε → ε' → Prop} {BE : ε' → Prop}

/-- `SimG` forgets the errors. -/
theorem SimG.sim {bad : α → Prop} {R : α → β → Prop} {re : Except ε α} {se : Except ε' β}
    (h : SimG EF BE bad R re se) : Sim bad R re se := by
  unfold SimG at h; unfold Sim
  split at h
  · exact h
  · obtain ⟨e, he, -⟩ | ⟨-, h⟩ := h
    · exact .inl ⟨e, he⟩
    · exact .inr h

theorem SimG.mono {bad bad' : α → Prop} {R R' : α → β → Prop} {re : Except ε α}
    {se : Except ε' β} (h : SimG EF BE bad R re se) (hb : ∀ x, bad x → bad' x)
    (hR : ∀ x y, R x y → R' x y) : SimG EF BE bad' R' re se := by
  unfold SimG at *
  split at h
  · obtain ⟨x, hx, hr⟩ := h; exact ⟨x, hx, hR _ _ hr⟩
  · obtain h | ⟨hbe, x, hx, hb'⟩ := h
    · exact .inl h
    · exact .inr ⟨hbe, x, hx, hb _ hb'⟩

theorem simG_pure {bad : α → Prop} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    SimG EF BE bad R (pure a : Except ε α) (pure b : Except ε' β) := ⟨a, rfl, h⟩

theorem simG_throw {bad : α → Prop} {R : α → β → Prop} {e : ε} {e' : ε'} (h : EF e e') :
    SimG EF BE bad R (throw e : Except ε α) (throw e' : Except ε' β) := .inl ⟨e, rfl, h⟩

theorem simG_error {bad : α → Prop} {R : α → β → Prop} {re : Except ε α} {e' : ε'}
    (h : ∃ e, re = .error e ∧ EF e e') : SimG EF BE bad R re (.error e') := .inl h

/-- Bind past related results, a bad state going on to an end `EF`-related to the statement's
error or a bad state. -/
theorem simG_bind {bad : α → Prop} {bad' : γ → Prop} {R : α → β → Prop} {S : γ → δ → Prop}
    {re : Except ε α} {se : Except ε' β} {f : α → Except ε γ} {f' : β → Except ε' δ}
    (h : SimG EF BE bad R re se) (hf : ∀ a b, R a b → SimG EF BE bad' S (f a) (f' b))
    (hb : ∀ a, bad a → ∀ e', BE e' → SimG EF BE bad' S (f a) (.error e')) :
    SimG EF BE bad' S (re >>= f) (se >>= f') := by
  cases se with
  | error e' =>
    obtain ⟨e, rfl, he⟩ | ⟨hbe, a, rfl, ha⟩ := h
    · exact .inl ⟨e, rfl, he⟩
    · exact hb a ha e' hbe
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact hf a b hab

/-- Bind past results with no bad state. -/
theorem simG_bind' {R : α → β → Prop} {bad' : γ → Prop} {S : γ → δ → Prop}
    {re : Except ε α} {se : Except ε' β} {f : α → Except ε γ} {f' : β → Except ε' δ}
    (h : SimG EF BE (fun _ ↦ False) R re se) (hf : ∀ a b, R a b → SimG EF BE bad' S (f a) (f' b)) :
    SimG EF BE bad' S (re >>= f) (se >>= f') :=
  simG_bind h hf fun _ h ↦ h.elim

/-- Bind past two results equal on success. -/
theorem simG_bind_eq {bad' : γ → Prop} {S : γ → δ → Prop} {re : Except ε α} {se : Except ε' α}
    {f : α → Except ε γ} {f' : α → Except ε' δ} (h : SimG EF BE (fun _ ↦ False) Eq re se)
    (hf : ∀ a, SimG EF BE bad' S (f a) (f' a)) : SimG EF BE bad' S (re >>= f) (se >>= f') :=
  simG_bind' h fun a _ hab ↦ hab ▸ hf a

/-- The statement's result mapped. -/
theorem simG_map_right {bad : α → Prop} {R : α → β → Prop} {S : α → γ → Prop} {re : Except ε α}
    {se : Except ε' β} {g : β → γ} (h : SimG EF BE bad R re se) (hg : ∀ a b, R a b → S a (g b)) :
    SimG EF BE bad S re (se >>= fun b ↦ pure (g b)) := by
  cases se with
  | error e => exact h
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact ⟨a, rfl, hg a b hab⟩

/-- The model's result mapped. -/
theorem simG_map_left {bad : α → Prop} {bad' : γ → Prop} {R : α → β → Prop} {S : γ → β → Prop}
    {re : Except ε α} {se : Except ε' β} {f : α → γ} (h : SimG EF BE bad R re se)
    (hf : ∀ a b, R a b → S (f a) b) (hb : ∀ a, bad a → bad' (f a)) :
    SimG EF BE bad' S (re >>= fun a ↦ pure (f a)) se := by
  cases se with
  | error e =>
    obtain ⟨e', rfl, he⟩ | ⟨hbe, a, rfl, ha⟩ := h
    · exact .inl ⟨e', rfl, he⟩
    · exact .inr ⟨hbe, f a, rfl, hb a ha⟩
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact ⟨f a, rfl, hf a b hab⟩

/-- Both sides' errors mapped. -/
theorem SimG.mapError {EF₂ : ε₂ → ε₂' → Prop} {BE₂ : ε₂' → Prop} {bad : α → Prop}
    {R : α → β → Prop} {re : Except ε α} {se : Except ε' β} {f : ε → ε₂} {f' : ε' → ε₂'}
    (h : SimG EF BE bad R re se) (hE : ∀ e e', EF e e' → EF₂ (f e) (f' e'))
    (hB : ∀ e', BE e' → BE₂ (f' e')) : SimG EF₂ BE₂ bad R (re.mapError f) (se.mapError f') := by
  cases se with
  | error e' =>
    obtain ⟨e, rfl, he⟩ | ⟨hbe, x, rfl, hx⟩ := h
    · exact .inl ⟨f e, rfl, hE e e' he⟩
    · exact .inr ⟨hB e' hbe, x, rfl, hx⟩
  | ok b =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, hx⟩

/-- A model result relates to a statement error it matches whatever the error: it fails, or, where
`BE`, ends bad. -/
theorem simG_of_all {bad : α → Prop} {R : α → β → Prop} {re : Except ε α} {e' : ε'}
    (hE : ∀ e, EF e e') (hB : BE e')
    (h : (∃ e, re = .error e) ∨ ∃ x, re = .ok x ∧ bad x) : SimG EF BE bad R re (.error e') := by
  obtain ⟨e, rfl⟩ | h := h
  · exact .inl ⟨e, rfl, hE e⟩
  · exact .inr ⟨hB, h⟩

end SimG

/-! ## One instruction or hint -/

section SimE

variable {α β : Type}

theorem simE_throw {bad : α → Prop} {R : α → β → Prop} {e : Fault} {e' : Exec.Fault}
    (h : specCode e' = some e.code) : SimE bad R (throw e : Except Fault α) (throw e') :=
  simG_throw (.inr h)

/-- Past the statement's read of an unwritten cell, the model fails in any way or ends bad. -/
theorem simE_of_unwritten {bad : α → Prop} {R : α → β → Prop} {re : Except Fault α} {c : Nat}
    (h : (∃ e, re = .error e) ∨ ∃ x, re = .ok x ∧ bad x) :
    SimE bad R re (.error (.unwrittenRead c)) :=
  simG_of_all (fun e ↦ faultMatch_unwritten e c) ⟨c, rfl⟩ h

/-- `SimE` with no bad state. -/
abbrev SimE' (R : α → β → Prop) (re : Except Fault α) (se : Except Exec.Fault β) : Prop :=
  SimE (fun _ ↦ False) R re se

/-- `SimE` with no bad state is `Sim'`'s strengthening. -/
theorem SimE.sim' {R : α → β → Prop} {re : Except Fault α} {se : Except Exec.Fault β}
    (h : SimE (fun _ ↦ False) R re se) : Sim (fun _ ↦ False) R re se := h.sim

end SimE

/-! ## The writes fail with conflicts -/

/-- A model fault is a write conflict. -/
def Fault.IsConflict : Fault → Prop
  | .conflict .. => True
  | _ => False

/-- A statement fault is a write conflict. -/
def specIsConflict : Exec.Fault → Prop
  | .conflict .. => True
  | _ => False

theorem faultMatch_of_conflict {e : Fault} {e' : Exec.Fault} (h : e.IsConflict)
    (h' : specIsConflict e') : FaultMatch e e' := by
  right
  cases e <;> cases e' <;> first | rfl | exact h.elim | exact h'.elim

variable {T : Type}

namespace Mem

theorem store_error {m : Mem T} {c : Nat} {v : E} {e : Fault} (h : m.store c v = .error e) :
    e.IsConflict := by
  unfold Mem.store at h
  dsimp only at h
  split_ifs at h
  · cases h; trivial
  · cases h

theorem spreadTo_error {v : E} : ∀ {ps : List Nat} {a : List Nat × Mem T} {e : Fault},
    spreadTo v ps a = .error e → e.IsConflict
  | [], _, _, h => by cases h
  | p :: ps, (todo, m), e, h => by
    simp only [spreadTo, bind, Except.bind] at h
    split at h
    · rename_i e' he; cases h; exact store_error he
    · exact spreadTo_error h

theorem spreadLoop_error {v : E} : ∀ {n : Nat} {todo : List Nat} {m : Mem T} {e : Fault},
    spreadLoop v n todo m = .error e → e.IsConflict
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | n + 1, c :: todo, m, e, h => by
    simp only [spreadLoop, bind, Except.bind] at h
    split at h
    · rename_i e' he; cases h; exact spreadTo_error he
    · exact spreadLoop_error h

/-- The model's write fails only with a conflict. -/
theorem put_error {m : Mem T} {c : Nat} {v : E} {e : Fault} (h : m.put c v = .error e) :
    e.IsConflict := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · rename_i e' he; cases h; exact store_error he
  · split at h
    · exact spreadLoop_error h
    · cases h

theorem derefCell_error {m : Mem T} {a2 a3 : Nat} {e : Fault} (h : m.derefCell a2 a3 = .error e) :
    e.IsConflict := by
  unfold Mem.derefCell at h
  split at h
  · exact put_error h
  · split at h
    · exact put_error h
    · cases h

end Mem

/-- The statement's write fails only with a conflict. -/
theorem Exec.Mem.put_error {m : Exec.Mem} {c : Nat} {v : E} {e : Exec.Fault}
    (h : m.put c v = .error e) : specIsConflict e := by
  rw [Exec.Mem.put_eq] at h
  split at h
  · split_ifs at h; cases h; trivial
  · split at h
    · split_ifs at h; cases h; trivial
    · cases h
  · cases h

/-- The statement's read fails only on an unwritten cell. -/
theorem Exec.Mem.read_error {m : Exec.Mem} {c : Nat} {e : Exec.Fault} (h : m.read c = .error e) :
    e = .unwrittenRead c := by
  rw [Exec.Mem.read_eq] at h
  split at h
  · cases h
  · cases h; rfl

/-- The statement's cell check fails only past `maxCells`. -/
theorem Exec.cellAt_error {b o : Nat} {e : Exec.Fault} (h : Exec.cellAt b o = .error e) :
    e = .outOfMemory := by
  unfold Exec.cellAt at h
  split at h
  · cases h
  · cases h; rfl

/-- A `mapM` fails with an error of one of its calls. -/
theorem mapM_error {ε α β : Type} {f : α → Except ε β} {P : ε → Prop}
    (hf : ∀ a e, f a = .error e → P e) : ∀ {l : List α} {e : ε}, l.mapM f = .error e → P e
  | [], e, h => by cases h
  | a :: l, e, h => by
    rw [List.mapM_cons] at h
    rcases hfa : f a with e' | b <;> rw [hfa] at h
    · cases h; exact hf a _ hfa
    · rcases hl : l.mapM f with e'' | bs <;> rw [hl] at h
      · cases h; exact mapM_error hf hl
      · cases h

theorem specDerefCell_error {m : Exec.Mem} {a2 a3 : Nat} {e : Exec.Fault}
    (h : specDerefCell m a2 a3 = .error e) : specIsConflict e := by
  unfold specDerefCell at h
  split at h
  · exact Exec.Mem.put_error h
  · split at h
    · exact Exec.Mem.put_error h
    · cases h

/-- Two results that succeed together, each failing only with a conflict, fail alike. -/
theorem simE_of_conflicts {α β : Type} {R : α → β → Prop} {re : Except Fault α}
    {se : Except Exec.Fault β} (h : Sim (fun _ ↦ False) R re se)
    (hr : ∀ e, re = .error e → e.IsConflict) (hs : ∀ e', se = .error e' → specIsConflict e') :
    SimE (fun _ ↦ False) R re se := by
  cases se with
  | ok b => exact h
  | error e' =>
    obtain ⟨e, he⟩ | ⟨_, _, ⟨⟩⟩ := h
    exact .inl ⟨e, he, faultMatch_of_conflict (hr e he) (hs e' rfl)⟩

/-- `MemFacts.put`, its errors related. -/
theorem put_simE (H : MemFacts T) {rm : Mem T} {sm : Exec.Mem} (hm : MemRel rm sm) {c : Nat}
    {v : E} :
    SimE (fun _ ↦ False) (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (rm.put c v) (sm.put c v) :=
  simE_of_conflicts (H.put hm) (fun _ h ↦ Mem.put_error h) fun _ h ↦ Exec.Mem.put_error h

/-- `MemFacts.derefCell`, its errors related. -/
theorem derefCell_simE (H : MemFacts T) {rm : Mem T} {sm : Exec.Mem} (hm : MemRel rm sm)
    {a2 a3 : Nat} :
    SimE (fun _ ↦ False) (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (rm.derefCell a2 a3)
      (specDerefCell sm a2 a3) :=
  simE_of_conflicts (H.derefCell hm) (fun _ h ↦ Mem.derefCell_error h)
    fun _ h ↦ specDerefCell_error h

end

end ProverAsm.Model.Execute
