module

public import ProverAsm.Model.Execute.Hints
import Mathlib.Tactic.SplitIfs

/-!
# The executor's model against the statement: the instructions but `KECCAK`

`runOp_sim`: an instruction of the model (`runOp`, `execute.rs:1216-1390`) against the
statement's (`Exec.runOp`), for `XOR`, `MUL`, `SET`, `DEREF` and `JUMP`. The model reads an
unwritten cell as zero and records it, where the statement fails; past such a read the model
fails or ends bad (`Ends`). Each instruction is split into the pieces the two write alike: the
operands' cells, `MUL`'s back-solve (`backSolve_sim`), the reads and the write (`arithTail_sim`),
`DEREF`'s second cell (`derefA2_sim`) and its write by mode (`derefMode_sim`), which needs the
statement's `link` and cell-mode `DEREF` to commute with `ensure` (`Exec.Mem.link_ensure`,
`specDerefCell_ensure`).

`runOp_frame`: these instructions keep the step count and `next_free`, and only extend the
unwritten reads.
-/

/-! ## The statement's memory: `put` and `ensure` -/

namespace LeanVM.Prover.Exec.Mem

open LeanVM.Parameters

@[expose] public section

/-- A write covers its cell. -/
theorem lt_used_of_put {m m' : Exec.Mem} {c : Nat} {v : E} (h : m.put c v = .ok m') : c < m'.used := by
  rw [Exec.Mem.put_eq] at h
  split at h
  · split_ifs at h; cases h; simp [Exec.Mem.ensure_used]
  · split at h
    · split_ifs at h; cases h; simp [Exec.Mem.ensure_used]
    · cases h; simp [Exec.Mem.ensure_used]
  · cases h; simp [Exec.Mem.setCell_used, Exec.Mem.ensure_used]

/-- `ensure` of a covered cell changes nothing. -/
theorem ensure_of_lt {m : Exec.Mem} {c : Nat} (h : c < m.used) : m.ensure c = m := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  simp only [Exec.Mem.ensure, Exec.Mem.mk.injEq, true_and]
  simp only at h
  omega

/-- A read ignores `ensure`. -/
theorem read_ensure (m : Exec.Mem) (a c : Nat) : (m.ensure a).read c = m.read c := rfl

theorem setCell_ensure (m : Exec.Mem) (d c : Nat) (x : Cell) :
    (m.ensure d).setCell c x = (m.setCell c x).ensure d := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  rfl

theorem join_ensure (m : Exec.Mem) (d c i : Nat) : (m.ensure d).join c i = (m.join c i).ensure d := by
  rw [Exec.Mem.join_eq, Exec.Mem.join_eq, setCell_ensure]
  rfl

theorem merge_ensure (m : Exec.Mem) (d i j : Nat) :
    (m.ensure d).merge i j = (m.merge i j).ensure d := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  rfl

theorem linked0_ensure (m : Exec.Mem) (d a b : Nat) :
    Exec.Mem.linked0 (m.ensure d) a b = (Exec.Mem.linked0 m a b).ensure d := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  simp only [Exec.Mem.linked0, Exec.Mem.ensure, Exec.Mem.mk.injEq, true_and]
  omega

/-- `link` ignores `ensure`: both only raise `used`. -/
theorem link_ensure (m : Exec.Mem) (d a b : Nat) : (m.ensure d).link a b = (m.link a b).ensure d := by
  rw [Exec.Mem.link_eq, Exec.Mem.link_eq]
  simp only [Exec.Mem.clsOf_ensure, Exec.Mem.ensure_members, Exec.Mem.ensure_vals]
  split
  · split_ifs <;> simp [linked0_ensure, merge_ensure, *]
  · simp only [linked0_ensure, join_ensure]
  · simp only [linked0_ensure, join_ensure]
  · rw [← join_ensure, ← join_ensure, linked0_ensure]
    rfl

end

end LeanVM.Prover.Exec.Mem

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Prover in
/-- The statement's cell-mode `DEREF` ignores `ensure`. -/
theorem specDerefCell_ensure (sm : Exec.Mem) (d a2 a3 : Nat) :
    specDerefCell (sm.ensure d) a2 a3 = (specDerefCell sm a2 a3).map (·.ensure d) := by
  unfold specDerefCell
  simp only [Exec.Mem.written, Exec.Mem.peek, Exec.Mem.get_ensure]
  by_cases h1 : (sm.get a2).isSome = true
  · simp only [h1, ↓reduceIte, Exec.Mem.put_ensure]
  · by_cases h2 : (sm.get a3).isSome = true
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Exec.Mem.put_ensure]
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Exec.Mem.link_ensure]
      rfl

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section


/-! ## Runs that end failed or bad -/

section Ends

variable {ε ε' α β γ δ : Type}

/-- The Rust's result fails, or succeeds in a bad state. -/
def Ends (bad : α → Prop) (re : Except ε α) : Prop := (∃ e, re = .error e) ∨ ∃ x, re = .ok x ∧ bad x

theorem ends_pure {bad : α → Prop} {x : α} (h : bad x) : Ends bad (pure x : Except ε α) :=
  .inr ⟨x, rfl, h⟩

theorem ends_error {bad : α → Prop} (e : ε) : Ends bad (.error e : Except ε α) := .inl ⟨e, rfl⟩

theorem ends_bind {bad : α → Prop} {bad' : γ → Prop} {re : Except ε α} {f : α → Except ε γ}
    (h : Ends bad re) (hf : ∀ a, bad a → Ends bad' (f a)) : Ends bad' (re >>= f) := by
  obtain ⟨e, rfl⟩ | ⟨a, rfl, ha⟩ := h
  · exact .inl ⟨e, rfl⟩
  · exact hf a ha

/-- Where the statement fails and the Rust ends failed or bad. -/
theorem sim_of_ends {bad : α → Prop} {R : α → β → Prop} {re : Except ε α} {se : Except ε' β}
    (h : Ends bad re) (hse : ∃ e, se = .error e) : Sim bad R re se := by
  obtain ⟨e, rfl⟩ := hse
  exact h

/-- Bind past related results, a bad state going on bad. -/
theorem simB_bind {bad : α → Prop} {bad' : γ → Prop} {R : α → β → Prop} {S : γ → δ → Prop}
    {re : Except ε α} {se : Except ε' β} {f : α → Except ε γ} {f' : β → Except ε' δ}
    (h : Sim bad R re se) (hf : ∀ a b, R a b → Sim bad' S (f a) (f' b))
    (hb : ∀ a, bad a → Ends bad' (f a)) : Sim bad' S (re >>= f) (se >>= f') := by
  cases se with
  | error e =>
    exact ends_bind (bad := bad) h hb
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact hf a b hab

/-- The statement's result mapped. -/
theorem sim_map_right {bad : α → Prop} {R : α → β → Prop} {S : α → γ → Prop} {re : Except ε α}
    {se : Except ε' β} {g : β → γ} (h : Sim bad R re se) (hg : ∀ a b, R a b → S a (g b)) :
    Sim bad S re (se >>= fun b ↦ pure (g b)) := by
  cases se with
  | error e => exact h
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact ⟨a, rfl, hg a b hab⟩

/-- The Rust's result mapped. -/
theorem sim_map_left {bad : α → Prop} {bad' : γ → Prop} {R : α → β → Prop} {S : γ → β → Prop}
    {re : Except ε α} {se : Except ε' β} {f : α → γ} (h : Sim bad R re se)
    (hf : ∀ a b, R a b → S (f a) b) (hb : ∀ a, bad a → bad' (f a)) :
    Sim bad' S (re >>= fun a ↦ pure (f a)) se := by
  cases se with
  | error e =>
    obtain ⟨e', rfl⟩ | ⟨a, rfl, ha⟩ := h
    · exact .inl ⟨e', rfl⟩
    · exact .inr ⟨f a, rfl, hb a ha⟩
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact ⟨f a, rfl, hf a b hab⟩

end Ends

variable {T : Type} {names : Array String} {C : Exec.Ctx} {m : Mem T} {r : Run} {s : Exec.St}

/-- The model's statement-faithful steps fail where the statement fails. -/
theorem error_of_sim {ε ε' α β : Type} {R : α → β → Prop} {re : Except ε α} {e : ε'}
    (h : Sim (fun _ ↦ False) R re (.error e)) : ∃ e, re = .error e := by
  obtain h | ⟨_, _, ⟨⟩⟩ := h
  exact h

/-! ## Past a bad read -/

/-- A success goes on. -/
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a : Except ε α) >>= f = f a := rfl

/-- A bind fails where each continuation of a success fails. -/
theorem error_bind {ε α β : Type} {re : Except ε α} {f : α → Except ε β}
    (h : ∀ a, ∃ e, f a = .error e) : ∃ e, re >>= f = .error e := by
  cases re with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact h a

theorem ends_any {ε α : Type} (re : Except ε α) : Ends (fun _ ↦ True) re := by
  cases re with
  | error e => exact .inl ⟨e, rfl⟩
  | ok x => exact .inr ⟨x, rfl, trivial⟩

theorem ends_gLogOr [GPowTable T] {x : K} {b : Nat} {f : Fault} (h : m.Bad) :
    Ends (fun y ↦ Mem.Bad y.2) (m.gLogOr x b f) := by
  unfold Mem.gLogOr Mem.gLogBelow
  generalize GPowTable.logBelow m.g x b = p
  obtain ⟨k, t⟩ := p
  cases k
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl, h⟩

theorem ends_put {c : Nat} {v : E} (h : m.Bad) : Ends Mem.Bad (m.put c v) := by
  cases hp : m.put c v with
  | error e => exact .inl ⟨e, rfl⟩
  | ok m' => exact .inr ⟨m', rfl, Mem.bad_put h hp⟩

theorem ends_putCounted {c : Nat} {v : E} (h : m.Bad) :
    Ends (fun x ↦ Mem.Bad x.2) (m.putCounted c v) :=
  ends_bind (ends_put h) fun _ h' ↦ ends_pure (Mem.bad_bump h')

/-! ## `XOR` and `MUL` -/

/-- The reads and the write of `XOR` and `MUL` in the model (`execute.rs:1248-1252`): a read of an
unwritten cell reads zero and is recorded. -/
def arithTail (isXor : Bool) (m : Mem T) (aa ab ac : Nat) (r' : Run) :
    Except Fault (Mem T × Run) := do
  let (va, _, m) := m.read aa
  let (vb, _, m) := m.read ab
  let (_, m) ← m.putCounted ac (if isXor then va + vb else va * vb)
  pure (m, r')

/-- The reads and the write of `XOR` and `MUL` in the statement. -/
def specArithTail (isXor : Bool) (sm : Exec.Mem) (ca cb cc : Nat) : Except Exec.Fault Exec.Mem := do
  let x ← sm.read ca
  let y ← sm.read cb
  let p ← sm.put cc (if isXor then x + y else x * y)
  pure ((p.ensure ca).ensure cb)

/-- `MUL`'s back-solve in the model (`execute.rs:1232-1244`). -/
def backSolve (m : Mem T) (aa ab ac : Nat) : Except Fault (Mem T) :=
  if m.isWritten ac then
    if m.isWritten aa != m.isWritten ab then do
      let vk := m.word (if m.isWritten aa then aa else ab)
      if vk = 0 then throw .backSolveThroughZero
      m.put (if m.isWritten aa then ab else aa) (m.word ac * vk⁻¹)
    else pure m
  else pure m

/-- `MUL`'s back-solve in the statement. -/
def specBackSolve (m : Exec.Mem) (ca cb cc : Nat) : Except Exec.Fault Exec.Mem :=
  if m.written cc && m.written ca != m.written cb then do
    let (known, unknown) := if m.written ca then (ca, cb) else (cb, ca)
    let vk := m.peek known
    if vk = 0 then throw .backSolveThroughZero
    m.put unknown (m.peek cc * vk⁻¹)
  else pure m

/-- The reads and the write of `XOR` and `MUL`: the statement reads both operands, then writes
the result; the model reads (a read of an unwritten cell going bad), then writes and counts. -/
theorem arithTail_sim (H : MemFacts T) (isXor : Bool) {m : Mem T} {sm : Exec.Mem}
    (hm : MemRel m sm) (aa ab ac : Nat) (r' : Run) :
    Sim (fun x ↦ Mem.Bad x.1) (fun x sm' ↦ MemRel x.1 sm' ∧ x.1.g = m.g ∧ x.2 = r')
      (arithTail isXor m aa ab ac r') (specArithTail isXor sm aa ab ac) := by
  unfold arithTail specArithTail
  obtain ⟨hg1, h1⟩ := H.read hm (c := aa)
  generalize hA : m.read aa = A at hg1 h1
  obtain ⟨va, n1, m1⟩ := A
  dsimp only at hg1 h1 ⊢
  cases hsa : sm.read aa with
  | error e =>
    rw [hsa] at h1
    refine sim_of_ends ?_ ⟨e, rfl⟩
    exact ends_bind (ends_putCounted (Mem.bad_read h1)) fun _ h ↦ ends_pure h
  | ok x =>
    rw [hsa] at h1
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨hg2, h2⟩ := H.read h1 (c := ab)
    generalize hB : m1.read ab = B at hg2 h2
    obtain ⟨vb, n2, m2⟩ := B
    dsimp only at hg2 h2 ⊢
    rw [Exec.Mem.read_ensure] at h2
    cases hsb : sm.read ab with
    | error e =>
      rw [hsb] at h2
      exact sim_of_ends (ends_bind (ends_putCounted h2) fun _ h ↦ ends_pure h) ⟨e, rfl⟩
    | ok y =>
      rw [hsb] at h2
      obtain ⟨rfl, h2⟩ := h2
      simp only [ok_bind]
      have hp := H.put h2 (c := ac) (v := if isXor then va + vb else va * vb)
      rw [Exec.Mem.put_ensure, Exec.Mem.put_ensure] at hp
      unfold Mem.putCounted
      show Sim _ _ _ (sm.put ac (if isXor then va + vb else va * vb) >>= fun p ↦
        pure ((p.ensure aa).ensure ab))
      cases hP : sm.put ac (if isXor then va + vb else va * vb) with
      | error e =>
        rw [hP] at hp
        obtain ⟨e', he'⟩ := error_of_sim hp
        rw [he']
        exact sim_of_ends (.inl ⟨e', rfl⟩) ⟨e, rfl⟩
      | ok P =>
        rw [hP] at hp
        obtain ⟨m3, hm3, hR, hg3⟩ := hp
        rw [hm3]
        obtain ⟨hb, hgb⟩ := H.bump hR (c := ac)
        refine ⟨((m3.bump ac).2, r'), rfl, ?_, by rw [hgb, hg3, hg2, hg1], rfl⟩
        rwa [Exec.Mem.ensure_ensure ((P.ensure aa)) ab ac, Exec.Mem.ensure_ensure P aa ac,
          Exec.Mem.ensure_of_lt (Exec.Mem.lt_used_of_put hP)] at hb

/-- A bind after a branch is the branches' binds. -/
theorem ite_bind {ε α β : Type} (c : Prop) [Decidable c] (x y : Except ε α) (k : α → Except ε β) :
    (if c then x else y) >>= k = if c then x >>= k else y >>= k := by
  split <;> rfl

/-- A failure ends the bind. -/
theorem throw_bind {ε α β : Type} (e : ε) (k : α → Except ε β) :
    (throw e : Except ε α) >>= k = throw e := rfl

/-- `MUL`'s back-solve: the same write. -/
theorem backSolve_sim (H : MemFacts T) {m : Mem T} {sm : Exec.Mem} (hm : MemRel m sm)
    (aa ab ac : Nat) :
    Sim' (fun m' sm' ↦ MemRel m' sm' ∧ m'.g = m.g) (backSolve m aa ab ac)
      (specBackSolve sm aa ab ac) := by
  unfold backSolve specBackSolve
  simp only [H.isWritten hm, H.word hm]
  by_cases hc : sm.written ac = true
  · by_cases hd : (sm.written aa != sm.written ab) = true
    · simp only [hc, hd, Bool.and_self, ↓reduceIte]
      cases ha : sm.written aa
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact sim_throw _ _
        · exact H.put hm
      · simp only [↓reduceIte]
        split_ifs
        · exact sim_throw _ _
        · exact H.put hm
    · simp only [hc, hd, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      exact sim_pure ⟨hm, rfl⟩
  · simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact sim_pure ⟨hm, rfl⟩

/-- `XOR` and `MUL` in the model: the operands' cells, the back-solve of a `MUL`, the reads and the
write. -/
theorem runArith_eq (isXor : Bool) (m : Mem T) (r : Run) (a b c : Nat) :
    runArith isXor m r a b c = (do
      let aa ← cellAt r.fp a
      let ab ← cellAt r.fp b
      let ac ← cellAt r.fp c
      let m ← if isXor then pure m else backSolve m aa ab ac
      arithTail isXor m aa ab ac { r with pc := r.pc + 1 }) := by
  cases isXor
  · simp only [runArith, backSolve, arithTail, Bool.not_false, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, bind_assoc, pure_bind, ite_bind]
  · rfl

/-- `XOR` in the statement. -/
theorem specXor_eq (C : Exec.Ctx) (s : Exec.St) (a b c : Nat) : Exec.runOp C s (.xor a b c) = (do
    let ca ← Exec.cellAt s.fp a
    let cb ← Exec.cellAt s.fp b
    let cc ← Exec.cellAt s.fp c
    let sm ← pure s.mem >>= fun m ↦ specArithTail true m ca cb cc
    pure { s with mem := sm, pc := s.pc + 1 }) := by
  simp only [Exec.runOp, Exec.St.withMem, specArithTail, bind_assoc, pure_bind, ↓reduceIte]

/-- `MUL` in the statement. -/
theorem specMul_eq (C : Exec.Ctx) (s : Exec.St) (a b c : Nat) : Exec.runOp C s (.mul a b c) = (do
    let ca ← Exec.cellAt s.fp a
    let cb ← Exec.cellAt s.fp b
    let cc ← Exec.cellAt s.fp c
    let sm ← specBackSolve s.mem ca cb cc >>= fun m ↦ specArithTail false m ca cb cc
    pure { s with mem := sm, pc := s.pc + 1 }) := by
  simp only [Exec.runOp, Exec.St.withMem, specBackSolve, specArithTail, bind_assoc, pure_bind,
    ite_bind, throw_bind, Bool.false_eq_true, ↓reduceIte]

variable [GPowTable T] [LawfulGPowTable T]

/-- `XOR` and `MUL`, from the operands' cells, the back-solve (`bs` in the model, `bs'` in the
statement) related. -/
theorem arith_sim (H : MemFacts T) (isXor : Bool) (hs : StRelG names C m r s) (a b c : Nat)
    (bs : Mem T → Nat → Nat → Nat → Except Fault (Mem T))
    (bs' : Exec.Mem → Nat → Nat → Nat → Except Exec.Fault Exec.Mem)
    (hbs : ∀ aa ab ac, Sim' (fun m' sm' ↦ MemRel m' sm' ∧ m'.g = m.g) (bs m aa ab ac)
      (bs' s.mem aa ab ac)) :
    Sim (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2 s')
      (do
        let aa ← cellAt r.fp a
        let ab ← cellAt r.fp b
        let ac ← cellAt r.fp c
        let m ← bs m aa ab ac
        arithTail isXor m aa ab ac { r with pc := r.pc + 1 })
      (do
        let ca ← Exec.cellAt s.fp a
        let cb ← Exec.cellAt s.fp b
        let cc ← Exec.cellAt s.fp c
        let sm ← bs' s.mem ca cb cc >>= fun m ↦ specArithTail isXor m ca cb cc
        pure { s with mem := sm, pc := s.pc + 1 }) := by
  refine simB_bind (cellAt_sim hs.1.fp a) ?_ (fun _ h ↦ h.elim)
  rintro aa _ ⟨rfl, -⟩
  refine simB_bind (cellAt_sim hs.1.fp b) ?_ (fun _ h ↦ h.elim)
  rintro ab _ ⟨rfl, -⟩
  refine simB_bind (cellAt_sim hs.1.fp c) ?_ (fun _ h ↦ h.elim)
  rintro ac _ ⟨rfl, -⟩
  rw [bind_assoc]
  refine simB_bind (hbs aa ab ac) ?_ (fun _ h ↦ h.elim)
  rintro m1 sm1 ⟨h1, hg1⟩
  refine sim_map_right (arithTail_sim H isXor h1 aa ab ac _) ?_
  rintro ⟨m2, r2⟩ sm2 ⟨h2, hg2, rfl⟩
  exact ⟨⟨h2, hs.1.dl, congrArg (· + 1) hs.1.pc, hs.1.fp, hs.1.nextFree, hs.1.steps, hs.1.streams,
    hs.1.fpLt, hs.1.nextFreeLe⟩, hg2 ▸ hg1 ▸ hs.2⟩

/-- `dlogBelow` finds a logarithm below its bound. -/
theorem dlogBelow_lt {x : K} {b k : Nat} (h : dlogBelow x b = some k) : k < b :=
  List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- The logarithms below any bound up to `maxIndex` agree, and lie below it. -/
theorem gLogOr_simB (hg : GInj) (h : StRelG names C m r s) {b b' : Nat} (hbb : b = b')
    (hb : b ≤ maxIndex) (x : K) (f : Fault) (f' : Exec.Fault) :
    Sim' (fun (a : Nat × Mem T) (c : Nat × Exec.St) ↦ a.1 = c.1 ∧ a.1 < b ∧ StRelG names C a.2 r c.2)
      (m.gLogOr x b f) (s.logOr x b' f') := by
  subst hbb
  have e1 : (m.gLogBelow x b).1 = dlogBelow x b := Mem.gLogBelow_fst h.2 hb
  have e : (m.gLogBelow x b).1 = (s.log x b).1 := by rw [e1, St.log_fst hg h.1.dl hb]
  have hr : StRelG names C (m.gLogBelow x b).2 r (s.log x b).2 := by
    rw [Mem.gLogBelow_snd, St.log_snd]
    exact h.setTables (Dlog.good_log h.1.dl hb) (LawfulGPowTable.inv_logBelow h.2 hb)
  unfold Mem.gLogOr Exec.St.logOr
  revert e e1 hr
  generalize m.gLogBelow x b = p
  generalize s.log x b = q
  obtain ⟨k, m'⟩ := p
  obtain ⟨k', s'⟩ := q
  rintro e1 (rfl : k = k') hr
  cases k
  · exact sim_throw _ _
  · exact sim_pure ⟨rfl, dlogBelow_lt e1.symm, hr⟩

omit [GPowTable T] [LawfulGPowTable T] in
/-- A counted write: the statement's write, its cell covered. -/
theorem putCounted_sim (H : MemFacts T) {m : Mem T} {sm : Exec.Mem} (hm : MemRel m sm) (c : Nat)
    (v : E) :
    Sim' (fun x sm' ↦ MemRel x.2 sm' ∧ x.2.g = m.g) (m.putCounted c v) (sm.put c v) := by
  have hp := H.put hm (c := c) (v := v)
  unfold Mem.putCounted
  cases hP : sm.put c v with
  | error e =>
    rw [hP] at hp
    obtain ⟨e', he'⟩ := error_of_sim hp
    rw [he']
    exact .inl ⟨e', rfl⟩
  | ok P =>
    rw [hP] at hp
    obtain ⟨m', hm', hR, hg⟩ := hp
    rw [hm']
    obtain ⟨hb, hgb⟩ := H.bump hR (c := c)
    rw [Exec.Mem.ensure_of_lt (Exec.Mem.lt_used_of_put hP)] at hb
    exact ⟨_, rfl, hb, hgb.trans hg⟩

/-! ## `DEREF` -/

/-- `DEREF`'s second cell in the model (`execute.rs:1283-1290`): `b + o2` when the pointer is
`g^b` with `b + o2 < MAX_CELLS`, else the product's logarithm. -/
def derefA2 (m : Mem T) (p : E) (pAddr : K) (o2 : Nat) : Except Fault (Nat × Mem T) :=
  match m.gLogBelow pAddr maxCells with
  | (some b, m) =>
    if b + o2 < maxCells then pure (b + o2, m) else m.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p)
  | (none, m) => m.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p)

/-- `DEREF`'s write by mode in the model (`execute.rs:1292-1300`). -/
def derefMode (m : Mem T) (r : Run) (a2 a3 : Nat) : DerefMode → Except Fault (Mem T)
  | .cell => m.derefCell a2 a3
  | .pc => let m := m.gNote (r.pc + 2); m.put a2 (ofK (m.gPow (r.pc + 2)))
  | .fp => let m := m.gNote r.fp; m.put a2 (ofK (m.gPow r.fp))

/-- `DEREF`'s write by mode in the statement. -/
def specDerefMode (m : Exec.Mem) (pc fp a2 a3 : Nat) : DerefMode → Except Exec.Fault Exec.Mem
  | .cell => specDerefCell m a2 a3
  | .pc => m.put a2 (ofK (g ^ (pc + 2)))
  | .fp => m.put a2 (ofK (g ^ fp))

omit [LawfulGPowTable T] in
/-- `DEREF` in `runOp`. -/
theorem runOp_deref (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) : runOp plan ks m r (.deref o1 o2 o3 mode) = (do
      let a1 ← cellAt r.fp o1
      let (p, _, m) := m.read a1
      let some pAddr := asBase p | throw (.wildPointer p)
      let (a2, m) ← derefA2 m p pAddr o2
      let a3 ← cellAt r.fp o3
      let m ← derefMode m r a2 a3 mode
      let (_, m) := m.bump a2
      let (_, m) := m.bump a3
      pure (m, { r with pc := r.pc + 1 }, ks)) := by
  cases mode <;>
  · simp only [runOp, derefMode, derefA2]
    congr 1; funext a1
    split
    · rename_i heq
      simp only [heq]
      split
      · rename_i heq'
        simp only [heq']
        split <;> simp only [pure_bind]
      · rename_i heq'
        simp only [heq']
    · rename_i hn
      cases h : asBase (m.read a1).1 with
      | none => rfl
      | some q => exact (hn q h).elim

/-- `DEREF` in the statement. -/
theorem specDeref_eq (C : Exec.Ctx) (s : Exec.St) (o1 o2 o3 : Nat) (mode : DerefMode) :
    Exec.runOp C s (.deref o1 o2 o3 mode) = (do
      let a1 ← Exec.cellAt s.fp o1
      let p ← s.mem.read a1
      if ¬ IsInK p then throw (.wildPointer p)
      let (a2, s) ← s.derefCell (p.limb 0) o2 (.wildPointer p)
      let a3 ← Exec.cellAt s.fp o3
      let sm ← specDerefMode s.mem s.pc s.fp a2 a3 mode
      pure { s with mem := ((sm.ensure a1).ensure a2).ensure a3, pc := s.pc + 1 }) := by
  cases mode <;>
    simp only [Exec.runOp, Exec.St.withMem, specDerefMode, specDerefCell, bind_assoc, pure_bind,
      ite_bind, throw_bind]


/-! ### `DEREF`'s pieces against the statement's -/

/-- A model state that differs from `m` in its table alone, the table good. -/
def TabM (m : Mem T) (m' : Mem T) (Inv : T → Prop) : Prop := ∃ t, m' = { m with g := t } ∧ Inv t

/-- A statement state that differs from `s` in its table alone, the table good. -/
def TabS (s s' : Exec.St) : Prop := ∃ d, s' = { s with dl := d } ∧ Dlog.Good d

/-- A Rust result related to the statement's after a result: its relation. -/
theorem sim_of_map {ε ε' α β γ : Type} {R : α → γ → Prop} {re : Except ε α} {se : Except ε' β}
    {f : β → γ} (h : Sim' R re (se.map f)) : Sim' (fun a b ↦ R a (f b)) re se := by
  cases se with
  | error e => exact h
  | ok b => exact h

/-- The logarithms below any bound up to `maxIndex` agree; the states change their tables alone. -/
theorem gLogOr_simT (hg : GInj) {m : Mem T} {s : Exec.St} (hi : LawfulGPowTable.Inv m.g)
    (hd : Dlog.Good s.dl) {b b' : Nat} (hbb : b = b') (hb : b ≤ maxIndex) (x : K) (f : Fault)
    (f' : Exec.Fault) :
    Sim' (fun (a : Nat × Mem T) (c : Nat × Exec.St) ↦
        a.1 = c.1 ∧ TabM m a.2 LawfulGPowTable.Inv ∧ TabS s c.2)
      (m.gLogOr x b f) (s.logOr x b' f') := by
  subst hbb
  have e : (m.gLogBelow x b).1 = (s.log x b).1 := by
    rw [Mem.gLogBelow_fst hi hb, St.log_fst hg hd hb]
  have hm : TabM m (m.gLogBelow x b).2 LawfulGPowTable.Inv :=
    ⟨_, Mem.gLogBelow_snd m x b, LawfulGPowTable.inv_logBelow hi hb⟩
  have hs : TabS s (s.log x b).2 := ⟨_, St.log_snd, Dlog.good_log hd hb⟩
  unfold Mem.gLogOr Exec.St.logOr
  revert e hm hs
  generalize m.gLogBelow x b = p
  generalize s.log x b = q
  obtain ⟨k, m'⟩ := p
  obtain ⟨k', s'⟩ := q
  rintro (rfl : k = k') hm hs
  cases k
  · exact sim_throw _ _
  · exact sim_pure ⟨rfl, hm, hs⟩

/-- `DEREF`'s second cell: the statement's `St.derefCell`. -/
theorem derefA2_sim (hg : GInj) {m : Mem T} {s : Exec.St} (hi : LawfulGPowTable.Inv m.g)
    (hd : Dlog.Good s.dl) (p : E) (pAddr : K) (o2 : Nat) (f' : Exec.Fault) :
    Sim' (fun (a : Nat × Mem T) (c : Nat × Exec.St) ↦
        a.1 = c.1 ∧ TabM m a.2 LawfulGPowTable.Inv ∧ TabS s c.2)
      (derefA2 m p pAddr o2) (s.derefCell pAddr o2 f') := by
  have e : (m.gLogBelow pAddr maxCells).1 = (s.log pAddr Exec.maxCells).1 := by
    rw [Mem.gLogBelow_fst hi maxCells_le_maxIndex, St.log_fst hg hd exec_maxCells_le]
    rfl
  have hm : TabM m (m.gLogBelow pAddr maxCells).2 LawfulGPowTable.Inv :=
    ⟨_, Mem.gLogBelow_snd m pAddr maxCells, LawfulGPowTable.inv_logBelow hi maxCells_le_maxIndex⟩
  have hs : TabS s (s.log pAddr Exec.maxCells).2 :=
    ⟨_, St.log_snd, Dlog.good_log hd exec_maxCells_le⟩
  unfold derefA2 Exec.St.derefCell
  revert e hm hs
  generalize m.gLogBelow pAddr maxCells = P
  generalize s.log pAddr Exec.maxCells = Q
  obtain ⟨k, m1⟩ := P
  obtain ⟨k', s1⟩ := Q
  rintro (rfl : k = k') ⟨t1, rfl, ht1⟩ ⟨d1, rfl, hd1⟩
  -- A further logarithm keeps the tables' relation to `m` and `s`.
  have later : ∀ {m' : Mem T} {s' : Exec.St}, TabM m m' LawfulGPowTable.Inv → TabS s s' →
      Sim' (fun (a : Nat × Mem T) (c : Nat × Exec.St) ↦
          a.1 = c.1 ∧ TabM m a.2 LawfulGPowTable.Inv ∧ TabS s c.2)
        (m'.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p))
        (s'.logOr (pAddr * g ^ o2) Exec.maxCells f') := by
    rintro m' s' ⟨t, rfl, ht⟩ ⟨d, rfl, hd'⟩
    refine (gLogOr_simT hg ht hd' rfl maxCells_le_maxIndex _ _ _).mono (fun _ h ↦ h) ?_
    rintro a c ⟨h1, ⟨t', h2, ht'⟩, ⟨d', h3, hd''⟩⟩
    exact ⟨h1, ⟨t', h2, ht'⟩, ⟨d', h3, hd''⟩⟩
  cases k with
  | none => exact later ⟨t1, rfl, ht1⟩ ⟨s.dl, rfl, hd⟩
  | some bb =>
    dsimp only
    by_cases hlt : bb + o2 < maxCells
    · simp only [hlt, show bb + o2 < Exec.maxCells from hlt, ↓reduceIte]
      exact sim_pure ⟨rfl, ⟨t1, rfl, ht1⟩, ⟨d1, rfl, hd1⟩⟩
    · simp only [hlt, show ¬bb + o2 < Exec.maxCells from hlt, ↓reduceIte]
      exact later ⟨t1, rfl, ht1⟩ ⟨d1, rfl, hd1⟩

/-- `DEREF`'s write by mode: the statement's, on a memory the model's read of `a1` covered. -/
theorem derefMode_sim (H : MemFacts T) {M : Mem T} {sm : Exec.Mem} {a1 : Nat}
    (hM : MemRel M (sm.ensure a1)) (hi : LawfulGPowTable.Inv M.g) (r : Run) {pc fp : Nat}
    (hpc' : r.pc = pc) (hfp' : r.fp = fp) (hpc : r.pc + 2 < maxIndex) (hfp : r.fp < maxIndex)
    (a2 a3 : Nat) (mode : DerefMode) :
    Sim' (fun M' X ↦ MemRel M' (X.ensure a1) ∧ LawfulGPowTable.Inv M'.g)
      (derefMode M r a2 a3 mode) (specDerefMode sm pc fp a2 a3 mode) := by
  subst hpc' hfp'
  cases mode with
  | cell =>
    have h := H.derefCell hM (a2 := a2) (a3 := a3)
    rw [specDerefCell_ensure] at h
    exact (sim_of_map h).mono (fun _ h ↦ h) fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, h2 ▸ hi⟩
  | pc =>
    have hpow : (M.gNote (r.pc + 2)).gPow (r.pc + 2) = g ^ (r.pc + 2) :=
      LawfulGPowTable.pow_note hi hpc
    have h := H.put (hM.setG (GPowTable.note M.g (r.pc + 2))) (c := a2) (v := ofK (g ^ (r.pc + 2)))
    rw [Exec.Mem.put_ensure] at h
    simp only [derefMode, specDerefMode, hpow]
    exact (sim_of_map h).mono (fun _ h ↦ h) fun _ _ ⟨h1, h2⟩ ↦
      ⟨h1, h2 ▸ LawfulGPowTable.inv_note hi hpc⟩
  | fp =>
    have hpow : (M.gNote r.fp).gPow r.fp = g ^ r.fp := LawfulGPowTable.pow_note hi hfp
    have h := H.put (hM.setG (GPowTable.note M.g r.fp)) (c := a2) (v := ofK (g ^ r.fp))
    rw [Exec.Mem.put_ensure] at h
    simp only [derefMode, specDerefMode, hpow]
    exact (sim_of_map h).mono (fun _ h ↦ h) fun _ _ ⟨h1, h2⟩ ↦
      ⟨h1, h2 ▸ LawfulGPowTable.inv_note hi hfp⟩

/-! ### Past a bad read -/

omit [LawfulGPowTable T] in
theorem ends_derefA2 {p : E} {pAddr : K} {o2 : Nat} (h : m.Bad) :
    Ends (fun x ↦ Mem.Bad x.2) (derefA2 m p pAddr o2) := by
  unfold derefA2 Mem.gLogBelow
  generalize GPowTable.logBelow m.g pAddr maxCells = q
  obtain ⟨k, t⟩ := q
  cases k with
  | none => exact ends_gLogOr h
  | some bb =>
    dsimp only
    split
    · exact ends_pure h
    · exact ends_gLogOr h

omit [GPowTable T] [LawfulGPowTable T] in
theorem reads_link (a b : Nat) : (m.link a b).unwrittenReads = m.unwrittenReads := by
  unfold Mem.link Mem.linkTo
  dsimp only
  split <;> split <;> simp

omit [LawfulGPowTable T] in
theorem ends_derefMode {a2 a3 : Nat} {mode : DerefMode} (h : m.Bad) :
    Ends Mem.Bad (derefMode m r a2 a3 mode) := by
  cases mode with
  | cell =>
    simp only [derefMode, Mem.derefCell]
    split
    · exact ends_put h
    · split
      · exact ends_put h
      · exact ends_pure (by unfold Mem.Bad; rw [reads_link]; exact h)
  | pc => dsimp only [derefMode]; exact ends_put (m := m.gNote (r.pc + 2)) h
  | fp => dsimp only [derefMode]; exact ends_put (m := m.gNote r.fp) h

omit [LawfulGPowTable T] in
/-- `XOR` in `runOp`. -/
theorem runOp_xor (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (a b c : Nat) :
    runOp plan ks m r (.xor a b c) = runArith true m r a b c >>= fun x ↦ pure (x.1, x.2, ks) :=
  rfl

omit [LawfulGPowTable T] in
/-- `MUL` in `runOp`. -/
theorem runOp_mul (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (a b c : Nat) :
    runOp plan ks m r (.mul a b c) = runArith false m r a b c >>= fun x ↦ pure (x.1, x.2, ks) :=
  rfl

theorem runOp_sim (hg : GInj) (H : MemFacts T) {plan : Plan} {ks : Array KeccakState} {op : Op}
    {op' : Exec.Op} (hsz : plan.prog.size = C.ops.size) (hsize : plan.prog.size ≤ maxIndex)
    (hpc : r.pc + 2 < maxIndex) (hop : OpRel op op') (hk : ∀ mo tail b8 cap out x flags,
      op ≠ .keccak mo tail b8 cap out x flags) (hs : StRelG names C m r s) :
    Sim (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2.1 s' ∧ x.2.2 = ks)
      (runOp plan ks m r op) (Exec.runOp C s op') := by
  cases hop with
  | xor a b c =>
    rw [runOp_xor, runArith_eq, specXor_eq]
    exact sim_map_left (arith_sim H true hs a b c
      (fun m aa ab ac ↦ if true then pure m else backSolve m aa ab ac) (fun sm _ _ _ ↦ pure sm)
      (fun _ _ _ ↦ sim_pure ⟨hs.1.mem, rfl⟩)) (fun _ _ h ↦ ⟨h, rfl⟩) fun _ h ↦ h
  | mul a b c =>
    rw [runOp_mul, runArith_eq, specMul_eq]
    exact sim_map_left (arith_sim H false hs a b c
      (fun m aa ab ac ↦ if false then pure m else backSolve m aa ab ac) specBackSolve
      (fun aa ab ac ↦ backSolve_sim H hs.1.mem aa ab ac)) (fun _ _ h ↦ ⟨h, rfl⟩) fun _ h ↦ h
  | set o k =>
    have e : runOp plan ks m r (.set o k) = cellAt r.fp o >>= fun c ↦ m.putCounted c k >>= fun x ↦
        pure (x.2, { r with pc := r.pc + 1 }, ks) := rfl
    rw [e]
    simp only [Exec.runOp, Exec.St.withMem, bind_assoc, pure_bind]
    refine simB_bind (cellAt_sim hs.1.fp o) ?_ (fun _ h ↦ h.elim)
    rintro c _ ⟨rfl, -⟩
    refine simB_bind (putCounted_sim H hs.1.mem c k) ?_ (fun _ h ↦ h.elim)
    rintro ⟨_, m'⟩ sm' ⟨h', hg'⟩
    exact sim_pure ⟨⟨⟨h', hs.1.dl, congrArg (· + 1) hs.1.pc, hs.1.fp, hs.1.nextFree, hs.1.steps,
      hs.1.streams, hs.1.fpLt, hs.1.nextFreeLe⟩, hg' ▸ hs.2⟩, rfl⟩ |>.mono (fun _ h ↦ h.elim)
      fun _ _ h ↦ h
  | deref o1 o2 o3 mode =>
    rw [runOp_deref, specDeref_eq]
    refine simB_bind (cellAt_sim hs.1.fp o1) ?_ (fun _ h ↦ h.elim)
    rintro a1 _ ⟨rfl, -⟩
    obtain ⟨g1, h1⟩ := H.read hs.1.mem (c := a1)
    generalize m.read a1 = A at g1 h1 ⊢
    obtain ⟨p, _, m1⟩ := A
    dsimp only at g1 h1 ⊢
    have hi1 : LawfulGPowTable.Inv m1.g := g1 ▸ hs.2
    cases hsa : s.mem.read a1 with
    | error e =>
      rw [hsa] at h1
      refine sim_of_ends ?_ ⟨e, rfl⟩
      cases asBase p with
      | none => exact .inl ⟨_, rfl⟩
      | some pAddr =>
        exact ends_bind (ends_derefA2 h1) fun x hx ↦ ends_bind (ends_any _) fun a3 _ ↦
          ends_bind (ends_derefMode hx) fun M hM ↦ ends_pure (Mem.bad_bump (Mem.bad_bump hM))
    | ok x =>
      rw [hsa] at h1
      obtain ⟨rfl, h1⟩ := h1
      simp only [ok_bind]
      by_cases hk : IsInK p
      · have hb : asBase p = some (p.limb 0) := by
          unfold asBase
          split
          · rfl
          · next h => exact absurd hk h
        rw [hb]
        simp only [hk, not_true_eq_false, ↓reduceIte]
        refine simB_bind (derefA2_sim hg hi1 hs.1.dl p (p.limb 0) o2 _) ?_ (fun _ h ↦ h.elim)
        rintro ⟨a2, M⟩ ⟨a2', s2⟩ ⟨(rfl : a2 = a2'), ⟨t, rfl, ht⟩, ⟨d, rfl, hd⟩⟩
        refine simB_bind (cellAt_sim hs.1.fp o3) ?_ (fun _ h ↦ h.elim)
        rintro a3 _ ⟨rfl, -⟩
        refine simB_bind (derefMode_sim H (h1.setG t) ht r hs.1.pc hs.1.fp hpc
          (by rw [hs.1.fp]; exact Nat.lt_of_lt_of_le hs.1.fpLt maxCells_le_maxIndex) a2 a3 mode) ?_
          (fun _ h ↦ h.elim)
        rintro M' X ⟨hM', hi'⟩
        obtain ⟨hb2, gb2⟩ := H.bump hM' (c := a2)
        obtain ⟨hb3, gb3⟩ := H.bump hb2 (c := a3)
        exact ⟨_, rfl, ⟨⟨hb3, hd, congrArg (· + 1) hs.1.pc, hs.1.fp, hs.1.nextFree, hs.1.steps,
          hs.1.streams, hs.1.fpLt, hs.1.nextFreeLe⟩, gb3 ▸ gb2 ▸ hi'⟩, rfl⟩
      · have hb : asBase p = none := by
          unfold asBase
          split
          · next h => exact absurd h hk
          · rfl
        rw [hb]
        simp only [hk, not_false_eq_true, ↓reduceIte]
        exact .inl ⟨_, rfl⟩
  | jump c d f =>
    simp only [runOp, Exec.runOp, Exec.St.withMem, pure_bind]
    refine simB_bind (cellAt_sim hs.1.fp c) ?_ (fun _ h ↦ h.elim)
    rintro ac _ ⟨rfl, -⟩
    refine simB_bind (cellAt_sim hs.1.fp d) ?_ (fun _ h ↦ h.elim)
    rintro ad _ ⟨rfl, -⟩
    refine simB_bind (cellAt_sim hs.1.fp f) ?_ (fun _ h ↦ h.elim)
    rintro af _ ⟨rfl, -⟩
    -- The three reads: past an unwritten one, the model goes on bad.
    have tail_bad : ∀ M : Mem T, M.Bad → ∀ vc vd vf : E, Ends (fun x ↦ Mem.Bad x.1)
        (do
          let c ← inK vc
          let d ← inK vd
          let f ← inK vf
          if c ≠ 0 then do
            let x ← M.gLogOr d plan.prog.size (Fault.notAGPower d)
            let y ← x.2.gLogOr f maxCells (Fault.notAGPower f)
            pure (y.2, { r with pc := x.1, fp := y.1 }, ks)
          else pure (M, { r with pc := r.pc + 1 }, ks)) := by
      intro M hM vc vd vf
      refine ends_bind (ends_any _) fun c _ ↦ ends_bind (ends_any _) fun d _ ↦
        ends_bind (ends_any _) fun f _ ↦ ?_
      split
      · exact ends_bind (ends_gLogOr hM) fun x hx ↦ ends_bind (ends_gLogOr hx) fun y hy ↦ ends_pure hy
      · exact ends_pure hM
    obtain ⟨g1, h1⟩ := H.read hs.1.mem (c := ac)
    generalize m.read ac = A at g1 h1 ⊢
    obtain ⟨vc, _, m1⟩ := A
    dsimp only at g1 h1 ⊢
    cases hsa : s.mem.read ac with
    | error e =>
      rw [hsa] at h1
      exact sim_of_ends (tail_bad _ (Mem.bad_read (Mem.bad_read h1)) _ _ _) ⟨e, rfl⟩
    | ok x =>
      rw [hsa] at h1
      obtain ⟨rfl, h1⟩ := h1
      simp only [ok_bind]
      obtain ⟨g2, h2⟩ := H.read h1 (c := ad)
      generalize m1.read ad = B at g2 h2 ⊢
      obtain ⟨vd, _, m2⟩ := B
      dsimp only at g2 h2 ⊢
      rw [Exec.Mem.read_ensure] at h2
      refine simB_bind (inK_sim _ _) ?_ fun _ h ↦ h.elim
      rintro c _ rfl
      cases hsb : s.mem.read ad with
      | error e =>
        rw [hsb] at h2
        exact sim_of_ends (ends_bind (ends_any _) fun d _ ↦ ends_bind (ends_any _) fun f _ ↦
          (by
            split
            · exact ends_bind (ends_gLogOr (Mem.bad_read h2)) fun x hx ↦
                ends_bind (ends_gLogOr hx) fun y hy ↦ ends_pure hy
            · exact ends_pure (Mem.bad_read h2))) ⟨e, rfl⟩
      | ok y =>
        rw [hsb] at h2
        obtain ⟨rfl, h2⟩ := h2
        simp only [ok_bind]
        obtain ⟨g3, h3⟩ := H.read h2 (c := af)
        generalize m2.read af = D at g3 h3 ⊢
        obtain ⟨vf, _, m3⟩ := D
        dsimp only at g3 h3 ⊢
        rw [Exec.Mem.read_ensure, Exec.Mem.read_ensure] at h3
        refine simB_bind (inK_sim _ _) ?_ fun _ h ↦ h.elim
        rintro d _ rfl
        cases hsc : s.mem.read af with
        | error e =>
          rw [hsc] at h3
          exact sim_of_ends (ends_bind (ends_any _) fun f _ ↦
            (by
              split
              · exact ends_bind (ends_gLogOr h3) fun x hx ↦
                  ends_bind (ends_gLogOr hx) fun y hy ↦ ends_pure hy
              · exact ends_pure h3)) ⟨e, rfl⟩
        | ok z =>
          rw [hsc] at h3
          obtain ⟨rfl, h3⟩ := h3
          simp only [ok_bind]
          refine simB_bind (inK_sim _ _) ?_ fun _ h ↦ h.elim
          rintro f _ rfl
          have hs3 : StRelG names C m3 r { s with mem := ((s.mem.ensure ac).ensure ad).ensure af } :=
            ⟨⟨h3, hs.1.dl, hs.1.pc, hs.1.fp, hs.1.nextFree, hs.1.steps, hs.1.streams, hs.1.fpLt,
              hs.1.nextFreeLe⟩, g3 ▸ g2 ▸ g1 ▸ hs.2⟩
          by_cases hc : c = 0
          · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
            exact ⟨_, rfl, ⟨⟨h3, hs.1.dl, congrArg (· + 1) hs.1.pc, hs.1.fp, hs.1.nextFree,
              hs.1.steps, hs.1.streams, hs.1.fpLt, hs.1.nextFreeLe⟩, hs3.2⟩, rfl⟩
          · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
            refine simB_bind (gLogOr_simB hg hs3 hsz hsize d _ _) ?_ fun _ h ↦ h.elim
            rintro ⟨k1, m4⟩ ⟨k1', s4⟩ ⟨(rfl : k1 = k1'), -, h4⟩
            refine simB_bind (gLogOr_simB hg h4 rfl maxCells_le_maxIndex f _ _) ?_
              fun _ h ↦ h.elim
            rintro ⟨k2, m5⟩ ⟨k2', s5⟩ ⟨(rfl : k2 = k2'), hk2, h5⟩
            exact ⟨_, rfl, ⟨⟨h5.1.mem, h5.1.dl, rfl, rfl, h5.1.nextFree, h5.1.steps, h5.1.streams,
              hk2, h5.1.nextFreeLe⟩, h5.2⟩, rfl⟩
  | keccak mo tail b8 cap out x flags ins _ => exact absurd rfl (hk mo tail b8 cap out x flags)


/-! ## The model's frame -/

section Frame

variable {T : Type} [GPowTable T]

/-- The unwritten reads of `m'` extend those of `m`. -/
def Grows (m m' : Mem T) : Prop := ∃ l, m'.unwrittenReads = m.unwrittenReads ++ l

omit [GPowTable T] in
theorem Grows.refl (m : Mem T) : Grows m m := ⟨#[], by simp⟩

omit [GPowTable T] in
theorem Grows.read {m M : Mem T} (h : Grows m M) (c : Nat) : Grows m (M.read c).2.2 := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := Mem.reads_read (m := M) c
  exact ⟨l ++ l', by rw [hl', hl, Array.append_assoc]⟩

omit [GPowTable T] in
theorem Grows.bump {m M : Mem T} (h : Grows m M) (c : Nat) : Grows m (M.bump c).2 := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, by rw [Mem.reads_bump, hl]⟩

omit [GPowTable T] in
theorem Grows.of_eq {m M M' : Mem T} (h : Grows m M) (e : M'.unwrittenReads = M.unwrittenReads) :
    Grows m M' := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, by rw [e, hl]⟩

theorem Grows.gNote {m M : Mem T} (h : Grows m M) (k : Nat) : Grows m (M.gNote k) := h

/-- What a step keeps of the model's unwritten reads. -/
abbrev Keeps (M M' : Mem T) : Prop := ∀ m0, Grows m0 M → Grows m0 M'

omit [GPowTable T] in
theorem okP_putK (M : Mem T) (c : Nat) (v : E) : OkP (Keeps M) (M.put c v) :=
  fun _ h _ hg ↦ hg.of_eq (Mem.reads_put h)

omit [GPowTable T] in
theorem okP_putCountedK (M : Mem T) (c : Nat) (v : E) :
    OkP (fun x : Nat × Mem T ↦ Keeps M x.2) (M.putCounted c v) :=
  okP_bind (okP_putK M c v) fun _ h ↦ okP_pure fun _ hg ↦ (h _ hg).bump c

theorem okP_gLogOrK (M : Mem T) (x : K) (b : Nat) (f : Fault) :
    OkP (fun y : Nat × Mem T ↦ Keeps M y.2) (M.gLogOr x b f) :=
  (okP_gLogOr M x b f).mono fun _ h _ hg ↦ hg.of_eq h

omit [GPowTable T] in
theorem okP_derefCellK (M : Mem T) (a2 a3 : Nat) : OkP (Keeps M) (M.derefCell a2 a3) := by
  unfold Mem.derefCell
  split
  · exact okP_putK _ _ _
  · split
    · exact okP_putK _ _ _
    · exact okP_pure fun _ hg ↦ hg.of_eq (reads_link a2 a3)

theorem okP_derefA2K (M : Mem T) (p : E) (pAddr : K) (o2 : Nat) :
    OkP (fun y : Nat × Mem T ↦ Keeps M y.2) (derefA2 M p pAddr o2) := by
  unfold derefA2 Mem.gLogBelow
  generalize GPowTable.logBelow M.g pAddr maxCells = q
  obtain ⟨k, t⟩ := q
  cases k with
  | none => exact okP_gLogOrK _ _ _ _
  | some bb =>
    dsimp only
    split
    · exact okP_pure fun _ hg ↦ hg
    · exact okP_gLogOrK _ _ _ _

theorem okP_derefModeK (M : Mem T) (r : Run) (a2 a3 : Nat) (mode : DerefMode) :
    OkP (Keeps M) (derefMode M r a2 a3 mode) := by
  cases mode with
  | cell => exact okP_derefCellK _ _ _
  | pc => exact okP_putK (M.gNote (r.pc + 2)) _ _
  | fp => exact okP_putK (M.gNote r.fp) _ _

omit [GPowTable T] in
theorem okP_backSolveK (M : Mem T) (aa ab ac : Nat) : OkP (Keeps M) (backSolve M aa ab ac) := by
  unfold backSolve
  dsimp only
  repeat' (first | (exact okP_pure fun _ hg ↦ hg) | (exact okP_putK _ _ _) |
    (intro _ h; cases h) | split)

/-- Close a `Grows` goal from what the steps keep. -/
local macro "grows_auto" : tactic => `(tactic| repeat' (first | assumption | (with_reducible apply Grows.bump) | (with_reducible apply Grows.read) | (with_reducible apply Grows.gNote) | (with_reducible apply_assumption)))

/-- Close a frame goal: step through the binds, each with what it keeps. -/
local macro "frame_auto" : tactic => `(tactic| repeat' (first
  | with_reducible exact okP_throw _
  | with_reducible refine okP_bind (okP_putK _ _ _) fun _ _ ↦ ?_
  | with_reducible refine okP_bind (okP_putCountedK _ _ _) fun ⟨_, _⟩ _ ↦ ?_
  | with_reducible refine okP_bind (okP_derefModeK _ _ _ _ _) fun _ _ ↦ ?_
  | with_reducible refine okP_bind (okP_derefA2K _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
  | with_reducible refine okP_bind (okP_gLogOrK _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
  | with_reducible refine okP_bind (okP_backSolveK _ _ _ _) fun _ _ ↦ ?_
  | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
  | with_reducible exact okP_pure fun _ hg ↦ hg
  | (with_reducible refine okP_pure ?_); exact ⟨rfl, rfl, by grows_auto⟩
  | split))

/-- An instruction but `KECCAK` keeps the step count and `next_free`, and extends the unwritten
reads. -/
theorem runOp_frame {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op}
    (hk : ∀ mo tail b8 cap out x flags, op ≠ .keccak mo tail b8 cap out x flags) {m' : Mem T}
    {r' : Run} {ks' : Array KeccakState} (hr : runOp plan ks m r op = .ok (m', r', ks')) :
    r'.steps = r.steps ∧ r'.nextFree = r.nextFree ∧ Grows m m' := by
  revert hr
  suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ y.2.1.steps = r.steps ∧
      y.2.1.nextFree = r.nextFree ∧ Grows m y.1) (runOp plan ks m r op) from this (m', r', ks')
  have hm := Grows.refl m
  cases op with
  | keccak mo tail b8 cap out x flags => exact absurd rfl (hk mo tail b8 cap out x flags)
  | xor a b c =>
    rw [runOp_xor, runArith_eq]
    simp only [arithTail, ↓reduceIte, pure_bind, bind_assoc]
    frame_auto
  | mul a b c =>
    rw [runOp_mul, runArith_eq]
    simp only [arithTail, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    frame_auto
  | set o k =>
    simp only [runOp]
    frame_auto
  | deref o1 o2 o3 mode =>
    rw [runOp_deref]
    simp only
    frame_auto
  | jump c d f =>
    simp only [runOp]
    frame_auto

end Frame


end

end ProverAsm.Model.Execute
