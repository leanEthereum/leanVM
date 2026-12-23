module

public import ProverAsm.Model.Execute.Walk
import all Init.Data.Nat.Power2.Basic

/-!
# `execute_once` computes `Exec.execute`

`executeOnce_eq`: the model of `execute_once` (`execute.rs:820`) with `segments = false`, from a
plan of the statement's tabulated program, gives the statement's execution
(`LeanVM.Prover.Exec.execute`, `formal/Spec/Prover/Execute.lean`): when the statement's run halts,
the Rust's halts with no unwritten read, the same step count and the same memory image, a power of
two long; when the statement's run fails, the Rust's fails or reads an unwritten cell, which
`unconstrainedReads` records.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

omit [GPowTable T] in
/-- The memory `execute_once` starts from, against the statement's empty memory. -/
theorem MemRel.init (g : T) {n0 : Nat} (hn : 1 ≤ n0) :
    MemRel ((Mem.new g).ensure (n0 - 1)) ⟨#[], #[], #[], #[], n0⟩ := by
  have hget : ∀ c, (⟨#[], #[], #[], #[], n0⟩ : Exec.Mem).get c = none := fun _ ↦ rfl
  have hcls : ∀ c, (⟨#[], #[], #[], #[], n0⟩ : Exec.Mem).clsOf c = none := fun _ ↦ rfl
  exact {
    used := by rw [Mem.used_ensure]; show max 0 (n0 - 1 + 1) = n0; omega
    pages := Mem.pages_ensure (by show 0 ≤ 0 * page; omega) _
    wf := {
      size := rfl
      cls := fun c k hk ↦ by rw [hcls] at hk; exact absurd hk (by simp)
      mem := fun k c hc ↦ by simp at hc }
    state := fun c ↦ by
      rw [Mem.cells_ensure, sstate_of_get_none (hget c), hcls]; rfl
    word := fun c ↦ by rw [Mem.cells_ensure, Exec.Mem.peek_eq, hget]; rfl
    above := fun c _ ↦ ⟨hget c, hcls c⟩
    links := fun x y hy ↦ by rw [Mem.links_ensure] at hy; cases hy
    conn := fun x y k hx ↦ by rw [hcls] at hx; exact absurd hx (by simp)
    reads := by rw [Mem.reads_ensure]; rfl }

omit [GPowTable T] [LawfulGPowTable T] in
/-- The image the Rust returns is the statement's memory, read through `peek`. -/
theorem MemRel.image_word {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) (i : Nat) :
    (Memory.word ⟨rm.cells, rm.pages, rm.used.nextPowerOfTwo⟩ i) = sm.peek i := by
  unfold Memory.word
  dsimp only
  split_ifs with hi
  · exact h.word i
  · have hp := h.pages
    have : rm.used ≤ i := by unfold page pageLog at *; omega
    rw [Exec.Mem.peek_eq, (h.above i (h.used ▸ this)).1]; rfl

/-- `mapM` in `Except` keeps the length. -/
theorem mapM_length {ε α β : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i rs hrs
        cases h
        simp [mapM_length hrs]

/-- The statement's tabulated program has its instructions. -/
theorem Ctx.of_size {prog : LeanIsaProgram} {adv : Exec.Advice} {C : Exec.Ctx}
    (h : Exec.Ctx.of prog adv = .ok C) : C.ops.size = 2 ^ prog.logSize := by
  unfold Exec.Ctx.of at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ops hops
    cases h
    simp [mapM_length hops]

/-- Streams of distinct names are not given twice. -/
theorem givenTwice_eq_false {α : Type} {w : List (String × α)} (h : (w.map (·.1)).Nodup) :
    givenTwice w = false := by
  unfold givenTwice
  rw [List.any_eq_false]
  intro i hi
  rw [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  rw [Bool.not_eq_true, List.any_eq_false]
  intro x hx hxe
  have hxe : x.1 = w[i].1 := by simpa using hxe
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_take] at hj
  rw [List.getElem_take] at hxe
  have := (List.Nodup.getElem_inj_iff h (i := j) (j := i) (hi := by simp; omega)
    (hj := by simp; omega)).1 (by simpa using hxe)
  omega

/-- The step limits agree. -/
theorem maxSteps_eq : Exec.maxSteps = maxSteps := rfl

section SimLemmas

variable {ε ε' α β γ δ : Type}

theorem mapError_bind {ε'' : Type} (a : Except ε α) (b : α → Except ε β) (f : ε → ε'') :
    (a.bind b).mapError f = (a.mapError f) >>= fun x ↦ (b x).mapError f := by
  cases a <;> rfl

theorem sim_mapError {bad : α → Prop} {R : α → β → Prop} {re : Except ε α} {se : Except ε' β}
    {ε₂ ε₂' : Type} {f : ε → ε₂} {f' : ε' → ε₂'} (h : Sim bad R re se) :
    Sim bad R (re.mapError f) (se.mapError f') := by
  cases se with
  | error e' =>
    rcases h with ⟨e, rfl⟩ | ⟨x, rfl, hx⟩
    · exact .inl ⟨f e, rfl⟩
    · exact .inr ⟨x, rfl, hx⟩
  | ok b =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, hx⟩

theorem sim_bind_out {bad : α → Prop} {bad' : γ → Prop} {R : α → β → Prop} {S : γ → δ → Prop}
    {re : Except ε α} {se : Except ε' β} {f : α → Except ε γ} {g : β → Except ε' δ}
    (h : Sim bad R re se) (hf : ∀ a b, R a b → Sim bad' S (f a) (g b))
    (hb : ∀ a, bad a → ∀ c, f a = .ok c → bad' c) : Sim bad' S (re >>= f) (se >>= g) := by
  cases se with
  | error e' =>
    rcases h with ⟨e, rfl⟩ | ⟨a, rfl, ha⟩
    · exact .inl ⟨e, rfl⟩
    · show Sim bad' S (f a) (.error e')
      rcases hfa : f a with e2 | c
      · exact .inl ⟨e2, rfl⟩
      · exact .inr ⟨c, rfl, hb a ha c hfa⟩
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact hf a b hab

/-- The statement's success is the Rust's, with `P`; on its failure, every Rust success has `Q`. -/
abbrev Outcome (P : α → β → Prop) (Q : α → Prop) (re : Except ε α) (se : Except ε' β) : Prop :=
  match se with
  | .ok e => ∃ x, re = .ok x ∧ P x e
  | .error _ => ∀ x, re = .ok x → Q x

theorem sim_finish {bad : α → Prop} {R : α → β → Prop} {P : α → β → Prop} {Q : α → Prop}
    {re : Except ε α} {se : Except ε' β} (h : Sim bad R re se) (hP : ∀ x y, R x y → P x y)
    (hQ : ∀ x, bad x → Q x) : Outcome P Q re se := by
  unfold Outcome
  cases se with
  | error e' =>
    rcases h with ⟨e, rfl⟩ | ⟨a, rfl, ha⟩
    · intro x hx; cases hx
    · intro x hx; cases hx; exact hQ a ha
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact ⟨a, rfl, hP a b hab⟩

end SimLemmas

omit [LawfulGPowTable T] in
/-- `execute_once` past its checks. -/
theorem executeOnce_bind {plan : Plan} {adv : Exec.Advice} (hmf : plan.mainFrame = adv.mainFrame)
    (hm' : ¬ maxCells ≤ adv.mainFrame) {witness : List (String × List (List E))}
    (hw : givenTwice witness = false) {input : E × E} :
    executeOnce T plan witness input = (do
      let m ← (((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 input.1).mapError (⟨0, ·⟩)
      let m ← (m.put 1 input.2).mapError (⟨0, ·⟩)
      let (_, m, r, ks) ← walk plan .never #[] m ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩
      pure ⟨⟨m.cells, m.pages, m.used.nextPowerOfTwo⟩, r.steps, m.used, m.unwrittenReads, ks⟩) := by
  unfold executeOnce
  simp only [hmf, hm', ↓reduceIte, hw, Bool.false_eq_true]

/-- `Exec.execute` past its checks. -/
theorem execute_bind {prog : LeanIsaProgram} {pi : PublicInput} {adv : Exec.Advice} {C : Exec.Ctx}
    (hC : Exec.Ctx.of prog adv = .ok C) (hm : ¬ Exec.maxCells ≤ adv.mainFrame) :
    Exec.execute prog pi adv = (do
      let mem ← ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
        (·.put 1 pi.word1)).mapError (0, ·)
      let s ← Exec.loop C Exec.maxSteps ⟨mem, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame),
        0, 0, adv.mainFrame, ∅, 0⟩
      let ⟨κ, img⟩ := s.mem.image
      pure ⟨κ, img, s.steps⟩) := by
  unfold Exec.execute; simp only [hC, bind, Except.bind, hm, ↓reduceIte]

/-- **`execute_once` computes `Exec.execute`.** On a plan of the statement's program (`PlanRel`,
its streams those of `adv`, its `main` frame `adv`'s, at most `2^29` instructions), with streams of
distinct names, given the instruction arms (`Arms`) and that `g`'s powers below its order differ
(`GInj`). -/
theorem executeOnce_eq (hg : GInj) (A : Arms T) {prog : LeanIsaProgram} {pi : PublicInput}
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)
    {witness : List (String × List (List E))} (hw : givenTwice witness = false) :
    Outcome (fun x e ↦ x.unconstrainedReads = #[] ∧ x.cycles = e.stepCount ∧
        x.mem.len = 2 ^ e.logMemorySize ∧ ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (fun x ↦ x.unconstrainedReads ≠ #[])
      (executeOnce T plan witness (pi.word0, pi.word1)) (Exec.execute prog pi adv) := by
  have hsize := hP.size
  by_cases hm : Exec.maxCells ≤ adv.mainFrame
  · have hS : Exec.execute prog pi adv = .error (0, .outOfMemory) := by
      unfold Exec.execute; simp only [hC, bind, Except.bind, hm, ↓reduceIte]; rfl
    rw [hS]
    intro x hx
    have hm' : maxCells ≤ plan.mainFrame := hmf ▸ hm
    unfold executeOnce at hx
    simp only [hm', ↓reduceIte] at hx
    cases hx
  have hm' : ¬ maxCells ≤ adv.mainFrame := hm
  -- the starting memories
  have hN : max (plan.prog.size + 2) adv.mainFrame < maxIndex := by
    unfold maxIndex; unfold maxCells at hm'; omega
  have h0 := MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  have hR := executeOnce_bind (T := T) hmf hm' hw (input := (pi.word0, pi.word1))
  have hS := execute_bind (pi := pi) hC hm
  rw [hR, hS, mapError_bind]
  simp only [bind_assoc]
  refine sim_finish (bad := fun x : Execution ↦ x.unconstrainedReads ≠ #[])
    (R := fun x (e : LeanVM.Semantics.Execution prog) ↦ x.unconstrainedReads = #[] ∧
      x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
      ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
    ?_ (fun _ _ h ↦ h) (fun _ h ↦ h)
  refine sim_bind_out (sim_mapError (put_rel h0 0 pi.word0)) ?_ (fun _ h ↦ h.elim)
  rintro rm1 sm1 ⟨h1, hg1⟩
  refine sim_bind_out (sim_mapError (put_rel h1 1 pi.word1)) ?_ (fun _ h ↦ h.elim)
  rintro rm2 sm2 ⟨h2, hg2⟩
  have hInv : LawfulGPowTable.Inv rm2.g := by
    rw [hg2, hg1, Mem.g_ensure]; exact LawfulGPowTable.inv_new hN
  have hdl : Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Dlog.good_grow Dlog.good_empty (by unfold maxCells at hm'; omega)
  have hst : StRelG names C rm2 ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩
      ⟨sm2, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ :=
    ⟨⟨h2, hdl, rfl, rfl, rfl, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by omega⟩, hInv⟩
  refine sim_bind_out (walk_sim hg A hP hsz hpos Exec.maxSteps hst (by rw [Nat.zero_add, maxSteps_eq])) ?_ ?_
  · rintro ⟨b, m, r, ks⟩ sf hrel
    refine sim_ok_of rfl rfl ⟨hrel.1.mem.reads, hrel.1.steps, ?_, fun i ↦ ?_⟩
    · show m.used.nextPowerOfTwo = 2 ^ Nat.log2 sf.mem.used.nextPowerOfTwo
      obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo sf.mem.used
      rw [hrel.1.mem.used, hk, Nat.log2_two_pow]
    · exact hrel.1.mem.image_word i
  · rintro ⟨b, m, r, ks⟩ hb c hc
    cases hc
    exact hb

/-- **`execute_once` computes `Exec.execute`**, on a program of fewer than `2^30` instructions
whose witness streams have distinct names. -/
theorem executeOnce_eq' (hg : GInj) (A : Arms T) {prog : LeanIsaProgram} {pi : PublicInput}
    (hlog : prog.logSize < 30) {adv : Exec.Advice} {C : Exec.Ctx}
    (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String} {plan : Plan}
    (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) :
    Outcome (fun x e ↦ x.unconstrainedReads = #[] ∧ x.cycles = e.stepCount ∧
        x.mem.len = 2 ^ e.logMemorySize ∧ ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (fun x ↦ x.unconstrainedReads ≠ #[])
      (executeOnce T plan witness (pi.word0, pi.word1)) (Exec.execute prog pi adv) := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Ctx.of_size hC)
  exact executeOnce_eq hg A hC hP hstr hmf
    (by rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [hs]; exact Nat.two_pow_pos _) (givenTwice_eq_false hw)

end

end ProverAsm.Model.Execute
