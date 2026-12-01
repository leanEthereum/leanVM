module

public import X86.Cfg.SpecWNC13Kit

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: the body's steps and their joining

`S58W` .. `S300W`: the pilot's steps over `wstep (Wt m)`; `StepsW`, `TaskOkYW`; `foldW` .. `treesW`,
`taskOkY_ofW`.
-/

namespace X86.Pilot.NC13BodyInv

open X86.Sym X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Task
open X86.Pilot.GkrMsgModel (A8 V8 addA add8 mul8 mulU8 message accOff)

@[expose] public section

section
variable [XHostV]

/-! ## The steps, confined -/

/-- The task head to tree 0's head (`wK`). -/
def S58W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task st, At58 k m b task st →
  Eventually (wstep (Wt m)) (At109 k m b task 0) st

/-- A tree's head through `memset` to its first group's head, or to the reduction without groups (`wT t`, `wM`). -/
def S109W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t st, At109 k m b task t st →
  Eventually (wstep (Wt m)) (fun st' => At133 k m b task t 0 st' ∨ At300 k m b task t st') st

/-- A group's head: padded past the rows, or through `known` (`wG`). -/
def S133W (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j st, At133 k m b task t j st →
  Eventually (wstep (Wt m)) (fun st' => At164 k m b task t j st' ∨ At153 k m b task t j st') st

/-- Back from `known`: padded, the fold, or the half groups (`wQ`). -/
def S153W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At153 k m b task t j st →
  Eventually (wstep (Wt m)) (fun st' => At164 k m b task t j st' ∨ At195 k m b task t j 0 st' ∨
    At262 k m b task t j 0 st') st

/-- A fold turn through `mul_unreduced` (`wR`). -/
def S195W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At195 k m b task t j i st →
  Eventually (wstep (Wt m)) (At217 k m b task t j i) st

/-- Through `Acc8::reduce` (`wU`). -/
def S217W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At217 k m b task t j i st →
  Eventually (wstep (Wt m)) (At220 k m b task t j i) st

/-- The turn's values stored: the next turn, or after the last the group's end or `lanes` (`wO`). -/
def S220W (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j i st, At220 k m b task t j i st →
  Eventually (wstep (Wt m)) (fun st' => At195 k m b task t j (i + 1) st' ∨ At164 k m b task t j st' ∨
    At246 k m b task t j st') st

/-- Through `add_message` (`wL`). -/
def S246W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At246 k m b task t j st →
  Eventually (wstep (Wt m)) (At250 k m b task t j) st

/-- To the group's end (`wA`). -/
def S250W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At250 k m b task t j st →
  Eventually (wstep (Wt m)) (At164 k m b task t j) st

/-- A half group through `known` (`wH i`). -/
def S262W (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j i st, At262 k m b task t j i st →
  Eventually (wstep (Wt m)) (At270 k m b task t j i) st

/-- Known: the next half group or the group's end; else through `lanes` (`wC i`). -/
def S270W (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j i st, At270 k m b task t j i st →
  Eventually (wstep (Wt m)) (fun st' => (i = 0 ∧ At262 k m b task t j 1 st') ∨ (i = 1 ∧ At164 k m b task t j st') ∨
    At286 k m b task t j i st') st

/-- Through `add_message` (`wD`). -/
def S286W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At286 k m b task t j i st →
  Eventually (wstep (Wt m)) (At291 k m b task t j i) st

/-- The next half group or the group's end (`wJ i`). -/
def S291W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At291 k m b task t j i st →
  Eventually (wstep (Wt m)) (fun st' => (i = 0 ∧ At262 k m b task t j 1 st') ∨ (i = 1 ∧ At164 k m b task t j st'))
    st

/-- The next group's head or the reduction (`wN`). -/
def S164W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At164 k m b task t j st →
  Eventually (wstep (Wt m)) (fun st' => At133 k m b task t (j + 1) st' ∨ At300 k m b task t st') st

/-- The tree's sums into its messages: the next tree, the next task, or the block's tail (`wZ t`). -/
def S300W (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t st, At300 k m b task t st →
  Eventually (wstep (Wt m)) (fun st' => (t + 1 < 3 ∧ At109 k m b task (t + 1) st') ∨
    (t = 2 ∧ (At58 k m b (task + 1) st' ∨ AtT k m b st'))) st

/-- All the steps. -/
structure StepsW (k : Nat) : Prop where
  s58 : S58W k
  s109 : S109W k
  s133 : S133W k
  s153 : S153W k
  s195 : S195W k
  s217 : S217W k
  s220 : S220W k
  s246 : S246W k
  s250 : S250W k
  s262 : S262W k
  s270 : S270W k
  s286 : S286W k
  s291 : S291W k
  s164 : S164W k
  s300 : S300W k

/-! ## Joining the steps -/

/-- **One turn of the task loop** under `EqPre` too. -/
def TaskOkYW (k : Nat) : Prop :=
  ∀ m, PreX m → EqPre m → ∀ b task st, At58 k m b task st →
    Eventually (wstep (Wt m)) (fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st') st

end

section
variable [XHostV]

variable {k : Nat} (hs : StepsW k) {m : MachineData} (hpre : PreX m) (heq : EqPre m)
include hs hpre heq

/-- The fold's turns, from turn `i` to the group's end or `lanes`' return. -/
theorem foldW {b task t j : Nat} : ∀ {i : Nat} {st : MachineState}, At195 k m b task t j i st →
    Eventually (wstep (Wt m)) (fun st' => At164 k m b task t j st' ∨ At246 k m b task t j st') st := by
  intro i st h
  exact Sym.loop (tr := wstep (Wt m)) (Q := fun st' => At164 k m b task t j st' ∨ At246 k m b task t j st')
    (fun n st => ∃ i, At195 k m b task t j i st ∧ n = 8 - i)
    (fun _ st ⟨i, h, hn⟩ =>
      Eventually.bindW (hs.s195 m hpre b task t j i st h) fun st1 h1 =>
        Eventually.bindW (hs.s217 m hpre b task t j i st1 h1) fun st2 h2 =>
          Eventually.monoW (hs.s220 m hpre heq b task t j i st2 h2) fun st3 h3 => by
            rcases h3 with h3 | h3 | h3
            · exact .inr ⟨8 - (i + 1), by have := h3.i8; omega, i + 1, h3, rfl⟩
            · exact .inl (.inl h3)
            · exact .inl (.inr h3))
    ⟨i, h, rfl⟩

/-- The half groups, from half `i` to the group's end. -/
theorem halvesW {b task t j : Nat} : ∀ {i : Nat} {st : MachineState}, At262 k m b task t j i st →
    Eventually (wstep (Wt m)) (At164 k m b task t j) st := by
  intro i st h
  have nx : ∀ i st', (i = 0 ∧ At262 k m b task t j 1 st') ∨ (i = 1 ∧ At164 k m b task t j st') →
      At164 k m b task t j st' ∨ ∃ n' < 2 - i, ∃ i', At262 k m b task t j i' st' ∧ n' = 2 - i' := fun i st' h' => by
    rcases h' with ⟨rfl, h'⟩ | ⟨-, h'⟩
    · exact .inr ⟨1, by decide, 1, h', rfl⟩
    · exact .inl h'
  exact Sym.loop (tr := wstep (Wt m)) (Q := At164 k m b task t j)
    (fun n st => ∃ i, At262 k m b task t j i st ∧ n = 2 - i)
    (fun _ st ⟨i, h, hn⟩ => by
      subst hn
      refine Eventually.bindW (hs.s262 m hpre heq b task t j i st h) fun st1 h1 =>
        Eventually.bindW (hs.s270 m hpre heq b task t j i st1 h1) fun st2 h2 => ?_
      rcases h2 with h2 | h2 | h2
      · exact .done _ (nx i st2 (.inl h2))
      · exact .done _ (nx i st2 (.inr h2))
      · exact Eventually.bindW (hs.s286 m hpre b task t j i st2 h2) fun st3 h3 =>
          Eventually.monoW (hs.s291 m hpre b task t j i st3 h3) fun st4 h4 => nx i st4 h4)
    ⟨i, h, rfl⟩

/-- A group, from its head to its end. -/
theorem groupW {b task t j : Nat} (st : MachineState) (h : At133 k m b task t j st) :
    Eventually (wstep (Wt m)) (At164 k m b task t j) st := by
  refine Eventually.bindW (hs.s133 m hpre heq b task t j st h) fun st1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ h1
  refine Eventually.bindW (hs.s153 m hpre b task t j st1 h1) fun st2 h2 => ?_
  rcases h2 with h2 | h2 | h2
  · exact .done _ h2
  · refine Eventually.bindW (foldW hs hpre heq h2) fun st3 h3 => ?_
    rcases h3 with h3 | h3
    · exact .done _ h3
    · exact Eventually.bindW (hs.s246 m hpre b task t j st3 h3) fun st4 h4 => hs.s250 m hpre b task t j st4 h4
  · exact halvesW hs hpre heq h2

/-- A tree's groups, from group `j`'s head to the reduction. -/
theorem groupsW {b task t : Nat} : ∀ {j : Nat} {st : MachineState}, At133 k m b task t j st →
    Eventually (wstep (Wt m)) (At300 k m b task t) st := by
  intro j st h
  exact Sym.loop (tr := wstep (Wt m)) (Q := At300 k m b task t)
    (fun n st => ∃ j, At133 k m b task t j st ∧ n = nGr m t task - j)
    (fun _ st ⟨j, h, hn⟩ => Eventually.bindW (groupW hs hpre heq st h) fun st1 h1 =>
      Eventually.monoW (hs.s164 m hpre b task t j st1 h1) fun st2 h2 => h2.elim
        (fun h2 => .inr ⟨nGr m t task - (j + 1), by have := h.gw.jlt; omega, j + 1, h2, rfl⟩) .inl)
    ⟨j, h, rfl⟩

/-- The trees, from tree `t`'s head to the next task's head or the block's tail. -/
theorem treesW {b task : Nat} : ∀ {t : Nat} {st : MachineState}, At109 k m b task t st →
    Eventually (wstep (Wt m)) (fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st') st := by
  intro t st h
  exact Sym.loop (tr := wstep (Wt m)) (Q := fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st')
    (fun n st => ∃ t, At109 k m b task t st ∧ n = 3 - t)
    (fun _ st ⟨t, h, hn⟩ => by
      refine Eventually.bindW (hs.s109 m hpre b task t st h) fun _ h1 => ?_
      refine Eventually.bindW (h1.elim (fun h1 => groupsW hs hpre heq h1) fun h1 => .done _ h1) fun st2 h2 => ?_
      refine Eventually.monoW (hs.s300 m hpre b task t st2 h2) fun st3 h3 => ?_
      rcases h3 with ⟨h3, h3'⟩ | ⟨-, h3⟩
      · exact .inr ⟨3 - (t + 1), by have := h.t3; omega, t + 1, h3', rfl⟩
      · exact .inl h3)
    ⟨t, h, rfl⟩

end

/-- **One turn of the task loop**, confined, from the steps. -/
theorem taskOkY_ofW [XHostV] {k : Nat} (hs : StepsW k) : TaskOkYW k := fun m hpre heq b task st h =>
  Eventually.bindW (hs.s58 m hpre b task st h) fun _ h1 => treesW hs hpre heq h1

end

end X86.Pilot.NC13BodyInv
