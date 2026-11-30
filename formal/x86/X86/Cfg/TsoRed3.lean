module

public import X86.Cfg.TsoRed2Step

/-!
# The reduction from x86-TSO, restated again (`TsoReduction3`)

`TsoRed2.TsoReduction2` is false too: its coupling asks the replayed SC threads to equal the TSO threads
(`Coupled2.threads`), but a thread carries Kraken's whole `MachineData`, whose `dmem` is the memory its last step
ended on (`TState.exec` stores the step's outcome on the thread's view, `CState.after` the outcome on SC memory).
The machines never read that field (a step runs on `Thread.view`, which replaces it), yet it tells views apart.

**Counterexample** (store buffering on private bytes). `P` is thread 0's byte, `R` thread 1's, both 0. Thread 0 runs
`mov [P], 1; nop; call exit`, thread 1 `mov [R], 1; nop; call exit`, where the oracle's `exit` only marks its caller
exited (local, writes nothing). `Q σ` := both threads are past their `nop`, and not both "thread 0 carries
`P = 1, R = 0`" and "thread 1 carries `P = 0, R = 1`". In SC a thread carries a snapshot of memory taken after its own
store, so the second part would need thread 1's store after thread 0's snapshot and thread 0's store after thread 1's
snapshot, a cycle: every SC schedule reaches `Q`, and `DEventually2 O (Q ∘ fst)` holds. On TSO the schedule "both
stores (buffered), both `nop`s, both `call`s" leaves the threads carrying exactly that pattern, and no later move
changes it (flushes do not touch threads, `exit` keeps them). In a coupled state a thread that does not lag is `x`'s
own (`y.threads = τ.threads`, so `Q` fails on the replay's nodes), and a lagging one carries an SC memory of the
replay, so the cycle again rules out every coupling where `Q` holds on a node at or after both `nop`s: the goal never
holds on this schedule, which ends in deadlock (a fault), and `TEventually` fails.

**The fix**: threads are compared with that field cleared (`Thread.norm`): in the coupling, and in `Unseen` and
`SameMove`, the locality of external calls (an oracle that reads a thread's stale `dmem` is not local). Nothing else
changes; `RStep`, `Replay`, `lagOf` are `TsoRed2`'s.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- A thread with the memory its registers carry cleared. -/
def Thread.norm (t : Thread) : Thread := { t with cpu := { t.cpu with dmem := ∅ } }

/-- The threads, each with its carried memory cleared. -/
def normThreads (ts : Nat → Option Thread) (j : Nat) : Option Thread := (ts j).map Thread.norm

variable [Host]

/-- `σ2` differs from `σ` only in what thread `i` cannot see under `g` (threads up to their carried memory). -/
def Unseen3 (g : Ghost) (i : Nat) (σ σ2 : CState) : Prop :=
  σ2.live = σ.live ∧ normThreads σ2.threads i = normThreads σ.threads i ∧
  (∀ j, j ≠ i → normThreads σ2.threads j = normThreads σ.threads j ∨
    ((∃ t, σ.threads j = some t ∧ t.status = .run) ∧ ∃ t, σ2.threads j = some t ∧ t.status = .run)) ∧
  ∀ p : BitVec 64, σ2.mem[p]? = σ.mem[p]? ∨
    ((∃ j, j ≠ i ∧ g.own p = .thread j) ∧ (p ∈ σ2.mem ↔ p ∈ σ.mem))

/-- The move from `σ2` to `σ2'` is the move from `σ` to `σ'` where `σ2` agrees with `σ`; elsewhere both are left as
they were. -/
def SameMove3 (σ σ' σ2 σ2' : CState) : Prop :=
  σ2'.live = σ'.live ∧
  (∀ j, (normThreads σ2.threads j = normThreads σ.threads j →
      normThreads σ2'.threads j = normThreads σ'.threads j) ∧
    (normThreads σ2.threads j ≠ normThreads σ.threads j →
      σ2'.threads j = σ2.threads j ∧ σ'.threads j = σ.threads j)) ∧
  ∀ p : BitVec 64, (σ2.mem[p]? = σ.mem[p]? → σ2'.mem[p]? = σ'.mem[p]?) ∧
    (σ2.mem[p]? ≠ σ.mem[p]? → σ2'.mem[p]? = σ2.mem[p]? ∧ σ'.mem[p]? = σ.mem[p]?)

/-- **An external call of thread `i` at `a` is local** at `(σ, g)`. -/
def LocalCall3 (O : Oracle) (a : Int64) (σ : CState) (g : Ghost) (i : Nat) : Prop :=
  ∀ σ2, Unseen3 g i σ σ2 → (∃ σ2', O.call a i σ2 σ2') ∧
    ∀ σ2', O.call a i σ2 σ2' → ∃ σ', O.call a i σ σ' ∧ SameMove3 σ σ' σ2 σ2'

/-- A disciplined step with local external calls. -/
noncomputable def dexec3 (O : Oracle) (σ : CState) (g : Ghost) (i : Nat) (P : CState × Ghost → Prop) : Prop :=
  dexec O σ g i P ∧ ∀ t, σ.threads i = some t → t.status = .run → O.isExt t.pc → LocalCall3 O t.pc σ g i

/-- One step of the disciplined SC machine with local external calls. -/
noncomputable def dstep3 (O : Oracle) (x : CState × Ghost) (P : CState × Ghost → Prop) : Prop :=
  (∃ i, Enabled x.1 i) ∧ ∀ i, Enabled x.1 i → dexec3 O x.1 x.2 i P

/-- Under every schedule the disciplined SC machine with local external calls inevitably reaches `Q`. -/
abbrev DEventually3 (O : Oracle) (Q : CState × Ghost → Prop) (x : CState × Ghost) : Prop :=
  Eventually (dstep3 O) Q x

/-- **The coupling**, `Coupled2` with threads compared up to their carried memory. -/
structure Coupled3 (O : Oracle) (τ : TState) (x : CState × Ghost) (l : List (Nat × Entry)) (y : CState × Ghost) :
    Prop where
  replay : Replay O x l y
  live : x.1.live = τ.c.live
  mem : ∀ p : BitVec 64, x.1.mem[p]? = (match x.2.own p with
    | .thread j => bufGet (ownedPrefix x.2 j (τ.buf j)) p
    | _ => none).or τ.c.mem[p]?
  threads : normThreads y.1.threads = normThreads τ.c.threads
  view : ∀ i p, x.2.own p = .thread i → y.1.mem[p]? = (τ.view i)[p]?
  buf : ∀ i, τ.buf i = ownedPrefix x.2 i (τ.buf i) ++ lagOf i l
  first : ∀ i e l1 l2, l = l1 ++ (i, e) :: l2 → (∀ ie ∈ l1, ie.1 ≠ i) → ¬ OwnedEntry x.2 i e
  dirty : ∀ i e, (i, e) ∈ l → y.2.dirty i = true
  mapped : ∀ i e, e ∈ τ.buf i → ∀ p, p ∈ e.bytes → p ∈ τ.c.mem

/-- **The goal on TSO**: a coupled state whose replay passes through an SC state in `Q`. -/
def TsoGoal3 (O : Oracle) (Q : CState → Prop) (τ : TState) : Prop :=
  ∃ x l y, Coupled3 O τ x l y ∧ ∃ l1 l2 z, l = l1 ++ l2 ∧ Replay O x l1 z ∧ Replay O z l2 y ∧ Q z.1

/-- **The reduction theorem** (to prove): what the disciplined SC machine with local external calls inevitably
reaches, the x86-TSO machine inevitably reaches on the replay of a coupled state. -/
def TsoReduction3 (O : Oracle) : Prop :=
  KrakenFrame → KrakenFrameConv → TsoReduction.KrakenKeeps → KrakenStores →
    ∀ (Q : CState → Prop) (σ : CState) (g : Ghost), DEventually3 O (fun x ↦ Q x.1) (σ, g) →
      TEventually O (TsoGoal3 O Q) σ.toT

/-! ## Base facts -/

/-- A replayed step from a state outside the goal is a forced successor. -/
theorem rstep_succ3 {O : Oracle} {Q : CState × Ghost → Prop} {i : Nat} {e : Entry} {x x' : CState × Ghost}
    (hq : ¬ Q x) (h : RStep O i e x x') : Succ (dstep3 O) Q x' x := by
  obtain ⟨t, s0, ht, hs, hx, hl, ho, rfl, rfl⟩ := h
  refine ⟨hq, fun P ⟨_, hall⟩ ↦ ?_⟩
  exact (ho.2 _ (((hall i ⟨t, ht, hs⟩).1 t ht hs).2.2 hx hl)).2

/-- Along a replay from a state outside `Q` at every node, the end is a later state of the derivation. -/
theorem Replay.transGen3 {O : Oracle} {Q : CState × Ghost → Prop} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : Replay O x l y) (hq : ∀ l1 l2 z, l = l1 ++ l2 → Replay O x l1 z → Replay O z l2 y → ¬ Q z)
    (hl : l ≠ []) : Relation.TransGen (Succ (dstep3 O) Q) y x := by
  induction h with
  | nil => exact absurd rfl hl
  | cons x x1 y i e l hs hr ih =>
    have h1 : Succ (dstep3 O) Q x1 x := rstep_succ3 (hq [] _ x rfl (.nil _) (.cons _ _ _ _ _ _ hs hr)) hs
    cases l with
    | nil => cases hr; exact .single h1
    | cons ie l =>
      refine Relation.TransGen.tail (ih (fun l1 l2 z he h1' h2' ↦ ?_) (List.cons_ne_nil _ _)) h1
      exact hq ((i, e) :: l1) l2 z (by rw [he]; rfl) (.cons _ _ _ _ _ _ hs h1') h2'

/-- At the start the machines are coupled, with nothing to replay. -/
theorem coupled3_toT (O : Oracle) (σ : CState) (g : Ghost) : Coupled3 O σ.toT (σ, g) [] (σ, g) where
  replay := .nil _
  live := rfl
  mem p := by cases g.own p <;> simp [CState.toT, ownedPrefix, bufGet]
  threads := rfl
  view _ _ _ := rfl
  buf _ := by simp [CState.toT, ownedPrefix, lagOf]
  first _ _ l1 _ h _ := by cases l1 <;> cases h
  dirty _ _ h := by cases h
  mapped _ _ h := by cases h

end

end X86.Conc
