module

public import X86.Cfg.TsoRed2Base

/-!
# The reduction from x86-TSO, restated (`TsoReduction2`)

`TsoOwn.TsoReduction` cannot be proved: it is false. This module states the corrected theorem; `TsoOwn` is unchanged.

**Why `TsoReduction` fails.**
1. *Delayed flushes.* The scheduler of `tstep` may postpone a flush forever. A thread that stores `1` to a shared byte
   `A` with a plain `mov` and then spins on registers reaches `Q := (A = 1)` in one disciplined SC step, but on TSO
   it can run forever with the store buffered, and every state `Coupled` to a TSO state has `A = 0` (a shared byte's
   SC value is memory's). So the goal must look at the SC state *after* replaying what the TSO threads ran ahead
   (`TsoGoal2`: `Q` holds on the replay of the lagging threads' steps).
2. *A lag cannot start.* `Coupled.dirty` asks a thread with a buffered shared store to be dirty in the SC ghost, but
   at the TSO step that buffers its first such store the SC state does not move, so the ghost is the clean one. The
   dirty flag belongs to the replayed state (`Coupled2.dirty`).
3. *Ghost-dependent goals.* With `Q` reading the ghost (`A` owned by thread `j`), thread `i` buffers a store to
   shared `A`, then `j` acquires `A` with `xchg`: SC reaches `Q` right after the `xchg` on every schedule, while on
   TSO every state is coupled only with ghosts where `A` is not `j`'s (the replay must contain `i`'s store). So `Q`
   reads only the machine (`Q : CState → Prop`) and the goal picks the ghost.
4. *Oracle locality.* The oracle sees the whole state, and at a TSO state an external call sees other threads' owned
   bytes without their buffered stores and lagging threads ahead of SC: an oracle that faults exactly there breaks
   the theorem. The discipline now asks each external call to be local (`LocalCall`, in `dexec2`): from any state
   differing only in other threads' bytes and other running threads, it has outcomes, each the same move.
5. *Kraken facts beyond `KrakenFrame`.* A buffered `mov` to a shared byte is replayed in SC later, on a memory whose
   shared bytes others may have changed, so its outcome must not depend on them (`KrakenStores`, its second part);
   a step whose syntactic destination lies outside its view would buffer a silent store of a byte it cannot see
   (`cmpxchg` writes back on failure), so those bytes must be mapped (its first part); and a replayed step is moved to
   states whose view has more read-only bytes, which needs the converse of the frame (`KrakenFrameConv`).

**The coupling** (`Coupled2 τ x l y`): `x` is the lagging SC state (`Coupled`'s memory relation, owned prefixes in SC
memory), `l` a replay (`Replay`) from `x` to `y` of the steps the lagging threads ran ahead, in TSO order, each a
forced successor in the disciplined machine (`rstep_succ`); `y` has every thread at its TSO position. A thread's
entries in `l` are its buffer after the owned prefix, the first a store outside its bytes.
-/

namespace X86.Conc

open Std

@[expose] public section

variable [Host]

/-! ## Kraken obligations beyond `KrakenFrame` -/

/-- **The converse of the frame property** (an obligation about Kraken's definitions): when the step on the smaller
memory does not fault, each of its outcomes with `F` added back is an outcome of the step on the larger memory. With
`KrakenFrame` the outcomes on the two memories correspond exactly. -/
def KrakenFrameConv : Prop :=
  ∀ (s : MachineState) (F D : DataMem) (P : MachineState → Prop), Combines s.data.dmem F D →
    step1 Host.exe s (fun _ ↦ True) → step1 Host.exe ⟨{ s.data with dmem := D }, s.pc⟩ P →
    step1 Host.exe s fun s0 ↦ ∀ s', s'.pc = s0.pc → { s'.data with dmem := s0.data.dmem } = s0.data →
      Combines s0.data.dmem F s'.data.dmem → P s'

/-- **Stores** (obligations about Kraken's definitions and the program, whose `mov`s to memory have a register or
immediate source): every byte a step that does not fault writes (`written`: its syntax stores to it, or it changed)
is in its memory; a plain `mov` store reads no memory, so on any memory holding its destination it has the same
outcomes but for memory, which is the old memory with the destination's bytes as before. -/
def KrakenStores : Prop :=
  ∀ (t : Thread) (V : DataMem) (P : MachineState → Prop), step1 Host.exe (t.view V) P →
    step1 Host.exe (t.view V) (fun s' ↦ P s' ∧ ∀ p, written t V s'.data.dmem p = true → p ∈ V) ∧
    (movStoreAt t.pc = true → ∀ V' : DataMem, (∀ p, storesAt t p → p ∈ V') →
      step1 Host.exe (t.view V') fun s' ↦ ∃ s0, P s0 ∧ s'.pc = s0.pc ∧
        { s'.data with dmem := s0.data.dmem } = s0.data ∧
        (∀ p, storesAt t p → s'.data.dmem[p]? = s0.data.dmem[p]?) ∧
        ∀ p, ¬ storesAt t p → s'.data.dmem[p]? = V'[p]?)

/-! ## Local external calls -/

/-- `σ2` differs from `σ` only in what thread `i` cannot see under `g`: other threads' bytes (mapped alike) and other
running threads. -/
def Unseen (g : Ghost) (i : Nat) (σ σ2 : CState) : Prop :=
  σ2.live = σ.live ∧ σ2.threads i = σ.threads i ∧
  (∀ j, j ≠ i → σ2.threads j = σ.threads j ∨
    ((∃ t, σ.threads j = some t ∧ t.status = .run) ∧ ∃ t, σ2.threads j = some t ∧ t.status = .run)) ∧
  ∀ p : BitVec 64, σ2.mem[p]? = σ.mem[p]? ∨
    ((∃ j, j ≠ i ∧ g.own p = .thread j) ∧ (p ∈ σ2.mem ↔ p ∈ σ.mem))

/-- The move from `σ2` to `σ2'` is the move from `σ` to `σ'` where `σ2` agrees with `σ`; where they differ, both
are left as they were. -/
def SameMove (σ σ' σ2 σ2' : CState) : Prop :=
  σ2'.live = σ'.live ∧
  (∀ j, (σ2.threads j = σ.threads j → σ2'.threads j = σ'.threads j) ∧
    (σ2.threads j ≠ σ.threads j → σ2'.threads j = σ2.threads j ∧ σ'.threads j = σ.threads j)) ∧
  ∀ p : BitVec 64, (σ2.mem[p]? = σ.mem[p]? → σ2'.mem[p]? = σ'.mem[p]?) ∧
    (σ2.mem[p]? ≠ σ.mem[p]? → σ2'.mem[p]? = σ2.mem[p]? ∧ σ'.mem[p]? = σ.mem[p]?)

/-- **An external call of thread `i` at `a` is local** at `(σ, g)`: from any state differing only in what `i` cannot
see, the oracle has an outcome, and each is the same move as an outcome from `σ`. -/
def LocalCall (O : Oracle) (a : Int64) (σ : CState) (g : Ghost) (i : Nat) : Prop :=
  ∀ σ2, Unseen g i σ σ2 → (∃ σ2', O.call a i σ2 σ2') ∧
    ∀ σ2', O.call a i σ2 σ2' → ∃ σ', O.call a i σ σ' ∧ SameMove σ σ' σ2 σ2'

/-- **A disciplined step with local external calls**: `dexec`, and at an external function's entry `LocalCall`. -/
noncomputable def dexec2 (O : Oracle) (σ : CState) (g : Ghost) (i : Nat) (P : CState × Ghost → Prop) : Prop :=
  dexec O σ g i P ∧ ∀ t, σ.threads i = some t → t.status = .run → O.isExt t.pc → LocalCall O t.pc σ g i

/-- One step of the disciplined SC machine with local external calls. -/
noncomputable def dstep2 (O : Oracle) (x : CState × Ghost) (P : CState × Ghost → Prop) : Prop :=
  (∃ i, Enabled x.1 i) ∧ ∀ i, Enabled x.1 i → dexec2 O x.1 x.2 i P

/-- Under every schedule the disciplined SC machine with local external calls inevitably reaches `Q`. -/
abbrev DEventually2 (O : Oracle) (Q : CState × Ghost → Prop) (x : CState × Ghost) : Prop :=
  Eventually (dstep2 O) Q x

/-! ## Replays -/

/-- **A replayed step**: thread `i`'s unlocked step in the disciplined SC machine from `x` to the Kraken outcome `s0`
on its view, which appends `e`; the ghost as `dexec` updates it. -/
def RStep (O : Oracle) (i : Nat) (e : Entry) (x x' : CState × Ghost) : Prop :=
  ∃ t s0, x.1.threads i = some t ∧ t.status = .run ∧ ¬ O.isExt t.pc ∧ lockedAt t.pc = false ∧
    Outcome (t.view (restrictTo x.1.mem (accOf x.2 i t))) s0 ∧
    e = entryOf t (restrictTo x.1.mem (accOf x.2 i t)) s0.data.dmem ∧
    x' = (x.1.after i t ⟨{ s0.data with dmem := liftView x.1.mem (accOf x.2 i t) s0.data.dmem }, s0.pc⟩,
      { x.2 with dirty := dexec.setDirty x.2 i t e })

/-- A replay: replayed steps of the threads `l` names, appending its entries. -/
inductive Replay (O : Oracle) : CState × Ghost → List (Nat × Entry) → CState × Ghost → Prop
  | nil (x : CState × Ghost) : Replay O x [] x
  | cons (x x1 y : CState × Ghost) (i : Nat) (e : Entry) (l : List (Nat × Entry)) :
      RStep O i e x x1 → Replay O x1 l y → Replay O x ((i, e) :: l) y

/-- Thread `i`'s entries among a replay's, in order, empty ones dropped. -/
def lagOf (i : Nat) (l : List (Nat × Entry)) : List Entry :=
  (l.filter fun ie ↦ ie.1 == i).foldl (fun b ie ↦ pushEntry b ie.2) []

/-- **Cohen and Schirmer's coupling with the replay**: `x` the lagging disciplined SC state, `l` the steps the
lagging threads ran ahead, replayed from `x` to `y`. -/
structure Coupled2 (O : Oracle) (τ : TState) (x : CState × Ghost) (l : List (Nat × Entry)) (y : CState × Ghost) :
    Prop where
  replay : Replay O x l y
  live : x.1.live = τ.c.live
  /-- Each buffer's owned prefix is in SC memory. -/
  mem : ∀ p : BitVec 64, x.1.mem[p]? = (match x.2.own p with
    | .thread j => bufGet (ownedPrefix x.2 j (τ.buf j)) p
    | _ => none).or τ.c.mem[p]?
  /-- After the replay every thread is at its TSO position, and sees its own bytes as on TSO. -/
  threads : y.1.threads = τ.c.threads
  view : ∀ i p, x.2.own p = .thread i → y.1.mem[p]? = (τ.view i)[p]?
  /-- A buffer is its owned prefix, then its thread's replayed entries, the first a store outside its bytes. -/
  buf : ∀ i, τ.buf i = ownedPrefix x.2 i (τ.buf i) ++ lagOf i l
  first : ∀ i e l1 l2, l = l1 ++ (i, e) :: l2 → (∀ ie ∈ l1, ie.1 ≠ i) → ¬ OwnedEntry x.2 i e
  /-- A replayed thread is dirty after the replay. -/
  dirty : ∀ i e, (i, e) ∈ l → y.2.dirty i = true
  /-- Every buffered byte is data memory. -/
  mapped : ∀ i e, e ∈ τ.buf i → ∀ p, p ∈ e.bytes → p ∈ τ.c.mem

/-- **The goal on TSO**: a coupled state whose replay passes through an SC state in `Q`. -/
def TsoGoal2 (O : Oracle) (Q : CState → Prop) (τ : TState) : Prop :=
  ∃ x l y, Coupled2 O τ x l y ∧ ∃ l1 l2 z, l = l1 ++ l2 ∧ Replay O x l1 z ∧ Replay O z l2 y ∧ Q z.1

/-- SUPERSEDED, false: `Coupled2.threads` compares Kraken's per-thread memory snapshot exactly (counterexample in
`TsoRed3`); `TsoReduction3` replaces it.

**The reduction theorem, corrected**: what the disciplined SC machine with local external calls
inevitably reaches, the x86-TSO machine inevitably reaches on the replay of a coupled state. Its hypotheses are
theorems about Kraken's definitions to prove. -/
def TsoReduction2 (O : Oracle) : Prop :=
  KrakenFrame → KrakenFrameConv → TsoReduction.KrakenKeeps → KrakenStores →
    ∀ (Q : CState → Prop) (σ : CState) (g : Ghost), DEventually2 O (fun x ↦ Q x.1) (σ, g) →
      TEventually O (TsoGoal2 O Q) σ.toT

/-! ## What is proved -/

/-- **A replayed step from a state outside the goal is a forced successor** in every derivation. -/
theorem rstep_succ {O : Oracle} {Q : CState × Ghost → Prop} {i : Nat} {e : Entry} {x x' : CState × Ghost}
    (hq : ¬ Q x) (h : RStep O i e x x') : Succ (dstep2 O) Q x' x := by
  obtain ⟨t, s0, ht, hs, hx, hl, ho, rfl, rfl⟩ := h
  refine ⟨hq, fun P ⟨_, hall⟩ ↦ ?_⟩
  exact (ho.2 _ (((hall i ⟨t, ht, hs⟩).1 t ht hs).2.2 hx hl)).2

/-- A replayed step keeps ownership. -/
theorem RStep.own {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x') :
    x'.2.own = x.2.own := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- A replay keeps ownership. -/
theorem Replay.own {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y) :
    y.2.own = x.2.own := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ hs _ ih => rw [ih, hs.own]

/-- Replays compose. -/
theorem Replay.append {O : Oracle} {x y z : CState × Ghost} {l1 l2 : List (Nat × Entry)} (h1 : Replay O x l1 y)
    (h2 : Replay O y l2 z) : Replay O x (l1 ++ l2) z := by
  induction h1 with
  | nil => exact h2
  | cons _ _ _ _ _ _ hs _ ih => exact .cons _ _ _ _ _ _ hs (ih h2)

/-- **Along a replay from a derivation's state, `Q` holds somewhere or the end is a later state of the derivation.**
-/
theorem Replay.transGen {O : Oracle} {Q : CState × Ghost → Prop} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : Replay O x l y) (hq : ∀ l1 l2 z, l = l1 ++ l2 → Replay O x l1 z → Replay O z l2 y → ¬ Q z)
    (hl : l ≠ []) :
    Relation.TransGen (Succ (dstep2 O) Q) y x := by
  induction h with
  | nil => exact absurd rfl hl
  | cons x x1 y i e l hs hr ih =>
    have h1 : Succ (dstep2 O) Q x1 x := rstep_succ (hq [] _ x rfl (.nil _) (.cons _ _ _ _ _ _ hs hr)) hs
    cases l with
    | nil => cases hr; exact .single h1
    | cons ie l =>
      refine Relation.TransGen.tail (ih (fun l1 l2 z he h1' h2' ↦ ?_) (List.cons_ne_nil _ _)) h1
      exact hq ((i, e) :: l1) l2 z (by rw [he]; rfl) (.cons _ _ _ _ _ _ hs h1') h2'

/-- **At the start the machines are coupled**, with nothing to replay. -/
theorem coupled2_toT (O : Oracle) (σ : CState) (g : Ghost) : Coupled2 O σ.toT (σ, g) [] (σ, g) where
  replay := .nil _
  live := rfl
  mem p := by cases g.own p <;> simp [CState.toT, ownedPrefix, bufGet]
  threads := rfl
  view _ _ _ := rfl
  buf _ := by simp [CState.toT, ownedPrefix, lagOf]
  first _ _ l1 _ h _ := by cases l1 <;> cases h
  dirty _ _ h := by cases h
  mapped _ _ h := by cases h

/-- A start in `Q` is the goal. -/
theorem tsoGoal2_toT {O : Oracle} {Q : CState → Prop} {σ : CState} (g : Ghost) (h : Q σ) :
    TsoGoal2 O Q σ.toT :=
  ⟨_, _, _, coupled2_toT O σ g, [], [], (σ, g), rfl, .nil _, .nil _, h⟩

end

end X86.Conc
