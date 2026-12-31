/-
  LeanVM.Guest.B1.Opening.WalkMatch

  The walk of a flat body, block by block: its events, that they hold, where its loads read and
  the entries it pops.
-/

module

public import LeanVM.Core.Memory.Regions
public import LeanVM.Core.Memory.Straight
import LeanVM.Guest.B1.Sig.PopsKit
public import LeanVM.Guest.Memory.Plain
import Mathlib.Data.List.GetD
public import LeanVM.Guest.Pops
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field

/-!
# Walking a flat body

An iteration of `opening_queries` is atoms, `match`es whose arms are atoms (`walk_window`,
`walk_link`), a dispatch and a conditional call. Its placed form needs its path's events, that
each holds, where each load reads and the entries popped.

* `StmtOkQ rd σ Q s`: an atom that holds, is neither a `HeapBuf` nor a `frameAddr` (`Atom.plain`)
  and, a load, reads where `Q` says; or a `match` whose selector names an arm of such atoms, none
  a witness hint. `BlockOkQ`: every statement of a block;
* `Run rd σ Q ss es ks ps`: the block `ss` falls through along the events `es`, which hold, load
  where `Q` says and pop `ps`, its calls' entries `ks` spliced in. Built from blocks (`Run.block`),
  atoms, calls, conditional calls, dispatches and branches, in sequence (`Run.append`);
* `block_part`: a block's events have no `HeapBuf`, `frameAddr`, run or call.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- An atom that neither loads, allocates nor places a run. -/
def _root_.LeanVM.Core.Atom.quiet : Atom → Bool
  | .load .. => false
  | a => a.plain

/-- A block of quiet atoms. -/
def quietB (ss : List Stmt) : Bool := ss.all fun s ↦ match s with
  | .atom a => a.quiet
  | _ => false

theorem quietB_append (xs ys : List Stmt) : quietB (xs ++ ys) = (quietB xs && quietB ys) :=
  List.all_append

theorem quietB_flatten_map {α : Type} {f : α → List Stmt} : ∀ {l : List α},
    (∀ a ∈ l, quietB (f a) = true) → quietB (l.map f).flatten = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatten_cons, quietB_append, h a (by simp),
      quietB_flatten_map fun b hb => h b (by simp [hb])]
    rfl

/-- The events of an arm of atoms. -/
def armEvs (arm : List Stmt) : List Ev := arm.filterMap fun s ↦ match s with
  | .atom a => some (.atom a)
  | _ => none

/-- The events of a flat statement: a `match`'s taken arm's atoms. -/
noncomputable def fmEvs (σ : Val) : Stmt → List Ev
  | .match_ x arms => armEvs (arms.getD (logG (σ x)) [])
  | s => slEvs σ s

theorem fmEvs_match (σ : Val) (x : V) (arms : List (List Stmt)) :
    fmEvs σ (.match_ x arms) = armEvs (arms.getD (logG (σ x)) []) := rfl

/-- The entries a flat statement pops: an atom's. -/
def stmtPops (rd : Reader) (σ : Val) : Stmt → List Pop
  | .atom a => a.pops rd σ
  | _ => []

theorem stmtPops_match (rd : Reader) (σ : Val) (x : V) (arms : List (List Stmt)) :
    stmtPops rd σ (.match_ x arms) = [] := rfl

/-- The entries a block of atoms and `match`es pops. -/
def blockPops (rd : Reader) (σ : Val) (ss : List Stmt) : List Pop := ss.flatMap (stmtPops rd σ)

variable {rd : Reader} {σ : Val} {Q : E → ℕ → Prop}

/-- **An atom of a block**: it holds, is plain, and a load reads where `Q` says. -/
def AtomOkQ (rd : Reader) (σ : Val) (Q : E → ℕ → Prop) (a : Atom) : Prop :=
  a.Holds rd σ ∧ a.plain = true ∧ ∀ d p off, a = .load d p off → Q (σ p) off

/-- **A statement of a block**: such an atom, or a `match` whose selector names an arm of such
atoms, none a witness hint. -/
def StmtOkQ (rd : Reader) (σ : Val) (Q : E → ℕ → Prop) : Stmt → Prop
  | .atom a => AtomOkQ rd σ Q a
  | .match_ x arms => ∃ j < arms.length, j < 2 ^ 64 - 1 ∧ σ x = ofK (addressOfIndex j) ∧
      ∀ s ∈ arms.getD j [], ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = []
  | _ => False

/-- Every statement of the block is `StmtOkQ`. -/
def BlockOkQ (rd : Reader) (σ : Val) (Q : E → ℕ → Prop) (ss : List Stmt) : Prop :=
  ∀ s ∈ ss, StmtOkQ rd σ Q s

theorem blockOkQ_nil : BlockOkQ rd σ Q [] := fun _ h ↦ absurd h (by simp)

theorem blockOkQ_append {xs ys : List Stmt} :
    BlockOkQ rd σ Q (xs ++ ys) ↔ BlockOkQ rd σ Q xs ∧ BlockOkQ rd σ Q ys := by
  simp only [BlockOkQ, List.mem_append]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun h s hs ↦ hs.elim (h.1 s) (h.2 s)⟩

theorem blockOkQ_cons {s : Stmt} {ss : List Stmt} :
    BlockOkQ rd σ Q (s :: ss) ↔ StmtOkQ rd σ Q s ∧ BlockOkQ rd σ Q ss := by
  simp only [BlockOkQ, List.mem_cons]
  exact ⟨fun h ↦ ⟨h s (Or.inl rfl), fun t ht ↦ h t (Or.inr ht)⟩,
    fun h t ht ↦ ht.elim (fun e ↦ e ▸ h.1) (h.2 t)⟩

theorem blockOkQ_map {α : Type} {l : List α} {f : α → Stmt} :
    BlockOkQ rd σ Q (l.map f) ↔ ∀ i ∈ l, StmtOkQ rd σ Q (f i) := by
  simp only [BlockOkQ, List.mem_map]
  exact ⟨fun h i hi ↦ h _ ⟨i, hi, rfl⟩, fun h s ⟨i, hi, e⟩ ↦ e ▸ h i hi⟩

theorem BlockOkQ.mono {Q' : E → ℕ → Prop} {ss : List Stmt} (h : BlockOkQ rd σ Q ss)
    (hQ : ∀ p off, Q p off → Q' p off) : BlockOkQ rd σ Q' ss := fun s hs ↦ by
  have hs' := h s hs
  match s, hs' with
  | .atom a, ⟨h1, h2, h3⟩ => exact ⟨h1, h2, fun d p off e ↦ hQ _ _ (h3 d p off e)⟩
  | .match_ x arms, ⟨j, hj, hj64, hx, harm⟩ =>
    refine ⟨j, hj, hj64, hx, fun t ht ↦ ?_⟩
    obtain ⟨a, rfl, ⟨h1, h2, h3⟩, hp⟩ := harm t ht
    exact ⟨a, rfl, ⟨h1, h2, fun d p off e ↦ hQ _ _ (h3 d p off e)⟩, hp⟩

/-- A block of atoms: each holds, is plain and loads where `Q` says. -/
theorem blockOkQ_of_atoms {ss : List Stmt} (hA : ∀ s ∈ ss, ∃ a, s = .atom a)
    (h : ∀ a, Stmt.atom a ∈ ss → AtomOkQ rd σ Q a) : BlockOkQ rd σ Q ss := fun s hs ↦ by
  obtain ⟨a, rfl⟩ := hA s hs
  exact h a hs

theorem atomOkQ_of_quiet {a : Atom} (h : a.Holds rd σ) (hq : a.quiet = true) :
    AtomOkQ rd σ Q a := by
  refine ⟨h, ?_, fun d p off e ↦ ?_⟩
  · cases a <;> first | exact hq | rfl
  · subst e; simp [Atom.quiet] at hq

theorem atomOkQ_load {d p : V} {off : ℕ} (h : LoadHolds rd (σ p) off (σ d)) (hQ : Q (σ p) off) :
    AtomOkQ rd σ Q (.load d p off) :=
  ⟨h, rfl, fun _ _ _ e ↦ by cases e; exact hQ⟩

/-- A block of quiet atoms that hold. -/
theorem blockOkQ_of_quiet {ss : List Stmt} (hq : quietB ss = true)
    (h : ∀ a, Stmt.atom a ∈ ss → a.Holds rd σ) : BlockOkQ rd σ Q ss := fun s hs ↦ by
  have hs' := List.all_eq_true.mp hq s hs
  match s, hs' with
  | .atom a, hs' => exact atomOkQ_of_quiet (h a hs) hs'

/-! ## A statement's events -/

theorem walk_armAtoms (σ : Val) : ∀ arm : List Stmt, (∀ s ∈ arm, ∃ a, s = .atom a) →
    walk σ arm = .fall (armEvs arm)
  | [], _ => rfl
  | s :: arm, h => by
    obtain ⟨a, rfl⟩ := h s (by simp)
    rw [walk, walk1, walk_armAtoms σ arm fun t ht ↦ h t (by simp [ht]), Out.seq, Out.pre]
    rfl

theorem walkArms_at (σ : Val) (x : V) : ∀ (arms : List (List Stmt)) (j i : ℕ) (hi : i < arms.length),
    σ x = ofK (addressOfIndex (j + i)) → j + i < 2 ^ 64 - 1 → walkArms σ x j arms = walk σ arms[i]
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | a :: as, j, i, hi, hxi, hlt => by
    unfold walkArms
    cases i with
    | zero => rw [ite_eq_left (by simpa using hxi)]; rfl
    | succ i =>
      rw [ite_eq_right (fun h => by
        have := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
          (ofK_injective (h.symm.trans hxi))
        omega)]
      exact walkArms_at σ x as (j + 1) i (by simpa using hi) (by rw [hxi]; congr 2; omega) (by omega)

/-- A block's statement falls through along its events. -/
theorem walk1_stmtOkQ : ∀ s : Stmt, StmtOkQ rd σ Q s → walk1 σ s = .fall (fmEvs σ s)
  | .atom _, _ => rfl
  | .match_ x arms, ⟨j, hj, hj64, hx, harm⟩ => by
    rw [List.getD_eq_getElem _ _ hj] at harm
    rw [walk1, walkArms_at σ x arms 0 j hj (by rw [Nat.zero_add]; exact hx) (by omega),
      walk_armAtoms σ _ fun s hs ↦ (harm s hs).imp fun _ h ↦ h.1, fmEvs_match, hx, logG_spec hj64,
      List.getD_eq_getElem _ _ hj]

/-- A block's statement's events are its atoms, each `AtomOkQ`. -/
theorem fmEvs_stmtOkQ : ∀ s : Stmt, StmtOkQ rd σ Q s →
    ∀ e ∈ fmEvs σ s, ∃ a, e = .atom a ∧ AtomOkQ rd σ Q a
  | .atom a, h, e, he => by
    simp only [fmEvs, slEvs, List.mem_singleton] at he
    exact ⟨a, he, h⟩
  | .match_ x arms, ⟨j, hj, hj64, hx, harm⟩, e, he => by
    rw [fmEvs_match, hx, logG_spec hj64] at he
    obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp he
    obtain ⟨a, rfl, ha, -⟩ := harm s hs
    simp only [Option.some.injEq] at he
    exact ⟨a, he.symm, ha⟩

/-- A block's statement's events pop its entries. -/
theorem evPops_stmtOkQ : ∀ s : Stmt, StmtOkQ rd σ Q s →
    evPops rd σ (fmEvs σ s) = stmtPops rd σ s
  | .atom a, _ => by simp [fmEvs, slEvs, evPops, stmtPops, Ev.pops]
  | .match_ x arms, ⟨j, hj, hj64, hx, harm⟩ => by
    rw [fmEvs_match, hx, logG_spec hj64, stmtPops_match, evPops, List.flatMap_eq_nil_iff]
    intro e he
    obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp he
    obtain ⟨a, rfl, -, hp⟩ := harm s hs
    simp only [Option.some.injEq] at he
    rw [← he]
    exact hp

/-! ## A block's events -/

theorem walk_blockOkQ : ∀ {ss : List Stmt}, BlockOkQ rd σ Q ss →
    walk σ ss = .fall (ss.flatMap (fmEvs σ))
  | [], _ => rfl
  | s :: ss, h => by
    rw [blockOkQ_cons] at h
    rw [walk, walk1_stmtOkQ s h.1, walk_blockOkQ h.2, Out.seq, Out.pre, List.flatMap_cons]

theorem evs_blockOkQ {ss : List Stmt} (h : BlockOkQ rd σ Q ss) :
    ∀ e ∈ ss.flatMap (fmEvs σ), ∃ a, e = .atom a ∧ AtomOkQ rd σ Q a := fun e he ↦ by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
  exact fmEvs_stmtOkQ s (h s hs) e he

theorem evPops_blockOkQ : ∀ {ss : List Stmt}, BlockOkQ rd σ Q ss →
    evPops rd σ (ss.flatMap (fmEvs σ)) = blockPops rd σ ss
  | [], _ => rfl
  | s :: ss, h => by
    rw [blockOkQ_cons] at h
    rw [List.flatMap_cons, evPops_append, evPops_stmtOkQ s h.1, evPops_blockOkQ h.2]
    rfl

/-- A part of the events that no plain atom has. -/
def PlainF {β : Type} (F : Ev → Option β) : Prop := ∀ a : Atom, a.plain = true → F (.atom a) = none

/-- **A block's events have no part a plain atom lacks.** -/
theorem block_part {β : Type} {F : Ev → Option β} (hF : PlainF F) {ss : List Stmt}
    (h : BlockOkQ rd σ Q ss) : (ss.flatMap (fmEvs σ)).filterMap F = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, rfl, -, hp, -⟩ := evs_blockOkQ h e he
  exact hF a hp

theorem plainF_allocDst : PlainF Ev.allocDst? := fun a h ↦ by
  cases a with
  | hint hk => cases hk <;> first | rfl | simp [Atom.plain] at h
  | _ => rfl

theorem plainF_alloc (σ : Val) : PlainF (Ev.alloc? σ) := fun a h ↦ by
  cases a with
  | hint hk => cases hk <;> first | rfl | simp [Atom.plain] at h
  | _ => rfl

theorem plainF_addr : PlainF Ev.addr? := fun a h ↦ by
  cases a with
  | frameAddr => simp [Atom.plain] at h
  | hint hk => cases hk <;> rfl
  | _ => rfl

theorem plainF_run : PlainF Ev.run? := fun a h ↦ by
  cases a with
  | frameAddr => simp [Atom.plain] at h
  | hint hk => cases hk <;> rfl
  | _ => rfl

theorem plainF_call : PlainF Ev.call? := fun _ _ ↦ rfl

theorem block_calls {ss : List Stmt} (h : BlockOkQ rd σ Q ss) : calls (ss.flatMap (fmEvs σ)) = [] :=
  block_part plainF_call h

/-! ## Runs -/

/-- **The block `ss` falls through along `es`**, which hold, load where `Q` says and pop `ps`, the
calls' entries `ks` spliced in. -/
structure Run (rd : Reader) (σ : Val) (Q : E → ℕ → Prop) (ss : List Stmt) (es : List Ev)
    (ks : List (List Pop)) (ps : List Pop) : Prop where
  falls : walk σ ss = .fall es
  holds : ∀ e ∈ es, e.Holds rd σ
  loads : ∀ A ∈ loadAddrs σ es, ∃ p off, Q p off ∧ A = p.limb 0 * addressOfIndex off
  nk : (calls es).length = ks.length
  pops : splice rd σ es ks = ps

theorem Run.nil : Run rd σ Q [] [] [] [] :=
  ⟨rfl, fun _ h ↦ absurd h (by simp), fun _ h ↦ absurd h (by simp [loadAddrs]), rfl, rfl⟩

theorem Run.append {xs ys : List Stmt} {es es' : List Ev} {ks ks' : List (List Pop)}
    {p q : List Pop} (hx : Run rd σ Q xs es ks p) (hy : Run rd σ Q ys es' ks' q) :
    Run rd σ Q (xs ++ ys) (es ++ es') (ks ++ ks') (p ++ q) where
  falls := by rw [walk_append_fall ys hx.falls, hy.falls, Out.pre]
  holds := fun e he ↦ (List.mem_append.mp he).elim (hx.holds e) (hy.holds e)
  loads := fun A hA ↦ by
    rw [loadAddrs, List.filterMap_append] at hA
    exact (List.mem_append.mp hA).elim (hx.loads A) (hy.loads A)
  nk := by rw [calls_append', List.length_append, List.length_append, hx.nk, hy.nk]
  pops := by rw [splice_append es es' ks ks' hx.nk, hx.pops, hy.pops]

theorem Run.congr {ss ss' : List Stmt} {es es' : List Ev} {ks ks' : List (List Pop)}
    {p p' : List Pop} (h : Run rd σ Q ss es ks p) (e1 : ss = ss') (e2 : es = es') (e3 : ks = ks')
    (e4 : p = p') : Run rd σ Q ss' es' ks' p' := by
  subst e1 e2 e3 e4; exact h

/-- **A block of atoms and `match`es.** -/
theorem Run.block {ss : List Stmt} (h : BlockOkQ rd σ Q ss) :
    Run rd σ Q ss (ss.flatMap (fmEvs σ)) [] (blockPops rd σ ss) where
  falls := walk_blockOkQ h
  holds := fun e he ↦ by
    obtain ⟨a, rfl, ha, -⟩ := evs_blockOkQ h e he
    exact ha
  loads := fun A hA ↦ by
    obtain ⟨e, he, hA⟩ := List.mem_filterMap.mp hA
    obtain ⟨a, rfl, -, -, hl⟩ := evs_blockOkQ h e he
    cases a with
    | load d p off =>
      simp only [Ev.loadAddr?, Option.some.injEq] at hA
      exact ⟨σ p, off, hl d p off rfl, hA.symm⟩
    | _ => simp [Ev.loadAddr?] at hA
  nk := by rw [block_calls h]; rfl
  pops := by rw [splice_nil_of_calls _ (block_calls h), evPops_blockOkQ h]

/-- **An atom**, any: it holds, and a load reads where `Q` says. -/
theorem Run.atom {a : Atom} (h : a.Holds rd σ) (hQ : ∀ d p off, a = .load d p off → Q (σ p) off) :
    Run rd σ Q [.atom a] [.atom a] [] (a.pops rd σ) where
  falls := rfl
  holds := fun e he ↦ by rw [List.mem_singleton.mp he]; exact h
  loads := fun A hA ↦ by
    cases a with
    | load d p off =>
      simp only [loadAddrs, List.filterMap_cons, Ev.loadAddr?, List.filterMap_nil,
        List.mem_singleton] at hA
      exact ⟨σ p, off, hQ d p off rfl, hA⟩
    | _ => simp [loadAddrs, Ev.loadAddr?] at hA
  nk := rfl
  pops := by simp [splice]

/-- **A call** pops its callee's entries `k`. -/
theorem Run.call (f : FnId) (args rets : List V) (k : List Pop) :
    Run rd σ Q [.call f args rets] [.call f args rets] [k] k where
  falls := rfl
  holds := fun e he ↦ by rw [List.mem_singleton.mp he]; trivial
  loads := fun A hA ↦ by simp [loadAddrs, Ev.loadAddr?] at hA
  nk := rfl
  pops := by simp [splice]

/-- **A conditional call** pops its callee's entries `k`, a phantom's when not taken. -/
theorem Run.callIf {c : V} (hK : IsInK (σ c)) (f : FnId) (args : List V) (k : List Pop) :
    Run rd σ Q [.callIf c f args] [.inK c, if σ c = 0 then .skip f args else .call f args []]
      [k] k where
  falls := rfl
  holds := fun e he ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hK
    · split <;> trivial
  loads := fun A hA ↦ by
    by_cases h0 : σ c = 0 <;> simp [loadAddrs, Ev.loadAddr?, h0] at hA
  nk := by split <;> rfl
  pops := by split <;> simp [splice]

/-- **A fused dispatch** calls the callee its selector names, popping its entries `k`. -/
theorem Run.dispatch {x : V} {fs : List FnId} {j : ℕ} (hj : j < fs.length)
    (hfl : fs.length ≤ 2 ^ 64 - 1) (hx : σ x = ofK (addressOfIndex j)) (args rets : List V)
    (k : List Pop) :
    Run rd σ Q [.dispatch x fs args rets] [.call fs[j]! args rets] [k] k where
  falls := by
    rw [walk, walk1, Memory.pick_eq σ x args rets fs 0 j hj (by omega) (by rw [Nat.zero_add]; exact hx)]
    rfl
  holds := fun e he ↦ by rw [List.mem_singleton.mp he]; trivial
  loads := fun A hA ↦ by simp [loadAddrs, Ev.loadAddr?] at hA
  nk := rfl
  pops := by simp [splice]

/-- **A branch** runs the block its condition takes. -/
theorem Run.ite {c : V} {z n : List Stmt} {es : List Ev} {ks : List (List Pop)} {p : List Pop}
    (hK : IsInK (σ c)) (h : Run rd σ Q (if σ c = 0 then z else n) es ks p) :
    Run rd σ Q [.ite c z n] (.inK c :: es) ks p where
  falls := by
    have hw := h.falls
    rw [walk, walk1]
    split_ifs at hw ⊢ <;> simp [hw, Out.seq, Out.pre, walk]
  holds := fun e he ↦ by
    rcases List.mem_cons.mp he with rfl | he
    · exact hK
    · exact h.holds e he
  loads := fun A hA ↦ h.loads A (by simpa [loadAddrs, Ev.loadAddr?] using hA)
  nk := by simpa only [calls, List.filterMap_cons, Ev.call?] using h.nk
  pops := by simpa [splice] using h.pops

/-- **A body: a run, then its return.** -/
theorem Run.ret {ss : List Stmt} {es : List Ev} {ks : List (List Pop)} {p : List Pop}
    (h : Run rd σ Q ss es ks p) (vs : List V) : walk σ (ss ++ [.ret vs]) = .ret es vs := by
  rw [walk_append_fall _ h.falls]
  simp [walk, walk1, Out.seq, Out.pre]

/-- The entries of a block of atoms, none a witness hint, are none. -/
theorem blockPops_nil_of {ss : List Stmt}
    (h : ∀ s ∈ ss, stmtPops rd σ s = []) : blockPops rd σ ss = [] :=
  List.flatMap_eq_nil_iff.mpr h

theorem blockPops_append (xs ys : List Stmt) :
    blockPops rd σ (xs ++ ys) = blockPops rd σ xs ++ blockPops rd σ ys := List.flatMap_append

end
end LeanVM.Guest.B1
