/-
  LeanVM.Guest.B1.Pcs.RunLeaf

  A leaf of atoms that returns the address of one run of its frame, placed with its pops and exact:
  the tool of the placed lemmas of `shake_window`, `shake_part`, `pcs_leaf0` and `pcs_leaf1`.
-/

module

public import LeanVM.Guest.B1.Pcs.Placed
public import LeanVM.Guest.B1.Main.RelAtInE
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.Exact.Free
import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.B1.Sig.PopsKit
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Memory.LowDef

/-!
# A leaf returning a run of its frame, placed

`shake_window`, `shake_part`, `pcs_leaf0` and `pcs_leaf1` are bodies of atoms and a return, with no
callee and no `HeapBuf`. Each returns the address of one run of its frame (`frameAddr`): a window's
run, a leaf's last sponge state. Its caller reads the run, so the run is the call's output layout,
at an address the callee's frame pointer names.

* `atomsOf`, `popsOf`: a block's atoms and the entries they pop, with `popsOf_append`,
  `popsOf_flatten_map`, `popsOf_eq_nil`.
* `pops_of_valid_atoms`: a valid tree of such a function is one node, which pops its atoms'
  entries at a valuation satisfying them.
* `PopsExact ps`: the tree's predicate of these lemmas: it pops `ps` stream by stream and every
  node is exact.
* **`runLeaf_placedF`**: such a function is complete placed at every frame pointer `fp`, within
  its frame, returning the address `fp + cert f R` with the run's words `cells` as its output
  layout, from a valuation on each memory that holds the run and the caller's words: its atoms
  hold, the run's address is the frame's, its loads are in the caller's words, its pops are `ps`
  and its atoms are exact.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## A block's atoms and pops -/

/-- A statement's atom. -/
def atomOf? : Stmt → Option Atom
  | .atom a => some a
  | _ => none

/-- The atoms of a block. -/
def atomsOf (ss : List Stmt) : List Atom := ss.filterMap atomOf?

theorem mem_atomsOf {ss : List Stmt} {a : Atom} : a ∈ atomsOf ss ↔ Stmt.atom a ∈ ss := by
  unfold atomsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, he⟩
    cases s <;> simp only [atomOf?, Option.some.injEq, reduceCtorEq] at he
    exact he ▸ hs
  · exact fun h ↦ ⟨_, h, rfl⟩

theorem map_atomsOf : ∀ {ss : List Stmt}, AllAtoms ss → (atomsOf ss).map Stmt.atom = ss
  | [], _ => rfl
  | s :: ss, h => by
    obtain ⟨a, rfl⟩ := h s (by simp)
    have ih := map_atomsOf (ss := ss) fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    simp only [atomsOf, List.filterMap_cons, atomOf?, List.map_cons] at ih ⊢
    rw [ih]

theorem atomsOf_append (xs ys : List Stmt) : atomsOf (xs ++ ys) = atomsOf xs ++ atomsOf ys :=
  List.filterMap_append

/-- The entries a block's atoms pop, in order. -/
def popsOf (rd : Reader) (σ : Val) (ss : List Stmt) : List Pop :=
  (atomsOf ss).flatMap (Atom.pops rd σ)

theorem popsOf_nil (rd : Reader) (σ : Val) : popsOf rd σ [] = [] := rfl

theorem popsOf_append (rd : Reader) (σ : Val) (xs ys : List Stmt) :
    popsOf rd σ (xs ++ ys) = popsOf rd σ xs ++ popsOf rd σ ys := by
  rw [popsOf, atomsOf_append, List.flatMap_append]
  rfl

theorem popsOf_flatten_map (rd : Reader) (σ : Val) {α : Type} (f : α → List Stmt) :
    ∀ l : List α, popsOf rd σ (l.map f).flatten = l.flatMap fun a ↦ popsOf rd σ (f a)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.flatten_cons, popsOf_append, popsOf_flatten_map rd σ f l,
      List.flatMap_cons]

/-- A block none of whose atoms pops an entry pops nothing. -/
theorem popsOf_eq_nil {rd : Reader} {σ : Val} {ss : List Stmt}
    (h : ∀ a, Stmt.atom a ∈ ss → a.pops rd σ = []) : popsOf rd σ ss = [] :=
  List.flatMap_eq_nil_iff.mpr fun a ha ↦ h a (mem_atomsOf.mp ha)

/-! ## A closed block's shape -/

/-- An atom's witness hint into frame cells: its stream and cells. -/
def atomWit : Atom → List (String × List V)
  | .hint (.witness s (.stack vs)) => [(s, vs)]
  | _ => []

/-- A witness hint into the heap. -/
def heapWitB : Atom → Bool
  | .hint (.witness _ (.heap ..)) => true
  | _ => false

theorem pops_of_atomWit (rd : Reader) (σ : Val) {a : Atom} (h : heapWitB a = false) :
    a.pops rd σ = (atomWit a).map fun w ↦ (w.1, w.2.map σ) := by
  cases a with
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack vs => rfl
      | heap p off len => exact absurd h (by simp [heapWitB])
    | _ => rfl
  | _ => rfl

/-- The witness hints of a block, into frame cells. -/
def witsOf (ss : List Stmt) : List (String × List V) := (atomsOf ss).flatMap atomWit

/-- **A block's pops from its witness hints**, none of them into the heap: each pops its cells'
words. -/
theorem popsOf_of_wits (rd : Reader) (σ : Val) {ss : List Stmt}
    (h : (atomsOf ss).all (fun a ↦ !heapWitB a) = true) :
    popsOf rd σ ss = (witsOf ss).map fun w ↦ (w.1, w.2.map σ) := by
  have h' : ∀ a ∈ atomsOf ss, heapWitB a = false := fun a ha ↦ by
    have := List.all_eq_true.mp h a ha
    simpa using this
  unfold popsOf witsOf
  generalize atomsOf ss = as at h'
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append,
        pops_of_atomWit rd σ (h' a (by simp)),
      ih fun b hb ↦ h' b (by simp [hb])]

/-- The loads of a block: pointer and offset. -/
def loadsOf (ss : List Stmt) : List (V × ℕ) := (atomsOf ss).filterMap atomLoad?

/-- The `frameAddr`s of a block: pointer and first cell. -/
def addrsOf (ss : List Stmt) : List (V × V) := (atomsOf ss).filterMap atomAddr?

/-- The runs of a block: first cell and length. -/
def runsOf (ss : List Stmt) : List (V × ℕ) := (atomsOf ss).filterMap atomRun?

theorem mem_loadsOf {ss : List Stmt} {a : Atom} {q : V × ℕ} (ha : Stmt.atom a ∈ ss)
    (hq : atomLoad? a = some q) : q ∈ loadsOf ss :=
  List.mem_filterMap.mpr ⟨a, mem_atomsOf.mpr ha, hq⟩

theorem mem_addrsOf {ss : List Stmt} {a : Atom} {q : V × V} (ha : Stmt.atom a ∈ ss)
    (hq : atomAddr? a = some q) : q ∈ addrsOf ss :=
  List.mem_filterMap.mpr ⟨a, mem_atomsOf.mpr ha, hq⟩

theorem exists_of_mem_runsOf {ss : List Stmt} {q : V × ℕ} (hq : q ∈ runsOf ss) :
    ∃ a, Stmt.atom a ∈ ss ∧ atomRun? a = some q := by
  obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hq
  exact ⟨a, mem_atomsOf.mp ha, h⟩

theorem noAlloc_of_all {ss : List Stmt} (h : (atomsOf ss).all (fun a ↦ !atomAllocB a) = true)
    {a : Atom} (ha : Stmt.atom a ∈ ss) : atomAllocB a = false := by
  have := List.all_eq_true.mp h a (mem_atomsOf.mpr ha)
  simpa using this

/-! ## A valid tree of a block of atoms -/

/-- **A valid tree of a function whose body is atoms and a return is one node**, at a valuation
that holds its arguments and results and satisfies its atoms: it pops its atoms' entries. -/
theorem pops_of_valid_atoms {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {ss : List Stmt} {vs : List V} (hb : fn.body = ss ⧺ [.ret vs]) (hss : AllAtoms ss) {t : Tree}
    {rd : Reader} {args rets : List E} (hn : t.name = f)
    (hv : t.Valid coreProgram rd args rets) :
    ∃ σ : Val, t.pops coreProgram rd = popsOf rd σ ss ∧ fn.params.map σ = args ∧
      vs.map σ = rets ∧ ∀ a, Stmt.atom a ∈ ss → a.Holds rd σ := by
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    obtain ⟨fn', hf', hp, es, vs', hwk, hr, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    have hbody : fn.body = (atomsOf ss).map Stmt.atom ++ [.ret vs] := by rw [map_atomsOf hss, hb]
    have hw : walk σ fn.body = .ret ((atomsOf ss).map Ev.atom) vs := by
      rw [hbody]
      exact Memory.walk_atoms σ _ vs
    rw [hw, LeanVM.Guest.Memory.Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    rw [Memory.calls_atoms] at hk
    cases kids with
    | cons _ _ => exact hk.elim
    | nil =>
      have hk0 : Tree.popsKids coreProgram rd [] = [] := rfl
      refine ⟨σ, ?_, hp, hr, fun a ha ↦ hes (.atom a) (List.mem_map_of_mem (mem_atomsOf.mpr ha))⟩
      rw [Tree.pops_node hf hw, hk0, splice_nil_of_calls _ (Memory.calls_atoms _),
        Digest.vp_evPops_atoms]
      rfl

/-! ## The tree's predicate -/

/-- **The tree pops `ps`, stream by stream, and every node of it is exact.** -/
def PopsExact (ps : List Pop) : Reader → Tree → Prop := fun rd t ↦
  SameStreams (t.pops coreProgram rd) ps ∧ t.Every (ExactAt coreProgram rd)

/-! ## The leaf -/

/-- **A leaf of atoms returning the address of a run of its frame is complete placed**, at every
frame pointer, within its frame: its output layout is the run's words `cells` at the run's place
in the frame, and its tree pops `ps` and is exact. -/
theorem runLeaf_placedF {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {ss : List Stmt} {vs : List V}
    (hb : fn.body = ss ⧺ [.ret vs]) (hss : AllAtoms ss)
    (hna : ∀ a, Stmt.atom a ∈ ss → atomAllocB a = false) {R : V} {m : ℕ}
    (hrun : ∃ a, Stmt.atom a ∈ ss ∧ atomRun? a = some (R, m))
    (hfit : cert f R + m ≤ fs f) {Lin : Layout} {args cells : List E} (hcells : cells.length = m)
    {ps : List Pop}
    (hσ : ∀ fp rd, LowDef κ rd → MemL rd [(fp + cert f R, cells)] → MemL rd Lin →
      ∃ σ : Val, fn.params.map σ = args ∧ vs.map σ = [ofK (addressOfIndex (fp + cert f R))] ∧
        (∀ a, Stmt.atom a ∈ ss → a.Holds rd σ) ∧
        (∀ a, Stmt.atom a ∈ ss → ∀ q, atomAddr? a = some q →
          σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ a, Stmt.atom a ∈ ss → ∀ q, atomLoad? a = some q →
          ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ RegionL Lin i) ∧
        popsOf rd σ ss = ps ∧ ∀ a, Stmt.atom a ∈ ss → a.Exact rd σ) :
    CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args
      (fun fp rets Lout ↦ rets = [ofK (addressOfIndex (fp + cert f R))] ∧
        Lout = [(fp + cert f R, cells)])
      (PopsExact ps) (fs f) := by
  intro fp
  refine ⟨fs f, [], _, _, le_rfl, ⟨rfl, rfl⟩, ?_, ?_, fun rd hlow hL ↦ ?_⟩
  · intro q hq
    rw [List.append_nil, List.mem_singleton] at hq
    subst hq
    refine ⟨Nat.le_add_right _ _, ?_⟩
    show fp + cert f R + cells.length ≤ fp + fs f
    rw [hcells]
    omega
  · rw [List.append_nil]
    exact List.pairwise_singleton _ _
  rw [List.append_nil] at hL
  obtain ⟨hLo, hLi⟩ := Main.memL_append.mp hL
  obtain ⟨σ, hp, hr, hh, haddr, hld, hps, hex⟩ := hσ fp rd hlow hLo hLi
  have hbody : fn.body = (atomsOf ss).map Stmt.atom ++ [.ret vs] := by rw [map_atomsOf hss, hb]
  have hw : walk σ fn.body = .ret ((atomsOf ss).map Ev.atom) vs := by
    rw [hbody]
    exact Memory.walk_atoms σ _ vs
  have hna' : (atomsOf ss).all (fun a ↦ !atomAllocB a) = true :=
    List.all_eq_true.mpr fun a ha ↦ by rw [hna a (mem_atomsOf.mp ha)]; rfl
  have hal : allocs σ ((atomsOf ss).map Ev.atom) = [] := Memory.allocs_atoms σ hna'
  have hown : ∀ i, RegionL [(fp + cert f R, cells)] i →
      ownData cert fp (fp + fs f) f (allocs σ ((atomsOf ss).map Ev.atom))
        ((atomsOf ss).map Ev.atom) i ∨ False := by
    rintro i ⟨q, hq, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨a, ha, hra⟩ := hrun
    refine Or.inl (Or.inr ⟨(R, m), ?_, h1, ?_⟩)
    · rw [runs_atoms]
      exact List.mem_filterMap.mpr ⟨a, mem_atomsOf.mpr ha, hra⟩
    · show i < fp + cert f R + m
      rw [← hcells]
      exact h2
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (rd := rd) (σ := σ)
    (Q := ExactAt coreProgram rd) (R := RegionL Lin) (D := RegionL [(fp + cert f R, cells)])
    (Dk := fun _ ↦ False) (N := 0) (fp := fp) (pss := []) (ps := ps) coreProgram_wf hf
    (Or.inr (Memory.calls_atoms _)) hp hw hr
    (holds_atoms fun a ha ↦ hh a (mem_atomsOf.mp ha))
    (by rw [Memory.allocDsts_atoms hna', hal]; rfl)
    (by
      rw [addrs_atoms]
      intro q hq
      obtain ⟨a, ha, hq⟩ := List.mem_filterMap.mp hq
      exact haddr a (mem_atomsOf.mp ha) q hq)
    (by rw [Memory.calls_atoms]; exact ⟨rfl, fun _ h ↦ h⟩)
    (fun A hA ↦ by
      rw [loadAddrs_atoms] at hA
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
      obtain ⟨a, ha, hq⟩ := List.mem_filterMap.mp hq
      obtain ⟨i, hi, hR⟩ := hld a (mem_atomsOf.mp ha) q hq
      exact ⟨i, hi, Or.inr (Or.inl hR)⟩)
    hown
    (by
      rw [splice_nil_of_calls _ (Memory.calls_atoms _), Digest.vp_evPops_atoms]
      exact hps)
    (exactAt_of_walk hf hw fun e he ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact hex a (mem_atomsOf.mp ha))
  rw [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h
  obtain ⟨t, ht, hpops, hE⟩ := h
  refine ⟨t, ht, ?_⟩
  show SameStreams (t.pops coreProgram rd) ps ∧ t.Every (ExactAt coreProgram rd)
  exact ⟨by rw [hpops]; exact fun _ ↦ rfl, hE⟩

end
end LeanVM.Guest.B1.Pcs
