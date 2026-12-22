module

public import ProverAsm.Model.Execute.Link

/-!
# Order-independence of puts and links

The merge of a segment replays its events in another order than the serial run made them
(`MergeStep.lean`). This module shows that the order of a batch of writes and links does not
matter: a batch that succeeds in one order succeeds in every order, with a memory the run cannot
tell apart (`Exec.Mem.Equiv`: every cell's value, `used`, and which unwritten cells share a class),
and a batch run from two such memories gives two such memories.

- `MemOp`: a write (`Exec.Mem.put`) or a link (cell-mode `DEREF`, `specDerefCell`); `applyAll`
  runs a list of them.
- `Exec.Mem.Good`: the classes' member lists hold their cells (`WF`), and no cell at or above
  `used` is written or in a class (`MemRel.above`). `WF` alone does not suffice: a class `{3, 9}`
  without a value and `used = 0` give `used = 4` after `put 3 v; link 9 1` and `used = 10` after
  `link 9 1; put 3 v`.
- `applyAll_perm`, `applyAll_congr`: the theorems.

The proof reads a memory as a record of what was done to it (`Reorder.Abs`): links as edges, writes
as values given to cells, and `used`. Adding an operation to the record commutes with adding
another, so the record of a batch does not depend on its order (`Abs.addAll_perm`). A memory
`Models` a record when its cells' values are the values given to their cells' components, its
`used` is the record's, and two unwritten cells share a class when they are one touched
component. Each operation keeps that (`Models.step`), or fails exactly when the record gives a
component two values, which adding more operations does not undo.
-/

namespace LeanVM.Prover.Exec.Mem

open LeanVM.Parameters

@[expose] public section

/-- Cells `a` and `b` in one link class. -/
def SameClass (m : Mem) (a b : Nat) : Prop := ∃ k, m.clsOf a = some k ∧ m.clsOf b = some k

/-- What the run reads of a memory: each cell's value, `used`, and which unwritten cells share a
class. -/
def Equiv (m m' : Mem) : Prop :=
  (∀ c, m.get c = m'.get c) ∧ m.used = m'.used ∧
    ∀ a b, m.get a = none → m.get b = none → (m.SameClass a b ↔ m'.SameClass a b)

/-- The memory's classes are well formed, and `used` covers its written and linked cells. -/
structure Good (m : Mem) : Prop where
  wf : ProverAsm.SpecMem.WF m
  above : ∀ c, m.used ≤ c → m.get c = none ∧ m.clsOf c = none

theorem Equiv.refl (m : Mem) : m.Equiv m := ⟨fun _ ↦ rfl, rfl, fun _ _ _ _ ↦ Iff.rfl⟩

theorem Equiv.symm {m m' : Mem} (h : m.Equiv m') : m'.Equiv m :=
  ⟨fun c ↦ (h.1 c).symm, h.2.1.symm, fun a b ha hb ↦
    (h.2.2 a b ((h.1 a).trans ha) ((h.1 b).trans hb)).symm⟩

theorem Equiv.trans {m m' m'' : Mem} (h : m.Equiv m') (h' : m'.Equiv m'') : m.Equiv m'' :=
  ⟨fun c ↦ (h.1 c).trans (h'.1 c), h.2.1.trans h'.2.1, fun a b ha hb ↦
    (h.2.2 a b ha hb).trans (h'.2.2 a b ((h.1 a).symm.trans ha) ((h.1 b).symm.trans hb))⟩

/-- Two cells of a class hold its value. -/
theorem SameClass.get_eq {m : Mem} {a b : Nat} (h : m.SameClass a b) : m.get a = m.get b := by
  obtain ⟨k, ha, hb⟩ := h
  rw [get_of_clsOf ha, get_of_clsOf hb]

theorem Good.lt_of_get {m : Mem} (h : m.Good) {c : Nat} {w : E} (hc : m.get c = some w) :
    c < m.used := by
  refine Nat.lt_of_not_le fun hn ↦ ?_
  rw [(h.above c hn).1] at hc
  cases hc

end

end LeanVM.Prover.Exec.Mem

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover Exec.Mem ProverAsm.SpecMem Relation
open ProverAsm.Model.Execute (specDerefCell LinkResult LinkGroup)

@[expose] public section

/-- A write or a link, as the merge replays them. -/
inductive MemOp where
  | put (c : Nat) (v : E)
  | link (a b : Nat)

/-- `put`, or cell-mode `DEREF`. -/
def MemOp.apply : MemOp → Exec.Mem → Except Exec.Fault Exec.Mem
  | .put c v, m => m.put c v
  | .link a b, m => specDerefCell m a b

/-- The operations in turn, stopping at the first fault. -/
def applyAll (ops : List MemOp) (m : Exec.Mem) : Except Exec.Fault Exec.Mem :=
  ops.foldlM (fun m o ↦ o.apply m) m

namespace Reorder

/-- A record of what was done to a memory: links as edges, writes as values given to cells, and
`used`. -/
structure Abs where
  edge : Nat → Nat → Prop
  val : Nat → E → Prop
  used : Nat

namespace Abs

variable {s t : Abs} {a b c x y : Nat} {v w : E}

/-- One component of the links. -/
def Conn (s : Abs) : Nat → Nat → Prop := EqvGen s.edge

/-- `x`'s component was given `v`. -/
def Has (s : Abs) (x : Nat) (v : E) : Prop := ∃ y, s.Conn x y ∧ s.val y v

/-- `x` is at an end of a link. -/
def Touched (s : Abs) (x : Nat) : Prop := ∃ y, s.edge x y ∨ s.edge y x

/-- No component was given two values. -/
def Ok (s : Abs) : Prop := ∀ x v w, s.Has x v → s.Has x w → v = w

/-- The record with one operation more. -/
def add (s : Abs) : MemOp → Abs
  | .put c v => ⟨s.edge, fun x w ↦ s.val x w ∨ (x = c ∧ w = v), max s.used (c + 1)⟩
  | .link a b => ⟨fun x y ↦ s.edge x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a), s.val,
      max s.used (max a b + 1)⟩

/-- The record with the operations added in turn. -/
def addAll (s : Abs) (ops : List MemOp) : Abs := ops.foldl add s

/-- `t` records at least what `s` does. -/
def Le (s t : Abs) : Prop := (∀ x y, s.edge x y → t.edge x y) ∧ ∀ x v, s.val x v → t.val x v

theorem add_comm (s : Abs) (o o' : MemOp) : (s.add o).add o' = (s.add o').add o := by
  cases o <;> cases o' <;> simp only [add, mk.injEq] <;> and_intros <;>
    first | trivial | omega | (funext x y; exact propext (by tauto))

/-- The record of a batch does not depend on its order. -/
theorem addAll_perm {ops ops' : List MemOp} (hp : ops.Perm ops') (s : Abs) :
    s.addAll ops = s.addAll ops' := by
  induction hp generalizing s with
  | nil => rfl
  | cons o _ ih => exact ih (s.add o)
  | swap o o' l => simp only [addAll, List.foldl_cons]; rw [add_comm]
  | trans _ _ ih1 ih2 => exact (ih1 s).trans (ih2 s)

theorem le_add (s : Abs) (o : MemOp) : s.Le (s.add o) := by
  cases o <;> exact ⟨fun _ _ h ↦ by simp [add, h], fun _ _ h ↦ by simp [add, h]⟩

theorem Le.trans {u : Abs} (h : s.Le t) (h' : t.Le u) : s.Le u :=
  ⟨fun x y e ↦ h'.1 x y (h.1 x y e), fun x v e ↦ h'.2 x v (h.2 x v e)⟩

theorem le_addAll (s : Abs) (ops : List MemOp) : s.Le (s.addAll ops) := by
  induction ops generalizing s with
  | nil => exact ⟨fun _ _ ↦ id, fun _ _ ↦ id⟩
  | cons o ops ih => exact (le_add s o).trans (ih (s.add o))

theorem Le.has (h : s.Le t) : s.Has x v → t.Has x v := fun ⟨y, hc, hv⟩ ↦
  ⟨y, EqvGen.mono (fun x y e ↦ h.1 x y e) x y hc, h.2 _ _ hv⟩

theorem Ok.anti (h : s.Le t) (ht : t.Ok) : s.Ok := fun x v w hv hw ↦ ht x v w (h.has hv) (h.has hw)

theorem Conn.rfl' : s.Conn x x := EqvGen.refl x

theorem Conn.symm' (h : s.Conn x y) : s.Conn y x := EqvGen.symm x y h

theorem Conn.trans' {z : Nat} (h : s.Conn x y) (h' : s.Conn y z) : s.Conn x z :=
  EqvGen.trans x y z h h'

theorem Has.of_conn (h : s.Conn x y) (hy : s.Has y v) : s.Has x v :=
  let ⟨z, hz, hv⟩ := hy
  ⟨z, h.trans' hz, hv⟩

/-- Two cells of one component are one cell, or both touched. -/
theorem conn_eq_or (h : s.Conn x y) : x = y ∨ (s.Touched x ∧ s.Touched y) := by
  induction h with
  | rel x y h => exact .inr ⟨⟨y, .inl h⟩, ⟨x, .inr h⟩⟩
  | refl => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with e | ⟨h1, h2⟩
    · exact .inl e.symm
    · exact .inr ⟨h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, _⟩ <;> rcases ih2 with rfl | ⟨h2, h3⟩
    · exact .inl rfl
    · exact .inr ⟨h2, h3⟩
    · exact .inr ⟨h1, ‹_›⟩
    · exact .inr ⟨h1, h3⟩

/-- The components after adding the link of `a` and `b`. -/
theorem eqvGen_link {r : Nat → Nat → Prop} :
    EqvGen (fun x y ↦ r x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) x y ↔
      EqvGen r x y ∨ (EqvGen r x a ∧ EqvGen r b y) ∨ (EqvGen r x b ∧ EqvGen r a y) := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (.rel _ _ h)
      · exact .inr (.inl ⟨.refl _, .refl _⟩)
      · exact .inr (.inr ⟨.refl _, .refl _⟩)
    | refl => exact .inl (.refl _)
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (.symm _ _ h)
      · exact .inr (.inr ⟨.symm _ _ h2, .symm _ _ h1⟩)
      · exact .inr (.inl ⟨.symm _ _ h2, .symm _ _ h1⟩)
    | trans x y z _ _ ih1 ih2 =>
      have t := @EqvGen.trans
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with g | ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact .inl (t _ _ _ h g)
      · exact .inr (.inl ⟨t _ _ _ h g1, g2⟩)
      · exact .inr (.inr ⟨t _ _ _ h g1, g2⟩)
      · exact .inr (.inl ⟨h1, t _ _ _ h2 g⟩)
      · exact .inr (.inl ⟨h1, g2⟩)
      · exact .inl (t _ _ _ h1 g2)
      · exact .inr (.inr ⟨h1, t _ _ _ h2 g⟩)
      · exact .inl (t _ _ _ h1 g2)
      · exact .inr (.inr ⟨h1, g2⟩)
  · have mono := EqvGen.mono (r := r)
      (p := fun x y ↦ r x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) (fun _ _ h ↦ .inl h)
    have hab : EqvGen (fun x y ↦ r x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) a b :=
      .rel _ _ (.inr (.inl ⟨rfl, rfl⟩))
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mono _ _ h
    · exact .trans _ _ _ (mono _ _ h1) (.trans _ _ _ hab (mono _ _ h2))
    · exact .trans _ _ _ (mono _ _ h1) (.trans _ _ _ (.symm _ _ hab) (mono _ _ h2))

theorem add_put_has : (s.add (.put c v)).Has x w ↔ s.Has x w ∨ (s.Conn x c ∧ w = v) := by
  constructor
  · rintro ⟨y, hc, hv | ⟨rfl, rfl⟩⟩
    · exact .inl ⟨y, hc, hv⟩
    · exact .inr ⟨hc, rfl⟩
  · rintro (⟨y, hc, hv⟩ | ⟨hc, rfl⟩)
    · exact ⟨y, hc, .inl hv⟩
    · exact ⟨c, hc, .inr ⟨rfl, rfl⟩⟩

theorem add_link_conn : (s.add (.link a b)).Conn x y ↔
    s.Conn x y ∨ (s.Conn x a ∧ s.Conn b y) ∨ (s.Conn x b ∧ s.Conn a y) :=
  eqvGen_link

theorem add_link_touched : (s.add (.link a b)).Touched x ↔ s.Touched x ∨ x = a ∨ x = b := by
  simp only [Touched, add]
  constructor
  · rintro ⟨y, (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    all_goals first | exact .inl ⟨y, .inl h⟩ | exact .inl ⟨y, .inr h⟩ | simp
  · rintro (⟨y, h | h⟩ | rfl | rfl)
    · exact ⟨y, .inl (.inl h)⟩
    · exact ⟨y, .inr (.inl h)⟩
    · exact ⟨b, .inl (.inr (.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨a, .inl (.inr (.inr ⟨rfl, rfl⟩))⟩

theorem add_link_has : (s.add (.link a b)).Has x w ↔
    s.Has x w ∨ (s.Conn x a ∧ s.Has b w) ∨ (s.Conn x b ∧ s.Has a w) := by
  constructor
  · rintro ⟨y, hc, hv⟩
    rcases add_link_conn.1 hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨y, h, hv⟩
    · exact .inr (.inl ⟨h1, y, h2, hv⟩)
    · exact .inr (.inr ⟨h1, y, h2, hv⟩)
  · rintro (⟨y, h, hv⟩ | ⟨h1, y, h2, hv⟩ | ⟨h1, y, h2, hv⟩)
    · exact ⟨y, add_link_conn.2 (.inl h), hv⟩
    · exact ⟨y, add_link_conn.2 (.inr (.inl ⟨h1, h2⟩)), hv⟩
    · exact ⟨y, add_link_conn.2 (.inr (.inr ⟨h1, h2⟩)), hv⟩

theorem add_link_comm (s : Abs) (a b : Nat) : s.add (.link a b) = s.add (.link b a) := by
  simp only [add, Nat.max_comm b a]
  congr 1
  funext x y
  exact propext (by tauto)

end Abs

open Abs

/-- The memory `m` is what the record `s` leaves: each cell holds the value its component was
given, `used` is the record's, and two unwritten cells share a class when they are one touched
component. -/
structure Models (m : Exec.Mem) (s : Abs) : Prop where
  good : m.Good
  get : ∀ x v, m.get x = some v ↔ s.Has x v
  used : m.used = s.used
  cls : ∀ x y, m.get x = none → (m.SameClass x y ↔ s.Conn x y ∧ s.Touched x)

/-- A run's result against a record: a memory it models, or a fault where the record gives a
component two values. -/
def Tracks (r : Except Exec.Fault Exec.Mem) (s : Abs) : Prop :=
  match r with
  | .ok m' => Models m' s
  | .error _ => ¬ s.Ok

namespace Models

variable {m : Exec.Mem} {s t : Abs} {a b c x y : Nat} {v w : E}

theorem ok (h : Models m s) : s.Ok := fun x v w hv hw ↦ by
  rw [← h.get] at hv hw
  rw [hv] at hw
  exact Option.some.inj hw

theorem none_iff (h : Models m s) : m.get x = none ↔ ∀ v, ¬ s.Has x v := by
  constructor
  · intro hn v hv
    rw [← h.get, hn] at hv
    cases hv
  · intro H
    rcases hg : m.get x with _ | v
    · rfl
    · exact absurd ((h.get x v).1 hg) (H v)

theorem get_conn (h : Models m s) (hc : s.Conn x y) : m.get x = m.get y := by
  rcases hy : m.get y with _ | v
  · exact h.none_iff.2 fun v hv ↦ h.none_iff.1 hy v (hv.of_conn hc.symm')
  · exact (h.get x v).2 (((h.get y v).1 hy).of_conn hc)

/-- An unwritten cell's component is its class and itself. -/
theorem conn_iff (h : Models m s) (hx : m.get x = none) :
    s.Conn x y ↔ x = y ∨ m.SameClass x y := by
  constructor
  · intro hc
    rcases conn_eq_or hc with e | ⟨h1, _⟩
    · exact .inl e
    · exact .inr ((h.cls x y hx).2 ⟨hc, h1⟩)
  · rintro (rfl | hs)
    · exact Conn.rfl'
    · exact ((h.cls x y hx).1 hs).1

/-- A memory models every record that agrees on values, `used`, and the unwritten cells'
classes. -/
theorem transfer (h : Models m s) (hHas : ∀ x v, s.Has x v ↔ t.Has x v) (hu : s.used = t.used)
    (hc : ∀ x y, (∀ v, ¬ s.Has x v) →
      (s.Conn x y ∧ s.Touched x ↔ t.Conn x y ∧ t.Touched x)) : Models m t :=
  ⟨h.good, fun x v ↦ (h.get x v).trans (hHas x v), h.used.trans hu, fun x y hx ↦
    (h.cls x y hx).trans (hc x y (h.none_iff.1 hx))⟩

/-- A memory models the record of itself. -/
theorem ofMem (hm : m.Good) : Models m ⟨fun x y ↦ m.get x = none ∧ m.SameClass x y,
    fun x v ↦ m.get x = some v, m.used⟩ := by
  set s : Abs := ⟨fun x y ↦ m.get x = none ∧ m.SameClass x y, fun x v ↦ m.get x = some v, m.used⟩
  have hconn : ∀ {x y}, s.Conn x y → x = y ∨ (m.get x = none ∧ m.SameClass x y) := by
    intro x y hc
    induction hc with
    | rel x y h => exact .inr h
    | refl => exact .inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨hx, k, h1, h2⟩
      · exact .inl rfl
      · exact .inr ⟨(SameClass.get_eq ⟨k, h1, h2⟩).symm.trans hx, k, h2, h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨hx, k, h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, k', h3, h4⟩
        · exact .inr ⟨hx, k, h1, h2⟩
        · rw [h2] at h3; cases h3; exact .inr ⟨hx, k, h1, h4⟩
  refine ⟨hm, fun x v ↦ ⟨fun hv ↦ ⟨x, Conn.rfl', hv⟩, ?_⟩, rfl, fun x y hx ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y, hc, hv⟩
    rcases hconn hc with rfl | ⟨hx, hs⟩
    · exact hv
    · have hv : m.get y = some v := hv
      rw [← hs.get_eq, hx] at hv; cases hv
  · intro hs
    exact ⟨EqvGen.rel _ _ ⟨hx, hs⟩, y, .inl ⟨hx, hs⟩⟩
  · rintro ⟨hc, z, hz | hz⟩
    · rcases hconn hc with rfl | ⟨_, hs⟩
      · obtain ⟨k, h1, _⟩ := hz.2
        exact ⟨k, h1, h1⟩
      · exact hs
    · rcases hconn hc with rfl | ⟨_, hs⟩
      · obtain ⟨k, _, h2⟩ := hz.2
        exact ⟨k, h2, h2⟩
      · exact hs

/-! ## One operation -/

/-- A write. -/
theorem put (h : Models m s) (c : Nat) (v : E) : Tracks (m.put c v) (s.add (.put c v)) := by
  rcases hg : m.get c with _ | w
  · rcases hk : m.clsOf c with _ | k
    · -- a free cell: it alone is written
      have hconn : ∀ x, s.Conn x c → x = c := by
        intro x hx
        rcases (h.conn_iff hg).1 hx.symm' with e | ⟨k', hk', _⟩
        · exact e.symm
        · rw [hk] at hk'; cases hk'
      rw [put_of_free (cellD_of_none hg hk)]
      refine ⟨⟨(h.good.wf.ensure c).setCell_lit (by rw [clsOf_ensure]; exact hk) v, ?_⟩, ?_, ?_,
        ?_⟩
      · intro x hx
        rw [setCell_used, ensure_used] at hx
        have hxc : x ≠ c := by omega
        rw [get_setCell_lit, clsOf_setCell, ite_eq_right hxc, ite_eq_right hxc, get_ensure, clsOf_ensure]
        exact h.good.above x (by omega)
      · intro x w'
        rw [get_setCell_lit, add_put_has, get_ensure]
        by_cases hxc : x = c
        · subst hxc
          rw [ite_eq_left rfl, ← h.get, hg]
          simp only [reduceCtorEq, false_or, Option.some.injEq]
          exact ⟨fun e ↦ ⟨Conn.rfl', e.symm⟩, fun e ↦ e.2.symm⟩
        · rw [ite_eq_right hxc, h.get]
          exact ⟨.inl, fun e ↦ e.elim id fun e ↦ absurd (hconn x e.1) hxc⟩
      · simp only [setCell_used, ensure_used, add, h.used]
      · intro x y hx
        rw [get_setCell_lit, get_ensure] at hx
        have hxc : x ≠ c := by rintro rfl; simp at hx
        rw [ite_eq_right hxc] at hx
        refine Iff.trans ?_ (h.cls x y hx)
        simp only [SameClass, clsOf_setCell, clsOf_ensure, ite_eq_right hxc]
        refine exists_congr fun k' ↦ and_congr_right fun _ ↦ ?_
        by_cases hyc : y = c
        · subst hyc; simp [hk, Exec.Cell.cls?]
        · rw [ite_eq_right hyc]
    · -- a cell of a class without a value: the class is written
      have hkv : (m.vals[k]?).join = none := by rw [← get_of_clsOf hk, hg]
      have hks : k < m.vals.size := (h.good.wf.cls c k hk).1
      have hin : ∀ x, m.clsOf x = some k ↔ s.Conn x c := by
        intro x
        constructor
        · intro hx
          exact ((h.conn_iff hg).2 (.inr ⟨k, hk, hx⟩)).symm'
        · intro hx
          rcases (h.conn_iff hg).1 hx.symm' with rfl | ⟨k', h1, h2⟩
          · exact hk
          · rw [hk] at h1; cases h1; exact h2
      have hget : ∀ x, ((m.ensure c).setVal k (some v)).get x =
          if m.clsOf x = some k then some v else m.get x := by
        intro x
        rw [setVal_get, clsOf_ensure, ensure_vals, get_ensure]
        by_cases hx : m.clsOf x = some k
        · rw [ite_eq_left ⟨hx, hks⟩, ite_eq_left hx]
        · rw [ite_eq_right fun e ↦ hx e.1, ite_eq_right hx]
      rw [put_of_pending hk hkv]
      show Models ((m.ensure c).setVal k (some v)) _
      refine ⟨⟨(h.good.wf.ensure c).setVal k (some v), fun x hx ↦ ?_⟩, fun x w' ↦ ?_, ?_,
        fun x y hx ↦ h.cls x y ?_⟩
      · rw [setVal_used, ensure_used] at hx
        have := h.good.above x (by omega)
        rw [hget, ite_eq_right (by rw [this.2]; exact fun e ↦ nomatch e)]
        exact this
      · rw [hget, add_put_has]
        by_cases hx : m.clsOf x = some k
        · rw [ite_eq_left hx]
          have hn : m.get x = none := by rw [get_of_clsOf hx, hkv]
          rw [h.none_iff] at hn
          exact ⟨fun e ↦ .inr ⟨(hin x).1 hx, (Option.some.inj e).symm⟩,
            fun e ↦ e.elim (fun e ↦ absurd e (hn w')) fun e ↦ by rw [e.2]⟩
        · rw [ite_eq_right hx, h.get]
          exact ⟨.inl, fun e ↦ e.elim id fun e ↦ absurd ((hin x).2 e.1) hx⟩
      · simp only [setVal_used, ensure_used, add, h.used]
      · rw [hget] at hx
        split_ifs at hx
        exact hx
  · -- a written cell: no change, or a conflict
    rw [put_of_get_some' hg]
    split_ifs with hwv
    · subst hwv
      refine ⟨h.good.wf.ensure c |> fun wf ↦ ⟨wf, fun x hx ↦ h.good.above x (by
        rw [ensure_used] at hx; omega)⟩, fun x w' ↦ ?_, ?_, fun x y hx ↦ h.cls x y hx⟩
      · rw [get_ensure, h.get, add_put_has]
        refine ⟨.inl, fun e ↦ e.elim id fun ⟨hc, e⟩ ↦ ?_⟩
        subst e
        exact ((h.get c _).1 hg).of_conn hc
      · simp only [ensure_used, add, h.used]
    · intro hok
      exact hwv (hok c w v (add_put_has.2 (.inl ((h.get c w).1 hg)))
        (add_put_has.2 (.inr ⟨Conn.rfl', rfl⟩)))

/-- A link from a written cell: a write of its value to the other cell. -/
theorem link_written (h : Models m s) (ha : m.get a = some w) :
    Tracks (m.put b w) (s.add (.link a b)) := by
  have haw : s.Has a w := (h.get a w).1 ha
  have hsub : ∀ x z, (s.add (.put b w)).Has x z → (s.add (.link a b)).Has x z := by
    intro x z hx
    rcases add_put_has.1 hx with hx | ⟨hc, rfl⟩
    · exact add_link_has.2 (.inl hx)
    · exact add_link_has.2 (.inr (.inr ⟨hc, haw⟩))
  have hp := h.put b w
  rcases hr : m.put b w with e | m'
  · rw [hr] at hp
    exact fun hok ↦ hp fun x v v' hv hv' ↦ hok x v v' (hsub x v hv) (hsub x v' hv')
  · rw [hr] at hp
    have hp : Models m' (s.add (.put b w)) := hp
    have hpw : ∀ x, s.Conn x b → (s.add (.put b w)).Has x w :=
      fun x hc ↦ add_put_has.2 (.inr ⟨hc, rfl⟩)
    have haw' : ∀ x, s.Conn x a → (s.add (.put b w)).Has x w :=
      fun x hc ↦ add_put_has.2 (.inl (haw.of_conn hc))
    refine hp.transfer (fun x z ↦ ⟨hsub x z, fun hx ↦ ?_⟩) ?_ fun x y hx ↦ ?_
    · rcases add_link_has.1 hx with hx | ⟨hc, hb⟩ | ⟨hc, ha'⟩
      · exact add_put_has.2 (.inl hx)
      · rw [hp.ok b z w (add_put_has.2 (.inl hb)) (hpw b Conn.rfl')]
        exact haw' x hc
      · rw [h.ok a z w ha' haw]
        exact hpw x hc
    · have := h.good.lt_of_get ha
      simp only [add, ← h.used]
      omega
    · have hxa : ¬ s.Conn x a := fun hc ↦ hx w (haw' x hc)
      have hxb : ¬ s.Conn x b := fun hc ↦ hx w (hpw x hc)
      rw [add_link_conn, add_link_touched]
      show s.Conn x y ∧ s.Touched x ↔ _
      constructor
      · rintro ⟨hc, ht⟩
        exact ⟨.inl hc, .inl ht⟩
      · rintro ⟨hc | ⟨hc, _⟩ | ⟨hc, _⟩, ht | rfl | rfl⟩
        all_goals first
          | exact ⟨hc, ht⟩
          | exact absurd hc hxa
          | exact absurd hc hxb
          | exact absurd Conn.rfl' hxa
          | exact absurd Conn.rfl' hxb

/-- A link of two unwritten cells: their classes become one. -/
theorem link_free (h : Models m s) (ha : m.get a = none) (hb : m.get b = none) :
    Models (m.link a b) (s.add (.link a b)) := by
  obtain ⟨kk, hL⟩ := LinkResult.of_link h.good.wf ha hb
  have hna := h.none_iff.1 ha
  have hnb := h.none_iff.1 hb
  -- the cells the link gathers are the unwritten cells of `a`'s and `b`'s components
  have hGu : ∀ z, LinkGroup m a b z → m.get z = none := by
    rintro z (rfl | rfl | ⟨hs, e | e⟩)
    · exact ha
    · exact hb
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
      rw [get_of_clsOf hk, ← get_of_clsOf (e.symm.trans hk), ha]
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
      rw [get_of_clsOf hk, ← get_of_clsOf (e.symm.trans hk), hb]
  have hG : ∀ z, m.get z = none → (LinkGroup m a b z ↔ s.Conn z a ∨ s.Conn z b) := by
    intro z hz
    constructor
    · rintro (rfl | rfl | ⟨hs, e | e⟩)
      · exact .inl Conn.rfl'
      · exact .inr Conn.rfl'
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
        exact .inl ((h.cls z a hz).1 ⟨k, hk, e.symm.trans hk⟩).1
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
        exact .inr ((h.cls z b hz).1 ⟨k, hk, e.symm.trans hk⟩).1
    · rintro (hc | hc)
      · rcases (h.conn_iff hz).1 hc with rfl | ⟨k, h1, h2⟩
        · exact .inl rfl
        · exact .inr (.inr ⟨by simp [h1], .inl (h1.trans h2.symm)⟩)
      · rcases (h.conn_iff hz).1 hc with rfl | ⟨k, h1, h2⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨by simp [h1], .inr (h1.trans h2.symm)⟩)
  refine ⟨⟨hL.wf, fun x hx ↦ ?_⟩, fun x z ↦ ?_, ?_, fun x y hx ↦ ?_⟩
  · rw [hL.used] at hx
    have habove := h.good.above x (by omega)
    refine ⟨(hL.get x).trans habove.1, ?_⟩
    by_cases hx' : LinkGroup m a b x
    · rcases hx' with rfl | rfl | ⟨hs, _⟩
      · omega
      · omega
      · rw [habove.2] at hs; cases hs
    · rw [hL.outG x hx', habove.2]
  · rw [hL.get, h.get, add_link_has]
    exact ⟨.inl, fun e ↦ e.elim id fun e ↦ e.elim (fun e ↦ absurd e.2 (hnb z))
      fun e ↦ absurd e.2 (hna z)⟩
  · rw [hL.used, h.used]; rfl
  · rw [hL.get] at hx
    rw [add_link_conn, add_link_touched]
    by_cases hgx : LinkGroup m a b x
    · -- `x` is gathered: its class is every gathered cell
      have hxab := (hG x hx).1 hgx
      have hcx : ∀ y, LinkGroup m a b y → (s.Conn x y ∨ (s.Conn x a ∧ s.Conn b y) ∨
          (s.Conn x b ∧ s.Conn a y)) := by
        intro y hy
        rcases hxab with hxa | hxb <;> rcases (hG y (hGu y hy)).1 hy with hya | hyb
        · exact .inl (hxa.trans' hya.symm')
        · exact .inr (.inl ⟨hxa, hyb.symm'⟩)
        · exact .inr (.inr ⟨hxb, hya.symm'⟩)
        · exact .inl (hxb.trans' hyb.symm')
      have htx : s.Touched x ∨ x = a ∨ x = b := by
        rcases hxab with hc | hc <;> rcases conn_eq_or hc with rfl | ⟨ht, _⟩
        · exact .inr (.inl rfl)
        · exact .inl ht
        · exact .inr (.inr rfl)
        · exact .inl ht
      constructor
      · rintro ⟨k, hk, hyk⟩
        rw [hL.inG x hgx] at hk
        cases hk
        refine ⟨hcx y ?_, htx⟩
        by_contra hy
        exact hL.outNe y hy hyk
      · rintro ⟨hc, _⟩
        refine ⟨kk, hL.inG x hgx, hL.inG y ?_⟩
        have hy : m.get y = none := by
          rcases hc with hc | ⟨_, hc⟩ | ⟨_, hc⟩
          · exact (h.get_conn hc).symm.trans hx
          · exact (h.get_conn hc).symm.trans hb
          · exact (h.get_conn hc).symm.trans ha
        rcases hc with hc | ⟨_, hc⟩ | ⟨_, hc⟩
        · exact (hG y hy).2 (hxab.imp (hc.symm'.trans' ·) (hc.symm'.trans' ·))
        · exact (hG y hy).2 (.inr hc.symm')
        · exact (hG y hy).2 (.inl hc.symm')
    · -- `x` is not gathered: its class stays
      have hxa : ¬ s.Conn x a := fun hc ↦ hgx ((hG x hx).2 (.inl hc))
      have hxb : ¬ s.Conn x b := fun hc ↦ hgx ((hG x hx).2 (.inr hc))
      have hsame : (m.link a b).SameClass x y ↔ m.SameClass x y := by
        constructor
        · rintro ⟨k, hk, hyk⟩
          rw [hL.outG x hgx] at hk
          by_cases hgy : LinkGroup m a b y
          · rw [hL.inG y hgy] at hyk
            cases hyk
            exact absurd hk (hL.outG x hgx ▸ hL.outNe x hgx)
          · exact ⟨k, hk, (hL.outG y hgy).symm.trans hyk⟩
        · rintro ⟨k, hk, hyk⟩
          have hgy : ¬ LinkGroup m a b y := by
            intro hgy
            have hc : s.Conn x y := ((h.cls x y hx).1 ⟨k, hk, hyk⟩).1
            rcases (hG y (hGu y hgy)).1 hgy with hya | hyb
            · exact hxa (hc.trans' hya)
            · exact hxb (hc.trans' hyb)
          exact ⟨k, (hL.outG x hgx).trans hk, (hL.outG y hgy).trans hyk⟩
      rw [hsame, h.cls x y hx]
      constructor
      · rintro ⟨hc, ht⟩
        exact ⟨.inl hc, .inl ht⟩
      · rintro ⟨hc | ⟨hc, _⟩ | ⟨hc, _⟩, ht | rfl | rfl⟩
        all_goals first
          | exact ⟨hc, ht⟩
          | exact absurd hc hxa
          | exact absurd hc hxb
          | exact absurd Conn.rfl' hxa
          | exact absurd Conn.rfl' hxb

/-- A link: cell-mode `DEREF`. -/
theorem link (h : Models m s) (a b : Nat) :
    Tracks (specDerefCell m a b) (s.add (.link a b)) := by
  unfold specDerefCell
  rcases ha : m.get a with _ | w
  · rcases hb : m.get b with _ | w
    · simp only [Exec.Mem.written, ha, hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact h.link_free ha hb
    · simp only [Exec.Mem.written, Exec.Mem.peek, ha, hb, Option.isSome_none,
        Option.isSome_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
      rw [add_link_comm]
      exact h.link_written hb
  · simp only [Exec.Mem.written, Exec.Mem.peek, ha, Option.isSome_some, Option.getD_some,
      ↓reduceIte]
    exact h.link_written ha

/-- One operation. -/
theorem step (h : Models m s) : ∀ o : MemOp, Tracks (o.apply m) (s.add o)
  | .put c v => h.put c v
  | .link a b => h.link a b

/-- A batch: a memory the batch's record models, or a fault where that record gives a component
two values. -/
theorem applyAll (h : Models m s) (ops : List MemOp) :
    Tracks (Segments.applyAll ops m) (s.addAll ops) := by
  induction ops generalizing m s with
  | nil => exact h
  | cons o ops ih =>
    have hs := h.step o
    show Tracks ((o.apply m) >>= Segments.applyAll ops) ((s.add o).addAll ops)
    rcases hr : o.apply m with e | m'
    · rw [hr] at hs
      exact fun hok ↦ hs (Ok.anti (le_addAll _ ops) hok)
    · rw [hr] at hs
      exact ih hs

/-- Two memories that model one record are equivalent. -/
theorem equiv {m' : Exec.Mem} (h : Models m s) (h' : Models m' s) : m.Equiv m' := by
  have hget : ∀ c, m.get c = m'.get c := by
    intro c
    rcases hc : m'.get c with _ | v
    · exact h.none_iff.2 (h'.none_iff.1 hc)
    · exact (h.get c v).2 ((h'.get c v).1 hc)
  refine ⟨hget, h.used.trans h'.used.symm, fun a b ha _ ↦ ?_⟩
  rw [h.cls a b ha, h'.cls a b ((hget a).symm.trans ha)]

/-- A memory equivalent to one that models a record models it too. -/
theorem of_equiv {m' : Exec.Mem} (h : Models m s) (he : m.Equiv m') (hm' : m'.Good) :
    Models m' s := by
  refine ⟨hm', fun x v ↦ (he.1 x).symm ▸ h.get x v, he.2.1.symm.trans h.used, fun x y hx ↦ ?_⟩
  have hx' : m.get x = none := (he.1 x).trans hx
  rw [← h.cls x y hx']
  rcases hy : m.get y with _ | w
  · exact (he.2.2 x y hx' hy).symm
  · constructor
    · intro hs
      have := hs.get_eq
      rw [hx, ← he.1 y, hy] at this
      cases this
    · intro hs
      have := hs.get_eq
      rw [hx', hy] at this
      cases this

end Models

end Reorder

open Reorder

/-- A batch from a good memory ends in a good memory. -/
theorem applyAll_good {ops : List MemOp} {m m1 : Exec.Mem} (hm : m.Good)
    (h : applyAll ops m = .ok m1) : m1.Good := by
  have := (Models.ofMem hm).applyAll ops
  rw [h] at this
  exact this.good

/-- **Order-independence.** A batch of writes and links that succeeds in one order succeeds in
every order, with an equivalent memory. -/
theorem applyAll_perm {ops ops' : List MemOp} {m m1 : Exec.Mem} (hm : m.Good)
    (hp : ops.Perm ops') (h : applyAll ops m = .ok m1) :
    ∃ m2, applyAll ops' m = .ok m2 ∧ m1.Equiv m2 := by
  obtain ⟨s, h0⟩ : ∃ s, Models m s := ⟨_, Models.ofMem hm⟩
  have h1 : Models m1 (s.addAll ops) := by
    have := h0.applyAll ops
    rw [h] at this
    exact this
  have h2 := h0.applyAll ops'
  rw [← Abs.addAll_perm hp] at h2
  rcases hr : applyAll ops' m with e | m2
  · rw [hr] at h2
    exact absurd h1.ok h2
  · rw [hr] at h2
    exact ⟨m2, rfl, h1.equiv h2⟩

/-- **Congruence.** A batch that succeeds from a good memory succeeds from every equivalent good
memory, with an equivalent memory. -/
theorem applyAll_congr {ops : List MemOp} {m m' m1 : Exec.Mem} (he : m.Equiv m') (hm : m.Good)
    (hm' : m'.Good) (h : applyAll ops m = .ok m1) :
    ∃ m2, applyAll ops m' = .ok m2 ∧ m1.Equiv m2 := by
  obtain ⟨s, h0⟩ : ∃ s, Models m s := ⟨_, Models.ofMem hm⟩
  have h1 : Models m1 (s.addAll ops) := by
    have := h0.applyAll ops
    rw [h] at this
    exact this
  have h2 := (h0.of_equiv he hm').applyAll ops
  rcases hr : applyAll ops m' with e | m2
  · rw [hr] at h2
    exact absurd h1.ok h2
  · rw [hr] at h2
    exact ⟨m2, rfl, h1.equiv h2⟩

end

end ProverAsm.Model.Segments
