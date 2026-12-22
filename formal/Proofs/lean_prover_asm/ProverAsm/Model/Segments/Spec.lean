module

public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.SegHist
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.SerialInv

/-!
# The serial record at a segment's end (`hspec` of `mergeRel_of_merge`)

At a segment's end, `SegSim.spec` gives a statement's memory `σ` of the serial memory `u` and a
record `s` it models, below the merge's record. `mergeRel_of_merge` asks more of the record: its
links between cells reflexive where the merge's record is (`Refl`), and a self-link only where the
merge's record touches the cell. A record's edges are free but for what `Models` reads: the
components and the touched cells. So the record is rebuilt (`trim`) with the edges of `s`
between distinct cells and the serial self-links, which `SegHist.serialLinks` says come from `t`,
from an own link of the segment, or from a `link` event, each touched in the merge's record. A
singleton class keeps its self-link because a linked serial cell has a link (`LinkedLinks`), which
`MemRel.links` keeps within its class.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel sstate)
open Reorder Reorder.Abs

@[expose] public section

namespace SpecSim

variable {T : Type}

/-- `s` with its edges between distinct cells, and the serial self-links of `u`. -/
def trim (u : Mem T) (s : Abs) : Abs :=
  ⟨fun x y ↦ (s.Conn x y ∧ x ≠ y) ∨ (x = y ∧ x ∈ u.links x), s.val, s.used⟩

variable {u : Mem T} {s : Abs} {x y : Nat}

theorem trim_conn : (trim u s).Conn x y ↔ s.Conn x y := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with ⟨h, -⟩ | ⟨rfl, -⟩
      · exact h
      · exact Conn.rfl'
    | refl => exact Conn.rfl'
    | symm _ _ _ ih => exact ih.symm'
    | trans _ _ _ _ _ ih ih' => exact ih.trans' ih'
  · intro h
    by_cases e : x = y
    · subst e; exact Conn.rfl'
    · exact .rel _ _ (.inl ⟨h, e⟩)

theorem trim_has {v : E} : (trim u s).Has x v ↔ s.Has x v := by
  constructor
  · rintro ⟨z, hc, hv⟩; exact ⟨z, trim_conn.1 hc, hv⟩
  · rintro ⟨z, hc, hv⟩; exact ⟨z, trim_conn.2 hc, hv⟩

theorem trim_touched : (trim u s).Touched x ↔ (∃ y, y ≠ x ∧ s.Conn x y) ∨ x ∈ u.links x := by
  constructor
  · rintro ⟨y, (⟨h, hne⟩ | ⟨rfl, h⟩) | (⟨h, hne⟩ | ⟨rfl, h⟩)⟩
    · exact .inl ⟨y, Ne.symm hne, h⟩
    · exact .inr h
    · exact .inl ⟨y, hne, h.symm'⟩
    · exact .inr h
  · rintro (⟨y, hne, h⟩ | h)
    · exact ⟨y, .inl (.inl ⟨h, Ne.symm hne⟩)⟩
    · exact ⟨x, .inl (.inr ⟨rfl, h⟩)⟩

/-- A cell with a serial link is pending in the statement's memory: unwritten, in a class. -/
theorem pending_of_link {σ : Exec.Mem} (hσ : MemRel u σ) {a b : Nat} (h : b ∈ u.links a) :
    σ.get a = none ∧ ∃ k, σ.clsOf a = some k ∧ σ.clsOf b = some k := by
  obtain ⟨⟨k, hk, hv⟩, hc⟩ := hσ.links a b h
  exact ⟨by rw [Exec.Mem.get_of_clsOf hk]; exact hv, k, hk, hc.trans hk⟩

/-- **The trimmed record models the memory**, as `s` did, when a linked serial cell has a
link. -/
theorem trim_models {σ : Exec.Mem} (hσ : MemRel u σ) (hs : Models σ s)
    (hlinked : u.LinkedLinks) : Models σ (trim u s) where
  good := hs.good
  get x v := (hs.get x v).trans trim_has.symm
  used := hs.used
  cls x y hx := by
    rw [hs.cls x y hx, trim_conn]
    refine and_congr_right fun _ ↦ ⟨fun ht ↦ trim_touched.2 ?_, fun ht ↦ ?_⟩
    · -- An unwritten touched cell is in a class: another member, or its own link.
      obtain ⟨k, hk, -⟩ := (hs.cls x x hx).2 ⟨Conn.rfl', ht⟩
      by_cases hz : ∃ z, z ≠ x ∧ σ.clsOf z = some k
      · obtain ⟨z, hzx, hzk⟩ := hz
        exact .inl ⟨z, hzx, ((hs.cls x z hx).1 ⟨k, hk, hzk⟩).1⟩
      · have hst : (u.cells x).state = .linked := by
          rw [hσ.state, Execute.sstate_of_get_none hx, hk]; rfl
        obtain ⟨z, hz'⟩ := hlinked x hst
        have hzc : σ.clsOf z = some k := ((hσ.links x z hz').2).trans hk
        by_cases e : z = x
        · subst e; exact .inr hz'
        · exact absurd ⟨z, e, hzc⟩ hz
    · rcases trim_touched.1 ht with ⟨z, hzx, hc⟩ | hl
      · rcases conn_eq_or hc with e | ⟨h, -⟩
        · exact absurd e.symm hzx
        · exact h
      · obtain ⟨k, hk, -⟩ := (pending_of_link hσ hl).2
        exact ((hs.cls x x hx).1 ⟨k, hk, hk⟩).2

theorem trim_sub {σ : Exec.Mem} {t : Abs} (hσ : MemRel u σ) (hs : Models σ s) (h : Sub s t) :
    Sub (trim u s) t := by
  refine ⟨fun x v hx ↦ h.1 x v (trim_has.1 hx), fun x y hc ht ↦ h.2 x y (trim_conn.1 hc) ?_⟩
  rcases trim_touched.1 ht with ⟨z, hzx, hz⟩ | hl
  · rcases conn_eq_or hz with e | ⟨h, -⟩
    · exact absurd e.symm hzx
    · exact h
  · obtain ⟨hg, k, hk, -⟩ := pending_of_link hσ hl
    exact ((hs.cls x x hg).1 ⟨k, hk, hk⟩).2

/-- Two cells the serial memory holds linked or written with one word are held so by the trimmed
record. -/
theorem refl_of_linkedOrEq [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] {σ : Exec.Mem}
    (hσ : MemRel u σ) (hs : Models σ s) {a b : Nat} (h : LinkedOrEq u a b) :
    Refl (trim u s) a b := by
  rcases h with h | ⟨ha, hb, hw⟩
  · by_cases e : a = b
    · subst e
      have he : (trim u s).edge a a := .inr ⟨rfl, h⟩
      exact .inl ⟨Conn.rfl', ⟨a, .inl he⟩, ⟨a, .inl he⟩⟩
    · obtain ⟨hg, k, hka, hkb⟩ := pending_of_link hσ h
      have hc : s.Conn a b := ((hs.cls a b hg).1 ⟨k, hka, hkb⟩).1
      have he : (trim u s).edge a b := .inl ⟨hc, e⟩
      exact .inl ⟨.rel _ _ he, ⟨b, .inl he⟩, ⟨a, .inr he⟩⟩
  · refine .inr ⟨u.word a, trim_has.2 ((hs.get a _).1 (Store.get_of_isWritten hσ ha)),
      trim_has.2 ((hs.get b _).1 ?_)⟩
    rw [hw]; exact Store.get_of_isWritten hσ hb

end SpecSim

open SpecSim

/-- **`hspec` of `mergeRel_of_merge`** at a segment's end: the serial memory's record holds the
merge's record's operations on the cells `X` (outside the later segments). The hypotheses: the
context's `t` is related to its `σ`; the segment's events are the final ones; a linked serial
cell has a link; and the merge's record touches, before any event, a cell of `X` that `t` links to
itself and an own cell the segment links to itself. -/
theorem segSpec {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
    {ctx : SegCtx T} {u : Mem T} {y : SegMem T} (X : Nat → Prop)
    (h : SegSim ctx u y) (hh : SegHist ctx u y)
    (htσ : MemRel ctx.t ctx.σ) (hE : y.seg.events.toList = ctx.E)
    (hlinked : u.LinkedLinks)
    (hR0t : ∀ x, X x → x ∈ ctx.t.links x → (ctx.view.record []).Touched x)
    (hR0o : ∀ x, y.own x = true → x ∈ y.seg.links x → (ctx.view.record []).Touched x) :
    ∃ σ s, MemRel u σ ∧ Models σ s ∧ Sub s (ctx.view.record ctx.E) ∧
      (∀ x, X x → (∀ v, ¬ s.Has x v) → s.edge x x → (ctx.view.record ctx.E).Touched x) ∧
      (∀ a b, b ∈ ctx.t.links a → Refl s a b) ∧
      (∀ k, (ctx.t.cells k).state = .written → s.Has k (ctx.t.cells k).word) ∧
      (∀ k j, y.own k = true → y.own j = true → j ∈ y.seg.links k → Refl s k j) ∧
      (∀ c v, Event.put c v ∈ ctx.E → s.Has c v) ∧
      (∀ a b, Event.link a b ∈ ctx.E → Refl s a b) := by
  obtain ⟨σ, s, hσ, hs, hsub, hl, hmem, hput, -⟩ := h.spec
  rw [hE] at hsub hput
  -- The merge's record before any event is below the one after all of them.
  have hle0 : (ctx.view.record []).Le (ctx.view.record ctx.E) := by
    have := ctx.view.record_le ctx.E [] (by simp)
    simpa using this
  refine ⟨σ, trim u s, hσ, trim_models hσ hs hlinked, trim_sub hσ hs hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A self-edge is a serial self-link: `t`'s, an own link, or a `link` event's.
    rintro x hx - (⟨-, hne⟩ | ⟨-, hxx⟩)
    · exact absurd rfl hne
    rcases hh.serialLinks x x hxx with ht | ⟨ho, -, hy | hy⟩ | he | he
    · obtain ⟨z, hz⟩ := hR0t x hx ht
      exact ⟨z, hz.imp (hle0.1 _ _) (hle0.1 _ _)⟩
    · obtain ⟨z, hz⟩ := hR0o x ho hy
      exact ⟨z, hz.imp (hle0.1 _ _) (hle0.1 _ _)⟩
    · obtain ⟨z, hz⟩ := hR0o x ho hy
      exact ⟨z, hz.imp (hle0.1 _ _) (hle0.1 _ _)⟩
    all_goals
      rw [hE] at he
      obtain ⟨evs, rest, hsplit⟩ := List.mem_iff_append.1 he
      have hp : evs ++ [Event.link x x] <+: ctx.E := ⟨rest, by rw [hsplit]; simp⟩
      have hle := ctx.view.record_le rest (evs ++ [Event.link x x]) (by rw [hsplit]; simp)
      rw [List.append_assoc, List.singleton_append, ← hsplit] at hle
      have he' : (ctx.view.record (evs ++ [Event.link x x])).edge x x := by
        rw [ctx.view.step evs _ hp]
        exact .inr (.inl ⟨rfl, rfl⟩)
      exact ⟨x, .inl (hle.1 _ _ he')⟩
  · exact fun a b hab ↦ refl_of_linkedOrEq hσ hs (hh.tLinks a b hab)
  · intro k hk
    have hg : ctx.σ.get k = some (ctx.t.cells k).word := Store.get_of_cell htσ hk
    exact trim_has.2 (hmem.1 k _ ⟨k, Conn.rfl', hg⟩)
  · exact fun k j hk hj hkj ↦ refl_of_linkedOrEq hσ hs (hh.ownLinks k j hk hj hkj)
  · intro c v hc
    exact trim_has.2 (hput c v hc)
  · intro a b hab
    rw [← hE] at hab
    exact refl_of_linkedOrEq hσ hs (hh.evLinks a b hab)

end

end ProverAsm.Model.Segments
