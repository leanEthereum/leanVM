module

public import X86.Code.HostExists
public import X86.Pilot.EndGateMem

/-!
# Where the image's items sit in the program

Every data item of `X86.Code.image` is one of the program's data pieces (`dataPieces`, the pieces after the code and
the traps), headed by its label (`image_pieces`), found piece by piece over subtrees of the image. The pieces'
directives (`region`) sit in the program at `dataOffset` (`region_in`), hold no instruction (`region_free`), and span
at most `regionMax` bytes (`region_size`).
-/

namespace X86.Pilot.EndGate

open X86 X86.Code

@[expose] public section

/-! ## Subtrees -/

/-- The left subtree. -/
def lt : DataTree → DataTree
  | .leaf => .leaf
  | .node l _ _ _ _ _ _ => l

/-- The right subtree. -/
def rt : DataTree → DataTree
  | .leaf => .leaf
  | .node _ _ _ _ _ _ r => r

/-- `P` of the root item. -/
def Top (P : Label → List Directive → Nat → Prop) : DataTree → Prop
  | .leaf => True
  | .node _ _ lab ds a _ _ => P lab ds a

theorem split {P : Label → List Directive → Nat → Prop} :
    ∀ {t : DataTree}, (lt t).All P → (rt t).All P → Top P t → t.All P
  | .leaf, _, _, _ => trivial
  | .node _ _ _ _ _ _ _, hl, hr, hp => ⟨hl, hp, hr⟩

theorem node_intro {P : Label → List Directive → Nat → Prop} {l r : DataTree} {k : Nat} {lab : Label}
    {ds : List Directive} {a al : Nat} (hl : l.All P) (hp : P lab ds a) (hr : r.All P) :
    (DataTree.node l k lab ds a al r).All P := ⟨hl, hp, hr⟩

theorem leaf_intro {P : Label → List Directive → Nat → Prop} : DataTree.leaf.All P := trivial

/-! ## Each item a data piece -/

/-- The item is a data piece, headed by its label. -/
def Piece (l : Label) (ds : List Directive) (_ : Nat) : Prop := ds ∈ dataPieces ∧ ds[0]? = some (.label l)

theorem piece_intro {l : Label} {ds : List Directive} {a : Nat} (h : ds ∈ dataPieces) (h0 : ds[0]? = some (.label l)) :
    Piece l ds a := ⟨h, h0⟩

macro "piece_item" : tactic =>
  `(tactic| (apply piece_intro _ rfl; (repeat' (first | exact List.Mem.head _ | apply List.Mem.tail))))
macro "piece_all" : tactic =>
  `(tactic| (simp only [image, lt, rt]; (repeat' apply node_intro); all_goals first | exact leaf_intro | piece_item))
macro "piece_top" : tactic => `(tactic| (simp only [image, lt, rt, Top]; piece_item))

theorem pc000 : (lt (lt (lt image))).All Piece := by piece_all
theorem pc001 : (rt (lt (lt image))).All Piece := by piece_all
theorem pc010 : (lt (rt (lt image))).All Piece := by piece_all
theorem pc011 : (rt (rt (lt image))).All Piece := by piece_all
theorem pc100 : (lt (lt (rt image))).All Piece := by piece_all
theorem pc101 : (rt (lt (rt image))).All Piece := by piece_all
theorem pc110 : (lt (rt (rt image))).All Piece := by piece_all
theorem pc111 : (rt (rt (rt image))).All Piece := by piece_all

/-- **Every item of the image is a data piece of the program**, headed by its label. -/
theorem image_pieces : image.All Piece :=
  split (split (split pc000 pc001 (by piece_top)) (split pc010 pc011 (by piece_top)) (by piece_top))
    (split (split pc100 pc101 (by piece_top)) (split pc110 pc111 (by piece_top)) (by piece_top)) (by piece_top)

/-! ## The data pieces in the program -/

/-- The data pieces' directives. -/
def region : List Directive := dataPieces.flatten

/-- **The data pieces sit at `dataOffset`.** -/
theorem region_in : region.IsInfixAt prog dataOffset := by
  have hp : prog = (ps0.take dataIdx).flatten ++ dataPieces.flatten := by
    rw [← data_drop, ← List.flatten_append, List.take_append_drop]
    rfl
  have hl : (ps0.take dataIdx).flatten.length = dataOffset := by
    rw [List.length_flatten]
    exact data_sum
  show List.IsPrefix _ _
  rw [hp, List.drop_left' hl]
  exact List.prefix_refl _

/-- A list of a list of lists sits in their concatenation. -/
theorem infix_of_mem {L : List (List Directive)} {ds : List Directive} (h : ds ∈ L) :
    ∃ j, ds.IsInfixAt L.flatten j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨_, List.isInfixAt_flatten hi⟩

theorem instrFree_flatten : ∀ L : List (List Directive), instrFree L.flatten = L.all instrFree
  | [] => rfl
  | ds :: L => by rw [List.flatten_cons, instrFree_append, instrFree_flatten L, List.all_cons]

theorem region_free : instrFree region = true := by
  rw [region, instrFree_flatten]
  decide +kernel

/-- The bytes the data pieces span, at most. -/
abbrev regionMax : Nat := dataBytes

theorem apply_length (L : Layout) (p : Program) : (L.apply p).program.length = p.length := List.length_mapIdx

theorem region_size : usizes region ≤ regionMax := by
  have h := sizeBefore_span (unitLayout 0) region_in fun d _ k => unit_size 0 d k
  have hle := sizeBefore_le_length ((unitLayout 0).apply prog) (dataOffset + region.length)
  have hu := u_data
  rw [apply_length, prog_length, u_end, h] at hle
  unfold regionMax
  omega

end

end X86.Pilot.EndGate
