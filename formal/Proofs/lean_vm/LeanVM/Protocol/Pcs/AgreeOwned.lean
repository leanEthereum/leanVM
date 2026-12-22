/-
  LeanVM.Protocol.Pcs.AgreeOwned

  The leanPCS openings of a level's queries, walked in the order of their positions and each hashed
  only up to where it meets an earlier one, agree wherever they meet.
-/

module

public import LeanVM.Protocol.Pcs.Agree

/-!
# Paths hashed up to an earlier path's sibling agree

The guest opens a level's queries in the order of their positions (`pcs_queries`). It hashes a
path's row, then the path by its tie to the path walked before it (`pcs_path`, `Tie`):

* the first path, and one that parts from the path before inside the cap, are hashed whole, up to a
  leaf of the cap, a table of the tree's top nodes whose flagged nodes are hashed up to the root
  (`pcs_reach`, `pcs_cap`, `CapOk`);
* a path at the position of the path before hashes nothing (`pcs_same`);
* a path that parts from the path before at level `t`, which goes left there, is hashed up to its
  node at level `t`. That node is compared with the sibling at level `t` of an earlier path, its
  owner: one hashed past level `t`, at a position that also goes left at level `t` under the same
  node (`pcs_merge`).

`Walked` is one such path as the guest holds it, `Walked.Ok` what the guest checks of it, and
`fullOpenings` rebuilds every query's opening: a path's levels that it does not hash are its
owner's, the node beside it the owner's node there, and the levels inside the cap are the cap's. A
path at the position of the path before takes that path's opening, its row included: the guest
compares the two leaves' nodes, not the rows. No hash is computed.

* **`pairAgrees_fullOpenings`**, **`phaseAgrees_fullOpenings`**: the rebuilt openings agree
  (`PhaseAgrees`), so they are the paths of one pruned opening;
* **`openOne_fullOpenings`**: each passes the check of one opening against the root;
* `fullOpenings_rebuilt`: each one's position, its nodes and siblings below the level its path
  stops at, and its leaf (`LeafOf`, read with `LeafOf.map_eq`);
* `CapOk.of_heap`: the cap's checks from their form on the cap's nodes numbered from the root;
  `WalkOk.congr`: the walk's checks read the cap at its flagged leaves only.

The owner's index is below the path's own, so the induction is on the order of the walk: a path's
opening is rebuilt from those of the paths before it.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Digest320)

/-! ## A walked path -/

/-- A walked path's tie to the path walked before it. -/
inductive Tie where
  /-- No path is before it. -/
  | first
  /-- It parts from the path before inside the cap. -/
  | cap
  /-- It is at the position of the path before. -/
  | same
  /-- It parts from the path before `d` levels below the cap's leaves. -/
  | level (d : ℕ)
  deriving DecidableEq, Inhabited

/-- A tie's number in the guest: `PCS_TIE_FIRST`, `PCS_TIE_CAP`, `PCS_TIE_SAME`, and
`PCS_TIE_LEVEL + d`. -/
def Tie.code : Tie → ℕ
  | .first => 0
  | .cap => 1
  | .same => 2
  | .level d => d + 3

/-- The tie of a number. -/
def Tie.ofCode : ℕ → Tie
  | 0 => .first
  | 1 => .cap
  | 2 => .same
  | d + 3 => .level d

theorem Tie.ofCode_code (t : Tie) : Tie.ofCode t.code = t := by
  cases t <;> rfl

/-- The levels a path hashes, of the `depth` levels below the cap: all of them, none, or those
below the level where it parts from the path before. -/
def Tie.hashed (depth : ℕ) : Tie → ℕ
  | .first => depth
  | .cap => depth
  | .same => 0
  | .level d => depth - 1 - d

/-- A query's path as the guest walks it. -/
structure Walked where
  leafIndex : ℕ
  /-- The row hashed into its leaf. -/
  leaf : List K
  tie : Tie
  /-- Under `Tie.level`, the earlier path whose sibling its top node is, counted in the order of
  the walk. -/
  owner : ℕ
  /-- The siblings of the levels it hashes, from the leaf up. -/
  siblings : List Digest320
  /-- Its nodes: its leaf's, then the node above each level it hashes. -/
  nodes : List Digest320
  deriving Inhabited

/-- The part of its opening a walked path holds: its leaf and the siblings of the levels it
hashes. -/
def Walked.below (w : Walked) : Opening := ⟨w.leafIndex, w.leaf, w.siblings⟩

instance : Inhabited Opening := ⟨⟨0, [], []⟩⟩

/-- **Two positions part at level `t`**: one node above it, the first position under its left
child and the second under its right child. -/
def PartsAt (t p q : ℕ) : Prop :=
  p / 2 ^ (t + 1) = q / 2 ^ (t + 1) ∧ p / 2 ^ t % 2 = 0 ∧ q / 2 ^ t % 2 = 1

theorem PartsAt.ne {t p q : ℕ} (h : PartsAt t p q) : p / 2 ^ t ≠ q / 2 ^ t := fun e ↦ by
  obtain ⟨-, h2, h3⟩ := h
  rw [e] at h2
  omega

theorem PartsAt.lt {t p q : ℕ} (h : PartsAt t p q) : p < q := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hn
  have hle : q / 2 ^ t ≤ p / 2 ^ t := Nat.div_le_div_right (Nat.le_of_not_lt hn)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
  omega

/-! ## What the guest checks -/

/-- **The cap's checks.** `cap k i` is the node at level `k` and index `i` of the tree's top
levels, from the cap's leaves at level `depth` up to the root at level `height`, and `flag k i` its
flag. The top node is the root. A flagged node is the hash of its children, and an unflagged one
has unflagged children. -/
structure CapOk (root : Digest320) (depth height : ℕ) (cap : ℕ → ℕ → Digest320)
    (flag : ℕ → ℕ → Prop) : Prop where
  root : cap height 0 = root
  hashed : ∀ k, depth ≤ k → k < height → ∀ i < 2 ^ (height - (k + 1)), flag (k + 1) i →
    cap (k + 1) i = H (digestBytes (cap k (2 * i)) ++ digestBytes (cap k (2 * i + 1)))
  idle : ∀ k, depth ≤ k → k < height → ∀ i < 2 ^ (height - (k + 1)), ¬ flag (k + 1) i →
    ¬ flag k (2 * i) ∧ ¬ flag k (2 * i + 1)

/-- **The cap's checks, its nodes numbered from the root**: node `1` the root, the children of node
`x` nodes `2 x` and `2 x + 1`, down to the leaves `2 ^ capDepth` to `2 ^ (capDepth + 1) - 1`. -/
theorem CapOk.of_heap {root : Digest320} {depth capDepth : ℕ} {cap : ℕ → Digest320}
    {flag : ℕ → Prop} (hroot : cap 1 = root)
    (hhashed : ∀ x, 1 ≤ x → x < 2 ^ capDepth → flag x →
      cap x = H (digestBytes (cap (2 * x)) ++ digestBytes (cap (2 * x + 1))))
    (hidle : ∀ x, 1 ≤ x → x < 2 ^ capDepth → ¬ flag x → ¬ flag (2 * x) ∧ ¬ flag (2 * x + 1)) :
    CapOk H root depth (depth + capDepth)
      (fun k i ↦ cap (2 ^ (depth + capDepth - k) + i))
      (fun k i ↦ flag (2 ^ (depth + capDepth - k) + i)) := by
  have key : ∀ k, depth ≤ k → k < depth + capDepth → ∀ i < 2 ^ (depth + capDepth - (k + 1)),
      2 ^ (depth + capDepth - (k + 1)) + i < 2 ^ capDepth ∧
        2 ^ (depth + capDepth - k) + 2 * i = 2 * (2 ^ (depth + capDepth - (k + 1)) + i) ∧
        2 ^ (depth + capDepth - k) + (2 * i + 1) =
          2 * (2 ^ (depth + capDepth - (k + 1)) + i) + 1 := by
    intro k hk1 hk2 i hi
    obtain ⟨e, he⟩ : ∃ e, depth + capDepth - k = e + 1 := ⟨depth + capDepth - k - 1, by omega⟩
    rw [show depth + capDepth - (k + 1) = e by omega] at hi ⊢
    rw [he]
    have hle : 2 ^ (e + 1) ≤ 2 ^ capDepth := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at hle ⊢
    omega
  refine ⟨?_, fun k hk1 hk2 i hi hf ↦ ?_, fun k hk1 hk2 i hi hf ↦ ?_⟩
  · show cap (2 ^ (depth + capDepth - (depth + capDepth)) + 0) = root
    rw [Nat.sub_self, pow_zero]
    exact hroot
  · obtain ⟨hx, h0, h1⟩ := key k hk1 hk2 i hi
    show cap _ = H (digestBytes (cap _) ++ digestBytes (cap _))
    rw [h0, h1]
    exact hhashed _ (Nat.le_add_right_of_le Nat.one_le_two_pow) hx hf
  · obtain ⟨hx, h0, h1⟩ := key k hk1 hk2 i hi
    show ¬ flag _ ∧ ¬ flag _
    rw [h0, h1]
    exact hidle _ (Nat.le_add_right_of_le Nat.one_le_two_pow) hx hf

/-- A path hashed whole reaches a flagged leaf of the cap, which its top node is. -/
def Walked.Reaches (cap : ℕ → ℕ → Digest320) (flag : ℕ → ℕ → Prop) (depth : ℕ) (w : Walked) :
    Prop :=
  flag depth (w.leafIndex / 2 ^ depth) ∧
    cap depth (w.leafIndex / 2 ^ depth) = w.nodes.getD depth default

/-- The path walked before the `j`-th. -/
def walkedBefore (ws : List Walked) : ℕ → Option Walked
  | 0 => none
  | j + 1 => ws[j]?

/-- **What the guest checks of a path's tie**, the path `w` walked `j`-th among `ws`.

* `Tie.first`: no path is before it, and it reaches the cap.
* `Tie.cap`: its cap leaf is past that of the path before, and it reaches the cap.
* `Tie.same`: the position and the leaf's node of the path before are its own.
* `Tie.level d`: with `t = depth - 1 - d`, it parts at level `t` from the path before, and from its
  owner, an earlier path that hashes level `t`, whose sibling there is this path's top node. -/
def Walked.TieOk (cap : ℕ → ℕ → Digest320) (flag : ℕ → ℕ → Prop) (depth : ℕ) (ws : List Walked)
    (j : ℕ) (w : Walked) : Tie → Prop
  | .first => j = 0 ∧ w.Reaches cap flag depth
  | .cap => (∃ p, walkedBefore ws j = some p ∧
      p.leafIndex / 2 ^ depth < w.leafIndex / 2 ^ depth) ∧ w.Reaches cap flag depth
  | .same => ∃ p, walkedBefore ws j = some p ∧ p.leafIndex = w.leafIndex ∧
      p.nodes.getD 0 default = w.nodes.getD 0 default
  | .level d => d < depth ∧ ∃ p o, walkedBefore ws j = some p ∧
      PartsAt (depth - 1 - d) p.leafIndex w.leafIndex ∧
      w.owner < j ∧ ws[w.owner]? = some o ∧ depth - 1 - d < o.tie.hashed depth ∧
      PartsAt (depth - 1 - d) o.leafIndex w.leafIndex ∧
      o.siblings.getD (depth - 1 - d) default = w.nodes.getD (depth - 1 - d) default

/-- **What the guest checks of a walked path**, the `j`-th among `ws`, in a tree of `height`
levels whose cap's leaves are at level `depth`: its position is in the tree, it holds one sibling
for each level it hashes, its nodes are those the hashes give, and its tie holds. -/
structure Walked.Ok (cap : ℕ → ℕ → Digest320) (flag : ℕ → ℕ → Prop) (depth height : ℕ)
    (ws : List Walked) (j : ℕ) (w : Walked) : Prop where
  lt : w.leafIndex < 2 ^ height
  siblings : w.siblings.length = w.tie.hashed depth
  nodes : ∀ k ≤ w.tie.hashed depth, w.nodes.getD k default = ownAt H w.below k
  tie : w.TieOk cap flag depth ws j w.tie

/-- What the guest checks of a level's walked paths: of each one, in its place. -/
def WalkOk (cap : ℕ → ℕ → Digest320) (flag : ℕ → ℕ → Prop) (depth height : ℕ)
    (ws : List Walked) : Prop :=
  ∀ (j : ℕ) (w : Walked), ws[j]? = some w → w.Ok H cap flag depth height ws j

/-- **The walk's checks read the cap at its flagged leaves only**: they pass on any cap that
flags these leaves and has their nodes. -/
theorem WalkOk.congr {cap cap' : ℕ → ℕ → Digest320} {flag flag' : ℕ → ℕ → Prop}
    {depth height : ℕ} {ws : List Walked} (h : WalkOk H cap flag depth height ws)
    (hleaf : ∀ i, flag depth i → flag' depth i ∧ cap' depth i = cap depth i) :
    WalkOk H cap' flag' depth height ws := fun j w hw ↦ by
  obtain ⟨hlt, hs, hn, ht⟩ := h j w hw
  have hreach : w.Reaches cap flag depth → w.Reaches cap' flag' depth := fun hr ↦
    ⟨(hleaf _ hr.1).1, (hleaf _ hr.1).2.trans hr.2⟩
  refine ⟨hlt, hs, hn, ?_⟩
  rcases htie : w.tie with _ | _ | _ | d
  · rw [htie] at ht
    have ht' : j = 0 ∧ w.Reaches cap flag depth := ht
    exact (show j = 0 ∧ w.Reaches cap' flag' depth from ⟨ht'.1, hreach ht'.2⟩)
  · rw [htie] at ht
    have ht' : (∃ p, walkedBefore ws j = some p ∧
        p.leafIndex / 2 ^ depth < w.leafIndex / 2 ^ depth) ∧ w.Reaches cap flag depth := ht
    exact (show (∃ p, walkedBefore ws j = some p ∧
        p.leafIndex / 2 ^ depth < w.leafIndex / 2 ^ depth) ∧ w.Reaches cap' flag' depth from
      ⟨ht'.1, hreach ht'.2⟩)
  · rw [htie] at ht
    exact ht
  · rw [htie] at ht
    exact ht

/-- **A path's checks read the paths before it only**: they pass among any paths that start with
the path and those before it. -/
theorem Walked.Ok.of_take {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height : ℕ}
    {ws : List Walked} {j : ℕ} {w : Walked}
    (h : w.Ok H cap flag depth height (ws.take (j + 1)) j) : w.Ok H cap flag depth height ws j := by
  obtain ⟨hlt, hs, hn, ht⟩ := h
  have hbefore : ∀ p, walkedBefore (ws.take (j + 1)) j = some p → walkedBefore ws j = some p := by
    intro p hp
    rcases j with _ | k
    · cases hp
    · have hp' : (ws.take (k + 1 + 1))[k]? = some p := hp
      rwa [List.getElem?_take_of_lt (by omega)] at hp'
  have howner : ∀ i o, i < j → (ws.take (j + 1))[i]? = some o → ws[i]? = some o :=
      fun i o hi ho ↦ by
    rwa [List.getElem?_take_of_lt (by omega)] at ho
  refine ⟨hlt, hs, hn, ?_⟩
  rcases htie : w.tie with _ | _ | _ | d
  · rw [htie] at ht
    exact ht
  · rw [htie] at ht
    have ht' : (∃ p, walkedBefore (ws.take (j + 1)) j = some p ∧
        p.leafIndex / 2 ^ depth < w.leafIndex / 2 ^ depth) ∧ w.Reaches cap flag depth := ht
    obtain ⟨⟨p, hp, hlt'⟩, hr⟩ := ht'
    exact (show (∃ p, walkedBefore ws j = some p ∧
        p.leafIndex / 2 ^ depth < w.leafIndex / 2 ^ depth) ∧ w.Reaches cap flag depth from
      ⟨⟨p, hbefore p hp, hlt'⟩, hr⟩)
  · rw [htie] at ht
    have ht' : ∃ p, walkedBefore (ws.take (j + 1)) j = some p ∧ p.leafIndex = w.leafIndex ∧
        p.nodes.getD 0 default = w.nodes.getD 0 default := ht
    obtain ⟨p, hp, h1, h2⟩ := ht'
    exact (show ∃ p, walkedBefore ws j = some p ∧ p.leafIndex = w.leafIndex ∧
        p.nodes.getD 0 default = w.nodes.getD 0 default from ⟨p, hbefore p hp, h1, h2⟩)
  · rw [htie] at ht
    have ht' : d < depth ∧ ∃ p o, walkedBefore (ws.take (j + 1)) j = some p ∧
        PartsAt (depth - 1 - d) p.leafIndex w.leafIndex ∧
        w.owner < j ∧ (ws.take (j + 1))[w.owner]? = some o ∧ depth - 1 - d < o.tie.hashed depth ∧
        PartsAt (depth - 1 - d) o.leafIndex w.leafIndex ∧
        o.siblings.getD (depth - 1 - d) default = w.nodes.getD (depth - 1 - d) default := ht
    obtain ⟨hd, p, o, hp, h1, h2, h3, h4, h5, h6⟩ := ht'
    exact (show d < depth ∧ ∃ p o, walkedBefore ws j = some p ∧
        PartsAt (depth - 1 - d) p.leafIndex w.leafIndex ∧
        w.owner < j ∧ ws[w.owner]? = some o ∧ depth - 1 - d < o.tie.hashed depth ∧
        PartsAt (depth - 1 - d) o.leafIndex w.leafIndex ∧
        o.siblings.getD (depth - 1 - d) default = w.nodes.getD (depth - 1 - d) default from
      ⟨hd, p, o, hbefore p hp, h1, h2, howner _ o h2 h3, h4, h5, h6⟩)

/-! ## The openings rebuilt -/

/-- The siblings of position `q` inside the cap, from the cap's leaves up. -/
def capPath (cap : ℕ → ℕ → Digest320) (depth height q : ℕ) : List Digest320 :=
  (List.range (height - depth)).map fun m ↦ cap (depth + m) (besideAt (q / 2 ^ (depth + m)))

/-- The opening of the walked path `w`, by its tie, from the openings `acc` of the paths before it:
its own siblings then the cap's, the opening before it, or its own siblings, its owner's node
beside its top node, and its owner's siblings above. -/
def fullStepAt (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked)
    (acc : List Opening) (w : Walked) : Tie → Opening
  | .first => ⟨w.leafIndex, w.leaf, w.siblings ++ capPath cap depth height w.leafIndex⟩
  | .cap => ⟨w.leafIndex, w.leaf, w.siblings ++ capPath cap depth height w.leafIndex⟩
  | .same => acc.getLastD default
  | .level d => ⟨w.leafIndex, w.leaf, w.siblings ++
      (ws.getD w.owner default).nodes.getD (depth - 1 - d) default ::
        (acc.getD w.owner default).path.drop (depth - 1 - d + 1)⟩

/-- The opening of a walked path from those of the paths before it. -/
def fullStep (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked)
    (acc : List Opening) (w : Walked) : Opening :=
  fullStepAt cap depth height ws acc w w.tie

/-- The openings of the first `n` walked paths. -/
def fullUpTo (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked) : ℕ → List Opening
  | 0 => []
  | n + 1 =>
    let acc := fullUpTo cap depth height ws n
    acc ++ [fullStep cap depth height ws acc (ws.getD n default)]

/-- **The openings of a level's walked paths**, in the order of the walk: each with a leaf and a
path of `height` siblings, read off the paths and the cap. -/
def fullOpenings (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked) : List Opening :=
  fullUpTo cap depth height ws ws.length

/-- The leaf of the `j`-th rebuilt opening: its path's own, or under `Tie.same` that of the opening
before it. -/
inductive LeafOf (ws : List Walked) : ℕ → List K → Prop
  | own {j : ℕ} {w : Walked} : ws[j]? = some w → w.tie ≠ .same → LeafOf ws j w.leaf
  | same {j : ℕ} {w : Walked} {leaf : List K} : ws[j + 1]? = some w → w.tie = .same →
      LeafOf ws j leaf → LeafOf ws (j + 1) leaf

/-- **What a rebuilt leaf shares with its path's own**: whatever a path under `Tie.same` shares
with the path before it. -/
theorem LeafOf.map_eq {α : Type} {ws : List Walked} (φ : List K → α)
    (hφ : ∀ j p w, ws[j]? = some p → ws[j + 1]? = some w → w.tie = .same → φ p.leaf = φ w.leaf)
    {j : ℕ} {leaf : List K} (h : LeafOf ws j leaf) : ∀ w, ws[j]? = some w → φ leaf = φ w.leaf := by
  induction h with
  | own hw _ =>
    intro w' hw'
    rw [hw] at hw'
    cases hw'
    rfl
  | @same j w leaf hw hs _ ih =>
    intro w' hw'
    rw [hw] at hw'
    cases hw'
    have hlt : j < ws.length := by
      have := (List.getElem?_eq_some_iff.mp hw).1
      omega
    exact (ih _ (List.getElem?_eq_getElem hlt)).trans
      (hφ j _ _ (List.getElem?_eq_getElem hlt) hw hs)

/-- **What the rebuilt opening `f` of the walked path `w` holds**: the path's position, `height`
siblings, the path's nodes and siblings at the levels it hashes, and the cap's inside the cap. -/
structure Rebuilt (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (w : Walked) (f : Opening) :
    Prop where
  leafIndex : f.leafIndex = w.leafIndex
  length : f.path.length = height
  nodes : ∀ k ≤ w.tie.hashed depth, ownAt H f k = w.nodes.getD k default
  siblings : ∀ k < w.tie.hashed depth, f.path.getD k default = w.siblings.getD k default
  capNode : ∀ k, depth ≤ k → k ≤ height → ownAt H f k = cap k (f.leafIndex / 2 ^ k)
  capSibling : ∀ k, depth ≤ k → k < height →
    f.path.getD k default = cap k (besideAt (f.leafIndex / 2 ^ k))

/-! ## Climbing -/

section Climb

variable {H} {root : Digest320} {depth height : ℕ} {cap : ℕ → ℕ → Digest320}
  {flag : ℕ → ℕ → Prop}

/-- A path of `t` siblings, then one more, then another path's above level `t`, a level at a
time. -/
theorem getD_splice {l l' : List Digest320} {x : Digest320} {t : ℕ} (hl : l.length = t) (k : ℕ) :
    (l ++ x :: l'.drop (t + 1)).getD k default =
      if k < t then l.getD k default else if k = t then x else l'.getD k default := by
  rw [List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  · next h =>
    rw [List.getElem?_append_right (by omega), hl]
    split
    · next e => rw [e, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · next e =>
      rw [show k - t = k - t - 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        show t + 1 + (k - t - 1) = k by omega, ← List.getD_eq_getElem?_getD]

/-- An opening's node at level `k` is read off its leaf and its first `k` siblings. -/
theorem ownAt_congr {o o' : Opening} (hi : o.leafIndex = o'.leafIndex) (hl : o.leaf = o'.leaf) :
    ∀ k, (∀ i < k, o.path.getD i default = o'.path.getD i default) → ownAt H o k = ownAt H o' k
  | 0, _ => by rw [ownAt, ownAt, hl]
  | k + 1, hp => by
    rw [ownAt, ownAt, ownAt_congr hi hl k fun i h ↦ hp i (Nat.lt_succ_of_lt h), hi,
      hp k (Nat.lt_succ_self k)]

/-- Two openings that agree have one node above a level whose node above they share. -/
theorem PairAgrees.ownAt_succ_eq {o o' : Opening} (h : PairAgrees H height o o') {k : ℕ}
    (hk : k < height) (e : o.leafIndex / 2 ^ (k + 1) = o'.leafIndex / 2 ^ (k + 1)) :
    ownAt H o (k + 1) = ownAt H o' (k + 1) := by
  obtain ⟨hl, hr⟩ := h.2 k hk e
  rw [ownAt_succ, ownAt_succ, inputAt, inputAt, hl, hr]

/-- **A path that reaches a flagged leaf of the cap climbs through the cap**: with the cap's
siblings, its nodes from the cap's leaves up are the cap's, each flagged. -/
theorem capClimb (hcap : CapOk H root depth height cap flag) {f : Opening}
    (hlt : f.leafIndex < 2 ^ height)
    (hsib : ∀ k, depth ≤ k → k < height →
      f.path.getD k default = cap k (besideAt (f.leafIndex / 2 ^ k)))
    (hown : ownAt H f depth = cap depth (f.leafIndex / 2 ^ depth))
    (hflag : flag depth (f.leafIndex / 2 ^ depth)) :
    ∀ m, depth + m ≤ height →
      ownAt H f (depth + m) = cap (depth + m) (f.leafIndex / 2 ^ (depth + m)) ∧
        flag (depth + m) (f.leafIndex / 2 ^ (depth + m))
  | 0, _ => ⟨hown, hflag⟩
  | m + 1, hm => by
    show ownAt H f (depth + m + 1) = cap (depth + m + 1) (f.leafIndex / 2 ^ (depth + m + 1)) ∧
      flag (depth + m + 1) (f.leafIndex / 2 ^ (depth + m + 1))
    obtain ⟨ho, hf⟩ := capClimb hcap hlt hsib hown hflag m (by omega)
    have hk : depth + m < height := by omega
    have hi : f.leafIndex / 2 ^ (depth + m + 1) < 2 ^ (height - (depth + m + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show height - (depth + m + 1) + (depth + m + 1) = height by omega]
      exact hlt
    obtain ⟨hl, hr⟩ := sides_node H (node := cap (depth + m)) ho (hsib _ (by omega) hk)
    have hfl : flag (depth + m + 1) (f.leafIndex / 2 ^ (depth + m + 1)) := by
      by_contra hn
      obtain ⟨h0, h1⟩ := hcap.idle _ (by omega) hk _ hi hn
      have hx : f.leafIndex / 2 ^ (depth + m + 1) = f.leafIndex / 2 ^ (depth + m) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hx] at h0 h1
      generalize f.leafIndex / 2 ^ (depth + m) = x at hf h0 h1
      rcases Nat.mod_two_eq_zero_or_one x with he | he
      · exact h0 (by rwa [show 2 * (x / 2) = x by omega])
      · exact h1 (by rwa [show 2 * (x / 2) + 1 = x by omega])
    refine ⟨?_, hfl⟩
    rw [ownAt_succ, inputAt, hl, hr]
    exact (hcap.hashed _ (by omega) hk _ hi hfl).symm

/-- Two openings that read the cap's nodes and part inside the cap agree. -/
theorem pairAgrees_of_cap {w w' : Walked} {f f' : Opening}
    (hf : Rebuilt H cap depth height w f) (hf' : Rebuilt H cap depth height w' f')
    (hlt : f.leafIndex / 2 ^ depth < f'.leafIndex / 2 ^ depth) : PairAgrees H height f f' := by
  refine ⟨fun e ↦ absurd (by rw [e]) (Nat.ne_of_lt hlt), fun k hk e ↦ ?_⟩
  have hk' : depth ≤ k := by
    by_contra hn
    exact absurd (div_pow_of_le (show k + 1 ≤ depth by omega) e) (Nat.ne_of_lt hlt)
  obtain ⟨l1, r1⟩ := sides_node H (node := cap k) (hf.capNode k hk' hk.le) (hf.capSibling k hk' hk)
  obtain ⟨l2, r2⟩ :=
    sides_node H (node := cap k) (hf'.capNode k hk' hk.le) (hf'.capSibling k hk' hk)
  rw [l1, r1, l2, r2, e]
  exact ⟨rfl, rfl⟩

/-- An opening agrees with a later one through that one's owner: wherever the two share a node, at
level `t + 1` or above, the owner shares it. -/
theorem pairAgrees_of_owner {fi fo f : Opening} {t : ℕ} (h1 : PairAgrees H height fi fo)
    (h2 : PairAgrees H height fo f)
    (hpart : fo.leafIndex / 2 ^ (t + 1) = f.leafIndex / 2 ^ (t + 1))
    (hfar : ∀ k, fi.leafIndex / 2 ^ (k + 1) = f.leafIndex / 2 ^ (k + 1) → t ≤ k)
    (hne : fi.leafIndex ≠ f.leafIndex) : PairAgrees H height fi f := by
  refine ⟨fun e ↦ absurd e hne, fun k hk e ↦ ?_⟩
  have eo : fo.leafIndex / 2 ^ (k + 1) = f.leafIndex / 2 ^ (k + 1) :=
    div_pow_of_le (Nat.succ_le_succ (hfar k e)) hpart
  obtain ⟨l1, r1⟩ := h1.2 k hk (e.trans eo.symm)
  obtain ⟨l2, r2⟩ := h2.2 k hk eo
  exact ⟨l1.trans l2, r1.trans r2⟩

end Climb

/-! ## One step of the walk -/

section Step

variable {H} {root : Digest320} {depth height : ℕ} {cap : ℕ → ℕ → Digest320}
  {flag : ℕ → ℕ → Prop} {ws : List Walked}

/-- The opening of a path hashed whole. -/
private theorem rebuilt_reach (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    {j : ℕ} {w : Walked} (hok : w.Ok H cap flag depth height ws j)
    (hh : w.tie.hashed depth = depth) (hreach : w.Reaches cap flag depth) :
    Rebuilt H cap depth height w
      ⟨w.leafIndex, w.leaf, w.siblings ++ capPath cap depth height w.leafIndex⟩ := by
  have hlen : w.siblings.length = depth := hok.siblings.trans hh
  have hsib : ∀ k < depth, (w.siblings ++ capPath cap depth height w.leafIndex).getD k default =
      w.siblings.getD k default := fun k hk ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  have hcs : ∀ k, depth ≤ k → k < height →
      (w.siblings ++ capPath cap depth height w.leafIndex).getD k default =
        cap k (besideAt (w.leafIndex / 2 ^ k)) := fun k hk1 hk2 ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, capPath,
      List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
      show depth + (k - depth) = k by omega]
  have hown : ∀ k ≤ depth, ownAt H
      ⟨w.leafIndex, w.leaf, w.siblings ++ capPath cap depth height w.leafIndex⟩ k =
        w.nodes.getD k default := fun k hk ↦ by
    rw [hok.nodes k (by omega)]
    exact ownAt_congr
      (o := ⟨w.leafIndex, w.leaf, w.siblings ++ capPath cap depth height w.leafIndex⟩)
      (o' := w.below) rfl rfl k fun i hi ↦ hsib i (by omega)
  have hclimb := capClimb hcap
    (f := ⟨w.leafIndex, w.leaf, w.siblings ++ capPath cap depth height w.leafIndex⟩) hok.lt hcs
    ((hown depth le_rfl).trans hreach.2.symm) hreach.1
  refine ⟨rfl, ?_, fun k hk ↦ hown k (by omega), fun k hk ↦ hsib k (by omega),
    fun k hk1 hk2 ↦ ?_, hcs⟩
  · show (w.siblings ++ capPath cap depth height w.leafIndex).length = height
    rw [List.length_append, hlen, capPath, List.length_map, List.length_range]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = depth + m := ⟨k - depth, by omega⟩
    exact (hclimb m hk2).1

/-- The opening of a path hashed up to level `t`, where it is beside its owner's path: it holds the
path's nodes, and it agrees with the owner's. -/
private theorem rebuilt_level (hd : depth ≤ height) {j t : ℕ} {w o : Walked} {fo : Opening}
    (ht : t < depth) (hok : w.Ok H cap flag depth height ws j) (hh : w.tie.hashed depth = t)
    (hro : Rebuilt H cap depth height o fo) (hto : t < o.tie.hashed depth)
    (hparts : PartsAt t o.leafIndex w.leafIndex)
    (hsib : o.siblings.getD t default = w.nodes.getD t default) :
    Rebuilt H cap depth height w
        ⟨w.leafIndex, w.leaf, w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)⟩ ∧
      PairAgrees H height fo
        ⟨w.leafIndex, w.leaf, w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)⟩ := by
  have hlen : w.siblings.length = t := hok.siblings.trans hh
  have hlow : ∀ k < t, (w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)).getD k
      default = w.siblings.getD k default := fun k hk ↦ by
    rw [getD_splice hlen, ite_eq_left hk]
  have hat : (w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)).getD t default =
      o.nodes.getD t default := by
    rw [getD_splice hlen, ite_eq_right (Nat.lt_irrefl t), ite_eq_left rfl]
  have habove : ∀ k, t < k → (w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)).getD k
      default = fo.path.getD k default := fun k hk ↦ by
    rw [getD_splice hlen, ite_eq_right (Nat.lt_asymm hk), ite_eq_right (Nat.ne_of_gt hk)]
  have hown : ∀ k ≤ t, ownAt H
      ⟨w.leafIndex, w.leaf, w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)⟩ k =
        w.nodes.getD k default := fun k hk ↦ by
    rw [hok.nodes k (by omega)]
    exact ownAt_congr
      (o := ⟨w.leafIndex, w.leaf, w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)⟩)
      (o' := w.below) rfl rfl k fun i hi ↦ hlow i (by omega)
  have hpart : fo.leafIndex / 2 ^ (t + 1) = w.leafIndex / 2 ^ (t + 1) := by
    rw [hro.leafIndex]
    exact hparts.1
  have hpair : PairAgrees H height fo
      ⟨w.leafIndex, w.leaf, w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)⟩ :=
    pairAgrees_of_tie (t := t) hpart
      (by rw [hro.leafIndex]; exact hparts.ne)
      ((hro.siblings t hto).trans (hsib.trans (hown t le_rfl).symm))
      (hat.trans (hro.nodes t hto.le).symm)
      (fun k hk _ ↦ (habove k hk).symm)
  refine ⟨⟨rfl, ?_, fun k hk ↦ hown k (by omega), fun k hk ↦ hlow k (by omega),
    fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 ↦ ?_⟩, hpair⟩
  · show (w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)).length = height
    rw [List.length_append, List.length_cons, List.length_drop, hlen, hro.length]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e : fo.leafIndex / 2 ^ (k + 1) = w.leafIndex / 2 ^ (k + 1) :=
      div_pow_of_le (show t + 1 ≤ k + 1 by omega) hpart
    rw [← hpair.ownAt_succ_eq (show k < height by omega) e, hro.capNode (k + 1) hk1 hk2, e]
  · show (w.siblings ++ o.nodes.getD t default :: fo.path.drop (t + 1)).getD k default = _
    rw [habove k (by omega), hro.capSibling k hk1 hk2,
      div_pow_of_le (show t + 1 ≤ k by omega) hpart]

/-- What the walk has established of its first `n` paths: each one's opening holds its path's
nodes, none is at a position past the last one's, and any two agree. -/
private structure Inv (H : Bytes → Digest320) (cap : ℕ → ℕ → Digest320) (depth height : ℕ)
    (ws : List Walked) (n : ℕ) : Prop where
  rebuilt : ∀ j w f, ws[j]? = some w → (fullUpTo cap depth height ws n)[j]? = some f →
    Rebuilt H cap depth height w f ∧ LeafOf ws j f.leaf
  last : ∀ f ∈ fullUpTo cap depth height ws n, ∀ p, walkedBefore ws n = some p →
    f.leafIndex ≤ p.leafIndex
  agree : ∀ f ∈ fullUpTo cap depth height ws n, ∀ f' ∈ fullUpTo cap depth height ws n,
    PairAgrees H height f f'

theorem length_fullUpTo (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked) :
    ∀ n, (fullUpTo cap depth height ws n).length = n
  | 0 => rfl
  | n + 1 => by
    rw [fullUpTo, List.length_append, length_fullUpTo cap depth height ws n, List.length_singleton]

@[simp] theorem length_fullOpenings (cap : ℕ → ℕ → Digest320) (depth height : ℕ)
    (ws : List Walked) : (fullOpenings cap depth height ws).length = ws.length :=
  length_fullUpTo cap depth height ws ws.length

/-- **One step of the walk**: the opening of the `n`-th path, from those of the paths before it,
holds the path's nodes, is at a position no earlier one is past, and agrees with each of them. -/
private theorem fullStep_spec (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    {n : ℕ} (hinv : Inv H cap depth height ws n) {w : Walked} (hw : ws[n]? = some w)
    (hok : w.Ok H cap flag depth height ws n) :
    Rebuilt H cap depth height w
        (fullStep cap depth height ws (fullUpTo cap depth height ws n) w) ∧
      LeafOf ws n (fullStep cap depth height ws (fullUpTo cap depth height ws n) w).leaf ∧
      ∀ f ∈ fullUpTo cap depth height ws n,
        f.leafIndex ≤ w.leafIndex ∧ PairAgrees H height f
          (fullStep cap depth height ws (fullUpTo cap depth height ws n) w) := by
  have hT := hok.tie
  -- The opening before, when there is one.
  have hprev : ∀ p, walkedBefore ws n = some p → ∃ m fp, n = m + 1 ∧ ws[m]? = some p ∧
      (fullUpTo cap depth height ws n)[m]? = some fp ∧ Rebuilt H cap depth height p fp ∧
      LeafOf ws m fp.leaf := by
    intro p hp
    rcases n with _ | m
    · cases hp
    · have hlt : m < (fullUpTo cap depth height ws (m + 1)).length := by
        rw [length_fullUpTo]
        exact Nat.lt_succ_self m
      exact ⟨m, _, rfl, hp, List.getElem?_eq_getElem hlt,
        hinv.rebuilt m p _ hp (List.getElem?_eq_getElem hlt)⟩
  rcases htie : w.tie with _ | _ | _ | d
  · -- The first path.
    rw [htie, Walked.TieOk] at hT
    obtain ⟨rfl, hreach⟩ := hT
    have hR := rebuilt_reach hcap hd hok (by rw [htie]; rfl) hreach
    rw [fullStep, htie, fullStepAt]
    exact ⟨hR, LeafOf.own hw (by rw [htie]; exact Tie.noConfusion),
      fun f hf ↦ absurd hf List.not_mem_nil⟩
  · -- A path past the cap leaf of the one before.
    rw [htie, Walked.TieOk] at hT
    obtain ⟨⟨p, hp, hlt⟩, hreach⟩ := hT
    have hR := rebuilt_reach hcap hd hok (by rw [htie]; rfl) hreach
    rw [fullStep, htie, fullStepAt]
    refine ⟨hR, LeafOf.own hw (by rw [htie]; exact Tie.noConfusion), fun f hf ↦ ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    have hi' : i < n := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      rwa [length_fullUpTo] at this
    have hil : i < ws.length := by
      have := (List.getElem?_eq_some_iff.mp hw).1
      omega
    have hRi := (hinv.rebuilt i _ f (List.getElem?_eq_getElem hil) hi).1
    have hle := hinv.last f hf p hp
    have hlt' : f.leafIndex / 2 ^ depth < w.leafIndex / 2 ^ depth :=
      Nat.lt_of_le_of_lt (Nat.div_le_div_right hle) hlt
    refine ⟨?_, pairAgrees_of_cap hRi hR hlt'⟩
    by_contra hn
    exact absurd (Nat.div_le_div_right (c := 2 ^ depth) (Nat.le_of_not_le hn))
      (Nat.not_le_of_lt hlt')
  · -- A path at the position of the one before.
    rw [htie, Walked.TieOk] at hT
    obtain ⟨p, hp, hpos, hnode⟩ := hT
    obtain ⟨m, fp, rfl, hpm, hfp, hRp, hLp⟩ := hprev p hp
    have hlast : (fullUpTo cap depth height ws (m + 1)).getLastD default = fp := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, length_fullUpTo,
        Nat.add_sub_cancel, hfp, Option.getD_some]
    rw [fullStep, htie, fullStepAt, hlast]
    refine ⟨⟨hRp.leafIndex.trans hpos, hRp.length, fun k hk ↦ ?_, fun k hk ↦ ?_, hRp.capNode,
      hRp.capSibling⟩, LeafOf.same hw htie hLp, fun f hf ↦ ⟨?_, hinv.agree f hf fp
        (List.mem_of_getElem? hfp)⟩⟩
    · rw [htie] at hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact (hRp.nodes 0 (Nat.zero_le _)).trans hnode
    · rw [htie] at hk
      exact absurd hk (Nat.not_lt_zero k)
    · rw [← hpos]
      exact hinv.last f hf p hp
  · -- A path that parts from the one before below the cap.
    rw [htie, Walked.TieOk] at hT
    obtain ⟨hdl, p, o, hp, hpp, hon, hwo, hto, hpo, hsib⟩ := hT
    have hfo : (fullUpTo cap depth height ws n)[w.owner]? =
        some ((fullUpTo cap depth height ws n).getD w.owner default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [length_fullUpTo]),
        Option.getD_some]
    have hRo := (hinv.rebuilt w.owner o _ hwo hfo).1
    have hwd : ws.getD w.owner default = o := by
      rw [List.getD_eq_getElem?_getD, hwo, Option.getD_some]
    obtain ⟨hR, hpair⟩ := rebuilt_level hd (t := depth - 1 - d) (by omega) hok
      (by rw [htie]; rfl) hRo hto hpo hsib
    rw [fullStep, htie, fullStepAt, hwd]
    refine ⟨hR, LeafOf.own hw (by rw [htie]; exact Tie.noConfusion), fun f hf ↦ ?_⟩
    have hle := hinv.last f hf p hp
    have hlt : f.leafIndex < w.leafIndex := Nat.lt_of_le_of_lt hle hpp.lt
    refine ⟨hlt.le, pairAgrees_of_owner (t := depth - 1 - d)
      (hinv.agree f hf _ (List.mem_of_getElem? hfo)) hpair
      (by rw [hRo.leafIndex]; exact hpo.1) (fun k e ↦ ?_) (Nat.ne_of_lt hlt)⟩
    by_contra hn
    have e' : f.leafIndex / 2 ^ (depth - 1 - d) = w.leafIndex / 2 ^ (depth - 1 - d) :=
      div_pow_of_le (show k + 1 ≤ depth - 1 - d by omega) e
    have h1 := Nat.div_le_div_right (c := 2 ^ (depth - 1 - d)) hle
    have h2 := Nat.div_le_div_right (c := 2 ^ (depth - 1 - d)) hpp.lt.le
    exact hpp.ne (by omega)

/-- **The walk's openings**, a path at a time. -/
private theorem inv (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    (hws : WalkOk H cap flag depth height ws) : ∀ n ≤ ws.length, Inv H cap depth height ws n
  | 0, _ => ⟨fun j w f _ hf ↦ (by rw [fullUpTo, List.getElem?_nil] at hf; cases hf),
      fun f hf ↦ absurd hf List.not_mem_nil, fun f hf ↦ absurd hf List.not_mem_nil⟩
  | n + 1, hn => by
    have hinv := inv hcap hd hws n (Nat.le_of_succ_le hn)
    have hw : ws[n]? = some (ws.getD n default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    obtain ⟨hR, hL, hE⟩ := fullStep_spec hcap hd hinv hw (hws n _ hw)
    have hlen := length_fullUpTo cap depth height ws n
    refine ⟨fun j w f hjw hjf ↦ ?_, fun f hf p hp ↦ ?_, fun f hf f' hf' ↦ ?_⟩
    · rw [fullUpTo] at hjf
      rcases Nat.lt_or_ge j n with hj | hj
      · rw [List.getElem?_append_left (by rwa [hlen])] at hjf
        exact hinv.rebuilt j w f hjw hjf
      · rw [List.getElem?_append_right (by rwa [hlen]), hlen] at hjf
        obtain rfl : j = n := by
          by_contra hne
          rw [List.getElem?_singleton, ite_eq_right (by omega)] at hjf
          cases hjf
        rw [Nat.sub_self, List.getElem?_cons_zero] at hjf
        rw [hw] at hjw
        cases hjw
        cases hjf
        exact ⟨hR, hL⟩
    · rw [show walkedBefore ws (n + 1) = ws[n]? from rfl, hw] at hp
      cases hp
      rw [fullUpTo] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact (hE f hf).1
      · rw [List.mem_singleton.mp hf]
        exact hR.leafIndex.le
    · rw [fullUpTo] at hf hf'
      rcases List.mem_append.mp hf with hf | hf <;> rcases List.mem_append.mp hf' with hf' | hf'
      · exact hinv.agree f hf f' hf'
      · rw [List.mem_singleton.mp hf']
        exact (hE f hf).2
      · rw [List.mem_singleton.mp hf]
        exact (hE f' hf').2.symm
      · rw [List.mem_singleton.mp hf, List.mem_singleton.mp hf']
        exact PairAgrees.refl _

end Step

/-! ## The rebuilt openings -/

section Sound

variable {H} {root : Digest320} {depth height : ℕ} {cap : ℕ → ℕ → Digest320}
  {flag : ℕ → ℕ → Prop} {ws : List Walked}

/-- **The rebuilt opening of each walked path**: it holds the path's position, its nodes and
siblings at the levels the path hashes, and the cap's nodes inside the cap, and its leaf is the
path's or that of the path it repeats. -/
theorem fullOpenings_rebuilt (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    (hws : WalkOk H cap flag depth height ws) {j : ℕ} {w : Walked} (hw : ws[j]? = some w) :
    ∃ f, (fullOpenings cap depth height ws)[j]? = some f ∧ Rebuilt H cap depth height w f ∧
      LeafOf ws j f.leaf := by
  have hj : j < (fullOpenings cap depth height ws).length := by
    rw [length_fullOpenings]
    exact (List.getElem?_eq_some_iff.mp hw).1
  exact ⟨_, List.getElem?_eq_getElem hj,
    (inv hcap hd hws ws.length le_rfl).rebuilt j w _ hw (List.getElem?_eq_getElem hj)⟩

/-- **Any two rebuilt openings agree.** -/
theorem pairAgrees_fullOpenings (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    (hws : WalkOk H cap flag depth height ws) :
    ∀ f ∈ fullOpenings cap depth height ws, ∀ f' ∈ fullOpenings cap depth height ws,
      PairAgrees H height f f' :=
  (inv hcap hd hws ws.length le_rfl).agree

/-- A rebuilt opening is that of a walked path. -/
theorem mem_fullOpenings (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    (hws : WalkOk H cap flag depth height ws) {f : Opening}
    (hf : f ∈ fullOpenings cap depth height ws) :
    ∃ j w, ws[j]? = some w ∧ (fullOpenings cap depth height ws)[j]? = some f ∧
      Rebuilt H cap depth height w f ∧ LeafOf ws j f.leaf := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
  have hlt : j < ws.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    rwa [length_fullOpenings] at this
  exact ⟨j, ws[j], List.getElem?_eq_getElem hlt, hj,
    (inv hcap hd hws ws.length le_rfl).rebuilt j _ f (List.getElem?_eq_getElem hlt) hj⟩

/-- **A phase of rebuilt openings agrees**: the openings of a level's queries, in any order, are
the paths of one pruned opening. -/
theorem phaseAgrees_fullOpenings (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    (hws : WalkOk H cap flag depth height ws) {phase : List Opening}
    (hmem : ∀ o ∈ phase, o ∈ fullOpenings cap depth height ws) : PhaseAgrees H phase :=
  fun o ho o' ho' ↦ by
    obtain ⟨_, _, _, _, hR, _⟩ := mem_fullOpenings hcap hd hws (hmem o ho)
    rw [hR.length]
    exact pairAgrees_fullOpenings hcap hd hws o (hmem o ho) o' (hmem o' ho')

/-- **Each rebuilt opening passes the check of one opening** against the root, at its position,
where every walked row has `width` words. -/
theorem openOne_fullOpenings (hcap : CapOk H root depth height cap flag) (hd : depth ≤ height)
    (hws : WalkOk H cap flag depth height ws) {width : ℕ}
    (hwidth : ∀ w ∈ ws, w.leaf.length = width) {f : Opening}
    (hf : f ∈ fullOpenings cap depth height ws) :
    openOneWithHash (m := Id) H root height width f.leafIndex f = true := by
  obtain ⟨j, w, hw, -, hR, hL⟩ := mem_fullOpenings hcap hd hws hf
  have hleaf : f.leaf.length = width :=
    (hL.map_eq List.length (fun i p w' hp hw' _ ↦ by
      rw [hwidth p (List.mem_of_getElem? hp), hwidth w' (List.mem_of_getElem? hw')]) w hw).trans
      (hwidth w (List.mem_of_getElem? hw))
  refine (openOneWithHash_id_iff H).mpr ⟨hleaf, hR.length, ?_⟩
  have hclimb := ownAt_eq_climb H f height hR.length.ge
  rw [List.take_of_length_le hR.length.le] at hclimb
  rw [← hclimb, hR.capNode height hd le_rfl,
    Nat.div_eq_of_lt (by rw [hR.leafIndex]; exact (hws j w hw).lt)]
  exact hcap.root

end Sound

end LeanPcs

end
