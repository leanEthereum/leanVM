module

public import LeanVM.Protocol.Extraction.AS.Fast.Block
import Common.Lanes
import LeanVM.Protocol.KeccakHash

/-!
# The transcript's replay, in the dictionary

`ReplayFast` (`Fast/Replay.lean`) on the dictionary and the number of paths. An edge's input and
output are marked in tables `tagIn` and `tagOut` (`markEdge`, the states packed); table `tagCap`
holds the newest path of each capacity (its index plus one); path `j` is four entries of table
`tagNode` (`nodeD`, what the proofs read): its last state, the forward query's input that ended
it, the path it extends and its length. A path's bytes are read back along its parents
(`pathBytesD`: each entry read once, the states left packed, `blockBytesP`), never stored, and its
length is kept, so its cut is a length test.

* `Sim`: the replay simulates `ReplayFast` (the same edges, the same paths with their bytes `cut`,
  the same newest path per capacity), kept by a step (`Sim.step`) under the invariant `WF`
  (`WF.step`): every path but the root extends an earlier one by one block, and distinct paths
  absorbed distinct bytes.
* `Sim.init`, `WF.init`: `replayInitD` on a dictionary whose tables `replayTags` are empty starts
  the simulation; a step keeps the other tables (`keeps_replayStepD`). The replay over a
  transcript is `replayF0D` (`ExtractL.lean`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction.Fast Common

@[expose] public section

/-- The replay's tables. -/
abbrev replayTags : List ℕ := [tagIn, tagOut, tagCap, tagNode]

/-! ## Blocks -/

theorem length_blockBytes (s x : KeccakState) : (blockBytes s x).length = rate := by
  simp [blockBytes, List.length_flatMap, wordBytes_length, rate]

theorem flatMap_range_inj {α : Type} {f g : ℕ → List α} {k : ℕ} (hf : ∀ i, (f i).length = k)
    (hg : ∀ i, (g i).length = k) :
    ∀ n, (List.range n).flatMap f = (List.range n).flatMap g → ∀ i < n, f i = g i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [List.length_flatMap, hf, hg])
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact flatMap_range_inj hf hg n h₁ i hi
    · exact h₂

/-- Two inputs whose blocks from one state agree, and whose capacities agree, are equal. -/
theorem eq_of_blockBytes {s x x' : KeccakState} (h : blockBytes s x = blockBytes s x')
    (hc : capKey x = capKey x') : x = x' := by
  have hl := flatMap_range_inj (fun _ ↦ wordBytes_length _) (fun _ ↦ wordBytes_length _) 17 h
  rw [capKey_inj] at hc
  apply Vector.toList_inj.mp
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 17
  · have h' := wordBytes_injective (hl i hi)
    simp only [UInt64.xor_right_inj] at h'
    rw [RpmVcv.lane_eq_getElem _ _ (by omega), RpmVcv.lane_eq_getElem _ _ (by omega)] at h'
    simp [h', show i < 25 by omega]
  · have h' := congrArg (·[i - 17]?) hc
    simp only [List.getElem?_drop] at h'
    rwa [Nat.add_sub_cancel' (by omega)] at h'

/-! ## Paths -/

/-- A path of the replay: its last state, the forward query's input that ended it, the path it
extends, and its length in bytes. -/
structure Node where
  /-- The path's last state. -/
  out : KeccakState
  /-- The input of the forward query that ended it. -/
  inp : KeccakState
  /-- The path it extends. -/
  parent : ℕ
  /-- The number of bytes it absorbed. -/
  len : ℕ

/-- The empty path, at the zero state. -/
def Node.root : Node := ⟨Vector.replicate 25 0, Vector.replicate 25 0, 0, 0⟩

/-- Field `f < 4` of path `j`: its state, its input, its parent, its length. -/
def nodeKey (j f : ℕ) : ℕ := tagKey tagNode (4 * j + f)

/-- Path `j`, read from table `tagNode`: the root where never written. -/
def nodeD (d : Dict) (j : ℕ) : Node :=
  ⟨unpackState (d.get (nodeKey j 0)), unpackState (d.get (nodeKey j 1)), d.get (nodeKey j 2),
    d.get (nodeKey j 3)⟩

/-- Path `j` written: its packed state and input, its parent and length. -/
def writeNode (d : Dict) (j out inp parent len : ℕ) : Dict :=
  (((d.set (nodeKey j 0) out).set (nodeKey j 1) inp).set (nodeKey j 2) parent).set (nodeKey j 3) len

theorem unpackState_zero : unpackState 0 = Vector.replicate 25 0 := by
  ext i hi
  simp [unpackState, laneOf]

theorem nodeD_fresh {d : Dict} (h : Fresh d tagNode) (j : ℕ) : nodeD d j = Node.root := by
  have h' : ∀ f, d.get (nodeKey j f) = 0 := fun _ ↦ h _
  simp only [nodeD, h', unpackState_zero]
  rfl

theorem nodeD_set {t : ℕ} (ht : t < 256) (hn : t ≠ tagNode) (d : Dict) (k v : ℕ) :
    nodeD (d.set (tagKey t k) v) = nodeD d := by
  funext j
  simp only [nodeD, nodeKey, get_set_ne_tag d ht (by decide : tagNode < 256) (Ne.symm hn)]

private theorem get_nodeKey_set (d : Dict) (j f j' f' v : ℕ) :
    (d.set (nodeKey j f) v).get (nodeKey j' f') =
      if 4 * j' + f' = 4 * j + f then v else d.get (nodeKey j' f') := by
  rw [nodeKey, nodeKey, get_set_tagKey d (by native_decide) (by native_decide)]
  simp

theorem nodeD_writeNode (d : Dict) (n out inp parent len j : ℕ) :
    nodeD (writeNode d n out inp parent len) j =
      if j = n then ⟨unpackState out, unpackState inp, parent, len⟩ else nodeD d j := by
  by_cases h : j = n
  · subst h
    simp [nodeD, writeNode, get_nodeKey_set]
  · have hne : ∀ f f' : ℕ, f < 4 → f' < 4 → (4 * j + f = 4 * n + f') = False :=
      fun _ _ _ _ ↦ eq_false (by omega)
    simp (disch := omega) only [nodeD, writeNode, get_nodeKey_set, hne, h, ite_false]

theorem keeps_writeNode (d : Dict) (n out inp parent len : ℕ) :
    Keeps [tagNode] d (writeNode d n out inp parent len) :=
  (((Keeps.set (by native_decide) List.mem_cons_self _ _ _).trans
    (Keeps.set (by native_decide) List.mem_cons_self _ _ _)).trans
    (Keeps.set (by native_decide) List.mem_cons_self _ _ _)).trans
    (Keeps.set (by native_decide) List.mem_cons_self _ _ _)

/-- The bytes path `i` absorbed, then `acc`: its parent's, then the block from the parent's state
to its query's input. A path extends an earlier one; one that does not is the root. Each entry is
read once, the states left packed. -/
def pathBytesD (d : Dict) (i : ℕ) (acc : Bytes) : Bytes :=
  let p := d.get (nodeKey i 2)
  if p < i then pathBytesD d p (blockBytesP (d.get (nodeKey p 0)) (d.get (nodeKey i 1)) ++ acc)
  else acc
termination_by i

theorem pathBytesD_eq (d : Dict) (i : ℕ) (acc : Bytes) :
    pathBytesD d i acc = if (nodeD d i).parent < i then
      pathBytesD d (nodeD d i).parent
        (blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp ++ acc)
    else acc := by
  rw [pathBytesD]
  simp only [nodeD, blockBytesP_eq]

theorem pathBytesD_acc (d : Dict) (i : ℕ) (acc : Bytes) :
    pathBytesD d i acc = pathBytesD d i [] ++ acc := by
  induction i using Nat.strong_induction_on generalizing acc with
  | _ i ih =>
    rw [pathBytesD_eq d i acc, pathBytesD_eq d i []]
    by_cases h : (nodeD d i).parent < i
    · simp only [h, ↓reduceIte]
      rw [ih _ h, ih _ h (_ ++ []), List.append_nil, List.append_assoc]
    · simp only [h, ↓reduceIte, List.nil_append]

theorem pathBytesD_of_lt {d : Dict} {i : ℕ} (h : (nodeD d i).parent < i) :
    pathBytesD d i [] = pathBytesD d (nodeD d i).parent [] ++
      blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp := by
  rw [pathBytesD_eq, ite_eq_left h, pathBytesD_acc, List.append_nil]

theorem pathBytesD_of_not_lt {d : Dict} {i : ℕ} (h : ¬(nodeD d i).parent < i) (acc : Bytes) :
    pathBytesD d i acc = acc := by
  rw [pathBytesD_eq, ite_eq_right h]

theorem pathBytesD_zero (d : Dict) (acc : Bytes) : pathBytesD d 0 acc = acc :=
  pathBytesD_of_not_lt (Nat.not_lt_zero _) acc

theorem length_pathBytesD_mod (d : Dict) (i : ℕ) : (pathBytesD d i []).length % rate = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : (nodeD d i).parent < i
    · rw [pathBytesD_of_lt h, List.length_append, length_blockBytes, Nat.add_mod_right]
      exact ih _ h
    · rw [pathBytesD_of_not_lt h]
      rfl

/-- Paths that read alike below `n` have the same bytes there. -/
theorem pathBytesD_congr {d d' : Dict} {n : ℕ} (h : ∀ j < n, nodeD d' j = nodeD d j) :
    ∀ i < n, ∀ acc, pathBytesD d' i acc = pathBytesD d i acc := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi acc
    rw [pathBytesD_eq d' i acc, pathBytesD_eq d i acc, h i hi]
    by_cases hp : (nodeD d i).parent < i
    · simp only [hp, ↓reduceIte]
      rw [h _ (by omega), ih _ hp (by omega)]
    · simp only [hp, ↓reduceIte]

theorem pathBytesD_of_nodeD {d d' : Dict} (h : nodeD d' = nodeD d) :
    pathBytesD d' = pathBytesD d :=
  funext fun i ↦ funext <| pathBytesD_congr (n := i + 1) (fun j _ ↦ congrFun h j) i (by omega)

/-! ## The replay's writes -/

/-- The edge `(x, y)` marked: `x` in table `tagIn`, `y` in table `tagOut`. -/
def markEdge (d : Dict) (x y : KeccakState) : Dict :=
  (d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1

theorem get_markEdge (d : Dict) (x y : KeccakState) {t : ℕ} (ht : t < 256) (k : ℕ) :
    (markEdge d x y).get (tagKey t k) =
      if t = tagOut ∧ k = packState y then 1
      else if t = tagIn ∧ k = packState x then 1 else d.get (tagKey t k) := by
  rw [markEdge, get_set_tagKey _ (by native_decide) ht, get_set_tagKey _ (by native_decide) ht]

theorem get_markEdge_cap (d : Dict) (x y : KeccakState) (k : ℕ) :
    (markEdge d x y).get (tagKey tagCap k) = d.get (tagKey tagCap k) := by
  rw [get_markEdge _ _ _ (by native_decide)]
  rfl

theorem markEdge_ne_zero {d : Dict} (x y : KeccakState) {k : ℕ} (h : d.get (tagKey tagIn k) ≠ 0) :
    (markEdge d x y).get (tagKey tagIn k) ≠ 0 := by
  rw [get_markEdge _ _ _ (by native_decide)]
  split_ifs <;> simp_all

/-- Marking `(x, y)` marks `x` as an input and `y` as an output. -/
theorem markEdge_marks (d : Dict) (x y w : KeccakState) :
    ((markEdge d x y).get (tagKey tagIn (packState w)) != 0) =
        (decide (x = w) || (d.get (tagKey tagIn (packState w)) != 0)) ∧
      ((markEdge d x y).get (tagKey tagOut (packState w)) != 0) =
        (decide (y = w) || (d.get (tagKey tagOut (packState w)) != 0)) := by
  simp only [get_markEdge _ _ _ (by decide : tagIn < 256),
    get_markEdge _ _ _ (by decide : tagOut < 256), packState_inj, eq_comm (a := w)]
  constructor <;> split_ifs <;> simp_all

theorem nodeD_markEdge (d : Dict) (x y : KeccakState) : nodeD (markEdge d x y) = nodeD d := by
  rw [markEdge, nodeD_set (by native_decide) (by native_decide), nodeD_set (by native_decide) (by native_decide)]

theorem keeps_markEdge (d : Dict) (x y : KeccakState) : Keeps replayTags d (markEdge d x y) :=
  (Keeps.set (by native_decide) (by simp) _ _ _).trans (Keeps.set (by native_decide) (by simp) _ _ _)

/-- Path `n` written, extending path `p` by the block to `x` and ending at `y`: the newest path
of `y`'s capacity. Path `p`'s length is read before any write. -/
def extendD (d : Dict) (n : ℕ) (x y : KeccakState) (p : ℕ) : Dict :=
  (writeNode d n (packState y) (packState x) p (d.get (nodeKey p 3) + rate)).set
    (tagKey tagCap (capKey y)) (n + 1)

theorem nodeD_extendD (d : Dict) (n : ℕ) (x y : KeccakState) (p j : ℕ) :
    nodeD (extendD d n x y p) j =
      if j = n then ⟨y, x, p, (nodeD d p).len + rate⟩ else nodeD d j := by
  rw [extendD, nodeD_set (by native_decide) (by native_decide), nodeD_writeNode, unpackState_packState,
    unpackState_packState]
  rfl

theorem get_extendD (d : Dict) (n : ℕ) (x y : KeccakState) (p : ℕ) {t : ℕ} (ht : t < 256)
    (hn : t ≠ tagNode) (k : ℕ) : (extendD d n x y p).get (tagKey t k) =
      if t = tagCap ∧ k = capKey y then n + 1 else d.get (tagKey t k) := by
  rw [extendD, get_set_tagKey _ (by native_decide) ht,
    keeps_writeNode _ _ _ _ _ _ t ht (by simpa using hn) k]

theorem get_extendD_of_ne (d : Dict) (n : ℕ) (x y : KeccakState) (p : ℕ) {t : ℕ} (ht : t < 256)
    (hn : t ≠ tagNode) (hc : t ≠ tagCap) (k : ℕ) :
    (extendD d n x y p).get (tagKey t k) = d.get (tagKey t k) := by
  rw [get_extendD _ _ _ _ _ ht hn, ite_eq_right fun h ↦ hc h.1]

theorem keeps_extendD (d : Dict) (n : ℕ) (x y : KeccakState) (p : ℕ) :
    Keeps replayTags d (extendD d n x y p) :=
  ((keeps_writeNode _ _ _ _ _ _).mono (by simp)).trans (Keeps.set (by native_decide) (by simp) _ _ _)

theorem pathBytesD_extendD_lt (d : Dict) {n : ℕ} (x y : KeccakState) (p : ℕ) {i : ℕ}
    (hi : i < n) (acc : Bytes) : pathBytesD (extendD d n x y p) i acc = pathBytesD d i acc :=
  pathBytesD_congr (fun j hj ↦ by rw [nodeD_extendD, ite_eq_right (by omega)]) i hi acc

theorem pathBytesD_extendD (d : Dict) {n : ℕ} (x y : KeccakState) {p : ℕ} (hp : p < n) :
    pathBytesD (extendD d n x y p) n [] = pathBytesD d p [] ++ blockBytes (nodeD d p).out x := by
  have hn : nodeD (extendD d n x y p) n = ⟨y, x, p, (nodeD d p).len + rate⟩ := by
    rw [nodeD_extendD, ite_eq_left rfl]
  rw [pathBytesD_of_lt (by rw [hn]; exact hp), hn]
  dsimp only
  rw [nodeD_extendD, ite_eq_right (by omega), pathBytesD_extendD_lt _ _ _ _ hp]

/-! ## The replay -/

/-- `ReplayFast.step` on the dictionary and the number of paths `n`. -/
def replayStepD (d : Dict) (n : ℕ) :
    PermutationQuery KeccakState × KeccakState → Dict × ℕ
  | (.forward x, y) =>
    if d.get (tagKey tagIn (packState x)) = 0 then
      let c := d.get (tagKey tagCap (capKey x))
      let d := markEdge d x y
      if c = 0 then (d, n) else (extendD d n x y (c - 1), n + 1)
    else (d, n)
  | (.inverse y, x) =>
    if d.get (tagKey tagOut (packState y)) = 0 then (markEdge d x y, n) else (d, n)

/-- The replay's start: the root, path `0` (never written), the newest path of its capacity. -/
def replayInitD (d : Dict) : Dict × ℕ :=
  (d.set (tagKey tagCap (capKey Node.root.out)) 1, 1)

/-! ## The simulation -/

/-- Path `i` as `ReplayFast` keeps it: its state, its bytes cut at `B`. -/
def view (d : Dict) (B i : ℕ) : KeccakState × Option Bytes :=
  ((nodeD d i).out, cut B (pathBytesD d i []))

/-- The newest path of `s`'s capacity, as `ReplayFast` keeps it. -/
def capView (d : Dict) (B : ℕ) (s : KeccakState) : Option (KeccakState × Option Bytes) :=
  let c := d.get (tagKey tagCap (capKey s))
  if c = 0 then none else some (view d B (c - 1))

/-- The first `n` paths, newest first, as `ReplayFast` keeps them. -/
def views (d : Dict) (n B : ℕ) : List (KeccakState × Option Bytes) :=
  (List.range n).reverse.map (view d B)

/-- The dictionary with `n` paths simulates `τ`, the bytes cut at `B`. -/
structure Sim (B : ℕ) (τ : ReplayFast) (d : Dict) (n : ℕ) : Prop where
  fwd : ∀ x : KeccakState, τ.fwd.contains x.toList = (d.get (tagKey tagIn (packState x)) != 0)
  inv : ∀ y : KeccakState, τ.inv.contains y.toList = (d.get (tagKey tagOut (packState y)) != 0)
  caps : ∀ s : KeccakState, τ.caps.get? (s.toList.drop 17) = capView d B s
  paths : τ.paths = views d n B

/-- The replay's invariant over `n` paths: every path but the root extends an earlier path by the
block to a marked input of its capacity, a path's length is its bytes', the capacity table names
paths of that capacity, distinct paths absorbed distinct bytes and end at distinct inputs, and a
path's input is held packed. -/
structure WF (d : Dict) (n : ℕ) : Prop where
  node : ∀ i, 0 < i → i < n → (nodeD d i).parent < i ∧
    capKey (nodeD d i).inp = capKey (nodeD d (nodeD d i).parent).out ∧
    d.get (tagKey tagIn (packState (nodeD d i).inp)) ≠ 0
  len : ∀ i < n, (nodeD d i).len = (pathBytesD d i []).length
  cap : ∀ k, d.get (tagKey tagCap k) ≠ 0 → d.get (tagKey tagCap k) - 1 < n ∧
    capKey (nodeD d (d.get (tagKey tagCap k) - 1)).out = k
  inj : ∀ i < n, ∀ j < n, pathBytesD d i [] = pathBytesD d j [] → i = j
  inp : ∀ i, 0 < i → i < n → ∀ j, 0 < j → j < n → (nodeD d i).inp = (nodeD d j).inp → i = j
  packed : ∀ i, 0 < i → i < n → d.get (nodeKey i 1) = packState (nodeD d i).inp

theorem WF.mark {d : Dict} {n : ℕ} (hw : WF d n) (x y : KeccakState) :
    WF (markEdge d x y) n := by
  have hp := pathBytesD_of_nodeD (nodeD_markEdge d x y)
  have hk : ∀ i, (markEdge d x y).get (nodeKey i 1) = d.get (nodeKey i 1) := fun i ↦ by
    rw [nodeKey, get_markEdge _ _ _ (by native_decide)]
    simp
  refine ⟨fun i h0 hi ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [nodeD_markEdge, hp, get_markEdge_cap, hk]
  · obtain ⟨h1, h2, h3⟩ := hw.node i h0 hi
    exact ⟨h1, h2, markEdge_ne_zero x y h3⟩
  · exact hw.len
  · exact hw.cap
  · exact hw.inj
  · exact hw.inp
  · exact hw.packed

/-- A new path's bytes are no earlier path's: an earlier path with the same bytes would extend the
same path by the same block, so its input would be `x`, which is not marked. -/
theorem WF.fresh {d : Dict} {n : ℕ} (hw : WF d n) {x : KeccakState}
    (hx : d.get (tagKey tagIn (packState x)) = 0) {p : ℕ} (hp : p < n)
    (hpc : capKey (nodeD d p).out = capKey x) :
    ∀ j < n, pathBytesD d j [] ≠ pathBytesD d p [] ++ blockBytes (nodeD d p).out x := by
  intro j hj he
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · have := congrArg List.length he
    rw [pathBytesD_zero, List.length_append, length_blockBytes, List.length_nil] at this
    exact absurd this (by simp [rate])
  · obtain ⟨h1, h2, h3⟩ := hw.node j h0 hj
    rw [pathBytesD_of_lt h1] at he
    obtain ⟨he₁, he₂⟩ := List.append_inj he (by
      have := congrArg List.length he
      simp only [List.length_append, length_blockBytes] at this
      omega)
    rw [hw.inj _ (by omega) _ hp he₁] at he₂ h2
    exact h3 (eq_of_blockBytes he₂ (h2.trans hpc) ▸ hx)

/-- Extending path `p`, the newest of `x`'s capacity, by an unmarked input `x` keeps `WF`. -/
theorem WF.extend {d : Dict} {n : ℕ} (hw : WF d n) {x : KeccakState}
    (hx : d.get (tagKey tagIn (packState x)) = 0) (z : KeccakState)
    (hc : d.get (tagKey tagCap (capKey x)) ≠ 0) :
    WF (extendD (markEdge d x z) n x z (d.get (tagKey tagCap (capKey x)) - 1)) (n + 1) := by
  obtain ⟨hp, hpc⟩ := hw.cap _ hc
  generalize d.get (tagKey tagCap (capKey x)) - 1 = p at hp hpc ⊢
  have hnd : ∀ j, nodeD (extendD (markEdge d x z) n x z p) j =
      if j = n then ⟨z, x, p, (nodeD d p).len + rate⟩ else nodeD d j := fun j ↦ by
    rw [nodeD_extendD, nodeD_markEdge]
  have hb : ∀ i < n + 1, pathBytesD (extendD (markEdge d x z) n x z p) i [] =
      if i < n then pathBytesD d i [] else pathBytesD d p [] ++ blockBytes (nodeD d p).out x := by
    intro i hi
    have hb' := pathBytesD_of_nodeD (nodeD_markEdge d x z)
    by_cases hin : i < n
    · rw [ite_eq_left hin, pathBytesD_extendD_lt _ _ _ _ hin, hb']
    · rw [ite_eq_right hin, show i = n by omega, pathBytesD_extendD _ _ _ hp, hb', nodeD_markEdge]
  have hin : ∀ k, (extendD (markEdge d x z) n x z p).get (tagKey tagIn k) =
      (markEdge d x z).get (tagKey tagIn k) :=
    get_extendD_of_ne _ _ _ _ _ (by native_decide) (by native_decide) (by native_decide)
  have hpn : p ≠ n := by omega
  have hraw : ∀ i, (extendD (markEdge d x z) n x z p).get (nodeKey i 1) =
      if i = n then packState x else d.get (nodeKey i 1) := fun i ↦ by
    have hk : (markEdge d x z).get (nodeKey i 1) = d.get (nodeKey i 1) := by
      rw [nodeKey, get_markEdge _ _ _ (by native_decide)]
      simp
    unfold extendD writeNode
    have hc : ∀ (D : Dict) (k v : ℕ), (D.set (tagKey tagCap k) v).get (nodeKey i 1) =
        D.get (nodeKey i 1) := fun D k v ↦
      get_set_ne_tag D (t := tagCap) (t' := tagNode) (by native_decide) (by native_decide) (by native_decide) _ _ _
    rw [hc, get_nodeKey_set, get_nodeKey_set, get_nodeKey_set, get_nodeKey_set, hk]
    by_cases hi : i = n
    · subst hi
      simp
    · have e : ∀ f < 4, ¬4 * i + 1 = 4 * n + f := fun f hf ↦ by omega
      simp only [hi, ↓reduceIte, e 3 (by omega), e 2 (by omega), e 1 (by omega), e 0 (by omega)]
  have hold : ∀ i, 0 < i → i < n → (nodeD d i).inp ≠ x := fun i h0 hi he ↦
    (hw.node i h0 hi).2.2 (he ▸ hx)
  refine ⟨fun i h0 hi ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_, fun i hi j hj he ↦ ?_,
    fun i h0 hi j h0' hj he ↦ ?_, fun i h0 hi ↦ ?_⟩
  · rw [hin]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨h1, h2, h3⟩ := hw.node i h0 hi
      have : (nodeD d i).parent ≠ n := by omega
      simp only [hnd, Nat.ne_of_lt hi, this, ↓reduceIte]
      exact ⟨h1, h2, markEdge_ne_zero x z h3⟩
    · simp only [hnd, hpn, ↓reduceIte]
      refine ⟨hp, hpc.symm, ?_⟩
      rw [get_markEdge _ _ _ (by native_decide)]
      simp
  · rw [hb i hi, hnd]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [Nat.ne_of_lt hi, hi, ↓reduceIte]
      exact hw.len i hi
    · simp only [Nat.lt_irrefl, ↓reduceIte, List.length_append, length_blockBytes, hw.len p hp]
  · rw [get_extendD _ _ _ _ _ (by native_decide) (by native_decide)] at hk ⊢
    by_cases hk' : k = capKey z
    · simp [hk', hnd]
    · simp only [hk', and_false, ↓reduceIte, get_markEdge_cap] at hk ⊢
      obtain ⟨h1, h2⟩ := hw.cap k hk
      simp only [hnd, Nat.ne_of_lt h1, ↓reduceIte]
      exact ⟨by omega, h2⟩
  · rw [hb i hi, hb j hj] at he
    have hf := hw.fresh hx hp hpc
    by_cases hi' : i < n <;> by_cases hj' : j < n <;> simp only [hi', hj', ↓reduceIte] at he
    · exact hw.inj i hi' j hj' he
    · exact absurd he (hf i hi')
    · exact absurd he.symm (hf j hj')
    · omega
  · simp only [hnd] at he
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · simp only [Nat.ne_of_lt hi, Nat.ne_of_lt hj, ↓reduceIte] at he
      exact hw.inp i h0 hi j h0' hj he
    · simp only [Nat.ne_of_lt hi, ↓reduceIte] at he
      exact absurd he (hold i h0 hi)
    · simp only [Nat.ne_of_lt hj, ↓reduceIte] at he
      exact absurd he.symm (hold j h0' hj)
    · rfl
  · rw [hraw, hnd]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [Nat.ne_of_lt hi, ↓reduceIte]
      exact hw.packed i h0 hi
    · simp

theorem WF.step {d : Dict} {n : ℕ} (hw : WF d n)
    (q : PermutationQuery KeccakState × KeccakState) :
    WF (replayStepD d n q).1 (replayStepD d n q).2 := by
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    simp only [replayStepD]
    split
    · exact hw.mark z y
    · exact hw
  | forward x =>
    simp only [replayStepD]
    by_cases hx : d.get (tagKey tagIn (packState x)) = 0
    · by_cases hc : d.get (tagKey tagCap (capKey x)) = 0
      · simp only [hx, hc, ↓reduceIte]
        exact hw.mark x z
      · simp only [hx, hc, ↓reduceIte]
        exact hw.extend hx z hc
    · simp only [hx, ↓reduceIte]
      exact hw

theorem view_extendD (d : Dict) {n : ℕ} (x y : KeccakState) (p B : ℕ) {i : ℕ} (h : i < n) :
    view (extendD d n x y p) B i = view d B i := by
  rw [view, view, nodeD_extendD, ite_eq_right (by omega), pathBytesD_extendD_lt _ _ _ _ h]

theorem views_extendD (d : Dict) (n : ℕ) (x y : KeccakState) (p B : ℕ) :
    views (extendD d n x y p) (n + 1) B = view (extendD d n x y p) B n :: views d n B := by
  rw [views, views, List.range_succ, List.reverse_append, List.map_append]
  refine congrArg _ (List.map_congr_left fun i hi ↦ view_extendD _ _ _ _ _ ?_)
  simpa using hi

theorem view_markEdge (d : Dict) (x y : KeccakState) (B : ℕ) :
    view (markEdge d x y) B = view d B := by
  funext i
  rw [view, view, nodeD_markEdge, pathBytesD_of_nodeD (nodeD_markEdge d x y)]

theorem capView_markEdge (d : Dict) (x y : KeccakState) (B : ℕ) :
    capView (markEdge d x y) B = capView d B := by
  funext s
  simp only [capView, get_markEdge_cap, view_markEdge]

/-- Marking an edge `(x, y)` simulates inserting it. -/
theorem Sim.mark {B : ℕ} {τ : ReplayFast} {d : Dict} {n : ℕ} (hs : Sim B τ d n)
    (x y : KeccakState) :
    Sim B ⟨τ.fwd.insert x.toList (), τ.inv.insert y.toList (), τ.caps, τ.paths⟩
      (markEdge d x y) n :=
  ⟨fun w ↦ by rw [contains_insert_toList, hs.fwd, (markEdge_marks d x y w).1],
    fun w ↦ by rw [contains_insert_toList, hs.inv, (markEdge_marks d x y w).2],
    fun s ↦ by rw [hs.caps, capView_markEdge],
    by simp only [hs.paths, views, view_markEdge]⟩

theorem Sim.step {B : ℕ} {τ : ReplayFast} {d : Dict} {n : ℕ} (hs : Sim B τ d n) (hw : WF d n)
    (q : PermutationQuery KeccakState × KeccakState) :
    Sim B (τ.step B q) (replayStepD d n q).1 (replayStepD d n q).2 := by
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    by_cases hy : d.get (tagKey tagOut (packState y)) = 0
    · have hτ : τ.inv.contains y.toList = false := by rw [hs.inv]; simp [hy]
      simp only [ReplayFast.step, hτ, replayStepD, hy, ↓reduceIte, Bool.false_eq_true]
      exact hs.mark z y
    · have hτ : τ.inv.contains y.toList = true := by rw [hs.inv]; simp [hy]
      simp only [ReplayFast.step, hτ, replayStepD, hy, ↓reduceIte]
      exact hs
  | forward x =>
    by_cases hx : d.get (tagKey tagIn (packState x)) = 0
    · have hτ : τ.fwd.contains x.toList = false := by rw [hs.fwd]; simp [hx]
      have hc := hs.caps x
      by_cases hc0 : d.get (tagKey tagCap (capKey x)) = 0
      · have hn : τ.caps.get? (x.toList.drop 17) = none := by rw [hc, capView]; simp [hc0]
        simp only [ReplayFast.step, hτ, replayStepD, hx, hc0, hn, ↓reduceIte, Bool.false_eq_true]
        exact hs.mark x z
      · obtain ⟨hp, -⟩ := hw.cap _ hc0
        have hv : τ.caps.get? (x.toList.drop 17) =
            some (view d B (d.get (tagKey tagCap (capKey x)) - 1)) := by
          rw [hc, capView]; simp [hc0]
        simp only [ReplayFast.step, hτ, replayStepD, hx, hc0, hv, ↓reduceIte, Bool.false_eq_true]
        generalize d.get (tagKey tagCap (capKey x)) - 1 = p at hp ⊢
        have hm := hs.mark x z
        have hN : view (extendD (markEdge d x z) n x z p) B n =
            (z, (view d B p).2.bind fun bs ↦ cut B (bs ++ blockBytes (view d B p).1 x)) := by
          rw [view, view, nodeD_extendD, ite_eq_left rfl, cut_append_bind,
            pathBytesD_extendD _ _ _ hp,
            pathBytesD_of_nodeD (nodeD_markEdge d x z), nodeD_markEdge]
        refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun s ↦ ?_, ?_⟩
        · rw [get_extendD_of_ne _ _ _ _ _ (by native_decide) (by native_decide) (by native_decide)]
          exact hm.fwd w
        · rw [get_extendD_of_ne _ _ _ _ _ (by native_decide) (by native_decide) (by native_decide)]
          exact hm.inv w
        · rw [SortedMap.get?_insert, hs.caps s]
          unfold capView
          rw [get_extendD _ _ _ _ _ (by native_decide) (by native_decide), get_markEdge_cap]
          by_cases hzs : z.toList.drop 17 = s.toList.drop 17
          · have hk : capKey s = capKey z := capKey_inj.mpr hzs.symm
            simp only [hzs, ↓reduceIte, hk, and_self, Nat.add_one_ne_zero, Nat.add_sub_cancel, hN]
          · have hk : ¬capKey s = capKey z := fun h ↦ hzs (capKey_inj.mp h).symm
            simp only [hzs, ↓reduceIte, hk, and_false]
            by_cases h0 : d.get (tagKey tagCap (capKey s)) = 0
            · simp only [h0, ↓reduceIte]
            · simp only [h0, ↓reduceIte, view_extendD _ _ _ _ _ (hw.cap _ h0).1, view_markEdge]
        · rw [views_extendD, hN, hm.paths]
    · have hτ : τ.fwd.contains x.toList = true := by rw [hs.fwd]; simp [hx]
      simp only [ReplayFast.step, hτ, replayStepD, hx, ↓reduceIte]
      exact hs

theorem nodeD_replayInitD {d : Dict} (h : Fresh d tagNode) (j : ℕ) :
    nodeD (replayInitD d).1 j = Node.root := by
  rw [replayInitD, nodeD_set (by native_decide) (by native_decide), nodeD_fresh h]

theorem get_replayInitD_cap {d : Dict} (h : Fresh d tagCap) (k : ℕ) :
    (replayInitD d).1.get (tagKey tagCap k) = if k = capKey Node.root.out then 1 else 0 := by
  rw [replayInitD, get_set_tagKey _ (by native_decide) (by native_decide), h k]
  simp

theorem Sim.init (B : ℕ) {d : Dict} (hf : ∀ t ∈ replayTags, Fresh d t) :
    Sim B ReplayFast.init (replayInitD d).1 (replayInitD d).2 := by
  have hn := nodeD_replayInitD (hf tagNode (by simp))
  have h1 : (replayInitD d).2 = 1 := rfl
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun s ↦ ?_, ?_⟩
  · rw [replayInitD, get_set_ne_tag _ (by native_decide) (by native_decide) (by native_decide), hf tagIn (by simp)]
    rfl
  · rw [replayInitD, get_set_ne_tag _ (by native_decide) (by native_decide) (by native_decide), hf tagOut (by simp)]
    rfl
  · simp only [ReplayFast.init, SortedMap.get?_insert, SortedMap.get?_empty, capView,
      get_replayInitD_cap (hf tagCap (by simp))]
    by_cases hk : capKey s = capKey Node.root.out
    · have h := (capKey_inj.mp hk).symm
      simp only [Node.root] at h
      simp at h
      simp [h, hk, view, hn, pathBytesD_zero, cut, Node.root]
    · have h : ¬Node.root.out.toList.drop 17 = s.toList.drop 17 :=
        fun h ↦ hk (capKey_inj.mpr h.symm)
      simp only [Node.root] at h
      simp at h
      simp [h, hk]
  · simp [ReplayFast.init, views, view, h1, hn, pathBytesD_zero, cut, Node.root]

theorem WF.init {d : Dict} (hf : ∀ t ∈ replayTags, Fresh d t) :
    WF (replayInitD d).1 (replayInitD d).2 := by
  have hn := nodeD_replayInitD (hf tagNode (by simp))
  have h1 : (replayInitD d).2 = 1 := rfl
  refine ⟨fun i h0 hi ↦ by omega, fun i hi ↦ ?_, fun k hk ↦ ?_, fun i hi j hj _ ↦ by omega,
    fun i h0 hi ↦ by omega, fun i h0 hi ↦ by omega⟩
  · obtain rfl : i = 0 := by omega
    rw [hn, pathBytesD_zero]
    rfl
  · rw [get_replayInitD_cap (hf tagCap (by simp))] at hk ⊢
    by_cases h : k = capKey Node.root.out
    · simp [h, hn, h1]
    · simp [h] at hk

theorem keeps_replayStepD (d : Dict) (n : ℕ) (q : PermutationQuery KeccakState × KeccakState) :
    Keeps replayTags d (replayStepD d n q).1 := by
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    simp only [replayStepD]
    split
    · exact keeps_markEdge d z y
    · exact Keeps.refl _ _
  | forward x =>
    simp only [replayStepD]
    split
    · split
      · exact keeps_markEdge d x z
      · exact (keeps_markEdge d x z).trans (keeps_extendD _ _ _ _ _)
    · exact Keeps.refl _ _

end

end LeanVM.Extraction.AS.Direct
