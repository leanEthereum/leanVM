module

public import LeanVM.Protocol.Extraction.AS.Fast.Keys
public import LeanVM.Protocol.Extraction.Fast.Replay
import LeanVM.Protocol.KeccakHash

/-!
# The transcript's replay, in the dictionary

`ReplayFast` (`Fast/Replay.lean`) on the dictionary: the edges' inputs and outputs marked in tables
`tagIn` and `tagOut` (packed states), the newest path of each capacity in table `tagCap` (its
index plus one), and a path a node of an array (`Node`): its state, the query's input that ended
it, the path it extends and its length. A path's bytes are read back along its parents
(`pathBytes`), never copied, and its length is kept, so its cut is a length test.

* `Sim`: the replay simulates `ReplayFast` (the same edges, the same paths with their bytes `cut`,
  the same newest path per capacity), preserved by a step (`Sim.step`) under the invariant `WF`
  (`WF.step`): every path but the root extends an earlier one by one block.
* **`replayD_sim`**: the replay of a transcript simulates `ReplayFast`'s, from `replayInit` on a
  dictionary whose three tables are empty (`Sim.init`, `WF.init`), and keeps the other tables
  (`keeps_replayD`).
* `WF.inj`: distinct paths absorbed distinct bytes, since a path is extended by a given block at
  most once (its query's input is then marked).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction.Fast Common

@[expose] public section

/-! ## Blocks -/

theorem length_flatMap_range {α : Type} {f : ℕ → List α} {k : ℕ} (hf : ∀ i, (f i).length = k) :
    ∀ n, ((List.range n).flatMap f).length = n * k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range hf n,
      List.flatMap_singleton, hf, Nat.succ_mul]

theorem flatMap_range_inj {α : Type} {f g : ℕ → List α} {k : ℕ} (hf : ∀ i, (f i).length = k)
    (hg : ∀ i, (g i).length = k) :
    ∀ n, (List.range n).flatMap f = (List.range n).flatMap g → ∀ i < n, f i = g i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h
      (by rw [length_flatMap_range hf, length_flatMap_range hg])
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact flatMap_range_inj hf hg n h₁ i hi
    · exact h₂

theorem length_blockBytes (s x : KeccakState) : (blockBytes s x).length = rate :=
  length_flatMap_range (fun _ ↦ wordBytes_length _) 17

theorem lane_eq_getElem (a : KeccakState) {i : ℕ} (hi : i < 25) : Keccak.lane a i = a[i] := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]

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
    rw [lane_eq_getElem _ (by omega), lane_eq_getElem _ (by omega)] at h'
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

/-- Path `i`, the root past the end. -/
def nodeAt (ns : Array Node) (i : ℕ) : Node := ns[i]?.getD .root

/-- The bytes path `i` absorbed, then `acc`: its parent's, then the block from the parent's state
to its query's input. A path extends an earlier one; one that does not is the root. -/
def pathBytes (ns : Array Node) (i : ℕ) (acc : Bytes) : Bytes :=
  if (nodeAt ns i).parent < i then
    pathBytes ns (nodeAt ns i).parent
      (blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp ++ acc)
  else acc
termination_by i

theorem pathBytes_eq (ns : Array Node) (i : ℕ) (acc : Bytes) :
    pathBytes ns i acc = if (nodeAt ns i).parent < i then
      pathBytes ns (nodeAt ns i).parent
        (blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp ++ acc)
    else acc := by
  rw [pathBytes]

theorem pathBytes_acc (ns : Array Node) (i : ℕ) (acc : Bytes) :
    pathBytes ns i acc = pathBytes ns i [] ++ acc := by
  induction i using Nat.strong_induction_on generalizing acc with
  | _ i ih =>
    rw [pathBytes_eq ns i acc, pathBytes_eq ns i []]
    split
    · rename_i h
      rw [ih _ h, ih _ h (_ ++ []), List.append_nil, List.append_assoc]
    · rfl

theorem pathBytes_of_lt {ns : Array Node} {i : ℕ} (h : (nodeAt ns i).parent < i) :
    pathBytes ns i [] = pathBytes ns (nodeAt ns i).parent [] ++
      blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp := by
  rw [pathBytes_eq, ite_eq_left_of_eq_true _ _ (eq_true h), pathBytes_acc, List.append_nil]

theorem pathBytes_of_not_lt {ns : Array Node} {i : ℕ} (h : ¬(nodeAt ns i).parent < i)
    (acc : Bytes) : pathBytes ns i acc = acc := by
  rw [pathBytes_eq, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem pathBytes_zero (ns : Array Node) (acc : Bytes) : pathBytes ns 0 acc = acc :=
  pathBytes_of_not_lt (Nat.not_lt_zero _) acc

theorem length_pathBytes_mod (ns : Array Node) (i : ℕ) : (pathBytes ns i []).length % rate = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : (nodeAt ns i).parent < i
    · rw [pathBytes_of_lt h, List.length_append, length_blockBytes, Nat.add_mod_right]
      exact ih _ h
    · rw [pathBytes_of_not_lt h]
      rfl

theorem nodeAt_push_lt (ns : Array Node) (n : Node) {i : ℕ} (h : i < ns.size) :
    nodeAt (ns.push n) i = nodeAt ns i := by
  simp [nodeAt, Array.getElem?_push, Nat.ne_of_lt h]

theorem nodeAt_push_size (ns : Array Node) (n : Node) : nodeAt (ns.push n) ns.size = n := by
  simp [nodeAt]

theorem pathBytes_push (ns : Array Node) (n : Node) :
    ∀ i < ns.size, ∀ acc, pathBytes (ns.push n) i acc = pathBytes ns i acc := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi acc
    rw [pathBytes_eq (ns.push n) i acc, pathBytes_eq ns i acc, nodeAt_push_lt ns n hi]
    split
    · rename_i h
      rw [nodeAt_push_lt ns n (by omega), ih _ h (by omega)]
    · rfl

theorem pathBytes_push_size (ns : Array Node) {N : Node} (h : N.parent < ns.size) :
    pathBytes (ns.push N) ns.size [] =
      pathBytes ns N.parent [] ++ blockBytes (nodeAt ns N.parent).out N.inp := by
  rw [pathBytes_of_lt (by rw [nodeAt_push_size]; exact h), nodeAt_push_size,
    pathBytes_push _ _ _ h, nodeAt_push_lt _ _ h]

/-! ## The replay -/

/-- `ReplayFast.step`, on the dictionary and the paths' array. -/
def replayStep (d : Dict) (ns : Array Node) :
    PermutationQuery KeccakState × KeccakState → Dict × Array Node
  | (.forward x, y) =>
    if d.get (tagKey tagIn (packState x)) = 0 then
      let c := d.get (tagKey tagCap (capKey x))
      let d := (d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1
      if c = 0 then (d, ns)
      else
        (d.set (tagKey tagCap (capKey y)) (ns.size + 1),
          ns.push ⟨y, x, c - 1, (nodeAt ns (c - 1)).len + rate⟩)
    else (d, ns)
  | (.inverse y, x) =>
    if d.get (tagKey tagOut (packState y)) = 0 then
      ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1, ns)
    else (d, ns)

/-- The replay's start: the root, the newest path of its capacity. -/
def replayInit (d : Dict) : Dict × Array Node :=
  (d.set (tagKey tagCap (capKey Node.root.out)) 1, #[Node.root])

/-- **The replay of a transcript**, oldest query first. -/
def replayD : List (PermutationQuery KeccakState × KeccakState) → Dict → Array Node →
    Dict × Array Node
  | [], d, ns => (d, ns)
  | q :: qs, d, ns =>
    match replayStep d ns q with
    | (d, ns) => replayD qs d ns

/-! ## The simulation -/

/-- Path `i` as `ReplayFast` keeps it: its state, its bytes cut at `B`. -/
def view (ns : Array Node) (B i : ℕ) : KeccakState × Option Bytes :=
  ((nodeAt ns i).out, cut B (pathBytes ns i []))

/-- The newest path of `s`'s capacity, as `ReplayFast` keeps it. -/
def capView (d : Dict) (ns : Array Node) (B : ℕ) (s : KeccakState) :
    Option (KeccakState × Option Bytes) :=
  let c := d.get (tagKey tagCap (capKey s))
  if c = 0 then none else some (view ns B (c - 1))

/-- The paths, newest first, as `ReplayFast` keeps them. -/
def views (ns : Array Node) (B : ℕ) : List (KeccakState × Option Bytes) :=
  (List.range ns.size).reverse.map (view ns B)

/-- The dictionary and the paths simulate `τ`, the bytes cut at `B`. -/
structure Sim (B : ℕ) (τ : ReplayFast) (d : Dict) (ns : Array Node) : Prop where
  fwd : ∀ x : KeccakState, τ.fwd.contains x.toList = (d.get (tagKey tagIn (packState x)) != 0)
  inv : ∀ y : KeccakState, τ.inv.contains y.toList = (d.get (tagKey tagOut (packState y)) != 0)
  caps : ∀ s : KeccakState, τ.caps.get? (s.toList.drop 17) = capView d ns B s
  paths : τ.paths = views ns B

/-- The replay's invariant: every path but the root extends an earlier path by the block to a
marked input of its capacity, a path's length is its bytes', the capacity table names paths of
that capacity, and distinct paths absorbed distinct bytes. -/
structure WF (d : Dict) (ns : Array Node) : Prop where
  node : ∀ i, 0 < i → i < ns.size → (nodeAt ns i).parent < i ∧
    capKey (nodeAt ns i).inp = capKey (nodeAt ns (nodeAt ns i).parent).out ∧
    d.get (tagKey tagIn (packState (nodeAt ns i).inp)) ≠ 0
  len : ∀ i < ns.size, (nodeAt ns i).len = (pathBytes ns i []).length
  cap : ∀ k, d.get (tagKey tagCap k) ≠ 0 → d.get (tagKey tagCap k) - 1 < ns.size ∧
    capKey (nodeAt ns (d.get (tagKey tagCap k) - 1)).out = k
  inj : ∀ i < ns.size, ∀ j < ns.size, pathBytes ns i [] = pathBytes ns j [] → i = j

/-- The gets after marking an edge `(x, y)`. -/
theorem get_mark (d : Dict) (x y : KeccakState) (t k : ℕ) (ht : t < 256) :
    ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1).get
        (tagKey t k) =
      if t = tagOut ∧ k = packState y then 1
      else if t = tagIn ∧ k = packState x then 1 else d.get (tagKey t k) := by
  rw [get_set_tagKey _ (by decide) ht, get_set_tagKey _ (by decide) ht]

/-- Marking keeps every mark. -/
theorem mark_ne_zero {d : Dict} {x y : KeccakState} {k : ℕ} (h : d.get (tagKey tagIn k) ≠ 0) :
    ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1).get
      (tagKey tagIn k) ≠ 0 := by
  rw [get_mark _ _ _ _ _ (by decide)]
  split_ifs <;> simp_all

theorem WF.step {d : Dict} {ns : Array Node} (hw : WF d ns)
    (q : PermutationQuery KeccakState × KeccakState) :
    WF (replayStep d ns q).1 (replayStep d ns q).2 := by
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    simp only [replayStep]
    split
    · refine ⟨fun i h0 hi ↦ ?_, hw.len, fun k hk ↦ ?_, hw.inj⟩
      · obtain ⟨h1, h2, h3⟩ := hw.node i h0 hi
        exact ⟨h1, h2, mark_ne_zero h3⟩
      · rw [get_mark _ _ _ _ _ (by decide)] at hk ⊢
        simp only [show tagCap ≠ tagOut by decide, show tagCap ≠ tagIn by decide, false_and,
          ↓reduceIte] at hk ⊢
        exact hw.cap k hk
    · exact hw
  | forward x =>
    simp only [replayStep]
    split
    · rename_i hx
      have hcap : ∀ k, ((d.set (tagKey tagIn (packState x)) 1).set
          (tagKey tagOut (packState z)) 1).get (tagKey tagCap k) = d.get (tagKey tagCap k) := by
        intro k
        rw [get_mark _ _ _ _ _ (by decide)]
        simp only [show tagCap ≠ tagOut by decide, show tagCap ≠ tagIn by decide, false_and,
          ↓reduceIte]
      split
      · refine ⟨fun i h0 hi ↦ ?_, hw.len, fun k hk ↦ ?_, hw.inj⟩
        · obtain ⟨h1, h2, h3⟩ := hw.node i h0 hi
          exact ⟨h1, h2, mark_ne_zero h3⟩
        · rw [hcap] at hk ⊢
          exact hw.cap k hk
      · rename_i hc
        obtain ⟨hp, hpc⟩ := hw.cap _ hc
        generalize d.get (tagKey tagCap (capKey x)) - 1 = p at hp hpc ⊢
        set N : Node := ⟨z, x, p, (nodeAt ns p).len + rate⟩
        have hbN : pathBytes (ns.push N) ns.size [] =
            pathBytes ns p [] ++ blockBytes (nodeAt ns p).out x :=
          pathBytes_push_size ns (N := N) hp
        have hb : ∀ i < ns.size + 1, pathBytes (ns.push N) i [] =
            if i < ns.size then pathBytes ns i [] else
              pathBytes ns p [] ++ blockBytes (nodeAt ns p).out x := by
          intro i hi
          split
          · exact pathBytes_push _ _ _ ‹_› _
          · rw [show i = ns.size by omega, hbN]
        have hfresh : ∀ j < ns.size, pathBytes ns j [] ≠
            pathBytes ns p [] ++ blockBytes (nodeAt ns p).out x := by
          intro j hj he
          rcases Nat.eq_zero_or_pos j with rfl | h0
          · rw [pathBytes_zero] at he
            have := congrArg List.length he
            rw [List.length_append, length_blockBytes, List.length_nil] at this
            exact absurd this (by simp [rate])
          · obtain ⟨h1, h2, h3⟩ := hw.node j h0 hj
            rw [pathBytes_of_lt h1] at he
            obtain ⟨he₁, he₂⟩ := List.append_inj he (by
              have := congrArg List.length he
              simp only [List.length_append, length_blockBytes] at this
              omega)
            have hpj := hw.inj _ (by omega) _ hp he₁
            rw [hpj] at he₂ h2
            have hc' : capKey (nodeAt ns j).inp = capKey x := by rw [h2, hpc]
            have hxx := eq_of_blockBytes he₂ hc'
            rw [hxx] at h3
            exact h3 hx
        refine ⟨fun i h0 hi ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_, fun i hi j hj he ↦ ?_⟩
        · rw [Array.size_push] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · obtain ⟨h1, h2, h3⟩ := hw.node i h0 hi
            rw [nodeAt_push_lt _ _ hi, nodeAt_push_lt _ _ (by omega)]
            refine ⟨h1, h2, ?_⟩
            rw [get_set_tagKey _ (by decide) (by decide)]
            simp only [show tagIn ≠ tagCap by decide, false_and, ↓reduceIte]
            exact mark_ne_zero h3
          · rw [nodeAt_push_size, show N.parent = p from rfl, show N.inp = x from rfl,
              nodeAt_push_lt _ _ hp]
            refine ⟨hp, hpc.symm, ?_⟩
            rw [get_set_tagKey _ (by decide) (by decide), get_mark _ _ _ _ _ (by decide)]
            simp
        · rw [Array.size_push] at hi
          rw [hb i hi]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [nodeAt_push_lt _ _ hi, ite_eq_left_of_eq_true _ _ (eq_true hi)]
            exact hw.len i hi
          · rw [nodeAt_push_size, ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _)),
              List.length_append, length_blockBytes, ← hw.len p hp]
        · rw [get_set_tagKey _ (by decide) (by decide)] at hk ⊢
          by_cases hk' : k = capKey z
          · subst hk'
            simp only [and_self, ↓reduceIte, Nat.add_sub_cancel, Array.size_push,
              nodeAt_push_size]
            exact ⟨Nat.lt_succ_self _, rfl⟩
          · simp only [hk', and_false, ↓reduceIte] at hk ⊢
            rw [hcap] at hk ⊢
            obtain ⟨h1, h2⟩ := hw.cap k hk
            rw [Array.size_push, nodeAt_push_lt _ _ h1]
            exact ⟨by omega, h2⟩
        · rw [Array.size_push] at hi hj
          rw [hb i hi, hb j hj] at he
          by_cases hi' : i < ns.size <;> by_cases hj' : j < ns.size <;>
            simp only [hi', hj', ↓reduceIte] at he
          · exact hw.inj i hi' j hj' he
          · exact absurd he (hfresh i hi')
          · exact absurd he.symm (hfresh j hj')
          · omega
    · exact hw

theorem contains_insert_toList (m : SortedMap (List UInt64) Unit) (a b : KeccakState) :
    (m.insert a.toList ()).contains b.toList = (decide (a = b) || m.contains b.toList) := by
  rw [SortedMap.contains_insert]
  congr 1
  simp [Vector.toList_inj]

theorem view_push {ns : Array Node} (N : Node) (B : ℕ) {i : ℕ} (h : i < ns.size) :
    view (ns.push N) B i = view ns B i := by
  rw [view, view, nodeAt_push_lt _ _ h, pathBytes_push _ _ _ h]

theorem views_push {ns : Array Node} (N : Node) (B : ℕ) :
    views (ns.push N) B = view (ns.push N) B ns.size :: views ns B := by
  rw [views, views, Array.size_push, List.range_succ, List.reverse_append, List.map_append]
  refine congrArg _ (List.map_congr_left fun i hi ↦ view_push N B ?_)
  simpa using hi

theorem capView_mark (d : Dict) (ns : Array Node) (B : ℕ) (x y s : KeccakState) :
    capView ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1) ns B s =
      capView d ns B s := by
  simp only [capView, get_mark _ _ _ _ _ (by decide : tagCap < 256)]
  simp

theorem mark_in (d : Dict) (x y w : KeccakState) :
    (((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1).get
        (tagKey tagIn (packState w)) != 0) =
      (decide (x = w) || (d.get (tagKey tagIn (packState w)) != 0)) := by
  rw [get_mark _ _ _ _ _ (by decide)]
  by_cases h : x = w
  · subst h
    simp
  · simp [packState_inj, Ne.symm h, h]

theorem mark_out (d : Dict) (x y w : KeccakState) :
    (((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1).get
        (tagKey tagOut (packState w)) != 0) =
      (decide (y = w) || (d.get (tagKey tagOut (packState w)) != 0)) := by
  rw [get_mark _ _ _ _ _ (by decide)]
  by_cases h : y = w
  · subst h
    simp
  · simp [packState_inj, Ne.symm h, h]

/-- Marking an edge `(x, y)` simulates inserting it. -/
theorem Sim.mark {B : ℕ} {τ : ReplayFast} {d : Dict} {ns : Array Node} (hs : Sim B τ d ns)
    (x y : KeccakState) :
    Sim B ⟨τ.fwd.insert x.toList (), τ.inv.insert y.toList (), τ.caps, τ.paths⟩
      ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1) ns :=
  ⟨fun w ↦ by rw [contains_insert_toList, hs.fwd, mark_in],
    fun w ↦ by rw [contains_insert_toList, hs.inv, mark_out],
    fun s ↦ by rw [hs.caps, capView_mark], hs.paths⟩

theorem Sim.step {B : ℕ} {τ : ReplayFast} {d : Dict} {ns : Array Node} (hs : Sim B τ d ns)
    (hw : WF d ns) (q : PermutationQuery KeccakState × KeccakState) :
    Sim B (τ.step B q) (replayStep d ns q).1 (replayStep d ns q).2 := by
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    by_cases hy : d.get (tagKey tagOut (packState y)) = 0
    · have hτ : τ.inv.contains y.toList = false := by rw [hs.inv]; simp [hy]
      simp only [ReplayFast.step, hτ, replayStep, hy, ↓reduceIte, Bool.false_eq_true]
      exact hs.mark z y
    · have hτ : τ.inv.contains y.toList = true := by rw [hs.inv]; simp [hy]
      simp only [ReplayFast.step, hτ, replayStep, hy, ↓reduceIte]
      exact hs
  | forward x =>
    by_cases hx : d.get (tagKey tagIn (packState x)) = 0
    · have hτ : τ.fwd.contains x.toList = false := by rw [hs.fwd]; simp [hx]
      have hc := hs.caps x
      by_cases hc0 : d.get (tagKey tagCap (capKey x)) = 0
      · have hn : τ.caps.get? (x.toList.drop 17) = none := by rw [hc, capView]; simp [hc0]
        simp only [ReplayFast.step, hτ, replayStep, hx, hc0, hn, ↓reduceIte, Bool.false_eq_true]
        exact hs.mark x z
      · obtain ⟨hp, hpc⟩ := hw.cap _ hc0
        have hv : τ.caps.get? (x.toList.drop 17) =
            some (view ns B (d.get (tagKey tagCap (capKey x)) - 1)) := by
          rw [hc, capView]; simp [hc0]
        simp only [ReplayFast.step, hτ, replayStep, hx, hc0, hv, ↓reduceIte, Bool.false_eq_true]
        generalize d.get (tagKey tagCap (capKey x)) - 1 = p at hp hpc ⊢
        have hm := hs.mark x z
        have hN : view (ns.push ⟨z, x, p, (nodeAt ns p).len + rate⟩) B ns.size =
            (z, (view ns B p).2.bind fun bs ↦ cut B (bs ++ blockBytes (view ns B p).1 x)) := by
          rw [view, view, nodeAt_push_size, cut_append_bind,
            pathBytes_push_size ns (N := ⟨z, x, p, _⟩) hp]
        refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun s ↦ ?_, ?_⟩
        · rw [get_set_ne_tag _ (t := tagCap) (t' := tagIn) (by decide) (by decide) (by decide)]
          exact hm.fwd w
        · rw [get_set_ne_tag _ (t := tagCap) (t' := tagOut) (by decide) (by decide) (by decide)]
          exact hm.inv w
        · have hcs : (((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState z))
              1).set (tagKey tagCap (capKey z)) (ns.size + 1)).get (tagKey tagCap (capKey s)) =
              if capKey s = capKey z then ns.size + 1 else d.get (tagKey tagCap (capKey s)) := by
            rw [get_set_tagKey _ (by decide) (by decide), get_mark _ _ _ _ _ (by decide)]
            simp
          rw [SortedMap.get?_insert, hs.caps s]
          unfold capView
          rw [hcs]
          by_cases hzs : z.toList.drop 17 = s.toList.drop 17
          · have hk : capKey s = capKey z := capKey_inj.mpr hzs.symm
            simp only [hzs, ↓reduceIte, hk, Nat.add_one_ne_zero, Nat.add_sub_cancel, hN]
          · have hk : ¬capKey s = capKey z := fun h ↦ hzs (capKey_inj.mp h).symm
            simp only [hzs, ↓reduceIte, hk]
            split
            · rfl
            · rw [view_push _ _ (hw.cap _ ‹_›).1]
        · rw [views_push, hN, hm.paths]
    · have hτ : τ.fwd.contains x.toList = true := by rw [hs.fwd]; simp [hx]
      simp only [ReplayFast.step, hτ, replayStep, hx, ↓reduceIte]
      exact hs

theorem Sim.init (B : ℕ) {d : Dict} (hi : Fresh d tagIn) (ho : Fresh d tagOut)
    (hc : Fresh d tagCap) : Sim B ReplayFast.init (replayInit d).1 (replayInit d).2 := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun s ↦ ?_, ?_⟩
  · rw [replayInit, get_set_ne_tag _ (by decide) (by decide) (by decide), hi]
    rfl
  · rw [replayInit, get_set_ne_tag _ (by decide) (by decide) (by decide), ho]
    rfl
  · have hc' : ∀ k, d.get (tagKey tagCap k) = 0 := hc
    simp only [ReplayFast.init, SortedMap.get?_insert, SortedMap.get?_empty, replayInit,
      capView, get_set_tagKey _ (by decide : tagCap < 256) (by decide : tagCap < 256), hc',
      true_and]
    by_cases hk : capKey s = capKey Node.root.out
    · have h := (capKey_inj.mp hk).symm
      simp only [Node.root] at h
      simp at h
      simp [h, hk, view, nodeAt, pathBytes_zero, cut, Node.root]
    · have h : ¬Node.root.out.toList.drop 17 = s.toList.drop 17 :=
        fun h ↦ hk (capKey_inj.mpr h.symm)
      simp only [Node.root] at h
      simp at h
      simp [h, hk]
  · simp [ReplayFast.init, replayInit, views, view, nodeAt, pathBytes_zero, cut, Node.root]

theorem WF.init {d : Dict} (hc : Fresh d tagCap) : WF (replayInit d).1 (replayInit d).2 := by
  refine ⟨fun i h0 hi ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_, fun i hi j hj _ ↦ ?_⟩
  · simp only [replayInit, List.size_toArray, List.length_cons, List.length_nil] at hi
    omega
  · simp only [replayInit, List.size_toArray, List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    simp [replayInit, nodeAt, pathBytes_zero, Node.root]
  · have hc' : ∀ k, d.get (tagKey tagCap k) = 0 := hc
    simp only [replayInit, get_set_tagKey _ (by decide : tagCap < 256) (by decide : tagCap < 256),
      hc', true_and] at hk ⊢
    by_cases h : k = capKey Node.root.out
    · subst h
      simp [nodeAt]
    · simp [h] at hk
  · simp only [replayInit, List.size_toArray, List.length_cons, List.length_nil] at hi hj
    omega

theorem replayD_cons (q : PermutationQuery KeccakState × KeccakState)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict) (ns : Array Node) :
    replayD (q :: qs) d ns = replayD qs (replayStep d ns q).1 (replayStep d ns q).2 := rfl

/-- **The replay simulates `ReplayFast`'s**, keeping the invariant. -/
theorem replayD_sim {B : ℕ} (T : List (PermutationQuery KeccakState × KeccakState))
    {τ : ReplayFast} {d : Dict} {ns : Array Node} (hs : Sim B τ d ns) (hw : WF d ns) :
    Sim B (T.foldl (ReplayFast.step B) τ) (replayD T d ns).1 (replayD T d ns).2 ∧
      WF (replayD T d ns).1 (replayD T d ns).2 := by
  induction T generalizing τ d ns with
  | nil => exact ⟨hs, hw⟩
  | cons q T ih =>
    rw [List.foldl_cons, replayD_cons]
    exact ih (hs.step hw q) (hw.step q)

theorem keeps_replayStep (d : Dict) (ns : Array Node)
    (q : PermutationQuery KeccakState × KeccakState) :
    Keeps [tagIn, tagOut, tagCap] d (replayStep d ns q).1 := by
  have hm : ∀ x y : KeccakState, Keeps [tagIn, tagOut, tagCap] d
      ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1) :=
    fun x y ↦ (Keeps.set (by decide) (by simp) _ _ _).trans (Keeps.set (by decide) (by simp) _ _ _)
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    simp only [replayStep]
    split
    · exact hm z y
    · exact Keeps.refl _ _
  | forward x =>
    simp only [replayStep]
    split
    · split
      · exact hm x z
      · exact (hm x z).trans (Keeps.set (by decide) (by simp) _ _ _)
    · exact Keeps.refl _ _

theorem keeps_replayD (T : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (ns : Array Node) : Keeps [tagIn, tagOut, tagCap] d (replayD T d ns).1 := by
  induction T generalizing d ns with
  | nil => exact Keeps.refl _ _
  | cons q T ih =>
    rw [replayD_cons]
    exact (keeps_replayStep d ns q).trans (ih _ _)

end

end LeanVM.Extraction.AS.Direct
