module

public import LeanVM.Protocol.Extraction.AS.Fast.Preimage

/-!
# The replay's paths in the dictionary

`replayD` and `transcriptIndexD` (`Replay.lean`, `Preimage.lean`) keep the paths in an array that
grows by `push`. Here path `j`'s four fields live in table `tagNode` (`nodeKey j f`, the states
packed), the count is a number, and a path never written reads as the root (`nodeD`, from an empty
table). The array stays as the proofs' view: `Rel` says the dictionary agrees with the array
version's off `tagNode` and holds its paths, and every step keeps it (`Rel.replay`, `Rel.preIndex`),
so T5's theorems carry over:

* **`preimageInN_transcriptIndexN`**: from a dictionary whose tables `tagIn`, `tagOut`, `tagCap`,
  `tagPre`, `tagNode` are empty, `preimageInN` answers as `preimageIn (transcriptIndex T L)`; the
  other tables are kept (`keeps_transcriptIndexN`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction LeanVM.Extraction.Fast Common

@[expose] public section

/-- The replay's paths. -/
abbrev tagNode : ℕ := 5

/-! ## Paths as entries -/

/-- Field `f < 4` of path `j`: its state, its input, its parent, its length. -/
def nodeKey (j f : ℕ) : ℕ := tagKey tagNode (4 * j + f)

/-- Path `j`, read from table `tagNode`. -/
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

theorem get_nodeKey_set (d : Dict) (j f j' f' v : ℕ) :
    (d.set (nodeKey j f) v).get (nodeKey j' f') =
      if 4 * j' + f' = 4 * j + f then v else d.get (nodeKey j' f') := by
  rw [nodeKey, nodeKey, get_set_tagKey d (by decide) (by decide)]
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
  (((Keeps.set (by decide) List.mem_cons_self _ _ _).trans
    (Keeps.set (by decide) List.mem_cons_self _ _ _)).trans
    (Keeps.set (by decide) List.mem_cons_self _ _ _)).trans
    (Keeps.set (by decide) List.mem_cons_self _ _ _)

theorem Keeps.set_both {ts : List ℕ} {d d' : Dict} (h : Keeps ts d d') {t : ℕ} (ht : t < 256)
    (k v : ℕ) : Keeps ts (d.set (tagKey t k) v) (d'.set (tagKey t k) v) := fun t' ht' hn k' ↦ by
  rw [get_set_tagKey _ ht ht', get_set_tagKey _ ht ht']
  split
  · rfl
  · exact h t' ht' hn k'

theorem nodeAt_push (ns : Array Node) (N : Node) (j : ℕ) :
    nodeAt (ns.push N) j = if j = ns.size then N else nodeAt ns j := by
  rcases lt_trichotomy j ns.size with h | rfl | h
  · rw [nodeAt_push_lt _ _ h]
    simp [show j ≠ ns.size by omega]
  · simp [nodeAt_push_size]
  · simp [show j ≠ ns.size by omega, nodeAt,
      Array.getElem?_eq_none (by simp; omega : (ns.push N).size ≤ j),
      Array.getElem?_eq_none (by omega : ns.size ≤ j)]

/-! ## The replay -/

/-- `replayStep`, the paths in table `tagNode` and their count `n`. -/
def replayStepN (d : Dict) (n : ℕ) : PermutationQuery KeccakState × KeccakState → Dict × ℕ
  | (.forward x, y) =>
    if d.get (tagKey tagIn (packState x)) = 0 then
      let c := d.get (tagKey tagCap (capKey x))
      let d := (d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1
      if c = 0 then (d, n)
      else
        let len := d.get (nodeKey (c - 1) 3)
        (writeNode (d.set (tagKey tagCap (capKey y)) (n + 1)) n (packState y) (packState x) (c - 1)
          (len + rate), n + 1)
    else (d, n)
  | (.inverse y, x) =>
    if d.get (tagKey tagOut (packState y)) = 0 then
      ((d.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState y)) 1, n)
    else (d, n)

/-- The replay's start: the root, path `0`, read from the empty table. -/
def replayInitN (d : Dict) : Dict × ℕ :=
  (d.set (tagKey tagCap (capKey Node.root.out)) 1, 1)

/-- **The replay of a transcript**, the paths in the dictionary. -/
def replayN : List (PermutationQuery KeccakState × KeccakState) → Dict → ℕ → Dict × ℕ
  | [], d, n => (d, n)
  | q :: qs, d, n =>
    match replayStepN d n q with
    | (d, n) => replayN qs d n

/-- The dictionary `dN` with `n` paths stands for the array version's `dA` and `ns`. -/
structure Rel (dN : Dict) (n : ℕ) (dA : Dict) (ns : Array Node) : Prop where
  keeps : Keeps [tagNode] dA dN
  size : n = ns.size
  node : ∀ j, nodeD dN j = nodeAt ns j

theorem Rel.get {dN dA : Dict} {n : ℕ} {ns : Array Node} (h : Rel dN n dA ns) {t : ℕ}
    (ht : t < 256) (hn : t ≠ tagNode) (k : ℕ) : dN.get (tagKey t k) = dA.get (tagKey t k) :=
  h.keeps t ht (by simpa using hn) k

theorem Rel.set {dN dA : Dict} {n : ℕ} {ns : Array Node} (h : Rel dN n dA ns) {t : ℕ}
    (ht : t < 256) (hn : t ≠ tagNode) (k v : ℕ) :
    Rel (dN.set (tagKey t k) v) n (dA.set (tagKey t k) v) ns :=
  ⟨h.keeps.set_both ht k v, h.size, fun j ↦ by rw [nodeD_set ht hn, h.node]⟩

theorem Rel.step {dN dA : Dict} {n : ℕ} {ns : Array Node} (h : Rel dN n dA ns)
    (q : PermutationQuery KeccakState × KeccakState) :
    Rel (replayStepN dN n q).1 (replayStepN dN n q).2 (replayStep dA ns q).1
      (replayStep dA ns q).2 := by
  obtain ⟨hk, hs, hnd⟩ := h
  subst hs
  have h : Rel dN ns.size dA ns := ⟨hk, rfl, hnd⟩
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    simp only [replayStepN, replayStep, h.get (t := tagOut) (by decide) (by decide)]
    split
    · exact (h.set (by decide) (by decide) _ _).set (by decide) (by decide) _ _
    · exact h
  | forward x =>
    simp only [replayStepN, replayStep, h.get (t := tagIn) (by decide) (by decide),
      h.get (t := tagCap) (by decide) (by decide)]
    split
    · have h' := (h.set (t := tagIn) (by decide) (by decide) (packState x) 1).set (t := tagOut)
        (by decide) (by decide) (packState z) 1
      split
      · exact h'
      · have h'' := h'.set (t := tagCap) (by decide) (by decide) (capKey z) (ns.size + 1)
        have hl : ((dN.set (tagKey tagIn (packState x)) 1).set (tagKey tagOut (packState z)) 1).get
            (nodeKey (dA.get (tagKey tagCap (capKey x)) - 1) 3) =
            (nodeAt ns (dA.get (tagKey tagCap (capKey x)) - 1)).len := by
          rw [← h'.node]
          rfl
        rw [hl]
        dsimp only
        refine ⟨h''.keeps.trans (keeps_writeNode _ ns.size (packState z) (packState x)
          (dA.get (tagKey tagCap (capKey x)) - 1)
          ((nodeAt ns (dA.get (tagKey tagCap (capKey x)) - 1)).len + rate)), by simp, fun j ↦ ?_⟩
        rw [nodeD_writeNode, nodeAt_push, h''.node, unpackState_packState, unpackState_packState]
    · exact h

theorem Rel.replay : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) {dN dA : Dict}
    {n : ℕ} {ns : Array Node}, Rel dN n dA ns →
    Rel (replayN T dN n).1 (replayN T dN n).2 (replayD T dA ns).1 (replayD T dA ns).2
  | [], _, _, _, _, h => h
  | q :: T, _, _, _, _, h => Rel.replay T (h.step q)

theorem Rel.init {d : Dict} (h : Fresh d tagNode) :
    Rel (replayInitN d).1 (replayInitN d).2 (replayInit d).1 (replayInit d).2 := by
  refine ⟨Keeps.refl _ _, rfl, fun j ↦ ?_⟩
  rw [replayInitN, nodeD_set (by decide) (by decide), nodeD_fresh h]
  rcases j with _ | j
  · rfl
  · simp [replayInit, nodeAt]

/-! ## The preimage index -/

/-- `pathBytes`, the paths read from the dictionary. -/
def pathBytesN (d : Dict) (i : ℕ) (acc : Bytes) : Bytes :=
  if (nodeD d i).parent < i then
    pathBytesN d (nodeD d i).parent
      (blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp ++ acc)
  else acc
termination_by i

theorem pathBytesN_eq {d : Dict} {ns : Array Node} (hn : ∀ j, nodeD d j = nodeAt ns j)
    (i : ℕ) (acc : Bytes) : pathBytesN d i acc = pathBytes ns i acc := by
  induction i using Nat.strong_induction_on generalizing acc with
  | _ i ih =>
    rw [pathBytesN, pathBytes_eq, hn, hn]
    split
    · rename_i h
      exact ih _ h _
    · rfl

/-- `evalAt`, the paths read from the dictionary. -/
def evalAtN (d : Dict) (L i : ℕ) : Option (ℕ × Digest256) :=
  let n := nodeD d i
  if n.parent < i ∧ n.len ≤ L + rate then
    match keccakUnpaddedFast (blockBytes (nodeD d n.parent).out n.inp) with
    | some r =>
      if n.len - rate + r.length ≤ L then
        some (n.len - rate + r.length, #v[n.out[0], n.out[1], n.out[2], n.out[3]])
      else none
    | none => none
  else none

theorem evalAtN_eq {d : Dict} {ns : Array Node} (hn : ∀ j, nodeD d j = nodeAt ns j) (L i : ℕ) :
    evalAtN d L i = evalAt ns L i := by
  simp only [evalAtN, evalAt, hn]
  split
  · cases keccakUnpaddedFast _ <;> rfl
  · rfl

/-- `preStep` on the dictionary. -/
def preStepN (L i : ℕ) (d : Dict) : Dict :=
  match evalAtN d L i with
  | some (len, dg) =>
    let k := tagKey tagPre (digestKey dg len)
    d.set k (if d.get k = 0 then i + 2 else 1)
  | none => d

/-- `preIndex` on the dictionary: paths `n - 1`, …, `0`. -/
def preIndexN (L : ℕ) : ℕ → Dict → Dict
  | 0, d => d
  | n + 1, d => preIndexN L n (preStepN L n d)

theorem Rel.preStep {dN dA : Dict} {n : ℕ} {ns : Array Node} (h : Rel dN n dA ns) (L i : ℕ) :
    Rel (preStepN L i dN) n (Direct.preStep ns L i dA) ns := by
  rw [preStepN, Direct.preStep, evalAtN_eq h.node]
  cases evalAt ns L i with
  | none => exact h
  | some p =>
    dsimp only
    rw [h.get (t := tagPre) (by decide) (by decide)]
    exact h.set (by decide) (by decide) _ _

theorem Rel.preIndex {dN dA : Dict} {n : ℕ} {ns : Array Node} (L : ℕ) : ∀ m,
    Rel dN n dA ns → Rel (preIndexN L m dN) n (Direct.preIndex ns L m dA) ns
  | 0, h => h
  | m + 1, h => Rel.preIndex L m (h.preStep L m)

/-- **`preimageIn` on the dictionary**: the message of the one path at a digest and a length. -/
def preimageInN (d : Dict) (dg : Digest256) (len : ℕ) : Option Bytes :=
  let c := d.get (tagKey tagPre (digestKey dg len))
  if c < 2 then none else some ((pathBytesN d (c - 2) []).take len)

theorem Rel.preimageIn {dN dA : Dict} {n : ℕ} {ns : Array Node} (h : Rel dN n dA ns) (dg : Digest256)
    (len : ℕ) : preimageInN dN dg len = preimageInD dA ns dg len := by
  simp only [preimageInN, preimageInD, h.get (t := tagPre) (by decide) (by decide),
    pathBytesN_eq h.node]

/-- **`transcriptIndex` on the dictionary**: the replay, then the index of its paths. -/
def transcriptIndexN (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : Dict :=
  match replayInitN d with
  | (d, n) =>
    match replayN T d n with
    | (d, n) => preIndexN L n d

theorem transcriptIndexN_eq (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : transcriptIndexN T L d = preIndexN L (replayN T (replayInitN d).1
      (replayInitN d).2).2 (replayN T (replayInitN d).1 (replayInitN d).2).1 := rfl

theorem Rel.transcriptIndex (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    {d : Dict} (h : Fresh d tagNode) :
    Rel (transcriptIndexN T L d) (replayD T (replayInit d).1 (replayInit d).2).2.size
      (transcriptIndexD T L d).1 (transcriptIndexD T L d).2 := by
  have hr := Rel.replay T (Rel.init h)
  have hp := Rel.preIndex L (replayN T (replayInitN d).1 (replayInitN d).2).2 hr
  rw [hr.size] at hp
  rw [transcriptIndexN_eq, hr.size, transcriptIndexD_eq]
  exact hp

/-- **The dictionary's preimage index answers as `transcriptIndex`.** -/
theorem preimageInN_transcriptIndexN (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} (hi : Fresh d tagIn) (ho : Fresh d tagOut) (hc : Fresh d tagCap)
    (hp : Fresh d tagPre) (hn : Fresh d tagNode) (dg : Digest256) (len : ℕ) :
    preimageInN (transcriptIndexN T L d) dg len = preimageIn (transcriptIndex T L) dg len := by
  rw [(Rel.transcriptIndex T L hn).preimageIn, preimageInD_transcriptIndexD T L hi ho hc hp]

theorem keeps_transcriptIndexN (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    {d : Dict} (hn : Fresh d tagNode) :
    Keeps [tagIn, tagOut, tagCap, tagPre, tagNode] d (transcriptIndexN T L d) := fun t ht hm k ↦ by
  rw [(Rel.transcriptIndex T L hn).get ht (fun h ↦ hm (by simp [h])),
    keeps_transcriptIndexD T L d t ht (fun h ↦ hm (by simp at h ⊢; omega))]

end

end LeanVM.Extraction.AS.Direct
