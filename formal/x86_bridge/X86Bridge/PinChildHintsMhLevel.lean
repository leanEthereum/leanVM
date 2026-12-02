module

public import X86Bridge.PinChildHintsMhWalk
public import X86Bridge.PinChildHintsGv

/-!
# C13: one level's Merkle hints are `formal/`'s `levelHints`

`NewCall0CModel.level P hs l` pushes, per path of level `l` (`opens`), its leaf's cells and its siblings below the cap,
then the cap's nodes and active flags. On paths related to `formal/`'s openings (`OpRel`: the leaf's words, the leaf
index, the siblings' bytes are `digestBytes` of `formal/`'s), `level_eq`: the streams read as `levelHints`' pushes.

- The cap's nodes: the model writes each walk's steps from the cap on, then node `1` to the walk's root, opening by
  opening; `formal/` writes all the steps (`nodesD`), then every root at `1` (`rootsD`). Both end with the last root
  at `1` and the steps' writes elsewhere: after `k` openings the model's nodes are the bytes of `rootsD` over the first
  `k` (`opens_fold`, through `nodesD_at`: a write elsewhere leaves a node).
- `formal/`'s arrays read as functions (`toList_set!`, `toList_nodes`, `toList_sets`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open LeanVM.Protocol.Compile (Opening)
open X86.Pilot.NewCall0CModel (CP MW walkH walk opens level dep cd sib kec pl leafW lIdx nSib rowV)
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.NewCall0XModel (nm)
open X86Bridge.Wit (strmE pushFrom hPushE strmE_hPush pushFrom_append)
open X86Bridge.Decode (toK)
open X86Bridge.BatchAD (vE)

/-! ## A path and its opening -/

/-- **Path `j` of level `l` is the opening `o`**: its leaf's words, its leaf index, its siblings' bytes. -/
structure OpRel (P : CP) (l j : Nat) (o : Opening) : Prop where
  leaf : (leafW P l j).map toK = o.leaf
  idx : lIdx P l j = o.leafIndex
  len : nSib P l j = o.path.length
  sib : ∀ h (hh : h < o.path.length), sib P l j h = digestBytes o.path[h]

/-- An opening's climb from its leaf, in a tree of depth `D`. -/
def clOf (D : Nat) (o : Opening) : List (Nat × Digest × Digest) × Digest :=
  climbSteps (2 ^ D + o.leafIndex) (keccak256 (o.leaf.flatMap K.toBytes)) o.path

theorem toBytes_toK (w : BitVec 64) : K.toBytes (toK w) = X86.leBytesOf 8 w := by
  rw [leBytesOf_wordBytes]
  rfl

theorem leaf_bytes {P : CP} {l j : Nat} {o : Opening} (h : OpRel P l j o) :
    (leafW P l j).flatMap (X86.leBytesOf 8) = o.leaf.flatMap K.toBytes := by
  rw [← h.leaf, List.flatMap_map]
  exact List.flatMap_congr fun w _ => (toBytes_toK w).symm

/-- **The walk of path `j`** is `formal/`'s climb. -/
theorem walk_rel {P : CP} {l j : Nat} {o : Opening} (h : OpRel P l j o) (M : Nat → List UInt8) (A : Nat → Bool) :
    WalkRel (dep P l - cd P l) M A (walk P l j M A) (clOf (dep P l) o)
      ((2 ^ dep P l + o.leafIndex) / 2 ^ nSib P l j) := by
  unfold walk clOf
  rw [leaf_bytes h, kec_eq, h.idx]
  have e := walk_fold P l j o.path (2 ^ dep P l + o.leafIndex) (keccak256 (o.leaf.flatMap K.toBytes)) M A h.sib
    o.path.length le_rfl
  rw [List.take_length] at e
  rw [h.len]
  exact e

theorem toK_zero : toK 0 = 0 := rfl

theorem vE_lo (a : BitVec 64) : vE (0#64 ++ a) = ofK (toK a) := by
  rw [X86Bridge.Wit.vE_app, ofK_eq_ofLimbs]
  rfl

theorem vE_pair2 (a b : BitVec 64) : vE (b ++ a) = E.ofLimbs (toK a) (toK b) := by
  rw [X86Bridge.Wit.vE_app]
  rfl

theorem getD_toK (w : List (BitVec 64)) (i : Nat) : (w.map toK).getD i 0 = toK (w.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases w[i]? <;> rfl

/-- **A leaf row's cells** are `leafCells`. -/
theorem rowV_eq {P : CP} {l j : Nat} {o : Opening} (h : OpRel P l j o) :
    (rowV P l j).map vE = leafCells (decide (l = 0)) o.leaf := by
  unfold rowV leafCells
  rw [← h.leaf]
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte, decide_true, List.map_map]
    exact List.map_congr_left fun a _ => vE_lo a
  · simp only [hl, ↓reduceIte, decide_false, Bool.false_eq_true, List.map_map, List.length_map]
    exact List.map_congr_left fun i _ => by
      simp only [Function.comp_apply, vE_pair2, getD_toK]

/-! ## Nodes as functions -/

/-- `formal/`'s cap writes: each step's node at its index, then its sibling at the sibling's. -/
def nodesD (G : Nat → Digest) (cs : List (Nat × Digest × Digest)) : Nat → Digest :=
  cs.foldl (fun G st q => if q = st.1 ^^^ 1 then st.2.2 else if q = st.1 then st.2.1 else G q) G

/-- `formal/`'s roots: each opening's at `1`. -/
def rootsD (D : Nat) (G : Nat → Digest) (ph : List Opening) : Nat → Digest :=
  ph.foldl (fun G o q => if q = 1 then (clOf D o).2 else G q) G

theorem xor_one_ne (x : Nat) : x ^^^ 1 ≠ x := by
  intro h
  have e : x ^^^ 1 ^^^ x = 1 := by rw [Nat.xor_comm x 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [h, Nat.xor_self] at e
  exact absurd e (by decide)

theorem mhNodes_dig : ∀ (G : Nat → Digest) (cs : List (Nat × Digest × Digest)),
    mhNodes (fun q => digestBytes (G q)) cs = fun q => digestBytes (nodesD G cs q)
  | _, [] => rfl
  | G, st :: cs => by
    unfold mhNodes nodesD
    rw [List.foldl_cons, List.foldl_cons]
    have e : (fun q => if q = st.1 then digestBytes st.2.1 else if q = st.1 ^^^ 1 then digestBytes st.2.2 else
        digestBytes (G q)) = fun q => digestBytes (if q = st.1 ^^^ 1 then st.2.2 else if q = st.1 then st.2.1 else
        G q) := by
      funext q
      by_cases h1 : q = st.1
      · simp only [h1, ↓reduceIte, show ¬(st.1 = st.1 ^^^ 1) from fun h => xor_one_ne _ h.symm]
      · by_cases h2 : q = st.1 ^^^ 1
        · simp only [h2, ↓reduceIte, show ¬(st.1 ^^^ 1 = st.1) from xor_one_ne _]
        · simp only [h1, h2, ↓reduceIte]
    rw [e]
    exact mhNodes_dig _ cs

theorem nodesD_at : ∀ (cs : List (Nat × Digest × Digest)) (G G' : Nat → Digest) (q : Nat), G q = G' q →
    nodesD G cs q = nodesD G' cs q
  | [], _, _, _, h => h
  | st :: cs, G, G', q, h => by
    unfold nodesD
    rw [List.foldl_cons, List.foldl_cons]
    refine nodesD_at cs _ _ q ?_
    show (if q = st.1 ^^^ 1 then st.2.2 else if q = st.1 then st.2.1 else G q) =
      (if q = st.1 ^^^ 1 then st.2.2 else if q = st.1 then st.2.1 else G' q)
    split_ifs
    · rfl
    · rfl
    · exact h

theorem rootsD_ne (D : Nat) : ∀ (ph : List Opening) (G : Nat → Digest) (q : Nat), q ≠ 1 → rootsD D G ph q = G q
  | [], _, _, _ => rfl
  | o :: ph, G, q, hq => by
    unfold rootsD
    rw [List.foldl_cons]
    exact (rootsD_ne D ph _ q hq).trans (by simp [hq])

theorem mhAct_append (A : Nat → Bool) (a b : List (Nat × Digest × Digest)) :
    mhAct A (a ++ b) = mhAct (mhAct A a) b := List.foldl_append ..

theorem nodesD_append (G : Nat → Digest) (a b : List (Nat × Digest × Digest)) :
    nodesD G (a ++ b) = nodesD (nodesD G a) b := List.foldl_append ..

/-! ## The openings, one by one -/

section
variable (P : CP) (l : Nat) (ph : List Opening)

/-- An opening's two pushes. -/
def opPushes (o : Opening) : List (String × Entry) :=
  [("merkle_leaf_rows", leafCells (decide (l = 0)) o.leaf),
    ("merkle_children", ((clOf (dep P l) o).1.take (dep P l - cd P l)).flatMap stepSibling)]

/-- The steps from the cap on, of the first `k` openings. -/
def capSt (k : Nat) : List (Nat × Digest × Digest) :=
  (ph.take k).flatMap fun o => (clOf (dep P l) o).1.drop (dep P l - cd P l)

/-- The model's state after `k` openings. -/
structure OpensRel (hs : List Strm) (k : Nat) (st : List Strm × (Nat → List UInt8) × (Nat → Bool)) : Prop where
  strm : strmE st.1 = pushFrom (strmE hs) ((ph.take k).flatMap (opPushes P l))
  nodes : st.2.1 = fun q => digestBytes (rootsD (dep P l) (nodesD (fun _ => Vector.replicate 4 0) (capSt P l ph k))
    (ph.take k) q)
  act : st.2.2 = mhAct (fun _ => false) (capSt P l ph k)

theorem opens_fold (hs : List Strm) (hop : ∀ j (hj : j < ph.length), OpRel P l j ph[j]) :
    ∀ k ≤ ph.length, OpensRel P l ph hs k ((List.range k).foldl (opens P l)
      (hs, fun _ => List.replicate 32 0, fun _ => false))
  | 0, _ => ⟨by simp [pushFrom], by funext q; simp [capSt, rootsD, nodesD, digestBytes_zero],
      by simp [capSt, mhAct]⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := opens_fold hs hop k (by omega)
    have hw := walk_rel (hop k (by omega)) (((List.range k).foldl (opens P l)
      (hs, fun _ => List.replicate 32 0, fun _ => false))).2.1 (((List.range k).foldl (opens P l)
      (hs, fun _ => List.replicate 32 0, fun _ => false))).2.2
    have ht : ph.take (k + 1) = ph.take k ++ [ph[k]] := List.take_succ_eq_append_getElem (by omega)
    have hc : capSt P l ph (k + 1) = capSt P l ph k ++ (clOf (dep P l) ph[k]).1.drop (dep P l - cd P l) := by
      unfold capSt
      rw [ht, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (opens P l) (hs, fun _ => List.replicate 32 0, fun _ => false) = st at h1 h2 h3 hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [opens]
      rw [strmE_hPush, strmE_hPush, h1, hw.sibs, rowV_eq (hop k (by omega)), ht, List.flatMap_append,
        pushFrom_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    · simp only [opens]
      rw [hw.node, hw.nodes, h2, mhNodes_dig]
      funext q
      by_cases hq : q = 1
      · subst hq
        simp only [rootsD, ht, List.foldl_append, List.foldl_cons, List.foldl_nil, ↓reduceIte]
      · simp only [hq, ↓reduceIte]
        rw [rootsD_ne _ _ _ _ hq, hc, nodesD_append]
        exact congrArg digestBytes (nodesD_at _ _ _ q (rootsD_ne _ _ _ _ hq))
    · simp only [opens]
      rw [hw.act, h3, hc, mhAct_append]

end

end X86Bridge.Pin

end
