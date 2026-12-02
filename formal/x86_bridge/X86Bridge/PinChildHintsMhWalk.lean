module

public import X86Bridge.PinChildHintsMhKec

/-!
# C13: one path's walk is `climbSteps`

`NewCall0CModel.walk` climbs path `j` of level `l` sibling by sibling (`walkH`); `formal/`'s `climbSteps` lists the
same climb's steps (index, node, sibling) and its root. On siblings whose bytes are `digestBytes` of `formal/`'s
(`sib P l j h = digestBytes ss[h]`), after `n` siblings (`walk_fold`, by `climb_snoc`): the walk's node is the climb's
root's bytes, its index the start's `/ 2 ^ n`, its pushed siblings `stepSibling` of the steps below the cap
(`take pd`), its cap nodes and active flags the steps from the cap on (`drop pd`) written in order (`mhNodes`,
`mhAct`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NewCall0CModel (CP MW walkH dep cd sib kec)
open X86Bridge.BatchAD (vE)

/-! ## `climbSteps` -/

/-- A step's parent: the pair's hash, the node on the side its index's parity says. -/
def mhPar (x : Nat) (r s : Digest) : Digest :=
  if x % 2 = 0 then keccak256 (digestBytes r ++ digestBytes s) else keccak256 (digestBytes s ++ digestBytes r)

theorem climb_cons (i : Nat) (node s : Digest) (ss : List Digest) :
    climbSteps i node (s :: ss) = ((i, node, s) :: (climbSteps (i / 2) (mhPar i node s) ss).1,
      (climbSteps (i / 2) (mhPar i node s) ss).2) := by
  simp only [climbSteps, mhPar]

theorem climb_len : ∀ (ss : List Digest) (i : Nat) (node : Digest), (climbSteps i node ss).1.length = ss.length
  | [], _, _ => rfl
  | s :: ss, i, node => by rw [climb_cons, List.length_cons, climb_len ss, List.length_cons]

theorem climb_snoc : ∀ (ss : List Digest) (i : Nat) (node s : Digest),
    climbSteps i node (ss ++ [s]) = ((climbSteps i node ss).1 ++ [(i / 2 ^ ss.length, (climbSteps i node ss).2, s)],
      mhPar (i / 2 ^ ss.length) (climbSteps i node ss).2 s)
  | [], i, node, s => by
    rw [List.nil_append, climb_cons]
    simp [climbSteps]
  | a :: ss, i, node, s => by
    rw [List.cons_append, climb_cons, climb_snoc ss, climb_cons, List.length_cons, Nat.div_div_eq_div_mul,
      ← Nat.pow_succ']
    rfl

/-! ## The cap's writes -/

/-- The cap nodes after the steps `cs`: each step writes its node at its index, then its sibling at the sibling's. -/
def mhNodes (M : Nat → List UInt8) (cs : List (Nat × Digest × Digest)) : Nat → List UInt8 :=
  cs.foldl (fun M st q => if q = st.1 then digestBytes st.2.1 else if q = st.1 ^^^ 1 then digestBytes st.2.2 else M q)
    M

/-- The active flags after the steps `cs`: each step's parent. -/
def mhAct (A : Nat → Bool) (cs : List (Nat × Digest × Digest)) : Nat → Bool :=
  cs.foldl (fun A st q => if q = st.1 / 2 then true else A q) A

theorem mhNodes_snoc (M : Nat → List UInt8) (cs : List (Nat × Digest × Digest)) (st : Nat × Digest × Digest) :
    mhNodes M (cs ++ [st]) = fun q => if q = st.1 then digestBytes st.2.1 else if q = st.1 ^^^ 1 then
      digestBytes st.2.2 else mhNodes M cs q := by
  unfold mhNodes
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem mhAct_snoc (A : Nat → Bool) (cs : List (Nat × Digest × Digest)) (st : Nat × Digest × Digest) :
    mhAct A (cs ++ [st]) = fun q => if q = st.1 / 2 then true else mhAct A cs q := by
  unfold mhAct
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## The walk -/

/-- The walk `w` after the climb `c` from the cap nodes `M` and flags `A`, its index `x`. -/
structure WalkRel (pd : Nat) (M : Nat → List UInt8) (A : Nat → Bool) (w : MW)
    (c : List (Nat × Digest × Digest) × Digest) (x : Nat) : Prop where
  node : w.node = digestBytes c.2
  idx : w.idx = x
  sibs : w.sibs.map vE = (c.1.take pd).flatMap stepSibling
  nodes : w.nodes = mhNodes M (c.1.drop pd)
  act : w.act = mhAct A (c.1.drop pd)

theorem walkH_eq (P : CP) (l j : Nat) (w : MW) (h : Nat) : walkH P l j w h =
    ⟨kec (if w.idx % 2 = 0 then w.node ++ sib P l j h else sib P l j h ++ w.node), w.idx / 2,
      if h < dep P l - cd P l then w.sibs ++ X86.Pilot.NewCall0CModel.h2s (sib P l j h) else w.sibs,
      if h < dep P l - cd P l then w.nodes
        else fun q => if q = w.idx then w.node else if q = w.idx ^^^ 1 then sib P l j h else w.nodes q,
      if h < dep P l - cd P l then w.act else fun q => if q = w.idx / 2 then true else w.act q⟩ := by
  unfold walkH
  by_cases hq : w.idx % 2 = 0 <;> by_cases hp : h < dep P l - cd P l <;> simp only [hq, hp, ↓reduceIte]

/-- **One sibling**: `walkH` at height `n` is the climb's next step. -/
theorem walkH_rel {P : CP} {l j n : Nat} {M : Nat → List UInt8} {A : Nat → Bool} {w : MW}
    {cs : List (Nat × Digest × Digest)} {r s : Digest} {x : Nat} (hl : cs.length = n)
    (h : WalkRel (dep P l - cd P l) M A w (cs, r) x) (hs : sib P l j n = digestBytes s) :
    WalkRel (dep P l - cd P l) M A (walkH P l j w n) (cs ++ [(x, r, s)], mhPar x r s) (x / 2) := by
  obtain ⟨hn, hx, hsb, hnd, hac⟩ := h
  simp only at hn hsb hnd hac
  have hpar : kec (if w.idx % 2 = 0 then w.node ++ sib P l j n else sib P l j n ++ w.node) =
      digestBytes (mhPar x r s) := by
    unfold mhPar
    rw [hx, hn, hs]
    by_cases hq : x % 2 = 0 <;> simp only [hq, ↓reduceIte] <;> exact kec_eq _
  rw [walkH_eq]
  by_cases hp : n < dep P l - cd P l
  · simp only [hp, ↓reduceIte]
    refine ⟨hpar, by rw [hx], ?_, ?_, ?_⟩
    · simp only
      rw [List.map_append, hsb, hs, h2s_cells,
        List.take_of_length_le (show (cs ++ [(x, r, s)]).length ≤ dep P l - cd P l by simp; omega),
        List.take_of_length_le (show cs.length ≤ dep P l - cd P l by omega), List.flatMap_append]
      simp [stepSibling]
    · simp only
      rw [hnd, List.drop_eq_nil_of_le (show (cs ++ [(x, r, s)]).length ≤ dep P l - cd P l by simp; omega),
        List.drop_eq_nil_of_le (show cs.length ≤ dep P l - cd P l by omega)]
    · simp only
      rw [hac, List.drop_eq_nil_of_le (show (cs ++ [(x, r, s)]).length ≤ dep P l - cd P l by simp; omega),
        List.drop_eq_nil_of_le (show cs.length ≤ dep P l - cd P l by omega)]
  · simp only [hp, ↓reduceIte]
    have hd : (cs ++ [(x, r, s)]).drop (dep P l - cd P l) = cs.drop (dep P l - cd P l) ++ [(x, r, s)] :=
      List.drop_append_of_le_length (by omega)
    refine ⟨hpar, by rw [hx], ?_, ?_, ?_⟩
    · simp only
      rw [hsb, List.take_append_of_le_length (by omega)]
    · simp only
      rw [hd, mhNodes_snoc, hnd, hx, hn, hs]
    · simp only
      rw [hd, mhAct_snoc, hac, hx]

/-- **The walk after `n` siblings** is the climb over the first `n`. -/
theorem walk_fold (P : CP) (l j : Nat) (ss : List Digest) (i0 : Nat) (node0 : Digest) (M : Nat → List UInt8)
    (A : Nat → Bool) (hs : ∀ h (hh : h < ss.length), sib P l j h = digestBytes ss[h]) :
    ∀ n ≤ ss.length, WalkRel (dep P l - cd P l) M A
      ((List.range n).foldl (walkH P l j) ⟨digestBytes node0, i0, [], M, A⟩)
      (climbSteps i0 node0 (ss.take n)) (i0 / 2 ^ n)
  | 0, _ => ⟨rfl, by simp, by simp [climbSteps], by simp [climbSteps, mhNodes], by simp [climbSteps, mhAct]⟩
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.take_succ_eq_append_getElem (by omega), climb_snoc, List.length_take_of_le (by omega)]
    rw [show i0 / 2 ^ (n + 1) = i0 / 2 ^ n / 2 by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]]
    exact walkH_rel (by rw [climb_len]; simp; omega) (walk_fold P l j ss i0 node0 M A hs n (by omega)) (hs n (by omega))

end X86Bridge.Pin

end
