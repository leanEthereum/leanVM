/-
  LeanVM.Guest.B1.Pcs.PathCommon

  What `pcs_path`'s three shapes share: blocks with calls, a position's windows, a path's nodes, the
  record before, and the walked path of the guest's cells.
-/

module

public import LeanVM.Guest.B1.Pcs.PathT
public import LeanVM.Guest.B1.Pcs.PathTies
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Guest.B1.Bits.QueryWindows
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.CoreLemmas
import LeanVM.Parameters.Generator

/-!
# What the shapes of `pcs_path` share

* `blockOkC_append`, `flatCb`, `flatC_of_all`: a block with calls, part by part;
* `WinsRun.window`, `WinsRun.capIndex`: a word loaded through a position's windows pointer;
  `eq_of_pathWindows`: positions with the same windows are one;
* `climbNode_prefix`, `climbNode_low`, `climbNode_split`: a path's node reads the siblings below it
  and the position's bits below it; `RunIf.of_low`: so does a window's run;
* `NodeIf.cells`, `nodeOfCells_eq`, `sibCells`: a node's and a sibling's cells from their loads;
* `PathRecOf.winsRun` to `PathRecOf.run`: a walked path's record from loads through it;
  `PathRecOf.of_runs`: the record from its cells;
  `PathPre.before`: a load through the windows pointer of the record before gives the path before
  and its record;
* `pathOf_node`, `pathOf_ok`: the nodes of the walked path of the guest's cells, and its checks
  from its tie's;
* `walk_wins`, `pwTop_load`: the walk loads the windows it hashes, and the node above them is read
  through `pwTopV` at `pwTopOff`;
* `rangeCheck_lt_ord`: a range check against a power of `g` below its order; `genLog`: the
  exponent of a power of `g`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Blocks with calls -/

theorem blockOkC_append {xs ys : List Stmt} :
    BlockOkC C rd σ (xs ++ ys) ↔ BlockOkC C rd σ xs ∧ BlockOkC C rd σ ys := by
  simp only [BlockOkC, List.mem_append]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun h s hs ↦ hs.elim (h.1 s) (h.2 s)⟩

/-- A statement of a block of atoms, calls and dispatches. -/
def flatCb : Stmt → Bool
  | .atom _ => true
  | .call _ _ _ => true
  | .dispatch _ _ _ _ => true
  | _ => false

theorem flatC_of_all {ss : List Stmt} (h : ss.all flatCb = true) : FlatC ss := fun s hs ↦ by
  have hb := List.all_eq_true.mp h s hs
  match s, hb with
  | .atom a, _ => exact Or.inl ⟨a, rfl⟩
  | .call f args rets, _ => exact Or.inr (Or.inr (Or.inl ⟨f, args, rets, rfl⟩))
  | .dispatch x fs args rets, _ => exact Or.inr (Or.inr (Or.inr ⟨x, fs, args, rets, rfl⟩))

/-- A statement of block `i` is one of the blocks' statements. -/
theorem mem_range_blocks {n i : ℕ} {f : ℕ → List Stmt} (hi : i < n) {s : Stmt} (hs : s ∈ f i) :
    s ∈ ((List.range n).map f).flatten :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩

/-- An equality check's two values are one. -/
theorem eq_of_assertEq {a b : V} (h : (Atom.assertEq a b).Holds rd σ) : σ a = σ b :=
  e_add_eq_zero_iff.mp h

/-! ## Powers of `g` -/

theorem gen_mul_oqGInv : gen * oqGInv = 1 := by rw [mul_comm, oqGInv_mul_gen]

theorem mul_oqGInv_mul_gen (x : E) : x * oqGInv * gen = x := by
  rw [mul_assoc, oqGInv_mul_gen, mul_one]

/-- `x·g^a = g^(a + b)` leaves `x = g^b`. -/
theorem eq_gen_pow_of_mul {x : E} {a b : ℕ} (h : x * gen ^ a = gen ^ (a + b)) : x = gen ^ b := by
  rw [pow_add, mul_comm (gen ^ a)] at h
  exact mul_right_cancel₀ (gen_pow_ne_zero a) h

/-- The exponent `e` below the order of `g` with `x = g^e`, if there is one. -/
noncomputable def genLog (x : E) : ℕ := Classical.epsilon fun e ↦ e < ordG ∧ x = gen ^ e

theorem genLog_gen_pow {e : ℕ} (he : e < ordG) : genLog (gen ^ e) = e := by
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec (p := fun e' ↦ e' < ordG ∧ gen ^ e = gen ^ e')
    ⟨e, he, rfl⟩
  exact (gen_pow_inj he h1 h2).symm

/-- **A range check against `k` with `k·g = g^c`**, `c` below the order of `g`, puts its value
below `g^c`, on a memory of at most `2^32` words. -/
theorem rangeCheck_lt_ord (hκ : κ ≤ 32) (hrd : rd = L.read) {x y t1 t2 k : E} {c : ℕ}
    (hc : c < ordG) (h : LoadHolds rd x 0 t1 ∧ k = x * y ∧ LoadHolds rd y 0 t2)
    (hk : k * gen = gen ^ c) : ∃ e < c, x = gen ^ e := by
  rw [hrd] at h
  have hc' : c < 2 ^ 64 - 1 := hc
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hκ
  obtain ⟨⟨hx, h1⟩, hxy, ⟨hy, h2⟩⟩ := h
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : x = ofK (addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : y = ofK (addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  have hg : gen = ofK (addressOfIndex 1) := by rw [← gen_pow_eq_ofK, pow_one]
  rw [gen_pow_eq_ofK] at hk
  rw [hxy, ex, ey, hg, ← ofK_mul, ← ofK_mul, addressOfIndex, addressOfIndex,
    addressOfIndex, addressOfIndex, ← pow_add, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk)
  exact ⟨i, by omega, by rw [ex, gen_pow_eq_ofK]⟩

/-! ## A position's windows -/

theorem pathWindow_lt_64 (q i : ℕ) : pathWindow q i < 64 := Nat.mod_lt _ (by decide)

private theorem qwNp_level (w cd : ℕ) : qwNp (qw * w + cd) cd = w := by
  rw [qwNp_add, qw_eq]
  omega

/-- A window below the cap is `QW` bits of the position. -/
theorem qwVal_window {w i : ℕ} (cd : ℕ) (hi : i < w) (q : ℕ) :
    qwVal (qw * w + cd) cd q i = pathWindow q i := by
  have e64 : (2 : ℕ) ^ (6 * i) = 64 ^ i := by rw [pow_mul]; norm_num
  rw [qwVal_path (by rw [qwNp_level]; exact hi), pathWindow, qw_eq, e64,
    show (2 : ℕ) ^ 6 = 64 from rfl]

/-- The last window is the cap leaf's index. -/
theorem qwVal_capIndex {w cd q : ℕ} (hq : q < 2 ^ (qw * w + cd)) :
    qwVal (qw * w + cd) cd q w = q / 2 ^ (qw * w) := by
  have h := qwVal_cap (d := qw * w + cd) (cd := cd) (Nat.le_add_left _ _) hq
  rwa [qwNp_level, Nat.add_sub_cancel] at h

/-- A cap leaf's index is below `2^8`, at a cap of depth at most `8`. -/
theorem capIndex_lt {w cd q : ℕ} (hq : q < 2 ^ (qw * w + cd)) (hcd8 : cd ≤ 8) :
    q / 2 ^ (qw * w) < 2 ^ 8 := by
  have h : q / 2 ^ (qw * w) < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact hq
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hcd8)

/-- A word loaded through a position's windows pointer below the cap is the window's, in the
exponent. -/
theorem WinsRun.window {wins v : E} {q w cd i : ℕ} (h : WinsRun rd wins q w cd)
    (hl : LoadHolds rd wins i v) (hi : i < w) : v = gen ^ pathWindow q i := by
  rw [← qwVal_window cd hi q]
  exact h.2 i (Nat.lt_succ_of_lt hi) v hl.2

/-- The word loaded after them is the cap leaf's index, in the exponent. -/
theorem WinsRun.capIndex {wins v : E} {q w cd : ℕ} (h : WinsRun rd wins q w cd)
    (hl : LoadHolds rd wins w v) (hq : q < 2 ^ (qw * w + cd)) :
    v = gen ^ (q / 2 ^ (qw * w)) := by
  rw [← qwVal_capIndex hq]
  exact h.2 w (Nat.lt_succ_self w) v hl.2

/-- **Positions with the same windows and the same cap leaf are one.** -/
theorem eq_of_pathWindows {q q' w : ℕ} (h : ∀ i < w, pathWindow q' i = pathWindow q i)
    (hc : q' / 2 ^ (qw * w) = q / 2 ^ (qw * w)) : q' = q := by
  have e64 : ∀ k : ℕ, (2 : ℕ) ^ (6 * k) = 64 ^ k := fun k ↦ by rw [pow_mul]; norm_num
  have hw : ∀ x k : ℕ, pathWindow x k = x / 64 ^ k % 64 := fun x k ↦ by
    rw [pathWindow, qw_eq, e64, show (2 : ℕ) ^ 6 = 64 from rfl]
  simp only [hw] at h
  rw [qw_eq, e64] at hc
  exact eq_of_windows h hc

/-! ## A path's nodes -/

private theorem climb_append (H : Compile.Bytes → Id Digest320) :
    ∀ (s1 s2 : List Digest320) (d : Digest320) (q : ℕ),
      climbWithHash (m := Id) H d q (s1 ++ s2) =
        climbWithHash (m := Id) H (climbWithHash (m := Id) H d q s1) (q / 2 ^ s1.length) s2
  | [], s2, d, q => by
    rw [List.nil_append, List.length_nil, pow_zero, Nat.div_one]
    rfl
  | t :: s1, s2, d, q => by
    rw [List.cons_append, climbWithHash_cons_id, climbWithHash_cons_id, climb_append H s1 s2,
      List.length_cons, Nat.div_div_eq_div_mul, ← pow_succ']

private theorem climb_low (H : Compile.Bytes → Id Digest320) :
    ∀ (s : List Digest320) (d : Digest320) (q m : ℕ), s.length ≤ m →
      climbWithHash (m := Id) H d (q % 2 ^ m) s = climbWithHash (m := Id) H d q s
  | [], _, _, _, _ => rfl
  | t :: s, d, q, 0, h => absurd h (by simp)
  | t :: s, d, q, m + 1, h => by
    have e : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    rw [climbWithHash_cons_id, climbWithHash_cons_id, e, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd q (Dvd.intro _ rfl),
      climb_low H s _ (q / 2) m (Nat.le_of_succ_le_succ h)]

theorem climbNode_zero' (d : Digest320) (q : ℕ) (sibs : List Digest320) :
    climbNode d q sibs 0 = d := rfl

/-- A path's node reads the siblings below it. -/
theorem climbNode_prefix (d : Digest320) (q : ℕ) (s1 s2 : List Digest320) {l : ℕ}
    (hl : l ≤ s1.length) : climbNode d q (s1 ++ s2) l = climbNode d q s1 l := by
  unfold climbNode
  rw [List.take_append_of_le_length hl]

/-- A path's node `r` levels up reads the position's `m ≥ r` low bits. -/
theorem climbNode_low (d : Digest320) {q q' : ℕ} (sibs : List Digest320) {r m : ℕ} (hr : r ≤ m)
    (h : q % 2 ^ m = q' % 2 ^ m) : climbNode d q sibs r = climbNode d q' sibs r := by
  have hlen : (sibs.take r).length ≤ m := (List.length_take_le _ _).trans hr
  unfold climbNode
  rw [← climb_low _ _ d q m hlen, ← climb_low _ _ d q' m hlen, h]

/-- **A path's node above the siblings `s1`**, `r` levels along `s2`: a climb from the node above
`s1`, at any position whose `m ≥ r` low bits are the path's from there on. -/
theorem climbNode_split (d : Digest320) (q : ℕ) (s1 s2 : List Digest320) {r m k : ℕ} (hr : r ≤ m)
    (hk : k % 2 ^ m = q / 2 ^ s1.length % 2 ^ m) :
    climbNode d q (s1 ++ s2) (s1.length + r) =
      climbNode (climbNode d q s1 s1.length) k s2 r := by
  rw [climbNode_low _ s2 hr hk]
  unfold climbNode
  rw [List.take_length_add_append, climb_append, List.take_length]
  rfl

/-- **A window's run reads its position's bits below its levels.** -/
theorem RunIf.of_low {run : E} {node : Digest320} {k k' : ℕ} {sibs : List Digest320}
    (h : RunIf rd run node k sibs) (hk : k % 2 ^ sibs.length = k' % 2 ^ sibs.length) :
    RunIf rd run node k' sibs :=
  ⟨fun r hr ↦ by
    rw [← climbNode_low node sibs hr hk]
    exact h.1 r hr, h.2⟩

/-! ## A node's and a sibling's cells -/

/-- The three words loaded through a node's pointer are its cells. -/
theorem NodeIf.cells {p : E} {d : Digest320} (h : NodeIf rd p d) {v0 v1 v2 : E}
    (h0 : LoadHolds rd p 0 v0) (h1 : LoadHolds rd p 1 v1) (h2 : LoadHolds rd p 2 v2) :
    [v0, v1, v2] = digestOdd d := by
  have e0 := ReadsIf.load h h0 (by simp [digestOdd])
  have e1 := ReadsIf.load h h1 (by simp [digestOdd])
  have e2 := ReadsIf.load h h2 (by simp [digestOdd])
  rw [e0, e1, e2]
  rfl

/-- A node off its three cells. -/
theorem nodeOfCells_eq {v0 v1 v2 : E} {d : Digest320} (h : [v0, v1, v2] = digestOdd d) :
    nodeOfCells v0 v1 v2 = d := by
  have e := nodeOfCells_digestOdd d
  rw [← h] at e
  exact e

theorem digestOdd_inj {d d' : Digest320} (h : digestOdd d = digestOdd d') : d = d' := by
  rw [← nodeOfCells_digestOdd d, h, nodeOfCells_digestOdd]

/-- The three words loaded at a hinted sibling's cells `0`, `2` and `1` are its even layout. -/
theorem sibCells {run : E} {n : ℕ} {s : Digest320}
    (h : ReadsIf rd (run * gen ^ n) (digestSib s)) {s0 s1 s2 : E} (h0 : LoadHolds rd run n s0)
    (h1 : LoadHolds rd run (n + 2) s1) (h2 : LoadHolds rd run (n + 1) s2) :
    [s0, s1, s2] = digestEven s := by
  have e0 := ReadsIf.load_add h (k := 0) h0 (by simp [digestSib])
  have e1 := ReadsIf.load_add h (k := 2) h1 (by simp [digestSib])
  have e2 := ReadsIf.load_add h (k := 1) h2 (by simp [digestSib])
  rw [e0, e1, e2]
  rfl

/-! ## A walked path's record, from loads through it -/

section Record

variable {w cd : ℕ} {rec fold v : E} {p : Walked}

theorem PathRecOf.winsRun (h : PathRecOf rd w cd rec p fold) (hl : LoadHolds rd rec recWins v) :
    WinsRun rd v p.leafIndex w cd := by
  obtain ⟨r, hat, -, -, hwins, -⟩ := h
  rw [loadHolds_unique hl hat.2.2.1]
  exact hwins

theorem PathRecOf.fold_eq (h : PathRecOf rd w cd rec p fold) (hl : LoadHolds rd rec recFold v) :
    v = fold := by
  obtain ⟨r, hat, hfold, -⟩ := h
  rw [loadHolds_unique hl hat.2.2.2.1, hfold]

theorem PathRecOf.leafNode (h : PathRecOf rd w cd rec p fold) (hl : LoadHolds rd rec recLeaf v) :
    NodeIf rd v (p.nodes.getD 0 default) := by
  obtain ⟨r, hat, -, -, -, hleaf, -⟩ := h
  rw [loadHolds_unique hl hat.2.2.2.2.1]
  exact hleaf

theorem PathRecOf.rest_eq (h : PathRecOf rd w cd rec p fold) (hl : LoadHolds rd rec recRest v) :
    v = gen ^ (qw * w - p.tie.hashed (qw * w)) := by
  obtain ⟨r, hat, -, hrest, -⟩ := h
  rw [loadHolds_unique hl hat.2.2.2.2.2, hrest]

/-- The run of a window the path hashed a level of. -/
theorem PathRecOf.run (h : PathRecOf rd w cd rec p fold) {i : ℕ} (hl : LoadHolds rd rec i v)
    (hi : qw * i < p.tie.hashed (qw * w)) :
    RunIf rd v (p.nodes.getD (qw * i) default) (pathWindow p.leafIndex i)
      ((p.siblings.drop (qw * i)).take qw) := by
  obtain ⟨r, hat, -, -, -, -, -, hle, hruns, -⟩ := h
  have hir : i < r.runs.length := by
    have : qw * i < qw * r.runs.length := by rw [Nat.mul_comm qw r.runs.length]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [loadHolds_unique hl (hat.2.1 i hir)]
  exact hruns i hir

/-- **A walked path's record from its cells**: the runs of its `n` windows as a function of the
window, each loaded from the record, and the record's four last cells. -/
theorem PathRecOf.of_runs {n rest : ℕ} {wins leaf : E} (run : ℕ → E) (hn : n ≤ pcsWindows)
    (hruns : ∀ i < n, LoadHolds rd rec i (run i) ∧
      RunIf rd (run i) (p.nodes.getD (qw * i) default) (pathWindow p.leafIndex i)
        ((p.siblings.drop (qw * i)).take qw))
    (hwins : LoadHolds rd rec recWins wins) (hfold : LoadHolds rd rec recFold fold)
    (hleaf : LoadHolds rd rec recLeaf leaf) (hrest : LoadHolds rd rec recRest (gen ^ rest))
    (hr : rest = qw * w - p.tie.hashed (qw * w)) (hW : WinsRun rd wins p.leafIndex w cd)
    (hN : NodeIf rd leaf (p.nodes.getD 0 default)) (h1 : n * qw < p.tie.hashed (qw * w) + qw)
    (h2 : p.tie.hashed (qw * w) ≤ n * qw) (hs : p.siblings.length = p.tie.hashed (qw * w)) :
    PathRecOf rd w cd rec p fold := by
  have hl : ((List.range n).map run).length = n := by rw [List.length_map, List.length_range]
  have hg : ∀ i (hi : i < ((List.range n).map run).length), ((List.range n).map run)[i] = run i :=
    fun i hi ↦ by rw [List.getElem_map, List.getElem_range]
  refine ⟨⟨(List.range n).map run, wins, fold, leaf, rest⟩,
    ⟨by rw [hl]; exact hn, fun i hi ↦ ?_, hwins, hfold, hleaf, hrest⟩, rfl, hr, hW, hN,
    by rw [hl]; exact h1, by rw [hl]; exact h2, fun i hi ↦ ?_, hs⟩
  · rw [hg i hi]
    exact (hruns i (hl ▸ hi)).1
  · rw [hg i hi]
    exact (hruns i (hl ▸ hi)).2

theorem PathRecOf.siblings (h : PathRecOf rd w cd rec p fold) :
    p.siblings.length = p.tie.hashed (qw * w) := by
  obtain ⟨r, -, -, -, -, -, -, -, -, hs⟩ := h
  exact hs

end Record

/-- **A load through the windows pointer of the record before.** The record before the first path
has the windows pointer `0`, through which nothing is read: so there is a path before, and the
record before is its own. -/
theorem PathPre.before (hrd : rd = L.read) {w cd : ℕ} {leaf rec prev links xi tabs wins fold : E}
    {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ} {row : List K}
    (hpre : PathPre w cd rd leaf rec prev links xi tabs j ws folds q row wins fold) {pwins v : E}
    {off : ℕ} (h1 : LoadHolds rd prev recWins pwins) (h2 : LoadHolds rd pwins off v)
    (p : Walked) :
    ∃ k, ∃ hk : k < ws.length, j = k + 1 ∧ walkedBefore (ws ++ [p]) j = some ws[k] ∧
      PathRecOf rd w cd prev ws[k] (folds.getD k 0) := by
  rcases j with _ | k
  · have hp : prev = links := by rw [hpre.hprev, Nat.mul_zero, pow_zero, mul_one]
    rw [hp] at h1
    rw [loadHolds_unique h1 hpre.first] at h2
    exact absurd rfl (load_ne_zero hrd h2)
  · have hk : k < ws.length := by rw [hpre.len]; exact Nat.lt_succ_self k
    refine ⟨k, hk, rfl, ?_, ?_⟩
    · show (ws ++ [p])[k]? = some ws[k]
      rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    · rw [hpre.hprev]
      exact hpre.recs k hk

/-! ## The walked path of the guest's cells -/

section PathOf

variable {w c o q : ℕ} {row : List K} {sibs : List Digest320}

/-- The path's node `k` levels up, a level it hashes along its siblings. -/
theorem pathOf_node {k : ℕ} (hk : k ≤ (Tie.ofCode c).hashed (qw * w)) (hs : k ≤ sibs.length) :
    (pathOf w c o q row sibs).nodes.getD k default = climbNode (leafDigest row) q sibs k := by
  rw [pathOf, walkedBy_nodes_getD _ _ _ hk]
  exact ownAt_eq_climb treeHash ⟨q, row, sibs⟩ k hs

theorem pathOf_siblings (hs : sibs.length = (Tie.ofCode c).hashed (qw * w)) :
    (pathOf w c o q row sibs).siblings = sibs := by
  show sibs.take _ = sibs
  rw [← hs, List.take_length]

/-- **The checks of the walked path of the guest's cells, from its tie's**: it holds a sibling for
each level it hashes, and its nodes are the hashes'. -/
theorem pathOf_ok {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {cd j : ℕ} {ws : List Walked}
    (hq : q < 2 ^ (qw * w + cd)) (hs : sibs.length = (Tie.ofCode c).hashed (qw * w))
    (ht : (pathOf w c o q row sibs).TieOk cap flag (qw * w) (ws ++ [pathOf w c o q row sibs]) j
      (Tie.ofCode c)) :
    (pathOf w c o q row sibs).Ok treeHash cap flag (qw * w) (qw * w + cd)
      (ws ++ [pathOf w c o q row sibs]) j := by
  refine ⟨hq, ?_, fun k hk ↦ ?_, ht⟩
  · rw [pathOf_siblings hs]
    exact hs
  · have hk' : k ≤ (Tie.ofCode c).hashed (qw * w) := hk
    rw [pathOf, walkedBy_nodes_getD _ _ _ hk']
    refine ownAt_congr (H := treeHash) (o := ⟨q, row, sibs⟩)
      (o' := (pathOf w c o q row sibs).below) rfl rfl k fun i hi ↦ ?_
    show sibs.getD i default = (sibs.take _).getD i default
    rw [← hs, List.take_length]

end PathOf

/-! ## The walk -/

/-- The walk loads each window it hashes: the position's window is at the windows pointer. -/
theorem walk_wins {leaf wins rec : V} {n c w cd q : ℕ}
    (h : BlockOkC C rd σ (pcsWalkT leaf wins rec n c)) (hw : WinsRun rd (σ wins) q w cd)
    (hn : n ≤ w) : ∀ i < n, LoadHolds rd (σ wins) i (gen ^ pathWindow q i) := fun i hi ↦ by
  have hl : LoadHolds rd (σ wins) i (σ (.n (pwAt c i))) :=
    h.atom (a := .load (.n (pwAt c i)) wins i) (mem_range_blocks hi (by simp [pwWinT]))
  rw [← hw.window hl (Nat.lt_of_lt_of_le hi hn)]
  exact hl

/-- The node above `w` walked windows is read through `pwTopV` from `pwTopOff`. -/
theorem pwTop_load {leaf : V} {c w j : ℕ} {v : E}
    (h : LoadHolds rd (σ (pwTopV leaf c w)) (pwTopOff w + j) v) :
    LoadHolds rd (pwTop σ leaf c w) j v := by
  unfold pwTopV pwTopOff at h
  unfold pwTop
  by_cases hw : w = 0
  · rw [ite_eq_left hw] at h ⊢
    rw [ite_eq_left hw, Nat.zero_add] at h
    exact h
  · rw [ite_eq_right hw] at h ⊢
    rw [ite_eq_right hw] at h
    exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr h

theorem pcsTopW_eq_gen : pcsTopW = gen ^ pcsTop := gw_eq (by decide)

theorem pcsWalkT_flat (leaf wins rec : V) (w c : ℕ) :
    (pcsWalkT leaf wins rec w c).all flatCb = true := by
  unfold pcsWalkT
  rw [List.all_flatten, List.all_map, List.all_eq_true]
  intro v _
  simp only [Function.comp_apply, pwWinT]
  split <;> rfl

end

end LeanVM.Guest.B1.Pcs
