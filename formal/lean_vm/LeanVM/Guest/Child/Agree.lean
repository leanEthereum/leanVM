/-
  LeanVM.Guest.Child.Agree

  The openings the verifier's walk rebuilds agree wherever they meet, so a child the deferring
  verifier accepts is one the guest program accepts.
-/

module

public import LeanVM.Guest.Batch.Def
public import LeanVM.Guest.Child.Accepted
public import LeanVM.Guest.Child.Range
public import LeanVM.Guest.Limits
public import LeanVM.Guest.WithHashBridge
public import LeanVM.Facts.MerkleLeaf

/-!
# The rebuilt openings agree

The verifier opens a commitment by climbing one partial tree from the leaves it reads
(`openWithHash`): a level's nodes are paired, each pair hashed once. So every query's path is read
off the same nodes, `labelAt levels top l j` at level `l` and position `j`
(`climbLevels_label`): the climb of position `q` reaches `labelAt l (q / 2^l)` after `l` levels,
and its sibling there is `labelAt l` of the position beside. A heap index fixes the level and the
position (`heap_inj`), so two openings giving one heap node a digest give it the same
(`openWithHash_agree`), at positions below the leaf count, which the verifier's programs query
(`InRange`, `inRange_deferringProgram`). The rebuilt openings are a function of the position
(`openWithHash_parts`), so two queries at one position have one opening (`openWithHash_agree`), and
openings that agree are tied where they part (`openingsAgree_tie`): each one's sibling there is the
other's node, and above it they carry the same siblings. These are the checks the guest program
makes between the paths of a level's distinct positions.

`steps_of_run` follows a run on the bytes: what holds of every rebuilt opening holds at every query
step of the typed run on what it read. So the steps agree (`steps_agree_of_run`,
`openingsAgree_of_verifies`), a child the deferring verifier accepts is one the guest program accepts
(`acceptableChild_of_accepted`), and a node `NodeRelation` admits has acceptable children
(`acceptableChildren`).
-/

namespace LeanVM.Guest.Child

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.Completeness LeanVM.Guest.B1.VerifySub

@[expose] public section

/-! ## The deferring program opens in range -/

theorem noCommit_verifyBusBalance_claimed (c : BytecodeClaim) (layout : Layout) :
    NoCommit (verifyBusBalance (claimedBytecodeValue c) layout) := by
  rw [verifyBusBalance_split]
  exact NoCommit.bind (noCommit_require _) fun _ ↦ NoCommit.bind (noCommit_grind _) fun _ ↦
    NoCommit.bind (noCommit_sampleN _) fun _ ↦ NoCommit.bind noCommit_sampleE fun _ ↦
    NoCommit.bind (noCommit_gkrPhase _) fun _ ↦ noCommit_busRest c _ _ _ _ _

/-- **The deferring verifier program opens in range**, from no commitment. -/
theorem inRange_deferringProgram (c : BytecodeClaim) (bytecode : List K) (publicInput : Digest256) :
    InRange (deferringVerifierProgram c bytecode publicInput) [] fun _ _ ↦ True := by
  rw [deferredProgram_eq]
  exact InRange.bind (Q := fun _ _ ↦ True)
    (inRange_verifyExecutionClaims (noCommit_verifyBusBalance_claimed c) _ _) fun _ _ _ ↦ trivial

/-! ## One partial tree -/

/-- The position beside `j`. -/
def beside (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

/-- The node at position `i` among a level's pairs. -/
def nodeIn (pairs : List (ℕ × Digest256 × Digest256)) (i : ℕ) : Digest256 :=
  match pairs.find? (·.1 = i / 2) with
  | some (_, l, r) => if i % 2 = 0 then l else r
  | none => default

/-- The node at level `l` and position `j` of the partial tree a climb builds: among the level's
pairs, or, past the levels, among the nodes reached. -/
def labelAt (levels : List (List (ℕ × Digest256 × Digest256))) (top : List (ℕ × Digest256))
    (l j : ℕ) : Digest256 :=
  match levels[l]? with
  | some pairs => nodeIn pairs j
  | none => ((top.find? (·.1 = j)).map (·.2)).getD default

/-- A position's sibling among a level's pairs is the node beside it. -/
theorem nodeIn_beside (pairs : List (ℕ × Digest256 × Digest256)) (j : ℕ) :
    nodeIn pairs (beside j) = siblingIn pairs j := by
  have h1 : beside j / 2 = j / 2 := by unfold beside; split <;> omega
  unfold nodeIn siblingIn
  rw [h1]
  generalize List.find? _ pairs = o
  rcases o with _ | ⟨_, l, r⟩
  · rfl
  · by_cases h : j % 2 = 0
    · have h2 : ¬ beside j % 2 = 0 := by
        unfold beside
        simp only [h, ↓reduceIte]
        omega
      simp only [h, h2, ↓reduceIte]
    · have h2 : beside j % 2 = 0 := by
        unfold beside
        simp only [h, ↓reduceIte]
        omega
      simp only [h, h2, ↓reduceIte]

/-- A node among a level's pairs. -/
theorem nodeIn_eq {nodes : List (ℕ × Digest256)} {pairs : List (ℕ × Digest256 × Digest256)}
    (hp : Paired nodes pairs) {i : ℕ} {l r : Digest256} (hm : (i / 2, l, r) ∈ pairs) :
    nodeIn pairs i = if i % 2 = 0 then l else r := by
  unfold nodeIn
  rw [show pairs.find? (·.1 = i / 2) = some (i / 2, l, r) from find?_of_pairwise hp.ascending hm]

/-- **Every node of a level in ascending positions climbs along the partial tree**: after `l`
levels it is the tree's node above it, and its `l`-th sibling is the tree's node beside that. -/
theorem climbLevels_label (H : Bytes → Id Digest256) : ∀ (height : ℕ)
    {nodes : List (ℕ × Digest256)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest256 × Digest256))} {top : List (ℕ × Digest256)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevelsWithHash (m := Id) H height nodes bytes = some (levels, top, rest) →
    ∀ i d, (i, d) ∈ nodes →
      (∀ l ≤ height, climbWithHash (m := Id) H d i ((siblingsOf levels i).take l) =
        labelAt levels top l (i / 2 ^ l)) ∧
      ∀ l < height, (siblingsOf levels i).getD l default = labelAt levels top l (beside (i / 2 ^ l))
  | 0, nodes, bytes, levels, top, rest, hasc, h, i, d, hm => by
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
    obtain rfl : l = 0 := by omega
    simp only [siblingsOf_nil, List.take_nil, pow_zero, Nat.div_one, labelAt, List.getElem?_nil,
      find?_of_pairwise hasc hm, Option.map_some, Option.getD_some]
    rfl
  | height + 1, nodes, bytes, levels, top, rest, hasc, h, i, d, hm => by
    rw [climbLevelsWithHash_succ_id] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · rw [hpu] at h
      cases h
    rw [hpu] at h
    dsimp only at h
    rcases hr : climbLevelsWithHash (m := Id) H height
        (pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))) b0 with
      _ | ⟨levels', top', rest'⟩
    · rw [hr] at h
      cases h
    rw [hr] at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    have hp := pairUp_paired nodes bytes hasc hpu
    have hup : ((pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))).map
        (·.1)).Pairwise (· < ·) := by
      rw [List.map_map]
      exact hp.ascending
    obtain ⟨a, b, hab, hd⟩ := hp.holds i d hm
    have hpar : (i / 2, H (digestBytes a ++ digestBytes b)) ∈
        pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2)) :=
      List.mem_map.mpr ⟨_, hab, rfl⟩
    obtain ⟨ih1, ih2⟩ := climbLevels_label H height hup hr _ _ hpar
    have hsib : siblingIn pairs i = if i % 2 = 0 then b else a := hp.siblingIn_eq hab
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rcases l with _ | l
      · simp only [List.take_zero, pow_zero, Nat.div_one, labelAt, List.getElem?_cons_zero,
          nodeIn_eq hp hab, hd]
        rfl
      · have hstep : climbWithHash (m := Id) H d i
            (siblingIn pairs i :: (siblingsOf levels' (i / 2)).take l) =
            climbWithHash (m := Id) H (H (digestBytes a ++ digestBytes b)) (i / 2)
              ((siblingsOf levels' (i / 2)).take l) := by
          rw [hsib, ← hd]
          by_cases hi : i % 2 = 0 <;> simp only [climbWithHash, hi, ↓reduceIte] <;> rfl
        rw [siblingsOf_cons, List.take_succ_cons, hstep, ih1 l (by omega)]
        simp only [labelAt, List.getElem?_cons_succ, pow_succ', Nat.div_div_eq_div_mul]
    · rcases l with _ | l
      · rw [siblingsOf_cons, List.getD_cons_zero, pow_zero, Nat.div_one]
        simp only [labelAt, List.getElem?_cons_zero, nodeIn_beside]
      · rw [siblingsOf_cons, List.getD_cons_succ, ih2 l (by omega)]
        simp only [labelAt, List.getElem?_cons_succ, pow_succ', Nat.div_div_eq_div_mul]

/-! ## Heap indices -/

private theorem not_testBit_toNat (q l : ℕ) :
    (!q.testBit l).toNat = if q / 2 ^ l % 2 = 0 then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all

private theorem div_two_pow_succ (q l : ℕ) : q / 2 ^ (l + 1) = q / 2 ^ l / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

private theorem two_pow_sub {D l : ℕ} (hl : l < D) : 2 ^ (D - l) = 2 * 2 ^ (D - (l + 1)) := by
  rw [← pow_succ']
  congr 1
  omega

theorem div_pow_lt {D q l : ℕ} (hq : q < 2 ^ D) (hl : l ≤ D) : q / 2 ^ l < 2 ^ (D - l) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hl]
  exact hq

/-- A heap index fixes the level and the position. -/
theorem heap_inj {a b j j' : ℕ} (hj : j < 2 ^ a) (hj' : j' < 2 ^ b)
    (h : 2 ^ a + j = 2 ^ b + j') : a = b ∧ j = j' := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at this
      omega
    · exact heq
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
      rw [pow_succ] at this
      omega
  subst hab
  exact ⟨rfl, by omega⟩

theorem mem_zip_map {ps : List ℕ} {f : ℕ → Opening} {x : ℕ × Opening}
    (h : x ∈ ps.zip (ps.map f)) : x = (x.1, f x.1) ∧ x.1 ∈ ps := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, List.mem_cons_self⟩
    · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-! ## An opening's queries agree -/

/-- An opening read off the bytes: its leaf among the leaves read and its siblings in the partial
tree the climb builds. -/
theorem openWithHash_parts {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) keccak256 root height width row ps bytes = some (ops, rest)) :
    ∃ leaves b0 levels top b1,
      readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b0) ∧
      climbLevelsWithHash (m := Id) keccak256 height
        (leaves.map fun p ↦ (p.1, keccak256 (p.2.flatMap K.toBytes))) b0 = some (levels, top, b1) ∧
      ops = ps.map fun q ↦ ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ := by
  rw [openWithHash_id_eq] at h
  rcases hl : readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · rw [hl] at h
    cases h
  rw [hl] at h
  dsimp only at h
  rcases hc : climbLevelsWithHash (m := Id) keccak256 height
      (leaves.map fun p ↦ (p.1, keccak256 (p.2.flatMap K.toBytes))) b0 with _ | ⟨levels, top, b1⟩
  · rw [hc] at h
    cases h
  rw [hc] at h
  dsimp only at h
  split_ifs at h
  exact ⟨leaves, b0, levels, top, b1, rfl, hc, (Prod.mk.inj (Option.some.inj h)).1.symm⟩

/-- **The openings of one commitment, read off the bytes, agree**, at positions below its leaf
count: wherever two meet, and two queries at one position have one opening. -/
theorem openWithHash_agree {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) keccak256 root height width row ps bytes = some (ops, rest))
    (hps : ∀ q ∈ ps, q < 2 ^ height) : Limits.OpeningsAgree height (ps.zip ops) := by
  obtain ⟨leaves, b0, levels, top, b1, hl, hc, rfl⟩ := openWithHash_parts h
  refine ⟨?_, fun a ha b hb hab ↦ by rw [(mem_zip_map ha).1, (mem_zip_map hb).1, hab]⟩
  obtain ⟨new, hnew, hpos, -, -⟩ := readLeaves_eq_some _ hl
  rw [List.nil_append] at hnew
  subst hnew
  have hasc : (leaves.map (·.1)).Pairwise (· < ·) := hpos ▸ distinctPositions_pairwise ps
  have hnodes : ((leaves.map fun p ↦ (p.1, keccak256 (p.2.flatMap K.toBytes))).map
      (·.1)).Pairwise (· < ·) := by
    rw [List.map_map]
    exact hasc
  -- every node an opening gives a digest is the partial tree's, at its heap index
  have key : ∀ q ∈ ps, ∀ v d,
      Limits.OpeningGivesNode height
        (q, ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩) v d →
      ∃ l ≤ height, ∃ j < 2 ^ (height - l), v = 2 ^ (height - l) + j ∧
        d = labelAt levels top l j := by
    intro q hq v d hg
    obtain ⟨⟨q', leaf⟩, hmem, rfl⟩ : ∃ p ∈ leaves, p.1 = q :=
      List.mem_map.mp (hpos ▸ mem_distinctPositions.mpr hq)
    have hfind : leaves.find? (·.1 = q') = some (q', leaf) := find?_of_pairwise hasc hmem
    have hnode : (q', keccak256 (leaf.flatMap K.toBytes)) ∈
        leaves.map fun p ↦ (p.1, keccak256 (p.2.flatMap K.toBytes)) :=
      List.mem_map.mpr ⟨_, hmem, rfl⟩
    obtain ⟨h1, h2⟩ := climbLevels_label keccak256 height hnodes hc _ _ hnode
    have hqlt : q' < 2 ^ height := hps _ hq
    rcases hg with ⟨l, hl, rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
    · refine ⟨l, hl, q' / 2 ^ l, div_pow_lt hqlt hl, rfl, ?_⟩
      simp only [hfind, Option.map_some, Option.getD_some]
      rw [Limits.climbTo_eq_withHash]
      exact h1 l hl
    · have hlt : q' / 2 ^ l < 2 ^ (height - l) := div_pow_lt hqlt hl.le
      have hpow := two_pow_sub hl
      refine ⟨l, hl.le, beside (q' / 2 ^ l), ?_, ?_, h2 l hl⟩
      · rw [hpow] at hlt ⊢
        generalize q' / 2 ^ l = x at hlt ⊢
        generalize 2 ^ (height - (l + 1)) = e at hlt ⊢
        unfold beside
        split <;> omega
      · simp only [Limits.siblingHeapIndex, Limits.merkleHeapIndex]
        rw [not_testBit_toNat, div_two_pow_succ, hpow]
        generalize q' / 2 ^ l = x
        generalize 2 ^ (height - (l + 1)) = e
        unfold beside
        split <;> omega
  intro a ha b hb v d d' hd hd'
  obtain ⟨ea, hqa⟩ := mem_zip_map ha
  obtain ⟨eb, hqb⟩ := mem_zip_map hb
  rw [ea] at hd
  rw [eb] at hd'
  obtain ⟨l, hl, j, hj, rfl, rfl⟩ := key _ hqa _ _ hd
  obtain ⟨l', hl', j', hj', hv, rfl⟩ := key _ hqb _ _ hd'
  obtain ⟨hll, rfl⟩ := heap_inj hj hj' hv
  have : l = l' := by omega
  subst this
  rfl

/-- **Openings that agree are tied where they part.** Two of them part at level `t` (one node
above it, two at it): each one's sibling there is the other's node, and above it they carry the
same siblings. -/
theorem openingsAgree_tie {depth : ℕ} {batch : List (ℕ × Opening)}
    (hag : Limits.OpeningsAgree depth batch) {a b : ℕ × Opening} (ha : a ∈ batch) (hb : b ∈ batch)
    {t : ℕ} (ht : t < depth) (hpart : a.1 / 2 ^ (t + 1) = b.1 / 2 ^ (t + 1))
    (hne : a.1 / 2 ^ t ≠ b.1 / 2 ^ t) :
    b.2.path.getD t default =
        Limits.climbTo (merkleLeafDigest a.2.leaf) a.1 (a.2.path.take t) ∧
      a.2.path.getD t default =
        Limits.climbTo (merkleLeafDigest b.2.leaf) b.1 (b.2.path.take t) ∧
      ∀ k, t < k → k < depth → a.2.path.getD k default = b.2.path.getD k default := by
  -- at the parting level, one's sibling is the other's node
  have key : ∀ x y : ℕ, x / 2 ^ (t + 1) = y / 2 ^ (t + 1) → x / 2 ^ t ≠ y / 2 ^ t →
      Limits.siblingHeapIndex depth y t = Limits.merkleHeapIndex depth x t := by
    intro x y h1 h2
    rw [div_two_pow_succ x, div_two_pow_succ y] at h1
    simp only [Limits.siblingHeapIndex, Limits.merkleHeapIndex]
    rw [not_testBit_toNat, two_pow_sub ht, div_two_pow_succ y]
    generalize 2 ^ (depth - (t + 1)) = e
    generalize x / 2 ^ t = u at h1 h2 ⊢
    generalize y / 2 ^ t = v at h1 h2 ⊢
    split <;> omega
  refine ⟨hag.nodes b hb a ha _ _ _ (Or.inr ⟨t, ht, rfl, rfl⟩)
      (Or.inl ⟨t, ht.le, key a.1 b.1 hpart hne, rfl⟩),
    hag.nodes a ha b hb _ _ _ (Or.inr ⟨t, ht, rfl, rfl⟩)
      (Or.inl ⟨t, ht.le, key b.1 a.1 hpart.symm (Ne.symm hne), rfl⟩), fun k htk hk ↦ ?_⟩
  have hk' : a.1 / 2 ^ k = b.1 / 2 ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ k from htk)
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart]
  refine hag.nodes a ha b hb _ _ _ (Or.inr ⟨k, hk, rfl, rfl⟩) (Or.inr ⟨k, hk, ?_, rfl⟩)
  simp only [Limits.siblingHeapIndex, Limits.merkleHeapIndex]
  rw [not_testBit_toNat, not_testBit_toNat, div_two_pow_succ a.1, div_two_pow_succ b.1, hk']

/-! ## A run's query steps agree -/

/-- **What holds of every rebuilt opening holds at every query step of the typed run on what a
run on the bytes read**, along a program in range from the state's roots' heights: a property `P`
of a tree's height and its positions with their openings, at positions below the leaf count. -/
theorem steps_of_run {P : ℕ → List (ℕ × Opening) → Prop}
    (hP : ∀ {root : Digest256} {height width row : ℕ} {ps : List ℕ} {bytes rest : Bytes}
      {ops : List Opening},
      openWithHash (m := Id) keccak256 root height width row ps bytes = some (ops, rest) →
      (∀ q ∈ ps, q < 2 ^ height) → P height (ps.zip ops))
    {α : Type} {Q : α → List ℕ → Prop} :
    ∀ (p : VerifierProgram α) (hs : List ℕ) (s : VerifierProgramState)
      (r : α × VerifierProgramState), InRange p hs Q → s.roots.map (·.2.1) = hs →
      Compile.runWithHash (m := Id) keccak256 keccakF1600 p s = some r →
      ∃ (xs : List E) (os : List (List Opening)),
        r.2.read.scalars = s.read.scalars ++ xs ∧ r.2.read.openings = s.read.openings ++ os ∧
        ∀ (rest : List E) (orest : List (List Opening)),
          ∀ step ∈ Limits.queryStepsOf p ⟨s.sponge, xs ++ rest, os ++ orest, s.roots⟩,
            P step.1 step.2 := by
  intro p
  induction p with
  | ret a =>
    intro hs s r _ _ h
    obtain rfl : (a, s) = r := Option.some.inj h
    exact ⟨[], [], by simp, by simp, fun _ _ step hstep ↦ by simp [Limits.queryStepsOf] at hstep⟩
  | fail =>
    intro hs s r _ _ h
    cases h
  | read k ih =>
    intro hs s r hir hR h
    obtain ⟨x, bytes, -, hg, h⟩ :=
      (Compile.runWithHash_read_eq_some_iff keccak256 keccakF1600 k s r).mp h
    obtain ⟨xs, os, h1, h2, hsteps⟩ := ih x hs
      { s with sponge := absorb (m := Id) keccakF1600 s.sponge x dsObserve, proof := bytes,
               read := { s.read with scalars := s.read.scalars ++ [x] } } r (hir x) hR h
    refine ⟨x :: xs, os, by simpa using h1, h2, fun rest orest step hstep ↦ ?_⟩
    simp only [Limits.queryStepsOf, List.cons_append, hg] at hstep
    exact hsteps rest orest step hstep
  | sample k ih =>
    intro hs s r hir hR h
    rw [B1.runWithHash_sample] at h
    obtain ⟨xs, os, h1, h2, hsteps⟩ := ih (squeeze (m := Id) keccakF1600 s.sponge).1 hs
      { s with sponge := (squeeze (m := Id) keccakF1600 s.sponge).2 } r (hir _) hR h
    refine ⟨xs, os, h1, h2, fun rest orest step hstep ↦ ?_⟩
    have e : Limits.queryStepsOf (VerifierProgram.sample k)
        ⟨s.sponge, xs ++ rest, os ++ orest, s.roots⟩ =
        Limits.queryStepsOf (k (Id.run (squeeze keccakF1600 s.sponge)).1)
          ⟨(Id.run (squeeze keccakF1600 s.sponge)).2, xs ++ rest, os ++ orest, s.roots⟩ := rfl
    rw [e] at hstep
    exact hsteps rest orest step hstep
  | grind bits k ih =>
    intro hs s r hir hR h
    obtain ⟨n, bytes, -, hg, hp, h⟩ :=
      (Compile.runWithHash_grind_eq_some_iff keccak256 keccakF1600 bits k s r).mp h
    obtain ⟨xs, os, h1, h2, hsteps⟩ := ih hs
      { s with sponge := (absorbNonce (m := Id) keccakF1600 s.sponge n).2, proof := bytes,
               read := { s.read with scalars := s.read.scalars ++ [n] } } r hir hR h
    refine ⟨n :: xs, os, by simpa using h1, h2, fun rest orest step hstep ↦ ?_⟩
    simp only [Limits.queryStepsOf, List.cons_append, hg] at hstep
    change step ∈ (if powOk bits (absorbNonce (m := Id) keccakF1600 s.sponge n).1 = true then _
      else _) at hstep
    rw [ite_eq_left hp] at hstep
    exact hsteps rest orest step hstep
  | commit height width row k ih =>
    intro hs s r hir hR h
    obtain ⟨x0, x1, b0, b1, -, -, hg, h⟩ :=
      (Compile.runWithHash_commit_eq_some_iff keccak256 keccakF1600 height width row k s r).mp h
    obtain ⟨xs, os, h1, h2, hsteps⟩ := ih (hs ++ [height])
      { s with sponge := absorb (m := Id) keccakF1600
                 (absorb (m := Id) keccakF1600 s.sponge x0 dsObserve) x1 dsObserve,
               proof := b1,
               roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)],
               read := { s.read with scalars := s.read.scalars ++ [x0, x1] } } r hir
      (by simp [hR]) h
    refine ⟨x0 :: x1 :: xs, os, by simpa using h1, h2, fun rest orest step hstep ↦ ?_⟩
    simp only [Limits.queryStepsOf, List.cons_append, hg] at hstep
    exact hsteps rest orest step hstep
  | query i ps k ih =>
    intro hs s r hir hR h
    obtain ⟨root, height, width, row, ops, bytes, hr, hop, h⟩ :=
      (Compile.runWithHash_query_eq_some_iff keccak256 keccakF1600 i ps k s r).mp h
    obtain ⟨xs, os, h1, h2, hsteps⟩ := ih (ops.map (·.leaf)) hs
      { s with proof := bytes,
               read := { s.read with openings := s.read.openings ++ [ops] } } r (hir.2 _) hR h
    refine ⟨xs, ops :: os, h1, by simpa using h2, fun rest orest step hstep ↦ ?_⟩
    have hphase : Id.run (B1.openPhaseWithHash (m := Id) keccak256 root height width row ps ops) =
        some (ops.map (·.leaf)) := B1.openPhase_of_openWithHash keccak256 hop
    simp only [Limits.queryStepsOf, hr, List.cons_append, hphase] at hstep
    rcases List.mem_cons.mp hstep with rfl | hstep
    · have hgi : hs.getD i 0 = height := by
        rw [← hR]
        simp [List.getD_eq_getElem?_getD, hr]
      exact hP hop fun q hq ↦ hgi ▸ hir.1 q hq
    · exact hsteps rest orest step hstep

/-- **Every query step of the typed run on what a run on the bytes read agrees**
(`steps_of_run`). -/
theorem steps_agree_of_run {α : Type} {Q : α → List ℕ → Prop} (p : VerifierProgram α)
    (hs : List ℕ) (s : VerifierProgramState) (r : α × VerifierProgramState)
    (hir : InRange p hs Q) (hR : s.roots.map (·.2.1) = hs)
    (hrun : Compile.runWithHash (m := Id) keccak256 keccakF1600 p s = some r) :
    ∃ (xs : List E) (os : List (List Opening)),
      r.2.read.scalars = s.read.scalars ++ xs ∧ r.2.read.openings = s.read.openings ++ os ∧
      ∀ (rest : List E) (orest : List (List Opening)),
        ∀ step ∈ Limits.queryStepsOf p ⟨s.sponge, xs ++ rest, os ++ orest, s.roots⟩,
          Limits.OpeningsAgree step.1 step.2 :=
  steps_of_run (P := Limits.OpeningsAgree) openWithHash_agree p hs s r hir hR hrun

/-! ## Acceptable children -/

/-- **The openings of a child the deferring verifier accepts agree**: at every query step of its
typed run. -/
theorem openingsAgree_of_verifies {bytecode : List K} {iv : Digest256} {child : Child}
    (hv : verifyDeferred bytecode iv (statementDigest iv child.statement) child.freshClaim
      child.proof = true) :
    ∀ step ∈ Limits.queryStepsOf
      (deferringVerifierProgram child.freshClaim bytecode (statementDigest iv child.statement))
        (Coverage.childVerifierStart bytecode iv child),
      Limits.OpeningsAgree step.1 step.2 := by
  obtain ⟨s, -, hrun, -, hread, -⟩ := child_accepts hv
  obtain ⟨xs, os, h1, h2, hsteps⟩ :=
    steps_agree_of_run _ [] _ _ (inRange_deferringProgram _ _ _) rfl hrun
  obtain rfl : s.read.scalars = xs := h1
  obtain rfl : s.read.openings = os := h2
  intro step hstep
  rw [Coverage.childVerifierStart_of_read hread] at hstep
  have := hsteps [] [] step
  simp only [List.append_nil] at this
  exact this hstep

/-- **A child the deferring verifier accepts is one the guest program accepts**, for a bytecode of
`2^23` words. -/
theorem acceptableChild_of_accepted {bytecode : List K} (hbl : bytecode.length = 2 ^ 23)
    {iv : Digest256} {child : Child}
    (hshape : child.statement.deferredClaim.HasBytecodeShape bytecode)
    (hv : verifyDeferred bytecode iv (statementDigest iv child.statement) child.freshClaim
      child.proof = true) :
    AcceptableChild bytecode iv child where
  deferredClaimShaped := hshape
  verifies := hv
  stackLogAtLeastMinimum _ _ h :=
    let ⟨_, _, hb⟩ := built_of_announced h
    stackLog_ge_of_buildLayout hbl hb
  streamWithinCap := childStream_le bytecode iv child
  openingsAgree := openingsAgree_of_verifies hv

/-- **The children of a node `NodeRelation` admits are children the guest program accepts**, for a
bytecode of `2^23` words. -/
theorem acceptableChildren {bytecode : List K} (hbl : bytecode.length = 2 ^ 23)
    {iv : Digest256} {statement : NodeStatement} {witness : NodeWitness}
    (hrel : NodeRelation bytecode iv statement witness) : ChildrenOk bytecode iv witness := by
  intro child hchild
  have hshape := (hrel.child_shapes child hchild).2
  unfold NodeRelation at hrel
  exact acceptableChild_of_accepted hbl hshape (hrel.2.2.1 child hchild)

end
end LeanVM.Guest.Child
