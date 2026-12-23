/-
  LeanVM.Guest.Pcs.Counts

  What a run of a leanPCS opening reads, counted along its skeleton: its scalars, and each
  opening's queries, their leaves, their paths and their positions' range, for every size.
-/

module

public import LeanVM.Guest.Pcs.SkelBytes
public import LeanVM.Protocol.Pcs.OpenLength

/-!
# The counts and the ranges of an opening's run

A typed run that returns performs its program's skeleton (`fits_typedHist`), and the skeleton
fixes what the run takes: the scalars (`skScalars`: one a read and a nonce, two a commitment's
root) and, for each opening, its commitment's tree and the depth and the count its positions are
sampled at (`skQueries`).

* **`reads_of_fits`**: a typed run along a skeleton takes exactly `skScalars` scalars and one phase
  an opening, each phase the opening's (`SkQuery.Opens`): at the positions its context's challenges
  give, its leaves and paths of its commitment's shape;
* `SkQuery.Opens.length`, `SkQuery.Opens.lt`: such a phase has one opening a query, at positions
  below `2^depth` (`length_positionsOf`, `positionsOf_lt`);
* `openScalars n`, `openQueries n`: the scalars and the openings of an opening of `2^n` words;
  `openScalars_le`: at most `137` scalars;
* **`whirOpen_reads`**: a typed run of the opening of `2^n` words takes exactly `openScalars n`
  scalars and `levelCount n` phases, phase `i` of `levelQueries n i` openings, each a leaf of
  `levelWidth i` words and a path of `levelDepth n i` siblings at a position below
  `2^(levelDepth n i)`;
* `openQueryCount_le`, `whirOpen_queryCount`: such a run opens at most `492` queries;
* `length_skelBytes_le`, **`length_proofOfRead_le`**: the bytes of the proof written from such a
  run, at most `openBytesBound n`, itself at most `804656`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Guest.B1.Whir (WhirEnd)
open LeanVM.Guest.B1 (LeafShaped)

/-! ## The positions -/

/-- **The positions' loop gives every position**, where a challenge gives at least one and the
challenges are as many as the loop draws. -/
theorem length_positionsOf {depth : ℕ} (h1 : 1 ≤ depth) (h192 : depth ≤ 192) :
    ∀ (fuel remaining : ℕ) (cs : List E), remaining ≤ fuel →
      sqSamples depth fuel remaining ≤ cs.length →
      (positionsOf depth fuel remaining cs).length = remaining
  | 0, remaining, cs, hf, _ => by
    obtain rfl : remaining = 0 := by omega
    simp [positionsOf]
  | fuel + 1, remaining, cs, hf, hcs => by
    by_cases hr : remaining = 0
    · subst hr
      cases cs <;> simp [positionsOf]
    · rw [sqSamples, ite_eq_right hr] at hcs
      rcases cs with _ | ⟨c, cs⟩
      · simp at hcs
      · have hd : 1 ≤ 192 / depth := (Nat.one_le_div_iff (by omega)).mpr h192
        have ih := length_positionsOf h1 h192 fuel (remaining - min (192 / depth) remaining) cs
          (by omega) (by rw [List.length_cons] at hcs; omega)
        simp only [positionsOf, hr, ↓reduceIte, List.length_append, List.length_map,
          List.length_range, ih]
        omega

/-! ## What a skeleton's walk takes -/

/-- The scalars a walk of a skeleton takes: one a read and a nonce, two a commitment's root. -/
def skScalars : List Op → ℕ
  | [] => 0
  | .read :: sk => skScalars sk + 1
  | .sample :: sk => skScalars sk
  | .grind _ :: sk => skScalars sk + 1
  | .commit _ _ _ :: sk => skScalars sk + 2
  | .query _ _ _ :: sk => skScalars sk

/-- An opening of a skeleton: its commitment's tree, the depth and the count its positions are
sampled at, and the number of challenges of its context. -/
structure SkQuery where
  /-- The height of the commitment's tree. -/
  height : ℕ
  /-- The words of a leaf. -/
  width : ℕ
  /-- The words of a leaf the proof carries. -/
  row : ℕ
  depth : ℕ
  count : ℕ
  context : ℕ

/-- The openings of a skeleton, in order, from a context of `c` challenges and commitments of
shapes `shapes` (height, leaf width, row width). -/
def skQueries : List Op → ℕ → List (ℕ × ℕ × ℕ) → List SkQuery
  | [], _, _ => []
  | .read :: sk, c, shapes => skQueries sk c shapes
  | .sample :: sk, c, shapes => skQueries sk (c + 1) shapes
  | .grind _ :: sk, _, shapes => skQueries sk 0 shapes
  | .commit h w r :: sk, _, shapes => skQueries sk 0 (shapes ++ [(h, w, r)])
  | .query i depth count :: sk, c, shapes =>
    ⟨(shapes.getD i (0, 0, 0)).1, (shapes.getD i (0, 0, 0)).2.1, (shapes.getD i (0, 0, 0)).2.2,
      depth, count, c⟩ :: skQueries sk 0 shapes

/-- **A phase of openings is the opening `q` of a skeleton**: at the positions its context's
challenges give, each leaf and path of the commitment's shape. -/
def SkQuery.Opens (q : SkQuery) (phase : List Opening) : Prop :=
  (∃ cs : List E, cs.length = q.context ∧
      phase.map Opening.leafIndex = positionsOf q.depth q.count q.count cs) ∧
    ∀ o ∈ phase, LeafShaped q.width q.row o.leaf ∧ o.path.length = q.height

/-- Such a phase has one opening a query. -/
theorem SkQuery.Opens.length {q : SkQuery} {phase : List Opening} (h : q.Opens phase)
    (h1 : 1 ≤ q.depth) (h192 : q.depth ≤ 192)
    (hc : sqSamples q.depth q.count q.count ≤ q.context) : phase.length = q.count := by
  obtain ⟨⟨cs, hcs, hp⟩, -⟩ := h
  rw [← List.length_map (f := Opening.leafIndex), hp,
    length_positionsOf h1 h192 _ _ _ le_rfl (hcs ▸ hc)]

/-- Such a phase's positions are below `2^depth`. -/
theorem SkQuery.Opens.lt {q : SkQuery} {phase : List Opening} (h : q.Opens phase) :
    ∀ o ∈ phase, o.leafIndex < 2 ^ q.depth := by
  obtain ⟨⟨cs, -, hp⟩, -⟩ := h
  intro o ho
  exact positionsOf_lt _ _ _ _ _ (hp ▸ List.mem_map_of_mem ho)

section Run

variable (H : Bytes → Digest320) (F : KeccakState → KeccakState)

/-- **What a typed run takes along a skeleton**: where a typed run returns and the program performs
the skeleton `sk` along its history, from the context `cs`, the run takes `skScalars sk` scalars
and one phase an opening of `sk`, each the opening's (`SkQuery.Opens`). -/
theorem reads_of_fits {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState) (sk : List Op)
    (cs : List E) (a : α) (st' : TypedState), runTyped (m := Id) H F p st = some (a, st') →
    Fits cs p (typedHist F p st) sk →
    st.stream.length = skScalars sk + st'.stream.length ∧
      ∃ used : List (List Opening), st.openings = used ++ st'.openings ∧
        List.Forall₂ SkQuery.Opens (skQueries sk cs.length (st.roots.map (·.2))) used := by
  induction p with
  | ret b =>
    intro st sk cs a st' h hf
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [typedHist, Fits] at hf
    subst hf
    exact ⟨by simp [skScalars], [], rfl, .nil⟩
  | fail => intro st sk cs a st' h; cases h
  | read k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · simp only [typedHist, hs] at hf
      rcases sk with _ | ⟨op, sk⟩
      · rw [Fits] at hf; exact hf.elim
      · rw [Fits] at hf
        obtain ⟨hop, p', hp', hf⟩ := hf
        cases op <;> simp only [opFits] at hop
        simp only [VerifierProgram.after, Option.some.injEq] at hp'
        subst hp'
        obtain ⟨h1, used, h2, h3⟩ := ih x _ sk _ a st' h hf
        exact ⟨by rw [List.length_cons, skScalars, show xs.length = _ from h1]; omega, used, h2, h3⟩
    · cases h
  | sample k ih =>
    intro st sk cs a st' h hf
    simp only [typedHist] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      obtain ⟨h1, used, h2, h3⟩ := ih _ _ sk _ a st' h hf
      exact ⟨h1, used, h2, h3⟩
  | grind bits k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨n, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · simp only [typedHist, hs] at hf
        rcases sk with _ | ⟨op, sk⟩
        · rw [Fits] at hf; exact hf.elim
        · rw [Fits] at hf
          obtain ⟨hop, p', hp', hf⟩ := hf
          cases op <;> simp only [opFits] at hop
          simp only [VerifierProgram.after, ↓reduceIte, Option.some.injEq] at hp'
          subst hp'
          obtain ⟨h1, used, h2, h3⟩ := ih _ sk _ a st' h hf
          exact ⟨by rw [List.length_cons, skScalars, show xs.length = _ from h1]; omega, used, h2,
            h3⟩
      · cases h
    · cases h
  | commit ht w r k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    split_ifs at h
    simp only [typedHist, hs] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      obtain ⟨rfl, rfl, rfl⟩ := hop
      simp only [VerifierProgram.after, and_self, ↓reduceIte, Option.some.injEq] at hp'
      subst hp'
      obtain ⟨h1, used, h2, h3⟩ := ih _ sk _ a st' h hf
      refine ⟨by rw [List.length_cons, List.length_cons, skScalars, show xs.length = _ from h1]
                 omega, used, h2, ?_⟩
      have h3' : List.Forall₂ SkQuery.Opens (skQueries sk 0
          ((st.roots ++ [(rootOfScalars (x0, x1), ht, w, r)]).map (·.2))) used := h3
      rwa [List.map_append, List.map_cons, List.map_nil] at h3'
  | query i ps k ih =>
    intro st sk cs a st' h hf
    obtain ⟨root, height, width, row, phase, restO, rows, hroot, hop, hphase, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    obtain rfl := openPhase_rows H hphase
    obtain ⟨hshape, hidx, -⟩ := openPhase_some H hphase
    simp only [typedHist, hop] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hopf, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hopf
      obtain ⟨rfl, hps⟩ := hopf
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      obtain ⟨h1, used, h2, h3⟩ := ih _ _ sk _ a st' hrun hf
      have hshapeAt : (st.roots.map (·.2)).getD i (0, 0, 0) = (height, width, row) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hroot]
        rfl
      have h2' : restO = used ++ st'.openings := h2
      refine ⟨h1, phase :: used, by rw [hop, h2']; rfl, ?_⟩
      rw [skQueries, hshapeAt]
      exact .cons ⟨⟨cs.reverse, List.length_reverse, hidx.trans hps⟩, hshape⟩ h3

end Run

/-! ## Every size -/

/-- The scalars an opening of `2^n` words reads. -/
def openScalars (n : ℕ) : ℕ := skScalars (skOpen n)

/-- The openings of an opening of `2^n` words, from the commitment's tree. -/
def openQueries (n : ℕ) : List SkQuery := skQueries (skOpen n) 0 [(levelDepth n 0, 64, 64)]

/-- Whether the opening of `2^n` words opens, at level `i`, a tree of height `levelDepth n i` and
leaves of `levelWidth i` words, carried whole, at `levelQueries n i` positions of as many bits as
the tree is high, drawn from enough challenges. -/
def openQueriesCheck (n : ℕ) : Bool :=
  ((openQueries n).all fun q ↦ decide (q.depth = q.height ∧ 1 ≤ q.depth ∧ q.depth ≤ 192 ∧
      sqSamples q.depth q.count q.count ≤ q.context)) &&
    decide ((openQueries n).map (fun q ↦ (q.height, q.width, q.row, q.count)) =
      (List.range (levelCount n)).map fun i ↦
        (levelDepth n i, levelWidth i, levelWidth i, levelQueries n i))

theorem openQueriesCheck_all : (List.range' 16 17).all openQueriesCheck = true := by
  decide +kernel

theorem openScalarsCheck_all :
    (List.range' 16 17).all (fun n ↦ decide (openScalars n ≤ 137)) = true := by decide +kernel

/-- **An opening of `2^n` words reads at most `137` scalars**, for `16 ≤ n ≤ 32`. -/
theorem openScalars_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : openScalars n ≤ 137 :=
  of_decide_eq_true
    (List.all_eq_true.mp openScalarsCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

/-- **What a typed run of the opening of `2^n` words takes**, from the commitment's tree: exactly
`openScalars n` scalars and `levelCount n` phases of openings; phase `i` has `levelQueries n i`
openings, each a leaf of `levelWidth i` words and a path of `levelDepth n i` siblings, at a
position below `2^(levelDepth n i)`. -/
theorem whirOpen_reads (H : Bytes → Digest320) (F : KeccakState → KeccakState) {n : ℕ}
    (h16 : 16 ≤ n) (h32 : n ≤ 32) {value oodValue : E} {sponge : Sponge} {root : Digest320}
    {xs : List E} {os : List (List Opening)} {a : E × WhirEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) H F (whirOpen (levelsOf n) n value oodValue)
      ⟨sponge, xs, os, [(root, levelDepth n 0, 64, 64)]⟩ = some (a, st')) :
    xs.length = openScalars n + st'.stream.length ∧
      ∃ used : List (List Opening), os = used ++ st'.openings ∧ used.length = levelCount n ∧
        ∀ i (hi : i < used.length), used[i].length = levelQueries n i ∧
          ∀ o ∈ used[i], o.leaf.length = levelWidth i ∧ o.path.length = levelDepth n i ∧
            o.leafIndex < 2 ^ levelDepth n i := by
  obtain ⟨h1, used, h2, h3⟩ := reads_of_fits H F _ _ _ _ _ _ hrun
    (fits_typedHist H F (skel_whirOpen (levelsOf n) n value oodValue []) hrun)
  have hcheck := List.all_eq_true.mp openQueriesCheck_all n
    (List.mem_range'_1.mpr ⟨h16, by omega⟩)
  rw [openQueriesCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hok, hmap⟩ := hcheck
  have hlen : (openQueries n).length = levelCount n := by
    have := congrArg List.length hmap
    simpa using this
  obtain ⟨hl, hget⟩ := List.forall₂_iff_get.mp (show List.Forall₂ SkQuery.Opens (openQueries n)
    used from h3)
  refine ⟨h1, used, h2, by rw [← hl, hlen], fun i hi ↦ ?_⟩
  have hi' : i < (openQueries n).length := by rw [hl]; exact hi
  have hopens := hget i hi' hi
  have hq := List.all_eq_true.mp hok _ (List.get_mem (openQueries n) ⟨i, hi'⟩)
  rw [decide_eq_true_eq] at hq
  obtain ⟨hdh, hd1, hd192, hctx⟩ := hq
  have hat : ((openQueries n).get ⟨i, hi'⟩).height = levelDepth n i ∧
      ((openQueries n).get ⟨i, hi'⟩).width = levelWidth i ∧
      ((openQueries n).get ⟨i, hi'⟩).row = levelWidth i ∧
      ((openQueries n).get ⟨i, hi'⟩).count = levelQueries n i := by
    have := congrArg (·[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_range (hlen ▸ hi'), Option.map_some,
      List.getElem?_eq_getElem hi'] at this
    simpa [Prod.ext_iff] using this
  obtain ⟨hh, hw, hr, hc⟩ := hat
  refine ⟨by rw [← hc]; exact hopens.length hd1 hd192 hctx, fun o ho ↦ ?_⟩
  have hs := hopens.2 o ho
  refine ⟨?_, by rw [← hh]; exact hs.2, by rw [← hh, ← hdh]; exact hopens.lt o ho⟩
  have := hs.1.1
  rw [hw, hr] at this
  omega

/-- The queries of an opening of `2^n` words, over its levels. -/
def openQueryCount (n : ℕ) : ℕ := ((List.range (levelCount n)).map (levelQueries n)).sum

theorem openQueryCountCheck_all :
    (List.range' 16 17).all (fun n ↦ decide (openQueryCount n ≤ 492)) = true := by decide +kernel

/-- **An opening of `2^n` words has at most `492` queries**, over its levels, for `16 ≤ n ≤ 32`. -/
theorem openQueryCount_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : openQueryCount n ≤ 492 :=
  of_decide_eq_true
    (List.all_eq_true.mp openQueryCountCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

/-- **A typed run of the opening of `2^n` words opens `openQueryCount n` queries**, over the phases
it takes. -/
theorem whirOpen_queryCount (H : Bytes → Digest320) (F : KeccakState → KeccakState) {n : ℕ}
    (h16 : 16 ≤ n) (h32 : n ≤ 32) {value oodValue : E} {sponge : Sponge} {root : Digest320}
    {xs : List E} {os : List (List Opening)} {a : E × WhirEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) H F (whirOpen (levelsOf n) n value oodValue)
      ⟨sponge, xs, os, [(root, levelDepth n 0, 64, 64)]⟩ = some (a, st')) :
    ∃ used : List (List Opening), os = used ++ st'.openings ∧
      (used.map List.length).sum = openQueryCount n := by
  obtain ⟨-, used, h2, h3, h4⟩ := whirOpen_reads H F h16 h32 hrun
  refine ⟨used, h2, congrArg List.sum (List.ext_getElem (by simp [h3]) fun i hi _ ↦ ?_)⟩
  have hi' : i < used.length := by simpa using hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range, (h4 i hi').1]

/-! ## The bytes -/

/-- The bytes of a phase's openings, each written whole: `8` a leaf's word, `40` a sibling. -/
def phaseBytes (phase : List Opening) : ℕ :=
  (phase.map fun o ↦ 8 * o.leaf.length + 40 * o.path.length).sum

/-- The bytes of the phases' openings. -/
def phasesBytes (os : List (List Opening)) : ℕ := (os.map phaseBytes).sum

theorem phasesBytes_cons (phase : List Opening) (os : List (List Opening)) :
    phasesBytes (phase :: os) = phaseBytes phase + phasesBytes os := by
  simp [phasesBytes]

theorem phasesBytes_append (os os' : List (List Opening)) :
    phasesBytes (os ++ os') = phasesBytes os + phasesBytes os' := by
  simp [phasesBytes]

/-- A phase of openings of one size is `8 * width + 40 * height` bytes an opening. -/
theorem phaseBytes_eq {width height : ℕ} : ∀ {phase : List Opening},
    (∀ o ∈ phase, o.leaf.length = width ∧ o.path.length = height) →
    phaseBytes phase = phase.length * (8 * width + 40 * height)
  | [], _ => by simp [phaseBytes]
  | o :: phase, h => by
    have ho := h o List.mem_cons_self
    have ih := phaseBytes_eq (phase := phase) fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')
    unfold phaseBytes at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, ho.1, ho.2, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

/-- A phase of openings of one shape is at least `8 * row + 40 * height` bytes an opening. -/
theorem le_phaseBytes {width row height : ℕ} {phase : List Opening}
    (h : ∀ o ∈ phase, LeafShaped width row o.leaf ∧ o.path.length = height) :
    phase.length * (8 * row + 40 * height) ≤ phaseBytes phase := by
  rw [phaseBytes_eq fun o ho ↦ ⟨(h o ho).1.1, (h o ho).2⟩]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem length_toBytes (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, wordBytes]

section Length

variable (H : Bytes → Digest320) (F : KeccakState → KeccakState)

/-- **The walk's bytes along a typed run**: `24` a scalar the run read, and at most `phasesBytes`
of the phases it opened. -/
theorem length_skelBytes_le {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState)
    (sk : List Op) (cs : List E) (a : α) (st' : TypedState),
    runTyped (m := Id) H F p st = some (a, st') → Fits cs p (typedHist F p st) sk →
    (skelBytes H sk st.roots st.stream st.openings).1.length +
        (skelBytes H sk st.roots st.stream st.openings).2.length + 24 * st'.stream.length +
        phasesBytes st'.openings ≤ 24 * st.stream.length + phasesBytes st.openings := by
  induction p with
  | ret b0 =>
    intro st sk cs a st' h hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [typedHist, Fits] at hf
    subst hf
    rw [skelBytes]
    simp
  | fail => intro st sk cs a st' h; cases h
  | read k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · simp only [typedHist, hs] at hf
      rcases sk with _ | ⟨op, sk⟩
      · rw [Fits] at hf; exact hf.elim
      · rw [Fits] at hf
        obtain ⟨hop, p', hp', hf⟩ := hf
        cases op <;> simp only [opFits] at hop
        simp only [VerifierProgram.after, Option.some.injEq] at hp'
        subst hp'
        have ih' : (skelBytes H sk st.roots xs st.openings).1.length +
            (skelBytes H sk st.roots xs st.openings).2.length + 24 * st'.stream.length +
            phasesBytes st'.openings ≤ 24 * xs.length + phasesBytes st.openings :=
          ih x _ sk _ a st' h hf
        rw [skelBytes]
        dsimp only
        rw [List.length_append, length_toBytes, List.length_cons]
        omega
    · cases h
  | sample k ih =>
    intro st sk cs a st' h hf
    simp only [typedHist] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      rw [skelBytes]
      exact ih (squeeze (m := Id) F st.sponge).1
        { st with sponge := (squeeze (m := Id) F st.sponge).2 } sk _ a st' h hf
  | grind bits k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨n, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · simp only [typedHist, hs] at hf
        rcases sk with _ | ⟨op, sk⟩
        · rw [Fits] at hf; exact hf.elim
        · rw [Fits] at hf
          obtain ⟨hop, p', hp', hf⟩ := hf
          cases op <;> simp only [opFits] at hop
          simp only [VerifierProgram.after, ↓reduceIte, Option.some.injEq] at hp'
          subst hp'
          have ih' : (skelBytes H sk st.roots xs st.openings).1.length +
              (skelBytes H sk st.roots xs st.openings).2.length +
              24 * st'.stream.length + phasesBytes st'.openings ≤
              24 * xs.length + phasesBytes st.openings := ih _ sk _ a st' h hf
          rw [skelBytes]
          dsimp only
          rw [List.length_append, length_toBytes, List.length_cons]
          omega
      · cases h
    · cases h
  | commit ht w r k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    split_ifs at h
    simp only [typedHist, hs] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      obtain ⟨rfl, rfl, rfl⟩ := hop
      simp only [VerifierProgram.after, and_self, ↓reduceIte, Option.some.injEq] at hp'
      subst hp'
      have ih' : (skelBytes H sk (st.roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs
          st.openings).1.length +
          (skelBytes H sk (st.roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs
            st.openings).2.length + 24 * st'.stream.length + phasesBytes st'.openings ≤
          24 * xs.length + phasesBytes st.openings := ih _ sk _ a st' h hf
      rw [skelBytes]
      dsimp only
      rw [List.length_append, List.length_append, length_toBytes, length_toBytes,
        List.length_cons, List.length_cons]
      omega
  | query i ps k ih =>
    intro st sk cs a st' h hf
    obtain ⟨root, height, width, row, phase, restO, rows, hroot, hop, hphase, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    obtain rfl := openPhase_rows H hphase
    obtain ⟨hshape, -, -⟩ := openPhase_some H hphase
    simp only [typedHist, hop] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hopf, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hopf
      obtain ⟨rfl, -⟩ := hopf
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      have ih' : (skelBytes H sk st.roots st.stream restO).1.length +
          (skelBytes H sk st.roots st.stream restO).2.length + 24 * st'.stream.length +
          phasesBytes st'.openings ≤ 24 * st.stream.length + phasesBytes restO :=
        ih _ _ sk _ a st' hrun hf
      have h1 := length_prunedOfOpenings_le H root height row phase
      have h2 := le_phaseBytes hshape
      rw [hop, skelBytes, hroot]
      dsimp only
      rw [List.length_append, phasesBytes_cons]
      omega

end Length

/-- The bytes of the leaves and the siblings of an opening of `2^n` words, each query's written
whole. -/
def openPhasesBytes (n : ℕ) : ℕ :=
  ((List.range (levelCount n)).map fun i ↦
    levelQueries n i * (8 * levelWidth i + 40 * levelDepth n i)).sum

/-- The most bytes a proof of an opening of `2^n` words has: `24` a scalar, and every query's leaf
and path written whole. -/
def openBytesBound (n : ℕ) : ℕ := 24 * openScalars n + openPhasesBytes n

theorem openBytesBoundCheck_all :
    (List.range' 16 17).all (fun n ↦ decide (openBytesBound n ≤ 804656)) = true := by
  decide +kernel

/-- The bound is at most `804656` bytes, for `16 ≤ n ≤ 32`. -/
theorem openBytesBound_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : openBytesBound n ≤ 804656 :=
  of_decide_eq_true
    (List.all_eq_true.mp openBytesBoundCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

/-- **The proof written from what a run read is short**: where a typed run of the opening of `2^n`
words returns, `proofOfRead` has at most `openBytesBound n` bytes. -/
theorem length_proofOfRead_le (H : Bytes → Digest320) (F : KeccakState → KeccakState) {n : ℕ}
    (h16 : 16 ≤ n) (h32 : n ≤ 32) {value oodValue : E} {sponge : Sponge} {root : Digest320}
    {xs : List E} {os : List (List Opening)} {a : E × WhirEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) H F (whirOpen (levelsOf n) n value oodValue)
      ⟨sponge, xs, os, [(root, levelDepth n 0, 64, 64)]⟩ = some (a, st')) :
    (proofOfRead n root xs os).length ≤ openBytesBound n := by
  obtain ⟨h1, used, h2, h3, h4⟩ := whirOpen_reads H F h16 h32 hrun
  have hlen := length_skelBytes_le H F _ _ _ _ _ _ hrun
    (fits_typedHist H F (skel_whirOpen (levelsOf n) n value oodValue []) hrun)
  have hused : phasesBytes used = openPhasesBytes n := by
    unfold phasesBytes openPhasesBytes
    refine congrArg List.sum (List.ext_getElem (by simp [h3]) fun i hi _ ↦ ?_)
    have hi' : i < used.length := by simpa using hi
    rw [List.getElem_map, List.getElem_map, List.getElem_range,
      phaseBytes_eq fun o ho ↦ ⟨((h4 i hi').2 o ho).1, ((h4 i hi').2 o ho).2.1⟩, (h4 i hi').1]
  have hos : phasesBytes os = phasesBytes used + phasesBytes st'.openings := by
    rw [h2, phasesBytes_append]
  rw [proofOfRead, skelBytesF_eq H, List.length_append, openBytesBound, ← hused, skOpen]
  dsimp only at hlen
  omega

end LeanPcs

end
