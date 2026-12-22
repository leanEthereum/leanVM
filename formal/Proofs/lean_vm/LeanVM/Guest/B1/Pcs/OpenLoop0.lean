/-
  LeanVM.Guest.B1.Pcs.OpenLoop0

  `pcs_open`'s loop over the levels between the first and the final one, complete and placed, from
  `pcs_level`'s placed statement at each level.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenLoop1
public import LeanVM.Guest.B1.Pcs.OpenChainC
public import LeanVM.Guest.B1.Pcs.OpeningPlaced
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `pcs_open`'s first loop

`pcs_open_loop0(xl, last, chain, levels, pt, tabs)` calls `pcs_level` on level `i`'s record, shape
and place in `pt`, at the counter `xl = g^i`, then itself at `xl · g` unless that is `last`. Its
body loads nothing and has no buffer. A level stores, in its record, pointers into its own block
and the next level's start, and the next level reads the run of its last permutation: the level is
a callee with a demand, and the loop returns its levels' layouts.

* `levelDem`, `LevelDemOut`, `pcs_level_dem`: the cells of its record a level asks of its caller,
  and `pcs_level` as a callee with that demand, from its placed statement;
* `levelNext`, `levelNext_start`: what the next level reads of a level;
* `levelsFix`: the words the levels read of their caller that no level writes for another;
* `levelOutL`, `levelsOutL`, `levelsDem`, `Loop0Out`: what the loop hands back, the levels'
  returned layouts in order, and what it asks, their demands in order; `length_levelsOutL`,
  `length_levelsDem`, `levelsOutL_drop`, `levelsDem_drop`: their entries by level;
* `openLoop0Pre`, `loop0Val`, `loop0_holds`: the body before its tail call and the honest
  valuation at a counter, on which the body holds whatever its callees are;
* **`openLoop0_complete`**, `openLoop0_placed`: on a chain of accepted levels from level `i ≥ 1`,
  the loop is complete, by a tree of the shape `levelsShp n Hs.length i` that pops the levels'
  Merkle hints and is exact at every node, within the shape's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

/-! ## A level as a callee with a demand -/

/-- **The cells of its record a level asks of its caller**, the level entered at `fp`, its record
at `lvE`, the stream's cursor at `curE`: its glue cells (the pointers to its two buffers, `λ`, its
inverse and the scale), then the next level's start (the pointer to the run of `λ`'s permutation,
the cursor past the level's words, the claim plus `λ` times the out-of-domain value, the next
root's scalars). -/
noncomputable def levelDem (H : LevelHonest) (n i lvE curE fp : ℕ) : Layout :=
  [(lvE + lvQueries, [ptr (levelQueriesAt i fp),
      H.lam (levelVars n i) (levelSqueezes n i), H.lamInv (levelVars n i) (levelSqueezes n i),
      H.lam (levelVars n i) (levelSqueezes n i) * H.lam (levelVars n i) (levelSqueezes n i) *
        H.lam (levelVars n i) (levelSqueezes n i) ^ levelQueries n i,
      ptr (levelOodAt i fp)]),
    (lvE + pcsLv, [ptr (levelFsAt i fp), ptr (curE + levelWordsLen n i),
      H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0, H.x0, H.x1])]

/-- What a level hands back and asks, entered at `fp`: `LevelOut`, and the demand `levelDem`. -/
abbrev LevelDemOut (H : LevelHonest) (n i lvE curE : ℕ) :
    ℕ → List E → Layout → Layout → Prop := fun fp rets Lout Ldem ↦
  LevelOut H n i fp rets Lout ∧ Ldem = levelDem H n i lvE curE fp

/-- **`pcs_level` is a callee with a demand**, from its placed statement: on any layout holding
the tables, the level's start, its counts' cells of the shape record, its sponge's cells, the
stream's words it reads and the fold challenges it writes, the cells of its record that hold
pointers into its block or the next level's start are its demand. -/
theorem pcs_level_dem {H : LevelHonest} {n i : ℕ} (hP : PcsLevelPlaced H n i)
    (lvE lsE ptE sqE fsE curE : ℕ) (Lfix : Layout) (hsq : (sqE, expTabAllWords) ∈ Lfix)
    (hstart : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lfix)
    (hq : (lsE + lsQ, [gen ^ levelQueries n i]) ∈ Lfix)
    (hsqz : (lsE + lsSqz, [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i,
      gen ^ levelPair n i, gen ^ (levelCapDepth n i - pcsCapMin),
      gen ^ (levelWindows n i - 1)]) ∈ Lfix)
    (hmu : (lsE + lsMusel, [gen ^ (levelVars n i - pcsMuMin), gen ^ levelVars n i]) ∈ Lfix)
    (hfs : (fsE, cellsList H.S) ∈ Lfix) (hcur : (curE, H.words n i) ∈ Lfix)
    (hpt : (ptE, H.alphas) ∈ Lfix) :
    ∃ v, (levelShp n i).eval true wcertOf B2C.fs = some v ∧
      CompleteAtDem B2C.fs B2C.cert 16 (levelFn i) (fun _ ↦ Lfix)
        [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt] (LevelDemOut H n i lvE curE)
        (PlacedT (levelShp n i) (Prover.pcsLevelHints (decide (i = 0)) H.openings)) v := by
  have hcurs : curE + roundLen (levelFoldGrind n i) * levelFold i + 4 =
      curE + levelWordsLen n i := Nat.add_assoc _ _ _
  obtain ⟨v, hv, hc⟩ := hP lvE lsE ptE sqE fsE curE
    (fun fp ↦ Lfix ++ levelDem H n i lvE curE fp)
    (fun _ ↦ List.mem_append_left _ hsq) (fun _ ↦ List.mem_append_left _ hstart)
    (fun _ ↦ List.mem_append_right _ (.head _))
    (fun _ ↦ List.mem_append_right _ (by rw [hcurs]; exact .tail _ (.head _)))
    (fun _ ↦ List.mem_append_left _ hq) (fun _ ↦ List.mem_append_left _ hsqz)
    (fun _ ↦ List.mem_append_left _ hmu) (fun _ ↦ List.mem_append_left _ hfs)
    (fun _ ↦ List.mem_append_left _ hcur) (fun _ ↦ List.mem_append_left _ hpt)
  refine ⟨v, hv, fun fp ↦ ?_⟩
  obtain ⟨m, Lown, rets, Lout, hm, ho, hw, hd, hr⟩ := hc fp
  refine ⟨m, Lown, rets, Lout, levelDem H n i lvE curE fp, hm, ⟨ho, rfl⟩, hw, hd,
    fun rd hl hmem ↦ ?_⟩
  rw [← regionL_append_eq]
  rw [List.append_assoc (Lout ++ Lown) Lfix] at hmem
  exact hr rd hl hmem

/-- **What the next level reads of a level**, the level entered at `p`: the run of `λ`'s
permutation, its sponge, and its start, the second entry of the level's demand. -/
noncomputable def levelNext (H : LevelHonest) (n i lvE curE p : ℕ) : Layout :=
  [(levelFsAt i p, cellsList (H.S6 (levelVars n i) (levelSqueezes n i))),
    (lvE + pcsLv, [ptr (levelFsAt i p), ptr (curE + levelWordsLen n i),
      H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0, H.x0, H.x1])]

/-- The next level's start, as its placed statement reads it: the root the level read is the one
of its two scalars. -/
theorem levelNext_start {H : LevelHonest} {n i chainE curE p : ℕ} (hx : H.x1.c2 = 0) :
    (chainE + pcsLv * (i + 1), [ptr (levelFsAt i p), ptr (curE + levelWordsLen n i),
      H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0,
      (rootScalars (rootOfScalars (H.x0, H.x1))).1,
      (rootScalars (rootOfScalars (H.x0, H.x1))).2]) ∈
      levelNext H n i (chainE + pcsLv * i) curE p := by
  rw [rootScalars_rootOfScalars _ _ hx, Nat.mul_succ, ← Nat.add_assoc]
  exact .tail _ (.head _)

/-- A level's returned layout holds the run the next level reads, and its demand the next start. -/
theorem levelNext_sub {H : LevelHonest} {n i lvE curE p : ℕ} {rets : List E} {Lo : Layout}
    (ho : LevelOut H n i p rets Lo) :
    ∀ q ∈ levelNext H n i lvE curE p, q ∈ Lo ∨ q ∈ levelDem H n i lvE curE p := by
  obtain ⟨-, wins, -, rfl⟩ := ho
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inl (.tail _ (.tail _ (.head _)))
  · rw [List.mem_singleton.mp hq]
    exact Or.inr (.tail _ (.head _))

/-! ## The levels' words -/

/-- **The words the levels `Hs` from level `i` read of their caller that no level writes for
another**, the shape record's levels from `levelsE`, the stream's cursor at `curE`, the closing
point's buffer at `ptE`: for each level its counts' cells of the shape record, the stream's words
it reads and the fold challenges it writes. -/
noncomputable def levelsFix (n levelsE ptE : ℕ) : ℕ → ℕ → List LevelHonest → Layout
  | _, _, [] => []
  | i, curE, H :: Hs =>
    [(levelsE + pcsLs * i + lsQ, [gen ^ levelQueries n i]),
      (levelsE + pcsLs * i + lsSqz, [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i,
        gen ^ levelPair n i, gen ^ (levelCapDepth n i - pcsCapMin),
        gen ^ (levelWindows n i - 1)]),
      (levelsE + pcsLs * i + lsMusel, [gen ^ (levelVars n i - pcsMuMin), gen ^ levelVars n i]),
      (curE, H.words n i), (ptE + (1 + pcsFold * i), H.alphas)] ++
      levelsFix n levelsE ptE (i + 1) (curE + levelWordsLen n i) Hs

/-- **A level's returned layout**, entered at `fp`, its windows' pointers `wins`: `LevelOut`'s
three entries, the out-of-domain point's buffer, the query records' and the run of `λ`'s
permutation. -/
noncomputable def levelOutL (H : LevelHonest) (n i fp : ℕ) (wins : List E) : Layout :=
  [(levelOodAt i fp, H.oodW (levelVars n i)),
    (levelQueriesAt i fp, levelQueriesW (levelPosW H n i) wins H.marks (H.folds i)),
    (levelFsAt i fp, cellsList (H.S6 (levelVars n i) (levelSqueezes n i)))]

/-- **The returned layouts of the levels `Hs` from level `i`**, in order, level `i + j` entered at
`fps[j]` with the windows' pointers `winss[j]`. -/
noncomputable def levelsOutL (n : ℕ) :
    ℕ → List LevelHonest → List ℕ → List (List E) → Layout
  | i, H :: Hs, p :: ps, w :: ws => levelOutL H n i p w ++ levelsOutL n (i + 1) Hs ps ws
  | _, _, _, _ => []

/-- **The demands of the levels `Hs` from level `i`**, in order, level `i + j` entered at
`fps[j]`, its record at `chainE + PCS_LV · (i + j)`, the stream's cursor at `curE` for level
`i`. -/
noncomputable def levelsDem (n chainE : ℕ) :
    ℕ → ℕ → List LevelHonest → List ℕ → Layout
  | i, curE, H :: Hs, p :: ps =>
    levelDem H n i (chainE + pcsLv * i) curE p ++
      levelsDem n chainE (i + 1) (curE + levelWordsLen n i) Hs ps
  | _, _, _, _ => []

/-- **What the loop hands back and asks**, on the levels `Hs` from level `i`: no word, the
levels' returned layouts in order and their demands in order, at some frame pointers and windows'
pointers of the levels. -/
def Loop0Out (n chainE i curE : ℕ) (Hs : List LevelHonest) :
    ℕ → List E → Layout → Layout → Prop := fun _ rets Lout Ldem ↦
  rets = [] ∧ ∃ (fps : List ℕ) (winss : List (List E)), fps.length = Hs.length ∧
    winss.length = Hs.length ∧
    (∀ j < Hs.length, (winss.getD j []).length =
      levelSqueezes n (i + j) * (192 / levelDepth n (i + j))) ∧
    Lout = levelsOutL n i Hs fps winss ∧ Ldem = levelsDem n chainE i curE Hs fps

theorem length_levelsOutL (n : ℕ) : ∀ (i : ℕ) (Hs : List LevelHonest) (fps : List ℕ)
    (winss : List (List E)), fps.length = Hs.length → winss.length = Hs.length →
    (levelsOutL n i Hs fps winss).length = 3 * Hs.length
  | _, [], _, _, _, _ => by
    rw [List.length_nil, Nat.mul_zero]
    unfold levelsOutL
    rfl
  | i, _ :: Hs, p :: ps, w :: ws, hf, hw => by
    rw [levelsOutL, List.length_append,
      length_levelsOutL n (i + 1) Hs ps ws (Nat.succ.inj hf) (Nat.succ.inj hw), List.length_cons,
      Nat.mul_succ, Nat.add_comm]
    rfl
  | _, _ :: _, [], _, hf, _ => by simp at hf
  | _, _ :: _, _ :: _, [], _, hw => by simp at hw

theorem length_levelsDem (n chainE : ℕ) :
    ∀ (i curE : ℕ) (Hs : List LevelHonest) (fps : List ℕ),
    fps.length = Hs.length → (levelsDem n chainE i curE Hs fps).length = 2 * Hs.length
  | _, _, [], _, _ => by
    rw [List.length_nil, Nat.mul_zero]
    unfold levelsDem
    rfl
  | i, curE, _ :: Hs, p :: ps, hf => by
    rw [levelsDem, List.length_append,
      length_levelsDem n chainE (i + 1) _ Hs ps (Nat.succ.inj hf), List.length_cons, Nat.mul_succ,
      Nat.add_comm]
    rfl
  | _, _, _ :: _, [], hf => by simp at hf

/-- **The returned layouts from level `i + j` on**: the layouts after the first `3 j` entries are
level `i + j`'s three, then the later levels'. -/
theorem levelsOutL_drop (n : ℕ) : ∀ (j i : ℕ) (Hs : List LevelHonest) (fps : List ℕ)
    (winss : List (List E)) (hj : j < Hs.length), fps.length = Hs.length →
    winss.length = Hs.length →
    (levelsOutL n i Hs fps winss).drop (3 * j) =
      levelOutL Hs[j] n (i + j) (fps.getD j 0) (winss.getD j []) ++
        levelsOutL n (i + j + 1) (Hs.drop (j + 1)) (fps.drop (j + 1)) (winss.drop (j + 1))
  | 0, _, _ :: _, _ :: _, _ :: _, _, _, _ => rfl
  | j + 1, i, _ :: Hs, _ :: ps, _ :: ws, hj, hf, hw => by
    have h := levelsOutL_drop n j (i + 1) Hs ps ws (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj hf)
      (Nat.succ.inj hw)
    rw [Nat.add_right_comm i 1 j, Nat.add_assoc i j 1] at h
    rw [levelsOutL, Nat.mul_succ, Nat.add_comm, ← List.drop_drop]
    exact h
  | _, _, _ :: _, [], _, _, hf, _ => by simp at hf
  | _, _, _ :: _, _ :: _, [], _, _, hw => by simp at hw

/-- **The demands from level `i + j` on**: the demands after the first `2 j` entries are level
`i + j`'s two, its cursor past the words of the levels before it, then the later levels'. -/
theorem levelsDem_drop (n chainE : ℕ) :
    ∀ (j i curE : ℕ) (Hs : List LevelHonest) (fps : List ℕ)
    (hj : j < Hs.length), fps.length = Hs.length →
    (levelsDem n chainE i curE Hs fps).drop (2 * j) =
      levelDem Hs[j] n (i + j) (chainE + pcsLv * (i + j))
          (curE + ((List.range' i j).map (levelWordsLen n)).sum) (fps.getD j 0) ++
        levelsDem n chainE (i + j + 1)
          (curE + ((List.range' i (j + 1)).map (levelWordsLen n)).sum) (Hs.drop (j + 1))
          (fps.drop (j + 1))
  | 0, _, _, _ :: _, _ :: _, _, _ => rfl
  | j + 1, i, curE, _ :: Hs, _ :: ps, hj, hf => by
    have h := levelsDem_drop n chainE j (i + 1) (curE + levelWordsLen n i) Hs ps
      (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj hf)
    rw [Nat.add_right_comm i 1 j, Nat.add_assoc i j 1, Nat.add_assoc curE,
      Nat.add_assoc curE] at h
    rw [levelsDem, Nat.mul_succ, Nat.add_comm, ← List.drop_drop]
    exact h
  | _, _, _, _ :: _, [], _, hf => by simp at hf

/-- The levels' Merkle hints, in order: none of them is level `0`. -/
abbrev levelsHints (Hs : List LevelHonest) : List Pop :=
  Prover.pcsMerkleHints false (Hs.map (·.openings))

/-! ## The body -/

/-- The loop's tail call's words. -/
abbrev loop0TailArgs : List V := [.n 26, .n 1, .n 2, .n 3, .n 4, .n 5]

/-- **The loop's body before its tail call.** -/
def openLoop0Pre : List Stmt := openLoop0Body.dropLast.dropLast

theorem openLoop0Body_pre : openLoop0Body =
    openLoop0Pre ++ [.callIf (.n 24) fn_idx% «pcs_open_loop0» loop0TailArgs, .ret []] := rfl

theorem openLoop0Pre_flat : openLoop0Pre.all LeanVM.Guest.Core.Stmt.flat = true := rfl

theorem openLoop0Pre_noLoadIte : openLoop0Pre.all noLoadIte = true := rfl

theorem openLoop0Pre_notDispatch : openLoop0Pre.all notDispatch = true := rfl

/-- The one frame the body sets up before its tail call: `pcs_level`'s. -/
theorem openLoop0Pre_calls (σ : Val) : flatCalls openLoop0Pre σ =
    [⟨fn_idx% «pcs_level__L0_L5», [.n 10, .n 15, .n 21, .n 5], [], true⟩] := rfl

/-- The two frames of the whole body: `pcs_level`'s, then the tail call's, entered unless its
condition is zero. -/
theorem openLoop0_walkCalls (σ : Val) :
    flatCalls (openLoop0Pre ++ [.callIf (.n 24) fn_idx% «pcs_open_loop0» loop0TailArgs]) σ =
      [⟨fn_idx% «pcs_level__L0_L5», [.n 10, .n 15, .n 21, .n 5], [], true⟩,
        ⟨fn_idx% «pcs_open_loop0», loop0TailArgs, [], decide (σ (.n 24) ≠ 0)⟩] := rfl

theorem openLoop0_isLoop : coreProgram.loop fn_idx% «pcs_open_loop0» = true := by decide +kernel

/-- The loop's body has no computed hint. -/
theorem openLoop0_pinned :
    Stmt.blockNextOk isComputed pinsInverse openLoop0Body = true := by decide +kernel

/-! ## The honest valuation -/

/-- **The loop's honest valuation** at the counter `x`, the last counter `last`, the pointers to
`chain`, the levels' shapes and `pt`, and the tables: every value is the product or the sum its
atom writes. -/
noncomputable def loop0Val (x last pc pl pp tabs : E) : Val := fun v ↦
  [x, last, pc, pl, pp, tabs,
    x * x, x * x * (x * x), x * x * (x * x) * x, x * x * (x * x) * x * (x * x * (x * x) * x),
    pc * (x * x * (x * x) * x * (x * x * (x * x) * x)),
    x * x, x * x * (x * x), x * x * (x * x) * x, x * x * (x * x) * x * (x * x * (x * x) * x),
    pl * (x * x * (x * x) * x * (x * x * (x * x) * x)),
    word 2 0, pp * word 2 0,
    x * x, x * x * (x * x), x * x * (x * x) * x, pp * word 2 0 * (x * x * (x * x) * x),
    word 2 0, x * word 2 0, x * word 2 0 + last, word 2 0, x * word 2 0].getD v.idx 0

/-- **The body holds at the honest valuation**, whatever its callees are, where the tail call's
condition is a word of `K`. The conjunction is split without unfolding `IsInK`: a `rfl` or a
mismatched limb on the condition's limbs would unfold the field's product. -/
theorem loop0_holds (rd : Reader) (x last pc pl pp tabs : E)
    (hk : IsInK (x * word 2 0 + last)) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (loop0Val x last pc pl pp tabs) openLoop0Body False
      (fun r ↦ r = []) := by
  simp only [openLoop0Body, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil]
  repeat' with_reducible apply And.intro
  all_goals first | exact hk | rfl | trivial | exact fun _ ↦ trivial

/-- A level's place in `pt`, as the body computes it. -/
theorem pow_fold0 (p : E) (i : ℕ) :
    p * word 2 0 * (gen ^ i * gen ^ i * (gen ^ i * gen ^ i) * gen ^ i) =
      p * gen ^ (1 + pcsFold * i) := by
  rw [word_gen, show pcsFold = 5 from rfl]
  ring

/-- The loop's callee's words at level `i`. -/
noncomputable abbrev levelArgs (chainE levelsE ptE sqE i : ℕ) : List E :=
  [ptr (chainE + pcsLv * i), ptr (levelsE + pcsLs * i), ptr (ptE + (1 + pcsFold * i)),
    ptr sqE * gen ^ winTabAt]

/-- The loop's words at the counter `g^i`. -/
noncomputable abbrev loop0Args (n chainE levelsE ptE sqE i : ℕ) : List E :=
  [gen ^ i, gen ^ (levelCount n - 1), ptr chainE, ptr levelsE, ptr ptE, ptr sqE * gen ^ winTabAt]

/-- **The callee's words at the honest valuation**: level `i`'s record, shape and place in `pt`,
and the tables. -/
theorem loop0_args (i : ℕ) (last tabs : E) (chainE levelsE ptE : ℕ) :
    [V.n 10, .n 15, .n 21, .n 5].map
        (loop0Val (gen ^ i) last (ptr chainE) (ptr levelsE) (ptr ptE) tabs) =
      [ptr (chainE + pcsLv * i), ptr (levelsE + pcsLs * i), ptr (ptE + (1 + pcsFold * i)),
        tabs] := by
  show [ptr chainE * _, ptr levelsE * _, ptr ptE * word 2 0 * _, tabs] = _
  rw [pow_ten, pow_fold0, ptr_add, ptr_add, ptr_add, show pcsLv = 10 from rfl,
    show pcsLs = 10 from rfl]

/-! ## The loop -/

/-- **The tree predicate of an iteration's callees**: `pcs_level`'s tree is placed at level `i`'s
shape and pops its Merkle hints, the rest of the loop's at the shape of the levels after it and
pops theirs. -/
def Loop0T (n i : ℕ) (H : LevelHonest) (Hs : List LevelHonest) (rd : Reader) (t : Tree) : Prop :=
  (t.name = fn_idx% «pcs_level__L0_L5» ∧
      PlacedT (levelShp n i) (Prover.pcsLevelHints false H.openings) rd t) ∨
    (t.name = fn_idx% «pcs_open_loop0» ∧
      PlacedT (levelsShp n Hs.length (i + 1)) (levelsHints Hs) rd t)

/-- **One iteration on the rest of the loop**: where `pcs_level` is complete at level `i` with its
demand and, unless level `i` is the last before the final one, the loop is complete from level
`i + 1` within `r` words on the caller's words and what level `i + 1` reads of level `i`, the loop
is complete from level `i` within its frame, `pcs_level`'s words and `r`. It hands back the
levels' layouts and asks their demands; its tree is placed at the levels' shape and pops their
Merkle hints. -/
theorem openLoop0_step {n i a r : ℕ} {H : LevelHonest} {Hs : List LevelHonest} (hi0 : i ≠ 0)
    (hi : i + Hs.length + 2 = levelCount n) (h32 : n ≤ 32) {Lin : Layout}
    {sqE chainE levelsE ptE curE : ℕ}
    (hkid : CompleteAtDem B2C.fs B2C.cert 16 fn_idx% «pcs_level__L0_L5» (fun _ ↦ Lin)
      (levelArgs chainE levelsE ptE sqE i) (LevelDemOut H n i (chainE + pcsLv * i) curE)
      (PlacedT (levelShp n i) (Prover.pcsLevelHints false H.openings)) a)
    (hlast : Hs = [] → r = B2C.fs (tailKey fn_idx% «pcs_open_loop0»))
    (htail : Hs ≠ [] → ∀ p, CompleteAtLRDem B2C.fs B2C.cert 16 fn_idx% «pcs_open_loop0»
      (fun _ ↦ Lin ++ levelNext H n i (chainE + pcsLv * i) curE p)
      (loop0Args n chainE levelsE ptE sqE (i + 1))
      (Loop0Out n chainE (i + 1) (curE + levelWordsLen n i) Hs)
      (PlacedT (levelsShp n Hs.length (i + 1)) (levelsHints Hs))
      (Hs.length * B2C.fs fn_idx% «pcs_open_loop0» + B2C.fs (tailKey fn_idx% «pcs_open_loop0»))
      (· ≤ r)) :
    CompleteAtLRDem B2C.fs B2C.cert 16 fn_idx% «pcs_open_loop0» (fun _ ↦ Lin)
      (loop0Args n chainE levelsE ptE sqE i) (Loop0Out n chainE i curE (H :: Hs))
      (PlacedT (levelsShp n (Hs.length + 1) i) (levelsHints (H :: Hs)))
      ((Hs.length + 1) * B2C.fs fn_idx% «pcs_open_loop0» +
        B2C.fs (tailKey fn_idx% «pcs_open_loop0»))
      (· ≤ B2C.fs fn_idx% «pcs_open_loop0» + a + r) := by
  obtain ⟨fn, hf, hps, hb⟩ := openLoop0_body
  have hL : levelCount n ≤ 6 := by unfold levelCount; omega
  have hbody : fn.body = openLoop0Pre ++
      [.callIf (.n 24) fn_idx% «pcs_open_loop0» loop0TailArgs, .ret []] := by
    rw [hb, openLoop0Body_pre]
  have hB : (Hs.length + 1) * B2C.fs fn_idx% «pcs_open_loop0» +
      B2C.fs (tailKey fn_idx% «pcs_open_loop0») =
      B2C.fs fn_idx% «pcs_open_loop0» + if decide (0 < Hs.length) = true then
        Hs.length * B2C.fs fn_idx% «pcs_open_loop0» + B2C.fs (tailKey fn_idx% «pcs_open_loop0»)
      else B2C.fs (tailKey fn_idx% «pcs_open_loop0») := by
    by_cases h0 : 0 < Hs.length
    · rw [ite_eq_left (decide_eq_true h0), Nat.succ_mul]
      omega
    · rw [ite_eq_right (by simpa using h0), show Hs.length = 0 by omega]
      simp
  -- the level, its tree's predicate by its name
  have hkd : CompleteAtDem B2C.fs B2C.cert 16 fn_idx% «pcs_level__L0_L5» (fun _ ↦ Lin)
      (levelArgs chainE levelsE ptE sqE i) (LevelDemOut H n i (chainE + pcsLv * i) curE)
      (Loop0T n i H Hs) a := hkid.mono (fun rd t ht ↦ by
    have h' := ht.1.1
    rw [levelShp, Shp.Holds] at h'
    exact Or.inl ⟨(name_of_flatShape h').trans (ite_eq_right hi0), ht⟩) le_rfl
  rw [hB]
  refine CompleteAtLRDem.monoV (loop_stepDemOK (fs := B2C.fs) (cert := B2C.cert) hf openLoop0_isLoop
    16 (fun _ ↦ Lin) (loop0Args n chainE levelsE ptE sqE i) hbody openLoop0Pre_flat
    openLoop0Pre_noLoadIte (fun _ _ ↦ []) (fun _ _ ↦ [])
    (fun _ _ q hq ↦ by simp at hq) (fun _ _ ↦ disj_nil)
    (fun _ ↦ [⟨fn_idx% «pcs_level__L0_L5», true, fun _ ↦ levelArgs chainE levelsE ptE sqE i,
      fun _ _ _ ↦ Lin, fun ps ↦ LevelDemOut H n i (chainE + pcsLv * i) curE (ps.getLastD 0)⟩])
    [a] a (Loop0T n i H Hs)
    (fun _ ↦ ⟨fun _ ps _ _ ↦ by
      show CompleteAtDem B2C.fs B2C.cert 16 fn_idx% «pcs_level__L0_L5» (fun _ ↦ Lin)
        (levelArgs chainE levelsE ptE sqE i)
        (fun p ↦ LevelDemOut H n i (chainE + pcsLv * i) curE ((ps ++ [p]).getLastD 0))
        (Loop0T n i H Hs) a
      simp only [List.getLastD_concat]
      exact hkd, trivial⟩)
    (fun _ ↦ by simp [kidsOBound])
    (decide (0 < Hs.length)) (fun _ _ _ _ ↦ loop0Args n chainE levelsE ptE sqE (i + 1))
    (fun _ fps _ _ _ ↦ Lin ++ levelNext H n i (chainE + pcsLv * i) curE (fps.headD 0))
    (Loop0Out n chainE (i + 1) (curE + levelWordsLen n i) Hs) (fun _ _ _ _ h ↦ h.1)
    (Hs.length * B2C.fs fn_idx% «pcs_open_loop0» + B2C.fs (tailKey fn_idx% «pcs_open_loop0»))
    (· ≤ r)
    (fun h _ fps _ _ ↦ (htail (List.ne_nil_of_length_pos (of_decide_eq_true h))
        (fps.headD 0)).mono
      (fun rd t ht ↦ by
        have h' := ht.1.1
        obtain ⟨H', Hs', rfl⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (of_decide_eq_true h))
        rw [List.length_cons, levelsShp, Shp.Holds] at h'
        exact Or.inr ⟨name_of_flatShape h', ht⟩) fun _ hx ↦ hx)
    (· ≤ B2C.fs fn_idx% «pcs_open_loop0» + a + r)
    (fun x h1 h2 y hy ↦ by
      by_cases h0 : 0 < Hs.length
      · have := h1 (decide_eq_true h0)
        show B2C.fs fn_idx% «pcs_open_loop0» + y + x ≤ _
        omega
      · have hx := h2 (decide_eq_false h0)
        have := hlast (List.eq_nil_of_length_eq_zero (by omega))
        show B2C.fs fn_idx% «pcs_open_loop0» + y + x ≤ _
        omega)
    (fun _ _ _ _ _ ↦ [])
    (fun _ fps _ _ rest ↦ levelDem H n i (chainE + pcsLv * i) curE (fps.headD 0) ++
      if decide (0 < Hs.length) = true then rest.2 else [])
    (Loop0Out n chainE i curE (H :: Hs))
    (fun _ _ _ σ ↦ σ (.n 24) = 0 → Hs = []) ?_) ?_
  · -- the iteration
    intro fp fps outs dems rest hlf hlo hld ho _ hrest
    obtain ⟨p, rfl⟩ : ∃ p, fps = [p] := List.length_eq_one_iff.mp hlf
    obtain ⟨d, rfl⟩ : ∃ d, dems = [d] := List.length_eq_one_iff.mp hld
    obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := List.length_eq_one_iff.mp hlo
    have hO : LevelOut H n i p o.1 o.2 ∧ d = levelDem H n i (chainE + pcsLv * i) curE p :=
      ho.1 rfl
    obtain ⟨hout, rfl⟩ := hO
    have ho1 : o.1 = [] := hout.1
    have hnext := levelNext_sub (lvE := chainE + pcsLv * i) (curE := curE) hout
    refine ⟨?_, fun rd _ _ hLin hDem hto _ ↦ ⟨?_, fun h ↦ ?_,
      ⟨fun _ j hj ↦ ?_, trivial⟩, fun h j hj ↦ ?_,
      loop0Val (gen ^ i) (gen ^ (levelCount n - 1)) (ptr chainE) (ptr levelsE) (ptr ptE)
        (ptr sqE * gen ^ winTabAt), ?_, dispOk_of_notDispatch openLoop0Pre_notDispatch, ?_, rfl,
      fun q hq ↦ absurd hq List.not_mem_nil, fun j hj ↦ ?_, ?_, ?_, ?_,
      fun q hq ↦ absurd hq List.not_mem_nil, ?_⟩⟩
    · -- what the loop hands back and asks
      show Loop0Out n chainE i curE (H :: Hs) fp []
        ([] ++ (o.2 ++ []) ++ if decide (0 < Hs.length) = true then rest.1 else [])
        (levelDem H n i (chainE + pcsLv * i) curE p ++
          if decide (0 < Hs.length) = true then rest.2 else [])
      obtain ⟨-, wins, hwl, ho2⟩ := hout
      rw [ho2]
      by_cases h : decide (0 < Hs.length) = true
      · obtain ⟨_, -, fps', winss, hfl, hwsl, hws, hLo, hLd⟩ := hrest h
        rw [ite_eq_left h, ite_eq_left h, hLo, hLd]
        refine ⟨rfl, p :: fps', wins :: winss, by simp [hfl], by simp [hwsl], fun j hj ↦ ?_,
          rfl, rfl⟩
        rcases j with _ | j
        · exact hwl
        · rw [List.getD_cons_succ, ← Nat.add_assoc i j 1, Nat.add_right_comm i j 1]
          exact hws j (Nat.lt_of_succ_lt_succ hj)
      · rw [ite_eq_right h, ite_eq_right h]
        have h0 : ¬ 0 < Hs.length := fun h' ↦ h (decide_eq_true h')
        have hnil : Hs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        refine ⟨rfl, [p], [wins], rfl, rfl, fun j hj ↦ ?_, rfl, rfl⟩
        obtain rfl : j = 0 := by simpa using hj
        exact hwl
    · -- the callee's words
      intro q hq
      simp only [atAllO, KidO.at, Kid.lins, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hLin q hq
      · exact hDem q (List.mem_append_left _ hq)
    · -- the rest's words
      intro q hq
      simp only [List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · exact hLin q hq
      · rcases hnext q hq with h' | h'
        · exact hto q (List.mem_append_left _ h')
        · exact hDem q (List.mem_append_left _ h')
      · exact hDem q (List.mem_append_right _ (by rw [ite_eq_left h]; exact hq))
    · -- the callee reads the caller's words and its demand
      obtain ⟨q, hq, hj'⟩ := hj
      simp only [KidO.at, List.nil_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Or.inl (Or.inl ⟨q, hq, hj'⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨q, List.mem_append_left _ hq, hj'⟩))
    · -- the rest reads the caller's words, the level's run and the demands
      obtain ⟨q, hq, hj'⟩ := hj
      simp only [List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · exact Or.inl ⟨q, hq, hj'⟩
      · rcases hnext q hq with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, q, h', hj'⟩)))
        · exact Or.inr (Or.inl ⟨q, List.mem_append_left _ h', hj'⟩)
      · exact Or.inr (Or.inl
          ⟨q, List.mem_append_right _ (by rw [ite_eq_left h]; exact hq), hj'⟩)
    · -- the parameters
      rw [hps]
      rfl
    · -- the body
      rw [hb]
      refine loop0_holds rd _ _ _ _ _ _ ?_
      rw [word_gen]
      exact isInK_add (isInK_mul (gen_pow_isInK _) (by simpa using gen_pow_isInK 1))
        (gen_pow_isInK _)
    · -- no frame run
      obtain ⟨q, hq, -⟩ := hj
      exact absurd hq List.not_mem_nil
    · -- the callee's frame
      rw [openLoop0Pre_calls]
      exact ⟨rfl, rfl, fun _ ↦ ⟨loop0_args i _ _ chainE levelsE ptE, ho1.symm⟩, trivial⟩
    · -- the tail call is entered unless this is the last level
      show gen ^ i * word 2 0 + gen ^ (levelCount n - 1) ≠ 0 ↔ decide (0 < Hs.length) = true
      rw [word_gen, ← pow_succ, decide_eq_true_iff]
      constructor
      · intro hne
        by_contra h0
        rw [show i + 1 = levelCount n - 1 by omega] at hne
        exact hne (e_add_self _)
      · intro h0 heq
        have := gen_pow_inj (a := i + 1) (b := levelCount n - 1) (by omega) (by omega)
          (e_add_eq_zero_iff.mp heq)
        omega
    · -- the tail call's words
      show [gen ^ i * word 2 0, _, _, _, _, _] = loop0Args n chainE levelsE ptE sqE (i + 1)
      rw [word_gen, ← pow_succ]
      rfl
    · -- the tail call is skipped at the last level only
      show gen ^ i * word 2 0 + gen ^ (levelCount n - 1) = 0 → Hs = []
      rw [word_gen, ← pow_succ]
      intro heq
      have := gen_pow_inj (a := i + 1) (b := levelCount n - 1) (by omega) (by omega)
        (e_add_eq_zero_iff.mp heq)
      exact List.eq_nil_of_length_eq_zero (by omega)
  · -- the node is placed
    rintro rd t rets hv ⟨fp, fps, σ, ks, hQ, rfl, hK⟩
    have hflat : (openLoop0Pre ++ [Stmt.callIf (.n 24) fn_idx% «pcs_open_loop0»
        loop0TailArgs]).all LeanVM.Guest.Core.Stmt.flat = true := rfl
    have hw : walk σ fn.body = .ret ((openLoop0Pre ++ [Stmt.callIf (.n 24)
        fn_idx% «pcs_open_loop0» loop0TailArgs]).flatMap (flEvs σ)) [] := by
      rw [hbody, show openLoop0Pre ++ [Stmt.callIf (.n 24) fn_idx% «pcs_open_loop0» loop0TailArgs,
        .ret []] = openLoop0Pre ++ [Stmt.callIf (.n 24) fn_idx% «pcs_open_loop0» loop0TailArgs] ++
          [.ret []] by simp]
      exact walk_flat σ [] _ hflat (dispOk_of_notDispatch rfl)
    obtain ⟨hKT, -⟩ := hK _ _ hw
    have hcalls : calls ((openLoop0Pre ++ [Stmt.callIf (.n 24) fn_idx% «pcs_open_loop0»
        loop0TailArgs]).flatMap (flEvs σ)) = _ :=
      ((flat_parts σ _ hflat).2.2.2.1).trans (openLoop0_walkCalls σ)
    -- the two callees' trees, by their names
    have hkv : Tree.KidsValid coreProgram rd σ (calls ((openLoop0Pre ++ [Stmt.callIf (.n 24)
        fn_idx% «pcs_open_loop0» loop0TailArgs]).flatMap (flEvs σ))) ks := by
      obtain ⟨fn', hf', -, es, vs, hw'', -, -, hkv⟩ := id hv
      rw [hf, Option.some.injEq] at hf'
      subst hf'
      rw [hw, Out.ret.injEq] at hw''
      rw [← hw''.1] at hkv
      exact hkv
    rw [hcalls] at hkv hKT
    match ks, hkv, hKT with
    | [k0, k1], hkv, hKT =>
    obtain ⟨m0, -, m1, -, -⟩ := hkv
    obtain ⟨q0, q1, -⟩ := hKT
    have hS : levelsShp n (Hs.length + 1) i = .node fn_idx% «pcs_open_loop0» 0
        [levelShp n i, levelsShp n Hs.length (i + 1)] := by rw [levelsShp]
    have hp : levelsHints (H :: Hs) =
        [] ++ (Prover.pcsLevelHints false H.openings ++ levelsHints Hs) := rfl
    rw [hS, hp]
    refine placedT_node2 hf (by rw [hb]; exact openLoop0_pinned) hv hw hcalls (own := [])
      (fun qs ↦ ?_) ⟨fun h ↦ ?_, fun h ↦ ?_, trivial⟩ (fun h ↦ absurd h (by decide))
      (fun h ↦ ?_) 0
    · rw [Digest.splice_flatND _ (by rfl), show (openLoop0Pre ++ [Stmt.callIf (.n 24)
        fn_idx% «pcs_open_loop0» loop0TailArgs]).filterMap Digest.popSD = [none, none] from rfl]
      simp [Main.spliceS]
    · rcases q0 h with ⟨-, hs⟩ | ⟨hn, -⟩
      · exact hs
      · exact absurd (m0.symm.trans hn)
          (show (fn_idx% «pcs_level__L0_L5» : FnId) ≠ fn_idx% «pcs_open_loop0» by decide)
    · rcases q1 h with ⟨hn, -⟩ | ⟨-, hs⟩
      · exact absurd (m1.symm.trans hn)
          (show (fn_idx% «pcs_open_loop0» : FnId) ≠ fn_idx% «pcs_level__L0_L5» by decide)
      · exact hs
    · rw [hQ (by simpa using h)]
      rfl

/-- **`pcs_open`'s loop over the levels is complete, placed, from level `i ≥ 1`**, on a chain of
accepted levels `Hs` before the final one: from `pcs_level`'s placed statement at every level, on
a layout holding the tables, the first level's start and its sponge's cells, and every level's
counts' cells of the shape record, words of the stream and fold challenges (`levelsFix`). It hands
back the levels' layouts in order and asks their demands in order (`Loop0Out`); its tree has the
shape `levelsShp n Hs.length i`, pops the levels' Merkle hints and is exact at every node, within
the shape's words. -/
theorem openLoop0_complete {n : ℕ} (h32 : n ≤ 32)
    (hlev : ∀ (H : LevelHonest) (k : ℕ), k + 1 < levelCount n → H.Ok n k →
      PcsLevelPlaced H n k)
    {sqE chainE levelsE ptE : ℕ} :
    ∀ (Hs : List LevelHonest) (i : ℕ) (S : KeccakState) (g : E) (root : Digest320)
      (F : FinalHonest), Hs ≠ [] → i ≠ 0 → ChainC n i S g root Hs F →
      ∀ (fsE curE : ℕ) (Lin : Layout) (v : ℕ), (sqE, expTabAllWords) ∈ Lin →
      (chainE + pcsLv * i, [ptr fsE, ptr curE, g, (rootScalars root).1,
        (rootScalars root).2]) ∈ Lin →
      (fsE, cellsList S) ∈ Lin → (∀ q ∈ levelsFix n levelsE ptE i curE Hs, q ∈ Lin) →
      (levelsShp n Hs.length i).eval true wcertOf B2C.fs = some v →
      CompleteAtLRDem B2C.fs B2C.cert 16 fn_idx% «pcs_open_loop0» (fun _ ↦ Lin)
        (loop0Args n chainE levelsE ptE sqE i) (Loop0Out n chainE i curE Hs)
        (PlacedT (levelsShp n Hs.length i) (levelsHints Hs))
        (Hs.length * B2C.fs fn_idx% «pcs_open_loop0» +
          B2C.fs (tailKey fn_idx% «pcs_open_loop0»))
        (· ≤ v) := by
  intro Hs
  induction Hs with
  | nil => exact fun _ _ _ _ _ h ↦ absurd rfl h
  | cons H Hs ih =>
    intro i S g root F _ hi0 hch fsE curE Lin v hsq hstart hfs hfix hv
    cases hch with
    | level hlt hS hg hroot hok hx1 hrest =>
    subst hS hg hroot
    have hlen := hrest.length
    -- the bound
    rw [List.length_cons, levelsShp] at hv
    obtain ⟨m, hm, hvm⟩ := Shp.eval_node_some hv
    have hvm' := hvm.symm
    subst hvm'
    obtain ⟨a, b, ha, hb, hab⟩ := Shp.evalL_cons_some hm
    subst hab
    obtain ⟨r, z, hr, hz, hrz⟩ := Shp.evalL_cons_some hb
    subst hrz
    rw [Shp.evalL] at hz
    obtain rfl : 0 = z := Option.some.inj hz
    -- the level
    have hhead : ∀ q ∈ ([(levelsE + pcsLs * i + lsQ, [gen ^ levelQueries n i]),
        (levelsE + pcsLs * i + lsSqz, [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i,
          gen ^ levelPair n i, gen ^ (levelCapDepth n i - pcsCapMin),
          gen ^ (levelWindows n i - 1)]),
        (levelsE + pcsLs * i + lsMusel, [gen ^ (levelVars n i - pcsMuMin), gen ^ levelVars n i]),
        (curE, H.words n i), (ptE + (1 + pcsFold * i), H.alphas)] : Layout), q ∈ Lin :=
      fun q hq ↦ hfix q (List.mem_append_left _ hq)
    obtain ⟨vi, hvi, hki⟩ := pcs_level_dem (hlev H i hlt hok) (chainE + pcsLv * i)
      (levelsE + pcsLs * i) (ptE + (1 + pcsFold * i)) sqE fsE curE Lin hsq hstart
      (hhead _ (.head _)) (hhead _ (.tail _ (.head _))) (hhead _ (.tail _ (.tail _ (.head _))))
      hfs (hhead _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (hhead _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain rfl : vi = a := Option.some.inj (hvi.symm.trans ha)
    rw [levelFn, ite_eq_right hi0, decide_eq_false hi0] at hki
    refine CompleteAtLRDem.mono (openLoop0_step hi0 (by omega) h32 hki (fun h ↦ ?_)
      fun hne p ↦ ih (i + 1) _ _ _ F hne (Nat.succ_ne_zero i) hrest (levelFsAt i p)
        (curE + levelWordsLen n i) (Lin ++ levelNext H n i (chainE + pcsLv * i) curE p) r
        (List.mem_append_left _ hsq) (List.mem_append_right _ (levelNext_start hx1))
        (List.mem_append_right _ (.head _))
        (fun q hq ↦ List.mem_append_left _ (hfix q (List.mem_append_right _ hq))) hr)
      (fun _ _ h ↦ h) fun x hx ↦ ?_
    · subst h
      rw [List.length_nil, levelsShp, Shp.eval] at hr
      have hr' : B2C.fs (tailKey fn_idx% «pcs_open_loop0») = r := Option.some.inj hr
      exact hr'.symm
    · refine le_trans hx (le_of_eq ?_)
      simp only [Bool.cond_true, Nat.add_zero, Nat.add_assoc]

/-- **`pcs_open`'s loop over the levels, entered** (`openLoop0_complete`): a callee with a
demand, within the words `v` of its shape. -/
theorem openLoop0_placed {n : ℕ} (h32 : n ≤ 32)
    (hlev : ∀ (H : LevelHonest) (k : ℕ), k + 1 < levelCount n → H.Ok n k →
      PcsLevelPlaced H n k)
    {sqE chainE levelsE ptE : ℕ} {Hs : List LevelHonest} {i : ℕ} {S : KeccakState} {g : E}
    {root : Digest320} {F : FinalHonest} (hne : Hs ≠ []) (hi0 : i ≠ 0)
    (hch : ChainC n i S g root Hs F) {fsE curE : ℕ} {Lin : Layout} {v : ℕ}
    (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hstart : (chainE + pcsLv * i, [ptr fsE, ptr curE, g, (rootScalars root).1,
      (rootScalars root).2]) ∈ Lin)
    (hfs : (fsE, cellsList S) ∈ Lin)
    (hfix : ∀ q ∈ levelsFix n levelsE ptE i curE Hs, q ∈ Lin)
    (hv : (levelsShp n Hs.length i).eval true wcertOf B2C.fs = some v) :
    CompleteAtDem B2C.fs B2C.cert 16 fn_idx% «pcs_open_loop0» (fun _ ↦ Lin)
      (loop0Args n chainE levelsE ptE sqE i) (Loop0Out n chainE i curE Hs)
      (PlacedT (levelsShp n Hs.length i) (levelsHints Hs)) v :=
  completeAt_ofLRDem (openLoop0_complete h32 hlev Hs i S g root F hne hi0 hch fsE curE Lin v hsq
    hstart hfs hfix hv) fun _ hx ↦ hx

end
end LeanVM.Guest.B1.Pcs
