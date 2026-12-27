/-
  LeanVM.Guest.B1.LeanPcs.QueriesSound

  `lean_pcs_queries` is sound: its body gives its meaning at the walked paths read off its frames.
-/

module

public import LeanVM.Guest.B1.LeanPcs.QueriesT
public import LeanVM.Guest.B1.LeanPcs.PathSpec
public import LeanVM.Guest.B1.LeanPcs.Leaf
public import LeanVM.Guest.B1.LeanPcs.TreeAt
public import LeanVM.Guest.B1.Opening.QueriesSound
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.B1.LeanPcs.PathWitness
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.LoopFrames
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_queries__L
import LeanVM.Guest.Data.ValNames.lean_pcs_queries__L_loop0
import Mathlib.Tactic.Ring

/-!
# `lean_pcs_queries`, sound

`lean_pcs_queries` walks a level's `n` queries in the order of their positions, one an iteration of its
loop. Iteration `j`, at the frame `V loop (g^j :: …) []`:

* opens a query (`open_query`, the stacked opening's `oqSlot_sound`): a slot below `n`, marked
  `g^j`, whose record names a position and its windows (`QueryRecsOk`);
* hashes its row (`lean_pcs_leaf_call`): the leaf's node behind the returned pointer and the row's fold
  in the query's fold cell;
* writes the path's record's windows pointer, fold and leaf, which with the records of the paths
  before (`WalkRecs`) is `PathPre`;
* dispatches on the hinted tie `c < 3 + QW · w` to `lean_pcs_path`'s specialisation, whose body at its
  frame gives `PathAt` of the walked path the witness reads there (`pathBodySound`).

`walkedOn …` is the iteration's walked path, read off its frame and its callees' frames; the
witness's `walkedAt` is it at the frame map's frame. `PqIterAt` is what an iteration starts from,
`pqIter_pre` what it hands `lean_pcs_path`, `pqIter_sound` the iteration, `lean_pcs_queries_sound` the
function: by induction on `j` the records of the paths before lie in `links`, and
`meaningLeanPcsQueries_of_paths` gives `MeaningLeanPcsQueries` at the witness's walk.

`lean_pcs_queries_soundW` is the function at a level of a size of leanPCS, as `lean_pcs_tree` calls it
(`QueriesSoundW`): its meaning at the walk the witness reads off the frames (`leanPcsWalkOf`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Fast (logGT)
open _root_.LeanPcs

@[expose] public section

/-! ## The walked paths, off the frames -/

/-- **The walked path of the loop's iteration `j`**, off its frame `σ` and the frames of its
callees: the tie it dispatches on, the position its query's record holds, its row off its leaf's
call's frame (`leafRow`), and the path the witness reads at its `lean_pcs_path` call's frame
(`pathWitness`). -/
noncomputable def walkedOn (rd : Reader) (V : FrameMap) (i w : ℕ)
    (links eqw tabs leaves reached : E) (j : ℕ) (σ : Val) : Walked :=
  pathWitness (logGT (σ (.n (valf% «lean_pcs_queries» «_loop0» "slot[1]"))) (leanPcsTies w)) w rd V
    (V (leanPcsPathName (logGT (σ (.n (valf% «lean_pcs_queries» «_loop0» "slot[1]"))) (leanPcsTies w)) w)
      [σ (.n (valf% «lean_pcs_queries» «_loop0» "leaf")), pathRecPtr links j,
        links * gen ^ (leanPcsRec * j), links, gen ^ j, tabs, leaves, reached] [0])
    (kToNat ((memRead rd (σ (.n (valf% «lean_pcs_queries» «_loop0» "query"))) 0).limb 0))
    (leafRow i (V (leafFn i) [eqw, σ (.n (valf% «lean_pcs_queries» «_loop0» "query"))]
      [σ (.n (valf% «lean_pcs_queries» «_loop0» "leaf"))]))

/-- The witness's `j`-th walked path is the iteration's, at the loop's frame at `g^j`. -/
theorem walkedAt_eq (rd : Reader) (V : FrameMap) (i w : ℕ) (links eqw tabs leaves reached : E)
    (la : List E) (j : ℕ) :
    walkedAt rd V i w links eqw tabs leaves reached la j =
      walkedOn rd V i w links eqw tabs leaves reached j
        (V (queriesLoopFn i w) (gen ^ j :: la) []) := rfl

/-! ## The statement -/

/-- **`lean_pcs_queries` is sound at the witness's walked paths**, at level `i` and `w` windows: on a
memory image, under a call relation `C ≤ Rel` unfolding at `V`, a valuation `σ` holding the body
of the specialisation on `[leaves, reached, eqw, queries, tabs, g^n]`, `n < 512`, the records
naming positions of depth `QW · w + cd` and the split tables at `tabs`, gives its meaning at the
paths the witness reads off the loop's frames (`walkedAt`), the loop's arguments off `σ`. -/
def lean_pcs_queries_sound_SpecP (i w : ℕ) : Prop :=
  ∀ (cd n : ℕ), 2 ≤ cd → cd ≤ 8 → n < 512 → ∀ {κ : ℕ}, κ ≤ 32 →
    ∀ (L : MemoryImage κ) (rd : Reader), rd = L.read → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsVP coreProgram rd C V → CallRel.Le C (coreProgram.Rel rd) →
    ∀ (fm : Fn) (σ : Val) (leaves reached eqw queries tabs : E) (rets : List E),
      coreProgram.find? (queriesFn i w) = some fm →
      fm.params.map σ = [leaves, reached, eqw, queries, tabs, gen ^ n] →
      Stmt.HoldsList C rd σ fm.body False (fun rs ↦ rs = rets) →
      QueryRecsOk rd queries n (qw * w + cd) cd → SplitTabs rd tabs →
      MeaningLeanPcsQueries (levelBase i) (levelFolds i) w cd n rd
        ((List.range n).map
          (walkedAt rd V i w (σ (.n (valf% «lean_pcs_queries» "links"))) eqw tabs leaves reached
            [gen ^ n, σ (.n (valf% «lean_pcs_queries» "links")), queries,
              σ (.n (valf% «lean_pcs_queries» "n_last")), eqw, tabs, leaves, reached]))
        [leaves, reached, eqw, queries, tabs, gen ^ n] rets

/-! ## The names -/

/-- The witness' names at the level of base `b` are the templates', decided. -/
theorem queriesFns_eq : ∀ b ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 →
    queriesFn (1 - b) w = pqName b w ∧ queriesLoopFn (1 - b) w = pqLoopName b w := by
  decide

/-- The witness' specialisation of `lean_pcs_queries` and its loop are the templates'. -/
theorem queriesFn_eq (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    queriesFn i w = pqName (levelBase i) w ∧
      queriesLoopFn i w = pqLoopName (levelBase i) w := by
  by_cases hi : i = 0
  · subst hi
    exact queriesFns_eq 1 le_rfl w hw1 hw4
  · have h := queriesFns_eq 0 (Nat.zero_le _) w hw1 hw4
    simp only [queriesFn, queriesLoopFn, levelBase, hi, ↓reduceIte] at h ⊢
    exact h

/-- The witness' leaf function is the template's. -/
theorem leafFn_eq (i : ℕ) : pqLeafName (levelBase i) = leafFn i := by
  unfold pqLeafName leafFn levelBase
  by_cases hi : i = 0 <;> simp [hi]

/-! ## The loop's shape -/

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader}

theorem pqGuardA_atoms (g : ℕ) : AllAtoms (pqGuardA g) := allAtoms_atoms [_, _, _, _, _]

theorem pqRecordA_atoms (w : ℕ) : AllAtoms (pqRecordA w) :=
  allAtoms_atoms [_, _, _, _, _, _, _, _, _]

/-- **An iteration is atoms, a call and a dispatch.** -/
theorem pqLoopA_flatC (base w : ℕ) : FlatC (pqLoopA base w) := by
  intro x hx
  unfold pqLoopA at hx
  simp only [List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h) | h
  · exact Or.inl (allAtoms_atoms [_, _, _, _] x h)
  · exact Or.inl (oqSlotT_atoms _ _ _ _ x h)
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
  · exact Or.inl (pqRecordA_atoms _ x h)
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
  · exact Or.inl (pqGuardA_atoms _ x h)

theorem pqLoopA_mem_slot {base w : ℕ} {a : Stmt}
    (h : a ∈ oqSlotT pqQueries pqNLast pqXi pqSlot) : a ∈ pqLoopA base w := by
  unfold pqLoopA; simp only [List.mem_append]; tauto

theorem pqLoopA_mem_record {base w : ℕ} {a : Stmt} (h : a ∈ pqRecordA w) :
    a ∈ pqLoopA base w := by
  unfold pqLoopA; simp only [List.mem_append]; tauto

theorem pqLoopA_mem_guard {base w : ℕ} {a : Stmt} (h : a ∈ pqGuardA (pqW + 9)) :
    a ∈ pqLoopA base w := by
  unfold pqLoopA; simp only [List.mem_append]; tauto

/-- A loop helper's frame's parameters. -/
theorem pqLoop_params {fl : Fn} (hpl : fl.params = pqLoopParams) {τ : Val} {x Nv : E}
    {rest : List E} (hp : fl.params.map τ = x :: Nv :: rest) :
    τ pqXi = x ∧ τ pqBound = Nv ∧
      rest = [τ pqLinks, τ pqQueries, τ pqNLast, τ pqEqw, τ pqTabs, τ pqCap, τ pqFlags] := by
  rw [hpl] at hp
  simp only [pqLoopParams, List.map_cons, List.map_nil, List.cons.injEq] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.symm⟩

/-- **An iteration's guard and next arguments**: on the parameters `x :: N_v :: rest`, a block
holding the guard's atoms from `g` has the guard `x·g + N_v` and the next call's arguments
`x·g :: N_v :: rest`. -/
theorem pqGuard_hc {C : CallRel} {fl : Fn} (hpl : fl.params = pqLoopParams) {Nv : E}
    {rest : List E} {τ : Val} {x : E} (hp : fl.params.map τ = x :: Nv :: rest) {A : List Stmt}
    (hA : BlockOkC C rd τ A) {g : ℕ} (hsub : ∀ a, a ∈ pqGuardA g → a ∈ A) :
    τ (.n (g + 2)) = x * gen + Nv ∧ (pqNextArgs g).map τ = x * gen :: Nv :: rest := by
  obtain ⟨h0, h1, hr⟩ := pqLoop_params hpl hp
  have a0 : τ (.n g) = word 2 0 := hA.atom (a := .const _ _) (hsub _ (by simp [pqGuardA]))
  have a1 : τ (.n (g + 1)) = τ pqXi * τ (.n g) :=
    hA.atom (a := .mul _ _ _) (hsub _ (by simp [pqGuardA]))
  have a2 : τ (.n (g + 2)) = τ (.n (g + 1)) + τ pqBound :=
    hA.atom (a := .add _ _ _) (hsub _ (by simp [pqGuardA]))
  have a3 : τ (.n (g + 3)) = word 2 0 := hA.atom (a := .const _ _) (hsub _ (by simp [pqGuardA]))
  have a4 : τ (.n (g + 4)) = τ pqXi * τ (.n (g + 3)) :=
    hA.atom (a := .mul _ _ _) (hsub _ (by simp [pqGuardA]))
  refine ⟨by rw [a2, a1, a0, word_gen, h0, h1], ?_⟩
  simp only [pqNextArgs, List.map_cons, List.map_nil]
  rw [a4, a3, word_gen, h0, h1, hr]

/-! ## One iteration -/

/-- The windows of a position of depth `QW · w + cd` are its `w` below the cap and the cap leaf's
index. -/
theorem qwN_windows (w cd : ℕ) : qwN (qw * w + cd) cd = w + 1 := by
  unfold qwN qwNp
  rw [qw_eq]
  omega

/-- **The `j`-th iteration of the loop at its frame `τ`**, of a level of `n < 512` queries: its
block holds, `n_last = g^(n - 1)`, the records name positions, the split tables lie at `tabs`,
`xi = g^j`, the record before the first has the windows pointer `0`, and the records of the `j`
paths `ws` before it, each in the tree, lie in `links`. -/
structure PqIterAt (C : CallRel) (rd : Reader) (i w cd n : ℕ) (τ : Val) (j : ℕ) (ws : List Walked)
    (folds : List E) : Prop where
  small : n < 512
  block : BlockOkC C rd τ (pqLoopA (levelBase i) w)
  nLast : τ pqNLast = gen ^ (n - 1)
  recs : QueryRecsOk rd (τ pqQueries) n (qw * w + cd) cd
  split : SplitTabs rd (τ pqTabs)
  xi : τ pqXi = gen ^ j
  lt : j < n
  first : LoadHolds rd (τ pqLinks) recWins 0
  len : ws.length = j
  before : WalkRecs rd w cd (τ pqLinks) ws folds
  inTree : ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)

/-- **What an iteration hands `lean_pcs_path`**: `PathPre` at the path's arguments, at the position `q`
its query's record holds and the row off its leaf's call's frame; and a walked path at that
position and of that row opens the query's slot, its record's fold its row's. -/
theorem pqIter_pre (hκ : κ ≤ 32) (hrd : rd = L.read) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP coreProgram rd C V) {i w cd n : ℕ} {τ : Val} {j : ℕ} {ws : List Walked}
    {folds : List E} (h : PqIterAt C rd i w cd n τ j ws folds) :
    ∃ slot q : ℕ,
      PathPre w cd rd (τ pqLeaf) (τ pqRec) (τ pqPrev) (τ pqLinks) (τ pqXi) (τ pqTabs) j ws folds q
        (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf])) (τ (.n pqW)) (τ pqFold) ∧
      LoadHolds rd (τ pqQuery) 0 (eOfNat q) ∧
      ∀ p : Walked, p.leafIndex = q →
        p.leaf = leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf]) →
        LeanPcsPathOpens (levelBase i) (levelFolds i) n rd (τ pqQueries) (τ pqEqw) j slot p ∧
          ∀ alphas : List E, alphas.length = levelFolds i →
            FoldTabAt rd (levelBase i) (τ pqEqw) alphas →
            τ pqFold = foldRow (lanesOf (levelBase i) p.leaf) alphas := by
  obtain ⟨hn, hA, hnl, hrecs, hT, hx, hj, hfirst, hlen, hws, hin⟩ := h
  -- the record before the path's, and the path's
  have m0 : τ (.n pqT) = τ pqXi * τ pqXi :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m1 : τ (.n (pqT + 1)) = τ (.n pqT) * τ (.n pqT) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m2 : τ (.n (pqT + 2)) = τ (.n (pqT + 1)) * τ (.n (pqT + 1)) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m3 : τ pqPrev = τ pqLinks * τ (.n (pqT + 2)) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have hprev : τ pqPrev = τ pqLinks * gen ^ (leanPcsRec * j) := by
    rw [m3, m2, m1, m0, hx, show leanPcsRec * j = j * 8 from Nat.mul_comm _ _, pow_mul]
    generalize gen ^ j = y
    ring
  have c6 : τ (.n (pqW + 6)) = word (2 ^ leanPcsRec) 0 :=
    hA.atom (a := .const _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have m7 : τ pqRec = τ pqPrev * τ (.n (pqW + 6)) :=
    hA.atom (a := .mul _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have hrecP : τ pqRec = τ pqPrev * gen ^ leanPcsRec := by
    rw [m7, c6, word_two_pow (by decide)]
  have hrec : τ pqRec = pathRecPtr (τ pqLinks) j := by
    rw [hrecP, hprev, pathRecPtr, mul_assoc, ← pow_add, Nat.mul_add, Nat.mul_one]
  -- the slot
  obtain ⟨slot, hslot, hq, hmark⟩ := oqSlot_sound hκ hrd (Nat.zero_lt_of_lt hj)
    (lt_trans hn (by decide)) (queries := pqQueries) (nLast := pqNLast) (mark := pqXi)
    (k := pqSlot) (fun a ha ↦ hA.atom (pqLoopA_mem_slot ha)) hnl
  have hq' : τ pqQuery = τ pqQueries * gen ^ slot := hq
  -- the leaf
  have hcl : C (pqLeafName (levelBase i)) [τ pqEqw, τ pqQuery] [τ pqLeaf] :=
    hA (.call (pqLeafName (levelBase i)) [pqEqw, pqQuery] [pqLeaf]) (by unfold pqLoopA; simp)
  rw [leafFn_eq] at hcl
  obtain ⟨_, _, _, ha, hr, ⟨hrl, hnode, hfold⟩, -⟩ := lean_pcs_leaf_call hU i hcl
  cases ha
  cases hr
  -- the record's cells
  have l1 : LoadHolds rd (τ pqQuery) qWins (τ (.n pqW)) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l2 : LoadHolds rd (τ pqPrev) (leanPcsRec + recWins) (τ (.n pqW)) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l3 : LoadHolds rd (τ pqQuery) qFold (τ pqFold) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l4 : LoadHolds rd (τ pqPrev) (leanPcsRec + recFold) (τ pqFold) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l5 : LoadHolds rd (τ pqPrev) (leanPcsRec + recLeaf) (τ pqLeaf) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  rw [← loadHolds_mul_gen_pow, ← hrecP] at l2 l4 l5
  -- the query's position and windows
  rw [hq', loadHolds_mul_gen_pow, Nat.add_comm slot] at l1
  obtain ⟨q, hq2, hpos, hrun⟩ := hrecs slot hslot _ l1
  rw [qwN_windows] at hrun
  have hposq : LoadHolds rd (τ pqQuery) 0 (eOfNat q) := by
    rw [hq', loadHolds_mul_gen_pow, Nat.add_zero]
    exact hpos
  refine ⟨slot, q, ⟨hlen, hx, lt_trans hj hn, hrec, hprev, hfirst, hws, hin, hq2, hT, hnode, l2,
    hrun, l4, l5⟩, hposq, fun p hli hlf ↦ ⟨⟨hslot, by rw [hli]; exact hpos, by rw [← hx]; exact hmark,
      fun alphas hal hE ↦ ?_, by rw [hlf]; exact hrl⟩, fun alphas hal hE ↦ ?_⟩⟩
  · rw [hlf, Nat.add_comm qFold slot, ← loadHolds_mul_gen_pow, ← hq']
    exact hfold alphas hal hE
  · rw [hlf]
    exact loadHolds_unique l3 (hfold alphas hal hE)

/-- **One iteration**, the `j`-th, at its frame `τ` (`PqIterAt`): the walked path `walkedOn` reads
off the frames is in the tree, opens a query marked `g^j`, satisfies `PathAt` among `ws`, and its
record's fold is its row's; its tie is the arm `c` its dispatch enters. -/
theorem pqIter_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP coreProgram rd C V) (hCle : CallRel.Le C (coreProgram.Rel rd))
    {i w cd n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hcd : 2 ≤ cd) (hcd8 : cd ≤ 8) {τ : Val} {j : ℕ}
    {ws : List Walked} {folds : List E} (h : PqIterAt C rd i w cd n τ j ws folds) :
    ∃ slot c : ℕ,
      (walkedOn rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j
          τ).leafIndex < 2 ^ (qw * w + cd) ∧
        LeanPcsPathOpens (levelBase i) (levelFolds i) n rd (τ pqQueries) (τ pqEqw) j slot
          (walkedOn rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ) ∧
        PathAt w cd rd (pathRecPtr (τ pqLinks) j) (τ pqCap) (τ pqFlags) j ws folds (τ pqFold)
          (walkedOn rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ) ∧
        (∀ alphas : List E, alphas.length = levelFolds i →
          FoldTabAt rd (levelBase i) (τ pqEqw) alphas →
          τ pqFold = foldRow (lanesOf (levelBase i)
            (walkedOn rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j
              τ).leaf) alphas) ∧
        c < 3 + 6 * w ∧ τ pqTie = ofK (addressOfIndex c) ∧
        (walkedOn rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ).tie =
          Tie.ofCode c := by
  obtain ⟨slot, q, hpre, hposq, hopen⟩ := pqIter_pre hκ hrd hU h
  have hA := h.block
  have hrp : recPos rd (τ pqQuery) = q :=
    recPos_of_load (lt_of_lt_of_le hpre.pos (Nat.pow_le_pow_right (by decide)
      (by rw [qw_eq]; omega))) hposq
  -- the tie's specialisation of `lean_pcs_path`
  obtain ⟨c, hc, hxc, hcall⟩ := hA.dispatch (x := pqTie) (fs := pqPathNames w)
    (args := pqPathArgs) (rets := [pqTied]) (by unfold pqLoopA; simp)
  have hc' : c < 3 + 6 * w := by
    rw [pqPathNames, List.length_map, List.length_range, qw_eq] at hc
    exact hc
  have hname : (pqPathNames w)[c]'hc = leanPcsPathName c w := by
    simp only [pqPathNames, List.getElem_map, List.getElem_range]
  rw [hname] at hcall
  simp only [pqPathArgs, List.map_cons, List.map_nil] at hcall
  have hct : c < leanPcsTies w := by
    show c < 3 + qw * w
    rw [qw_eq]
    exact hc'
  have h27 : leanPcsTies w ≤ 27 := by
    show 3 + qw * w ≤ 27
    rw [qw_eq]
    omega
  have hlog : logGT (τ pqTie) (leanPcsTies w) = c := by
    rw [← LeanVM.Guest.Fast.logG_eq_logGT (τ pqTie) (bound := leanPcsTies w) (le_trans h27 (by decide))]
    exact LeanVM.Guest.B1.Sig.logG_eq hct (le_trans h27 (by decide)) hxc
  obtain ⟨fp, hfp, hpp, hbp⟩ := leanPcsPath_shape hw1 hw4 hc'
  -- it returns `0`
  have htied : τ pqTied = 0 := by
    obtain ⟨fn, hfn, -, hbody⟩ := hU _ _ _ hcall
    rw [hfp] at hfn
    cases hfn
    rw [hbp] at hbody
    have h := (pathBodySound c w cd hw1 hw4 hc' hcd hcd8 L hκ rd hrd C V hU hCle _ _ hbody).1
    simpa using h
  -- its frame, on the record, the record before, and `g^j`
  have hpre' := hpre
  rw [hpre.hrec, hpre.hprev, h.xi] at hpre'
  rw [htied, hpre.hrec, hpre.hprev, h.xi] at hcall
  obtain ⟨fn, hfn, hpar, hbody⟩ := hU _ _ _ hcall
  rw [hfp] at hfn
  cases hfn
  rw [hbp] at hbody
  rw [hpp] at hpar
  simp only [ppParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hpar
  obtain ⟨-, hP⟩ := pathBodySound c w cd hw1 hw4 hc' hcd hcd8 L hκ rd hrd C V hU hCle _ _ hbody
  have hP' := hP j ws folds q (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf]))
    (τ (.n pqW)) (τ pqFold) (by rw [p0, p1, p2, p3, p4, p5]; exact hpre')
  rw [p1, p6, p7] at hP'
  -- the walked path off the frames is the witness's at that frame
  have hw : walkedOn rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ =
      pathWitness c w rd V
        (V (leanPcsPathName c w)
          [τ pqLeaf, pathRecPtr (τ pqLinks) j, τ pqLinks * gen ^ (leanPcsRec * j), τ pqLinks, gen ^ j,
            τ pqTabs, τ pqCap, τ pqFlags] [0]) q
        (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf])) := by
    show pathWitness (logGT (τ pqTie) (leanPcsTies w)) w rd V
      (V (leanPcsPathName (logGT (τ pqTie) (leanPcsTies w)) w)
        [τ pqLeaf, pathRecPtr (τ pqLinks) j, τ pqLinks * gen ^ (leanPcsRec * j), τ pqLinks, gen ^ j,
          τ pqTabs, τ pqCap, τ pqFlags] [0])
      (recPos rd (τ pqQuery)) (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf])) = _
    rw [hlog, hrp]
  rw [hw]
  obtain ⟨hli, hlf, htie, hat⟩ := hP'
  obtain ⟨hopens, hfold⟩ := hopen _ hli hlf
  exact ⟨slot, c, by rw [hli]; exact hpre.pos, hopens, hat, hfold, hc', hxc, htie⟩

/-! ## The function -/

/-- **`lean_pcs_queries` is sound at the witness's walked paths**, at every level and `1 ≤ w ≤ 4`
windows. -/
theorem lean_pcs_queries_sound (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    lean_pcs_queries_sound_SpecP i w := by
  intro cd n hcd hcd8 hn κ hκ L rd hrd C V hU hCle fm σ leaves reached eqw queries tabs rets hfm
    hp hh hrecs hT
  have hb : levelBase i ≤ 1 := by unfold levelBase; split <;> omega
  obtain ⟨⟨fm', hfm', hpm, hbm⟩, fl, hfl, hpl, hbl⟩ := leanPcsQueries_shape hb hw1 hw4
  obtain ⟨eq1, eq2⟩ := queriesFn_eq i hw1 hw4
  rw [eq1, hfm'] at hfm
  cases hfm
  rw [hpm] at hp
  simp only [pqMainParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hp
  -- the function's body
  rw [hbm, pqMainT, holdsList_append] at hh
  simp only [pqMainA, pqMainRest, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hh
  obtain ⟨-, -, -, -, -, -, c6, l6, c7, m8, c9, s10, c11, -, hcall, c12, hret⟩ := hh
  have hfirst : LoadHolds rd (σ pqmLinks) recWins 0 := by rw [c6, word_zero] at l6; exact l6
  have hNo : n < ordG := by show n < 2 ^ 64 - 1; omega
  have hnl : 1 ≤ n → σ pqmNLast = gen ^ (n - 1) := fun hn1 ↦ by
    rw [m8, c7, a5, show gen ^ n = gen ^ (n - 1) * gen by rw [← pow_succ, Nat.sub_add_cancel hn1],
      mul_assoc, mul_comm gen, oqGInv_mul_gen, mul_one]
  have hcall' : 0 < n → C (pqLoopName (levelBase i) w) (1 :: gen ^ n ::
      [σ pqmLinks, queries, σ pqmNLast, eqw, tabs, leaves, reached]) [] := fun hn0 ↦ by
    have h := hcall (by
      rw [s10, c9, word_one, a5]
      intro h0
      have := (gen_pow_eq_one_iff hNo).mp (e_add_eq_zero_iff.mp h0).symm
      omega)
    rwa [c11, word_one, a0, a1, a2, a3, a4, a5] at h
  -- the iterations' frames
  have hsub : ∀ a, a ∈ pqGuardA (pqW + 9) → a ∈ pqLoopA (levelBase i) w :=
    fun a h ↦ pqLoopA_mem_guard h
  have hfr := loopV_frames hU hfl (A := pqLoopA (levelBase i) w) (c := pqW + 9 + 2)
    (args := pqNextArgs (pqW + 9)) (by rw [hbl]; rfl) (pqLoopA_flatC _ _)
    (fun τ x hp hA ↦ pqGuard_hc hpl hp hA hsub) (N := n) rfl hNo hcall'
  rw [← eq2] at hfr
  rw [c12, word_zero] at hret
  subst hret
  show MeaningLeanPcsQueries _ _ w cd n rd
    ((List.range n).map (walkedAt rd V i w (σ pqmLinks) eqw tabs leaves reached
      [gen ^ n, σ pqmLinks, queries, σ pqmNLast, eqw, tabs, leaves, reached])) _ _
  generalize σ pqmLinks = links at hfirst hfr ⊢
  generalize σ pqmNLast = nlast at hnl hfr ⊢
  -- the walked paths and their folds
  obtain ⟨Wj, hWj⟩ : ∃ Wj : ℕ → Walked, ∀ j, Wj j =
      walkedOn rd V i w links eqw tabs leaves reached j (V (queriesLoopFn i w)
        (gen ^ j :: [gen ^ n, links, queries, nlast, eqw, tabs, leaves, reached]) []) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Fj, hFj⟩ : ∃ Fj : ℕ → E, ∀ j, Fj j = V (queriesLoopFn i w)
      (gen ^ j :: [gen ^ n, links, queries, nlast, eqw, tabs, leaves, reached]) [] pqFold :=
    ⟨_, fun _ ↦ rfl⟩
  have hWeq : (List.range n).map (walkedAt rd V i w links eqw tabs leaves reached
      [gen ^ n, links, queries, nlast, eqw, tabs, leaves, reached]) = (List.range n).map Wj :=
    List.map_congr_left fun j _ ↦ (walkedAt_eq ..).trans (hWj j).symm
  rw [hWeq]
  have hF : ∀ k < n, ((List.range n).map Fj).getD k 0 = Fj k := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have hW : ∀ k < n, ((List.range n).map Wj).getD k default = Wj k := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have key : ∀ j < n, ∃ slot : ℕ, (Wj j).leafIndex < 2 ^ (qw * w + cd) ∧
      LeanPcsPathOpens (levelBase i) (levelFolds i) n rd queries eqw j slot (Wj j) ∧
      PathAt w cd rd (pathRecPtr links j) leaves reached j ((List.range j).map Wj)
        ((List.range n).map Fj) (Fj j) (Wj j) ∧
      ∀ alphas : List E, alphas.length = levelFolds i →
        FoldTabAt rd (levelBase i) eqw alphas →
        Fj j = foldRow (lanesOf (levelBase i) (Wj j).leaf) alphas := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      obtain ⟨hpk, hAk⟩ := hfr j hj
      obtain ⟨e0, -, er⟩ := pqLoop_params hpl hpk
      simp only [List.cons.injEq, and_true] at er
      obtain ⟨r2, r3, r4, r5, r6, r7, r8⟩ := er
      obtain ⟨slot, c, hit⟩ := pqIter_sound hκ hrd hU hCle hw1 hw4 hcd hcd8
        (ws := (List.range j).map Wj) (folds := (List.range n).map Fj)
        ⟨hn, hAk, by rw [← r4]; exact hnl (by omega), by rw [← r3]; exact hrecs,
          by rw [← r6]; exact hT, e0, hj, by rw [← r2]; exact hfirst, by simp,
          fun k hk ↦ by
            have hk' : k < j := by simpa using hk
            obtain ⟨-, -, -, hat, -⟩ := ih k hk' (lt_trans hk' hj)
            rw [List.getElem_map, List.getElem_range, hF k (lt_trans hk' hj), ← r2]
            exact hat.2.1,
          fun p hp ↦ by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
            rw [List.mem_range] at hk
            obtain ⟨-, hlt, -⟩ := ih k hk (lt_trans hk hj)
            exact hlt⟩
      rw [← r2, ← r3, ← r5, ← r6, ← r7, ← r8] at hit
      rw [hWj j, hFj j]
      exact ⟨slot, hit.1, hit.2.1, hit.2.2.1, hit.2.2.2.1⟩
  choose! sl hsl using key
  refine meaningLeanPcsQueries_of_paths (by simp) (slots := (List.range n).map sl) (by simp)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj hs alphas hal hE ↦ ?_)
  · have hj' : j < n := by simpa using hj
    rw [List.getElem_map, List.getElem_range, ← List.map_take, List.take_range,
      Nat.min_eq_left (by omega), List.range_succ, List.map_append]
    exact (hsl j hj').2.2.1.1
  · rw [hW j hj, show ((List.range n).map sl).getD j 0 = sl j by
      simp [List.getD_eq_getElem?_getD, hj]]
    exact (hsl j hj).2.1
  · rw [hW (j + 1) hj] at hs ⊢
    rw [hW j (by omega)]
    obtain ⟨k, hk, hfk⟩ := (hsl (j + 1) hj).2.2.1.2.2 hs
    obtain rfl : k = j := by omega
    rw [hF k (by omega)] at hfk
    rw [← (hsl (k + 1) hj).2.2.2 alphas hal hE, ← (hsl k (by omega)).2.2.2 alphas hal hE]
    exact hfk

/-! ## A level of leanPCS -/

/-- **`lean_pcs_queries` at level `i` of `2^n` words, as `lean_pcs_tree` calls it** (`QueriesSoundW`), under
a call relation below the program's that unfolds at the frame map. -/
theorem lean_pcs_queries_soundW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {rd : Reader} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V)
    (hC : CallRel.Le C (coreProgram.Rel rd)) : QueriesSoundW rd C V n i := by
  intro σt queries tabs r hG hrecs hT hc
  obtain ⟨κ, -, hκ, L, hrd⟩ := hG
  have hrow := levelTables h16 h32 hi
  have hcd1 := hrow.capMin_le
  have hcd2 := hrow.capDepth_lt
  have hw1 := hrow.windows_pos
  have hw2 := hrow.windows_le
  have hdep := hrow.depth_eq
  have hcd2' : 2 ≤ levelCapDepth n i := le_trans (by decide) hcd1
  have hcd8 : levelCapDepth n i ≤ 8 := by
    have h : leanPcsCapMin + leanPcsCaps ≤ 9 := by decide
    omega
  rw [← hdep, Nat.add_comm (levelCapDepth n i)] at hrecs
  obtain ⟨fn, hfind, hpar, hbody⟩ := hU _ _ _ hc
  have h := lean_pcs_queries_sound i hw1 (le_trans hw2 (by decide))
    (levelCapDepth n i) (levelQueries n i) hcd2' hcd8 (levelQueries_lt h16 h32 hi) hκ L rd hrd C V
    hU hC fn _ _ _ _ _ _ _ hfind hpar hbody hrecs hT
  obtain rfl : r = 0 := by simpa using h.1
  exact h

end

end LeanVM.Guest.B1.LeanPcs
