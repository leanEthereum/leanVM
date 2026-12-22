/-
  LeanVM.Guest.B1.Pcs.QueriesSound

  `pcs_queries` is sound: its body gives its meaning at the walked paths read off its frames.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesT
public import LeanVM.Guest.B1.Pcs.PathSpec
public import LeanVM.Guest.B1.Pcs.Leaf
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Opening.QueriesSound
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.B1.Pcs.PathWitness
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.LoopFrames
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_queries__L
import LeanVM.Guest.Data.ValNames.pcs_queries__L_loop0
import LeanVM.Guest.Data.ValNames.«pcs_tree__L»
import Mathlib.Tactic.Ring

/-!
# `pcs_queries`, sound

`pcs_queries` walks a level's `n` queries in the order of their positions, one an iteration of its
loop. Iteration `j`, at the frame `V loop (g^j :: …) []`:

* opens a query (`open_query`, the stacked opening's `oqSlot_sound`): a slot below `n`, marked
  `g^j`, whose record names a position and its windows (`QueryRecsOk`);
* hashes its row (`LeafSound`, the leaves' statement, taken as a hypothesis): the leaf's node
  behind the returned pointer and the row's fold in the query's fold cell;
* writes the path's record's windows pointer, fold and leaf, which with the records of the paths
  before (`WalkRecs`) is `PathPre`;
* dispatches on the hinted tie `c < 3 + QW · w` to `pcs_path`'s specialisation, whose body at its
  frame gives `PathAt` of the walked path its witness names (`PathBodySound`, taken as a
  hypothesis).

`walkedOn pw …` is the iteration's walked path, read off its frame and its callees' frames, and
`pcsWalkWith pw …` the level's. `pqIter_sound` is one iteration, `pcs_queries_sound` the function:
by induction on `j` the records of the paths before lie in `links`, and
`meaningPcsQueries_of_paths` gives `MeaningPcsQueries` at `pcsWalkWith pw …`.

`pcs_queries_soundW` is the function at a level of a size of leanPCS, as `pcs_tree` calls it: its
meaning at the walk the witness reads off the frames (`pcsWalkOf`, which is `pcsWalkWith
pathWitness …`), from `pcs_path`'s soundness at the witness's paths (`pathBodySound`) and the
leaves' (`leafSound`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Fast (logGT)
open LeanPcs

@[expose] public section

/-! ## The walked paths, off the frames -/

/-- **The walked path of the loop's iteration `j`**, off its frame `σ` and the frames of its
callees: the tie it dispatches on, the position its query's record holds, its row off its leaf's
call's frame (`leafRow`), and the path `pw` names at its `pcs_path` call's frame. -/
noncomputable def walkedOn (pw : PathWitness) (rd : Reader) (V : FrameMap) (i w : ℕ)
    (links eqw tabs leaves reached : E) (j : ℕ) (σ : Val) : Walked :=
  pw (logGT (σ (.n (valf% «pcs_queries» «_loop0» "slot[1]"))) (pcsTies w)) w rd V
    (V (pcsPathName (logGT (σ (.n (valf% «pcs_queries» «_loop0» "slot[1]"))) (pcsTies w)) w)
      [σ (.n (valf% «pcs_queries» «_loop0» "leaf")), pathRecPtr links j,
        links * gen ^ (pcsRec * j), links, gen ^ j, tabs, leaves, reached] [0])
    (kToNat ((memRead rd (σ (.n (valf% «pcs_queries» «_loop0» "query"))) 0).limb 0))
    (leafRow i (V (leafFn i) [eqw, σ (.n (valf% «pcs_queries» «_loop0» "query"))]
      [σ (.n (valf% «pcs_queries» «_loop0» "leaf"))]))

/-- **The paths `pcs_queries` walks at level `i` of `w` windows**, in the order of the walk, their
paths named by `pw`: iteration `j`'s off the loop's frame at `g^j` on its other arguments `la`. -/
noncomputable def pcsWalkWith (pw : PathWitness) (rd : Reader) (V : FrameMap) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (n : ℕ) : List Walked :=
  (List.range n).map fun j ↦
    walkedOn pw rd V i w links eqw tabs leaves reached j (V (queriesLoopFn i w) (gen ^ j :: la) [])

/-! ## The leaves -/

/-- **The leaves are sound at a frame, their row `leafRow`**: under a call relation that unfolds at
`V`, a call of level `i`'s leaf on `[eqw, query]` returning `[leaf]` has a row of the level's
width, off its frame, whose leaf's node is read through `leaf` and whose fold at any challenges
with the eq table `eqw` is in the query's fold cell (`MeaningPcsLeafIf`). -/
def LeafSound : Prop :=
  ∀ (i : ℕ) {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd = L.read →
    ∀ (C : CallRel) (V : FrameMap), UnfoldsVP coreProgram rd C V →
      CallRel.Le C (coreProgram.Rel rd) →
    ∀ (eqw query leaf : E), C (leafFn i) [eqw, query] [leaf] →
      (leafRow i (V (leafFn i) [eqw, query] [leaf])).length =
          rowLen (levelBase i) (levelFolds i) ∧
        NodeIf rd leaf (leafDigest (leafRow i (V (leafFn i) [eqw, query] [leaf]))) ∧
        ∀ alphas : List E, alphas.length = levelFolds i → EqwAt rd eqw alphas →
          LoadHolds rd query qFold
            (foldRow (lanesOf (levelBase i) (leafRow i (V (leafFn i) [eqw, query] [leaf])))
              alphas)

/-- **The leaves' statement holds**: `pcs_leaf_call`, the leaf's row named off its call's frame. -/
theorem leafSound : LeafSound := by
  intro i κ L hκ rd hrd C V hU hle eqw query leaf hc
  obtain ⟨_, _, _, ha, hr, h, -⟩ := pcs_leaf_call hU i hc
  cases ha
  cases hr
  exact h

/-! ## The statement -/

/-- **`pcs_queries` is sound with its walked paths named**, at level `i` and `w` windows, the paths
by `pw`: on a memory image, under a call relation `C ≤ Rel` unfolding at `V`, a valuation `σ`
holding the body of the specialisation on `[leaves, reached, eqw, queries, tabs, g^n]`, the records
naming positions of depth `QW · w + cd` and the split tables at `tabs`, gives its meaning at
`pcsWalkWith pw …`, the loop's arguments off `σ`. -/
def pcs_queries_sound_SpecP (pw : PathWitness) (i w : ℕ) : Prop :=
  ∀ (cd n : ℕ), 2 ≤ cd → cd ≤ 8 → n < 2 ^ 32 → ∀ {κ : ℕ}, κ ≤ 32 →
    ∀ (L : MemoryImage κ) (rd : Reader), rd = L.read → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsVP coreProgram rd C V → CallRel.Le C (coreProgram.Rel rd) →
    ∀ (fm : Fn) (σ : Val) (leaves reached eqw queries tabs : E) (rets : List E),
      coreProgram.find? (queriesFn i w) = some fm →
      fm.params.map σ = [leaves, reached, eqw, queries, tabs, gen ^ n] →
      Stmt.HoldsList C rd σ fm.body False (fun rs ↦ rs = rets) →
      QueryRecsOk rd queries n (qw * w + cd) cd → SplitTabs rd tabs →
      MeaningPcsQueries (levelBase i) (levelFolds i) w cd n rd
        (pcsWalkWith pw rd V i w (σ (.n (valf% «pcs_queries» "links"))) eqw tabs leaves reached
          [gen ^ n, σ (.n (valf% «pcs_queries» "links")), queries,
            σ (.n (valf% «pcs_queries» "n_last")), eqw, tabs, leaves, reached] n)
        [leaves, reached, eqw, queries, tabs, gen ^ n] rets

/-! ## The names -/

/-- The witness' names at the level of base `b` are the templates', decided. -/
theorem queriesFns_eq : ∀ b ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 →
    queriesFn (1 - b) w = pqName b w ∧ queriesLoopFn (1 - b) w = pqLoopName b w := by
  decide

/-- The witness' specialisation of `pcs_queries` and its loop are the templates'. -/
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

/-- **One iteration**, the `j`-th, at its frame `τ`: with `n_last = g^(n - 1)`, the records naming
positions, the split tables, the record before the first, and the records of the `j` paths `ws`
before it in `links`, the walked path `walkedOn` reads off the frames is in the tree, opens a query
marked `g^j`, satisfies `PathAt` among `ws`, and its record's fold is its row's. -/
theorem pqIter_sound {pw : PathWitness} (hpw : PathBodySound pw) (hleaf : LeafSound)
    (hκ : κ ≤ 32) (hrd : rd = L.read) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP coreProgram rd C V) (hCle : CallRel.Le C (coreProgram.Rel rd))
    {i w cd n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hcd : 2 ≤ cd) (hcd8 : cd ≤ 8) (hn1 : 1 ≤ n)
    (hn : n < 2 ^ 32) {τ : Val} (hA : BlockOkC C rd τ (pqLoopA (levelBase i) w))
    (hnl : τ pqNLast = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (τ pqQueries) n (qw * w + cd) cd)
    (hT : SplitTabs rd (τ pqTabs)) {j : ℕ} (hx : τ pqXi = gen ^ j) (hj : j < n)
    (hfirst : LoadHolds rd (τ pqLinks) recWins 0) {ws : List Walked} {folds : List E}
    (hlen : ws.length = j) (hws : WalkRecs rd w cd (τ pqLinks) ws folds)
    (hin : ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)) :
    ∃ slot : ℕ,
      (walkedOn pw rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j
          τ).leafIndex < 2 ^ (qw * w + cd) ∧
        PcsPathOpens (levelBase i) (levelFolds i) n rd (τ pqQueries) (τ pqEqw) j slot
          (walkedOn pw rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ) ∧
        PathAt w cd rd (pathRecPtr (τ pqLinks) j) (τ pqCap) (τ pqFlags) j ws folds (τ pqFold)
          (walkedOn pw rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ) ∧
        ∀ alphas : List E, alphas.length = levelFolds i → EqwAt rd (τ pqEqw) alphas →
          τ pqFold = foldRow (lanesOf (levelBase i)
            (walkedOn pw rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j
              τ).leaf) alphas := by
  -- the record before the path's, and the path's
  have m0 : τ (.n pqT) = τ pqXi * τ pqXi :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m1 : τ (.n (pqT + 1)) = τ (.n pqT) * τ (.n pqT) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m2 : τ (.n (pqT + 2)) = τ (.n (pqT + 1)) * τ (.n (pqT + 1)) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m3 : τ pqPrev = τ pqLinks * τ (.n (pqT + 2)) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have hprev : τ pqPrev = τ pqLinks * gen ^ (pcsRec * j) := by
    rw [m3, m2, m1, m0, hx, show pcsRec * j = j * 8 from Nat.mul_comm _ _, pow_mul]
    generalize gen ^ j = y
    ring
  have c6 : τ (.n (pqW + 6)) = word (2 ^ pcsRec) 0 :=
    hA.atom (a := .const _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have m7 : τ pqRec = τ pqPrev * τ (.n (pqW + 6)) :=
    hA.atom (a := .mul _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have hrecP : τ pqRec = τ pqPrev * gen ^ pcsRec := by
    rw [m7, c6, word_two_pow (by decide)]
  have hrec : τ pqRec = pathRecPtr (τ pqLinks) j := by
    rw [hrecP, hprev, pathRecPtr, mul_assoc, ← pow_add, Nat.mul_add, Nat.mul_one]
  -- the slot
  obtain ⟨slot, hslot, hq, hmark⟩ := oqSlot_sound hκ hrd hn1 hn (queries := pqQueries)
    (nLast := pqNLast) (mark := pqXi) (k := pqSlot)
    (fun a ha ↦ hA.atom (pqLoopA_mem_slot ha)) hnl
  have hq' : τ pqQuery = τ pqQueries * gen ^ slot := hq
  -- the leaf
  have hcl : C (pqLeafName (levelBase i)) [τ pqEqw, τ pqQuery] [τ pqLeaf] :=
    hA (.call (pqLeafName (levelBase i)) [pqEqw, pqQuery] [pqLeaf]) (by unfold pqLoopA; simp)
  rw [leafFn_eq] at hcl
  obtain ⟨hrl, hnode, hfold⟩ := hleaf i L hκ rd hrd C V hU hCle _ _ _ hcl
  -- the record's cells
  have l1 : LoadHolds rd (τ pqQuery) qWins (τ (.n pqW)) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l2 : LoadHolds rd (τ pqPrev) (pcsRec + recWins) (τ (.n pqW)) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l3 : LoadHolds rd (τ pqQuery) qFold (τ pqFold) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l4 : LoadHolds rd (τ pqPrev) (pcsRec + recFold) (τ pqFold) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have l5 : LoadHolds rd (τ pqPrev) (pcsRec + recLeaf) (τ pqLeaf) :=
    hA.atom (a := .load _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  rw [← loadHolds_mul_gen_pow, ← hrecP, hrec] at l2 l4 l5
  -- the query's position and windows
  rw [hq', loadHolds_mul_gen_pow, Nat.add_comm slot] at l1
  obtain ⟨q, hq2, hpos, hrun⟩ := hrecs slot hslot _ l1
  rw [qwN_windows] at hrun
  have hq64 : q < 2 ^ 64 := lt_of_lt_of_le hq2 (Nat.pow_le_pow_right (by decide)
    (by rw [qw_eq]; omega))
  have hrp : recPos rd (τ pqQuery) = q :=
    recPos_of_load hq64 (by rw [hq', loadHolds_mul_gen_pow, Nat.add_zero]; exact hpos)
  -- the tie's specialisation of `pcs_path`
  obtain ⟨c, hc, hxc, hcall⟩ := hA.dispatch (x := pqTie) (fs := pqPathNames w)
    (args := pqPathArgs) (rets := [pqTied]) (by unfold pqLoopA; simp)
  have hc' : c < 3 + 6 * w := by
    rw [pqPathNames, List.length_map, List.length_range, qw_eq] at hc
    exact hc
  have hname : (pqPathNames w)[c]'hc = pcsPathName c w := by
    simp only [pqPathNames, List.getElem_map, List.getElem_range]
  rw [hname] at hcall
  simp only [pqPathArgs, List.map_cons, List.map_nil] at hcall
  have hct : c < pcsTies w := by
    show c < 3 + qw * w
    rw [qw_eq]
    exact hc'
  have h27 : pcsTies w ≤ 27 := by
    show 3 + qw * w ≤ 27
    rw [qw_eq]
    omega
  have hlog : logGT (τ pqTie) (pcsTies w) = c := by
    rw [← LeanVM.Guest.Fast.logG_eq_logGT (τ pqTie) (bound := pcsTies w) (le_trans h27 (by decide))]
    exact LeanVM.Guest.B1.Sig.logG_eq hct (le_trans h27 (by decide)) hxc
  obtain ⟨fp, hfp, hpp, hbp⟩ := pcsPath_shape hw1 hw4 hc'
  -- it returns `0`
  have htied : τ pqTied = 0 := by
    obtain ⟨fn, hfn, -, hbody⟩ := hU _ _ _ hcall
    rw [hfp] at hfn
    cases hfn
    rw [hbp] at hbody
    have h := (hpw c w cd hw1 hw4 hc' hcd hcd8 L hκ rd hrd C V hU hCle _ _ hbody).1
    simpa using h
  -- its frame, on the record, the record before, and `g^j`
  rw [htied, hrec, hprev, hx] at hcall
  obtain ⟨fn, hfn, hpar, hbody⟩ := hU _ _ _ hcall
  rw [hfp] at hfn
  cases hfn
  rw [hbp] at hbody
  rw [hpp] at hpar
  simp only [ppParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hpar
  obtain ⟨-, hP⟩ := hpw c w cd hw1 hw4 hc' hcd hcd8 L hκ rd hrd C V hU hCle _ _ hbody
  have hP' := hP j ws folds q (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf]))
    (τ (.n pqW)) (τ pqFold) (by
      rw [p0, p1, p2, p3, p4, p5]
      exact ⟨hlen, rfl, lt_trans hj (lt_trans hn (by decide)), rfl, rfl, hfirst, hws, hin, hq2,
        hT, hnode, l2, hrun, l4, l5⟩)
  rw [p1, p6, p7] at hP'
  -- the walked path off the frames is `pw`'s
  have hw : walkedOn pw rd V i w (τ pqLinks) (τ pqEqw) (τ pqTabs) (τ pqCap) (τ pqFlags) j τ =
      pw c w rd V
        (V (pcsPathName c w)
          [τ pqLeaf, pathRecPtr (τ pqLinks) j, τ pqLinks * gen ^ (pcsRec * j), τ pqLinks, gen ^ j,
            τ pqTabs, τ pqCap, τ pqFlags] [0]) q
        (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf])) := by
    show pw (logGT (τ pqTie) (pcsTies w)) w rd V
      (V (pcsPathName (logGT (τ pqTie) (pcsTies w)) w)
        [τ pqLeaf, pathRecPtr (τ pqLinks) j, τ pqLinks * gen ^ (pcsRec * j), τ pqLinks, gen ^ j,
          τ pqTabs, τ pqCap, τ pqFlags] [0])
      (recPos rd (τ pqQuery)) (leafRow i (V (leafFn i) [τ pqEqw, τ pqQuery] [τ pqLeaf])) = _
    rw [hlog, hrp]
  rw [hw]
  obtain ⟨hli, hlf, -, hat⟩ := hP'
  refine ⟨slot, by rw [hli]; exact hq2, ⟨hslot, by rw [hli]; exact hpos, by rw [← hx]; exact hmark,
    fun alphas hal hE ↦ ?_, by rw [hlf]; exact hrl⟩, hat, fun alphas hal hE ↦ ?_⟩
  · rw [hlf, Nat.add_comm qFold slot, ← loadHolds_mul_gen_pow, ← hq']
    exact hfold alphas hal hE
  · rw [hlf]
    exact loadHolds_unique l3 (hfold alphas hal hE)

/-! ## The function -/

/-- **`pcs_queries` is sound with its walked paths named**, at every level and `1 ≤ w ≤ 4`
windows, from `pcs_path`'s soundness at a frame and the leaves'. -/
theorem pcs_queries_sound {pw : PathWitness} (hpw : PathBodySound pw) (hleaf : LeafSound)
    (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) : pcs_queries_sound_SpecP pw i w := by
  intro cd n hcd hcd8 hn κ hκ L rd hrd C V hU hCle fm σ leaves reached eqw queries tabs rets hfm
    hp hh hrecs hT
  have hb : levelBase i ≤ 1 := by unfold levelBase; split <;> omega
  obtain ⟨⟨fm', hfm', hpm, hbm⟩, fl, hfl, hpl, hbl⟩ := pcsQueries_shape hb hw1 hw4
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
  show MeaningPcsQueries _ _ w cd n rd
    (pcsWalkWith pw rd V i w (σ pqmLinks) eqw tabs leaves reached
      [gen ^ n, σ pqmLinks, queries, σ pqmNLast, eqw, tabs, leaves, reached] n) _ _
  generalize σ pqmLinks = links at hfirst hfr ⊢
  generalize σ pqmNLast = nlast at hnl hfr ⊢
  -- the walked paths and their folds
  obtain ⟨Wj, hWj⟩ : ∃ Wj : ℕ → Walked, ∀ j, Wj j =
      walkedOn pw rd V i w links eqw tabs leaves reached j (V (queriesLoopFn i w)
        (gen ^ j :: [gen ^ n, links, queries, nlast, eqw, tabs, leaves, reached]) []) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Fj, hFj⟩ : ∃ Fj : ℕ → E, ∀ j, Fj j = V (queriesLoopFn i w)
      (gen ^ j :: [gen ^ n, links, queries, nlast, eqw, tabs, leaves, reached]) [] pqFold :=
    ⟨_, fun _ ↦ rfl⟩
  have hWeq : pcsWalkWith pw rd V i w links eqw tabs leaves reached
      [gen ^ n, links, queries, nlast, eqw, tabs, leaves, reached] n = (List.range n).map Wj := by
    unfold pcsWalkWith
    exact List.map_congr_left fun j _ ↦ (hWj j).symm
  rw [hWeq]
  have hF : ∀ k < n, ((List.range n).map Fj).getD k 0 = Fj k := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have hW : ∀ k < n, ((List.range n).map Wj).getD k default = Wj k := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have key : ∀ j < n, ∃ slot : ℕ, (Wj j).leafIndex < 2 ^ (qw * w + cd) ∧
      PcsPathOpens (levelBase i) (levelFolds i) n rd queries eqw j slot (Wj j) ∧
      PathAt w cd rd (pathRecPtr links j) leaves reached j ((List.range j).map Wj)
        ((List.range n).map Fj) (Fj j) (Wj j) ∧
      ∀ alphas : List E, alphas.length = levelFolds i → EqwAt rd eqw alphas →
        Fj j = foldRow (lanesOf (levelBase i) (Wj j).leaf) alphas := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      obtain ⟨hpk, hAk⟩ := hfr j hj
      obtain ⟨e0, -, er⟩ := pqLoop_params hpl hpk
      simp only [List.cons.injEq, and_true] at er
      obtain ⟨r2, r3, r4, r5, r6, r7, r8⟩ := er
      have hit := pqIter_sound hpw hleaf hκ hrd hU hCle hw1 hw4 hcd hcd8 (by omega) hn hAk
        (by rw [← r4]; exact hnl (by omega)) (by rw [← r3]; exact hrecs)
        (by rw [← r6]; exact hT) e0 hj (by rw [← r2]; exact hfirst)
        (ws := (List.range j).map Wj) (folds := (List.range n).map Fj) (by simp)
        (fun k hk ↦ by
          have hk' : k < j := by simpa using hk
          obtain ⟨-, -, -, hat, -⟩ := ih k hk' (lt_trans hk' hj)
          rw [List.getElem_map, List.getElem_range, hF k (lt_trans hk' hj), ← r2]
          exact hat.2.1)
        (fun p hp ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
          rw [List.mem_range] at hk
          obtain ⟨-, hlt, -⟩ := ih k hk (lt_trans hk hj)
          exact hlt)
      rw [← r2, ← r3, ← r5, ← r6, ← r7, ← r8] at hit
      rw [hWj j, hFj j]
      exact hit
  choose! sl hsl using key
  refine meaningPcsQueries_of_paths (by simp) (slots := (List.range n).map sl) (by simp)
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

/-- **`pcs_queries` at level `i` of `2^n` words, as `pcs_tree` calls it**, under a call relation
below the program's that unfolds at the frame map: on a memory image, query records naming
positions of the level's tree and the split tables, a call from `pcs_tree`'s frame `σt` on the
cap's leaves, their flags and the eq table has `pcs_queries`' meaning at the walked paths the
witness reads off the frames (`pcsWalkOf`). -/
theorem pcs_queries_soundW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {rd : Reader} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V)
    (hC : CallRel.Le C (coreProgram.Rel rd)) :
    ∀ (σt : Val) (queries tabs r : E), GrindImage rd →
      QueryRecsOk rd queries (levelQueries n i) (levelDepth n i) (levelCapDepth n i) →
      SplitTabs rd tabs →
      C (queriesFn i (levelWindows n i))
        [σt (.n (treeCapVal i)) * gen ^ (3 * 2 ^ levelCapDepth n i),
          σt (.n (treeFlagsVal i)) * gen ^ 2 ^ levelCapDepth n i,
          σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2), queries, tabs,
          gen ^ levelQueries n i] [r] →
      MeaningPcsQueries (levelBase i) (levelFolds i) (levelWindows n i) (levelCapDepth n i)
        (levelQueries n i) rd (pcsWalkOf rd V n i σt queries tabs)
        [σt (.n (treeCapVal i)) * gen ^ (3 * 2 ^ levelCapDepth n i),
          σt (.n (treeFlagsVal i)) * gen ^ 2 ^ levelCapDepth n i,
          σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2), queries, tabs,
          gen ^ levelQueries n i] [r] := by
  intro σt queries tabs r hG hrecs hT hc
  obtain ⟨κ, -, hκ, L, hrd⟩ := hG
  obtain ⟨-, hQ, -, -, -, -, -, -, hcd1, hcd2, -, hw1, hw2, hdep, -⟩ := levelTables h16 h32 hi
  have hcd2' : 2 ≤ levelCapDepth n i := le_trans (by decide) hcd1
  have hcd8 : levelCapDepth n i ≤ 8 := by
    have h : pcsCapMin + pcsCaps ≤ 9 := by decide
    omega
  rw [← hdep, Nat.add_comm (levelCapDepth n i)] at hrecs
  obtain ⟨fn, hfind, hpar, hbody⟩ := hU _ _ _ hc
  have h := pcs_queries_sound pathBodySound leafSound i hw1 (le_trans hw2 (by decide))
    (levelCapDepth n i) (levelQueries n i) hcd2' hcd8
    (lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by decide) (by decide))) hκ L rd hrd C V hU hC fn _
    _ _ _ _ _ _ hfind hpar hbody hrecs hT
  obtain rfl : r = 0 := by simpa using h.1
  exact h

end

end LeanVM.Guest.B1.Pcs
