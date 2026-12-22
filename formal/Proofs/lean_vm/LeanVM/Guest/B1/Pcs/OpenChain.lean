/-
  LeanVM.Guest.B1.Pcs.OpenChain

  The levels of a leanPCS opening, chained: from each level's run, the final level's and the glued
  weights, a run of the whole opening that passes the terminal's check.
-/

module

public import LeanVM.Guest.B1.Pcs.Roles
public import LeanVM.Guest.B1.Pcs.Run
import LeanVM.Guest.B1.Common.Run
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The levels of an opening, chained

`pcs_open` runs level `0`, then a loop of the levels before the final one, then the final level,
then a loop of the glued weights, and asserts the terminal's equation. Each of these has its role's
statement (`LevelRuns`, `FinalRuns`, `GluedOut`). This module joins them, with no reference to the
guest's code:

* `levelPt`: where level `i`'s fold challenges start in the opening's point;
* `LevelsRun rd n chain pt ph i m S st ds S' st'`: the levels `i` to `m - 1` run in a chain from the
  start `st` and the sponge `S`, level `k`'s record at `levelRecPtr chain k`, with what each read
  and drew `ds`, its phase `ph k`, and leave the start `st'` and the sponge `S'`;
* `tailPoint`, `gluedTerms`, `deficitTerms`: the closing point's coordinates from a level on, the
  glued claims' weights of the levels at them, and the query batches the guest's claim lacks;
* `levelsRun_of_levels`: a chain from each level's run;
* **`LevelsRun.opens`**: with the final level's run, the Spec's `whirLevelsOpen` runs from any
  state, to an end whose inner weight and target are the state's and these sums;
* **`glued_chain`**: the glued weights' loop adds the same sums to the running weight and claim;
* **`openRun_of_levels`**: from level `0` on, at the claim's seed, with the terminal's equation on
  the guest's words, a run of the whole opening (`OpenRun`).
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof VerifierProgram Sponge)
open LeanPcs

/-! ## Where a level's cells lie -/

/-- Where level `i`'s fold challenges start in the opening's point at `pt`: level `0`'s first,
then `PCS_FOLD` a level. -/
def levelPt (pt : E) (i : ℕ) : E := if i = 0 then pt else pt * gen ^ (1 + pcsFold * i)

/-- A level's fold challenges end where the next level's start. -/
theorem levelPt_succ (pt : E) (i : ℕ) : levelPt pt (i + 1) = levelPt pt i * gen ^ levelFold i := by
  have h0 : 1 + pcsFold * 1 = levelFold 0 := by decide
  have h1 : ∀ k, levelFold (k + 1) = pcsFold := fun k ↦ by
    rw [levelFold, ite_eq_right (Nat.succ_ne_zero k)]
    decide
  rcases i with _ | k
  · rw [levelPt, ite_eq_right (by omega), levelPt, ite_eq_left rfl, Nat.zero_add, h0]
  · rw [levelPt, ite_eq_right (by omega), levelPt, ite_eq_right (by omega), h1, mul_assoc,
      ← pow_add]
    congr 2

/-- A level's record ends where the next level's starts. -/
theorem levelRecPtr_succ (chain : E) (i : ℕ) :
    levelRecPtr chain (i + 1) = levelRecPtr chain i * gen ^ pcsLv := by
  rw [levelRecPtr, levelRecPtr, mul_assoc, ← pow_add, Nat.mul_succ]

/-- The levels from level `i`, a level of `2^n` words. -/
theorem levelsOf_drop {n i : ℕ} (hi : i < levelCount n) :
    (levelsOf n).drop i = levelAt n i :: (levelsOf n).drop (i + 1) := by
  have hl : i < (levelsOf n).length := by rw [length_levelsOf]; exact hi
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  simp [levelsOf]

/-! ## The chain -/

/-- **The levels `i` to `m - 1` of `2^n` words run in a chain**, from the start `st` and the sponge
`S`: level `k`'s record is at `levelRecPtr chain k` and its fold challenges at `levelPt pt k`, it
runs (`LevelRuns`) with what it read and drew, the `k - i`-th of `ds`, its phase is `ph k`, and the
next level starts from what it leaves. The chain leaves the start `st'` and the sponge `S'`. -/
inductive LevelsRun (rd : Reader) (n : ℕ) (chain pt : E) (ph : ℕ → List LeanPcs.Opening) :
    ℕ → ℕ → KeccakState → LevelStart → List LevelData → KeccakState → LevelStart → Prop
  | nil (i : ℕ) (S : KeccakState) (st : LevelStart) : LevelsRun rd n chain pt ph i i S st [] S st
  | cons {i m : ℕ} {S S' : KeccakState} {st next st' : LevelStart} {d : LevelData} {g : LevelGlue}
      {ds : List LevelData} :
      LevelRuns rd n i (levelRecPtr chain i) (levelPt pt i) S st d next g → d.phase = ph i →
      LevelsRun rd n chain pt ph (i + 1) m d.state next ds S' st' →
      LevelsRun rd n chain pt ph i m S st (d :: ds) S' st'

namespace LevelsRun

variable {rd : Reader} {n : ℕ} {chain pt : E} {ph : ℕ → List LeanPcs.Opening} {i m : ℕ}
  {S S' : KeccakState} {st st' : LevelStart} {ds : List LevelData}

/-- A chain has one entry a level. -/
theorem length (h : LevelsRun rd n chain pt ph i m S st ds S' st') : i + ds.length = m := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => rw [List.length_cons]; omega

/-- The phases of a chain's levels are the given ones. -/
theorem phases (h : LevelsRun rd n chain pt ph i m S st ds S' st') :
    ds.map (·.phase) = (List.range' i ds.length).map ph := by
  induction h with
  | nil => rfl
  | cons _ hp _ ih => rw [List.map_cons, List.length_cons, List.range'_succ, List.map_cons, hp, ih]

/-- A chain's levels' openings agree. -/
theorem agrees (h : LevelsRun rd n chain pt ph i m S st ds S' st') :
    ∀ d ∈ ds, PhaseAgrees treeHash d.phase := by
  induction h with
  | nil => intro d hd; cases hd
  | cons hl _ _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hl.agrees
    · exact ih d hd

/-- **The scalars a chain read lie at its start's cursor**, and its end's cursor is past them. -/
theorem stream (h : LevelsRun rd n chain pt ph i m S st ds S' st') :
    ReadsAt rd st.cursor (ds.flatMap (·.xs)) ∧
      st'.cursor = st.cursor * gen ^ (ds.flatMap (·.xs)).length := by
  induction h with
  | nil => exact ⟨readsAt_nil _ _, by simp⟩
  | cons hl _ _ ih =>
    obtain ⟨-, -, hcur, -⟩ := hl.next
    rw [hcur] at ih
    rw [List.flatMap_cons]
    exact ⟨readsAt_append.mpr ⟨hl.stream, ih.1⟩, by
      rw [ih.2, List.length_append, pow_add, mul_assoc]⟩

/-- **The fold challenges of a chain lie at its first level's place in the point**, and its end's
place is past them. -/
theorem point (h : LevelsRun rd n chain pt ph i m S st ds S' st') :
    ReadsAt rd (levelPt pt i) (ds.flatMap (·.alphas)) ∧
      levelPt pt m = levelPt pt i * gen ^ (ds.flatMap (·.alphas)).length := by
  induction h with
  | nil => exact ⟨readsAt_nil _ _, by simp⟩
  | @cons i m S S' st next st' d g ds hl _ _ ih =>
    rw [levelPt_succ, ← hl.shape.1] at ih
    rw [List.flatMap_cons]
    exact ⟨readsAt_append.mpr ⟨hl.alphas, ih.1⟩, by
      rw [ih.2, List.length_append, pow_add, mul_assoc]⟩

/-- **The start a chain leaves lies at its end's record**, with its sponge named, where the chain's
own start does. -/
theorem endAt (h : LevelsRun rd n chain pt ph i m S st ds S' st')
    (hst : LevelStartAt rd (levelRecPtr chain i) st) (hS : PtrOf rd st.fs S) :
    LevelStartAt rd (levelRecPtr chain m) st' ∧ PtrOf rd st'.fs S' := by
  induction h with
  | nil => exact ⟨hst, hS⟩
  | cons hl _ _ ih =>
    obtain ⟨hn, hp, -, -⟩ := hl.next
    exact ih (by rw [levelRecPtr_succ]; exact hn) hp

/-- **Each level of a chain runs.** -/
theorem level (h : LevelsRun rd n chain pt ph i m S st ds S' st') :
    ∀ k (hk : k < ds.length), ∃ (S1 : KeccakState) (st1 next : LevelStart) (g : LevelGlue),
      LevelRuns rd n (i + k) (levelRecPtr chain (i + k)) (levelPt pt (i + k)) S1 st1 ds[k] next
        g := by
  induction h with
  | nil => intro k hk; cases hk
  | @cons i m S S' st next st' d g ds hl _ _ ih =>
    intro k hk
    rcases k with _ | k
    · exact ⟨_, _, _, _, hl⟩
    · obtain ⟨S1, st1, next1, g1, h⟩ := ih k (by simpa using hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at h
      exact ⟨S1, st1, next1, g1, h⟩

end LevelsRun

/-! ## The closing point and the sums over the levels -/

/-- The closing point's coordinates from a level on: the fold challenges of the levels `ds`, the
final level's, and the closing rounds'. -/
def tailPoint (ds : List LevelData) (fd : FinalData) : List E :=
  ds.flatMap (·.alphas) ++ (fd.alphas ++ fd.tail)

/-- **The glued claims' weights of the levels `ds`**, the first of them level `i` of `2^n` words,
at the closing point: each level's out-of-domain claim's and its query batch's, at the coordinates
after its folds. -/
def gluedTerms (n : ℕ) (fd : FinalData) : ℕ → List LevelData → E
  | _, [] => 0
  | i, d :: ds => d.lam * eqEval d.oodPoint (tailPoint ds fd) +
      d.lam * d.lam * inducedWeight (levelVars n i) d.queries (powers d.lam d.queries.length)
        (tailPoint ds fd) + gluedTerms n fd (i + 1) ds

/-- **The query batches of the levels `ds`** that the guest's running claim lacks, each times the
challenges drawn after its level. -/
def deficitTerms (fd : FinalData) : ℕ → List LevelData → E
  | _, [] => 0
  | i, d :: ds => d.lam * d.lam * d.batched i * (tailPoint ds fd).prod + deficitTerms fd (i + 1) ds

theorem tailPoint_cons (d : LevelData) (ds : List LevelData) (fd : FinalData) :
    tailPoint (d :: ds) fd = d.alphas ++ tailPoint ds fd := by
  rw [tailPoint, tailPoint, List.flatMap_cons, List.append_assoc]

namespace LevelsRun

variable {rd : Reader} {n : ℕ} {chain pt : E} {ph : ℕ → List LeanPcs.Opening} {i m : ℕ}
  {S S' : KeccakState} {st st' : LevelStart} {ds : List LevelData}

/-- **A chain's last levels are a chain**, from a later level. -/
theorem drop (h : LevelsRun rd n chain pt ph i m S st ds S' st') :
    ∀ k, k ≤ ds.length → ∃ (S1 : KeccakState) (st1 : LevelStart),
      LevelsRun rd n chain pt ph (i + k) m S1 st1 (ds.drop k) S' st' := by
  induction h with
  | nil i S st =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨S, st, .nil i S st⟩
  | @cons i m S S' st next st' d g ds hl hp hr ih =>
    intro k hk
    rcases k with _ | k
    · exact ⟨S, st, .cons hl hp hr⟩
    · obtain ⟨S1, st1, h⟩ := ih k (by simpa using hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at h
      exact ⟨S1, st1, h⟩

/-- **The closing point from a chain's first level on** has the level's fold rounds and the
variables it leaves. -/
theorem tail_length (h : LevelsRun rd n chain pt ph i m S st ds S' st')
    (hm : m + 1 = levelCount n) {fd : FinalData} {cl res : E}
    (hfin : FinalRuns rd n m (levelPt pt m) S' st' fd cl res) :
    (tailPoint ds fd).length = levelFold i + levelVars n i := by
  induction h with
  | nil i S st =>
    rw [tailPoint, List.flatMap_nil, List.nil_append, List.length_append, hfin.shape.1,
      hfin.shape.2]
  | @cons i m S S' st next st' d g ds hl _ hr ih =>
    have him := hr.length
    have h5 : levelFold (i + 1) = 5 := by
      rw [levelFold, ite_eq_right (Nat.succ_ne_zero i)]
      rfl
    rw [tailPoint_cons, List.length_append, ih hm hfin, hl.shape.1, levelVars_succ, h5]
    simp only [levelVars]
    unfold levelCount at hm
    omega

/-- **The closing point from a chain's first level on lies at the level's place in the point.** -/
theorem tail_reads (h : LevelsRun rd n chain pt ph i m S st ds S' st') {fd : FinalData}
    {cl res : E} (hfin : FinalRuns rd n m (levelPt pt m) S' st' fd cl res) :
    ReadsAt rd (levelPt pt i) (tailPoint ds fd) := by
  obtain ⟨h1, h2⟩ := h.point
  rw [tailPoint]
  refine readsAt_append.mpr ⟨h1, ?_⟩
  rw [← h2]
  exact hfin.point

end LevelsRun

/-- **A chain from each level's run**: where every level `k < m` runs from any start at its record,
its phase `ph k`, the levels from `j` chain. -/
theorem levelsRun_of_levels {rd : Reader} {n : ℕ} {chain pt : E} {ph : ℕ → List LeanPcs.Opening}
    {m : ℕ}
    (hlev : ∀ k, k < m → ∀ (S : KeccakState) (st : LevelStart),
      LevelStartAt rd (levelRecPtr chain k) st → PtrOf rd st.fs S →
      ∃ (d : LevelData) (next : LevelStart) (g : LevelGlue),
        LevelRuns rd n k (levelRecPtr chain k) (levelPt pt k) S st d next g ∧ d.phase = ph k) :
    ∀ (c j : ℕ), j + c = m → ∀ (S : KeccakState) (st : LevelStart),
      LevelStartAt rd (levelRecPtr chain j) st → PtrOf rd st.fs S →
      ∃ (ds : List LevelData) (S' : KeccakState) (st' : LevelStart),
        LevelsRun rd n chain pt ph j m S st ds S' st'
  | 0, j, hj, S, st, _, _ => by
    obtain rfl : j = m := by omega
    exact ⟨[], S, st, .nil j S st⟩
  | c + 1, j, hj, S, st, hst, hS => by
    obtain ⟨d, next, g, hr, hp⟩ := hlev j (by omega) S st hst hS
    obtain ⟨hn, hpn, -, -⟩ := hr.next
    obtain ⟨ds, S', st', h⟩ := levelsRun_of_levels hlev c (j + 1) (by omega) d.state next
      (by rw [levelRecPtr_succ]; exact hn) hpn
    exact ⟨d :: ds, S', st', .cons hr hp h⟩

/-! ## The Spec's run of the levels -/

/-- **The Spec's levels run on a chain and its final level**: from any Spec state whose folds so
far leave level `i` its variables, the commitments read so far ending with level `i`'s tree,
`whirLevelsOpen` on the levels from `i` reads the chain's scalars then the final level's, and each
level's phase, and returns an end whose residual is the final level's, whose point is every
challenge rotated left by level `0`'s folds, whose inner weight is the state's glued claims' and
the chain's (`gluedTerms`), and whose target is the final level's claim, the state's deficit times
the chain's challenges, and the chain's own (`deficitTerms`). -/
theorem LevelsRun.opens {rd : Reader} {n : ℕ} {chain pt : E} {ph : ℕ → List LeanPcs.Opening}
    {i m : ℕ} {S S' : KeccakState} {st st' : LevelStart} {ds : List LevelData}
    (h : LevelsRun rd n chain pt ph i m S st ds S' st') (hm : m + 1 = levelCount n)
    {fd : FinalData} {claim residual : E}
    (hfin : FinalRuns rd n m (levelPt pt m) S' st' fd claim residual) :
    ∀ (ws : WhirState) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
      ws.alphas.length + levelFold i + levelVars n i = n → roots.length = i + 1 →
      roots[i]? = some (levelRoot n i st.root) →
      ∃ (opened : OpenEnd) (s' : Fs) (roots' : List (Digest320 × ℕ × ℕ × ℕ)),
        RunsWith (whirLevelsOpen n (levelFold 0) i ((levelsOf n).drop i) ws) ⟨S, []⟩
          (ds.flatMap (·.xs) ++ fd.xs) (ds.map (·.phase) ++ [fd.phase]) roots opened s' roots' ∧
        opened.residual = residual ∧
        opened.point = (ws.alphas ++ tailPoint ds fd).drop (levelFold 0) ++
          (ws.alphas ++ tailPoint ds fd).take (levelFold 0) ∧
        opened.inner = gluedWeight ws.glued (ws.alphas ++ tailPoint ds fd) +
          gluedTerms n fd i ds ∧
        opened.target = claim + (ws.claim - st.claim) * (tailPoint ds fd).prod +
          deficitTerms fd i ds := by
  induction h with
  | nil i S st =>
    intro ws roots hlen hrl hroot
    obtain ⟨opened, s', hrun, -, hres, hinner, hpoint, htarget⟩ := hfin.run ws roots hlen hroot
    have hdrop : (levelsOf n).drop i = [levelAt n i] := by
      rw [levelsOf_drop (by omega), List.drop_eq_nil_of_le (by rw [length_levelsOf]; omega)]
    refine ⟨opened, s', roots, ?_, hres, ?_, ?_, ?_⟩
    · rw [hdrop, whirLevelsOpen_singleton]
      exact hrun
    · rw [hpoint, tailPoint, List.flatMap_nil, List.nil_append, List.append_assoc]
    · rw [hinner, gluedTerms, add_zero, tailPoint, List.flatMap_nil, List.nil_append,
        List.append_assoc]
    · rw [deficitTerms, add_zero, tailPoint, List.flatMap_nil, List.nil_append]
      linear_combination htarget
  | @cons i m S S' st next st' d g ds hlev hph hrest ih =>
    intro ws roots hlen hrl hroot
    have him : i + 1 + ds.length = m := hrest.length
    obtain ⟨c, hrun, hc⟩ := hlev.run ws roots hlen hroot
    obtain ⟨hal, -, -, -⟩ := hlev.shape
    obtain ⟨-, -, -, hnr⟩ := hlev.next
    have hf1 : levelFold (i + 1) ≤ levelVars n i := by
      have h5 : levelFold (i + 1) = 5 := by
        rw [levelFold, ite_eq_right (Nat.succ_ne_zero i)]
        rfl
      rw [h5]
      simp only [levelVars]
      unfold levelCount at hm
      omega
    obtain ⟨opened, s', roots', hrun', hres, hpoint, hinner, htarget⟩ := ih hm hfin
      (glueLevel { ws with claim := c, alphas := ws.alphas ++ d.alphas } d.lam (levelVars n i)
        d.oodPoint d.oodValue d.queries (powers d.lam d.queries.length) (d.batched i))
      (roots ++ [levelRoot n (i + 1) d.nextRoot])
      (by
        show (ws.alphas ++ d.alphas).length + _ + _ = n
        rw [List.length_append, hal, levelVars_succ]
        omega)
      (by rw [List.length_append, hrl]; rfl)
      (by rw [List.getElem?_append_right (by omega), hrl, Nat.sub_self, hnr]; rfl)
    have hA : (glueLevel { ws with claim := c, alphas := ws.alphas ++ d.alphas } d.lam
        (levelVars n i) d.oodPoint d.oodValue d.queries (powers d.lam d.queries.length)
        (d.batched i)).alphas = ws.alphas ++ d.alphas := rfl
    have hT : ws.alphas ++ tailPoint (d :: ds) fd = ws.alphas ++ d.alphas ++ tailPoint ds fd := by
      rw [tailPoint_cons, List.append_assoc]
    rw [hA] at hpoint hinner
    refine ⟨opened, s', roots', ?_, hres, ?_, ?_, ?_⟩
    · rw [levelsOf_drop (by omega), levelsOf_drop (by omega), whirLevelsOpen_cons,
        List.flatMap_cons, List.append_assoc, List.map_cons, List.cons_append]
      rw [levelsOf_drop (by omega)] at hrun'
      exact RunsWith.bind hrun hrun'
    · rw [hT]
      exact hpoint
    · rw [hT, hinner, gluedTerms]
      have hgw : gluedWeight (glueLevel { ws with claim := c, alphas := ws.alphas ++ d.alphas }
          d.lam (levelVars n i) d.oodPoint d.oodValue d.queries (powers d.lam d.queries.length)
          (d.batched i)).glued (ws.alphas ++ d.alphas ++ tailPoint ds fd) =
          gluedWeight ws.glued (ws.alphas ++ d.alphas ++ tailPoint ds fd) +
            d.lam * eqEval d.oodPoint (tailPoint ds fd) +
            d.lam * d.lam * inducedWeight (levelVars n i) d.queries
              (powers d.lam d.queries.length) (tailPoint ds fd) := by
        show List.foldl _ 0 (ws.glued ++ [_, _]) = _
        rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil, gluedWeight]
        dsimp only
        rw [List.drop_left]
      rw [hgw]
      ring
    · rw [htarget, tailPoint_cons, List.prod_append, deficitTerms]
      show claim + (c + d.lam * d.oodValue + d.lam * d.lam * d.batched i - next.claim) * _ + _ = _
      linear_combination (tailPoint ds fd).prod * hc

/-! ## The glued weights' loop -/

/-- **The glued weights' loop adds the levels' sums**: where level `i + k`'s glued weights are
added at the cells `2 (i + k)` on of `acc` (`GluedOut`), at the closing point's coordinates after
its folds, the running weight and claim after the levels `ds` are those before them and
`gluedTerms`, `deficitTerms`. -/
theorem glued_chain {rd : Reader} {n : ℕ} {acc : E} {fd : FinalData} :
    ∀ (ds : List LevelData) (i : ℕ) (a0 a1 : E),
      (∀ k (hk : k < ds.length), GluedOut rd (acc * gen ^ (2 * (i + k))) ds[k] (i + k)
        (levelVars n (i + k)) (tailPoint (ds.drop (k + 1)) fd)) →
      LoadHolds rd acc (2 * i) a0 → LoadHolds rd acc (2 * i + 1) a1 →
      LoadHolds rd acc (2 * (i + ds.length)) (a0 + gluedTerms n fd i ds) ∧
        LoadHolds rd acc (2 * (i + ds.length) + 1) (a1 + deficitTerms fd i ds)
  | [], i, a0, a1, _, h0, h1 => by
    rw [gluedTerms, deficitTerms, add_zero, add_zero]
    exact ⟨h0, h1⟩
  | d :: ds, i, a0, a1, hg, h0, h1 => by
    have hd := hg 0 (by simp) a0 a1
      ((loadHolds_mul_gen_pow rd acc _ 0 a0).mpr h0) ((loadHolds_mul_gen_pow rd acc _ 1 a1).mpr h1)
    simp only [List.getElem_cons_zero, Nat.add_zero, Nat.zero_add, List.drop_succ_cons,
      List.drop_zero] at hd
    obtain ⟨h2, h3⟩ := hd
    rw [loadHolds_mul_gen_pow] at h2 h3
    have ih := glued_chain ds (i + 1) _ _ (fun k hk ↦ by
      have := hg (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ, List.drop_succ_cons] at this
      rw [show i + 1 + k = i + (k + 1) by omega]
      exact this) (by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; exact h2)
      (by rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]; exact h3)
    rw [gluedTerms, deficitTerms, List.length_cons, show i + (ds.length + 1) = i + 1 + ds.length by
      omega]
    refine ⟨?_, ?_⟩
    · convert ih.1 using 1
      ring
    · convert ih.2 using 1
      ring

/-! ## The whole opening -/

/-- A returned value runs, reading nothing. -/
theorem runsWith_ret {α : Type} (a : α) (s : Fs) (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    RunsWith (VerifierProgram.ret a) s [] [] roots a s roots :=
  fun sp h _ _ ↦ ⟨sp, h, rfl⟩

/-- **A run of the whole opening from its levels**, of the claim `claim` on `commitment`, of `2^n`
words: from the sponge after the seed's first challenge `ε` and the claim `value + ε · oodValue`,
on the commitment's root, the levels before the final one run in a chain, the final level runs, and
the terminal's equation holds of the guest's words: the chain's glued weights and the two batched
claims' weight, times the final polynomial's value, is the final level's claim and the chain's
query batches. Then the opening runs on the levels' scalars and phases (`OpenRun`). -/
theorem openRun_of_levels {rd : Reader} {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    {commitment : Commitment} {claim : PcsClaim n} {chain pt : E}
    {ph : ℕ → List LeanPcs.Opening} {st0 st' : LevelStart} {S' : KeccakState}
    {ds : List LevelData} {fd : FinalData} {cl residual : E}
    (hc0 : st0.claim = claim.value +
      (⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, []⟩ : Fs).squeeze.1 *
        commitment.oodValue)
    (hr0 : st0.root = commitment.root)
    (hlev : LevelsRun rd n chain pt ph 0 (levelCount n - 1)
      (⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, []⟩ : Fs).squeeze.2.state
      st0 ds S' st')
    (hfin : FinalRuns rd n (levelCount n - 1) (levelPt pt (levelCount n - 1)) S' st' fd cl
      residual)
    (hacc : (gluedTerms n fd 0 ds +
        batchedWeight claim.point.toList
          (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment.root)
          (⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, []⟩ : Fs).squeeze.1
          ((tailPoint ds fd).drop (levelFold 0) ++ (tailPoint ds fd).take (levelFold 0))) *
        residual = cl + deficitTerms fd 0 ds) :
    OpenRun n commitment claim (ds.flatMap (·.xs) ++ fd.xs) (ds.map (·.phase) ++ [fd.phase]) := by
  have hL := levelCount_bounds h16 h32
  have hm : levelCount n - 1 + 1 = levelCount n := by omega
  set s0 : Fs := ⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, []⟩ with hs0
  obtain ⟨opened, s', roots', hrun, hres, hpoint, hinner, htarget⟩ := hlev.opens hm hfin
    ⟨claim.value + s0.squeeze.1 * commitment.oodValue, [], []⟩
    (openRoots ⟨n, 1⟩ commitment (levelAt n 0))
    (by
      show 0 + levelFold 0 + levelVars n 0 = n
      rw [levelVars_zero]
      have : levelFold 0 ≤ 16 := by decide
      omega)
    (by rw [openRoots_eq]; rfl)
    (by rw [openRoots_eq, hr0]; rfl)
  refine ⟨h16, h32, ⟨s0.squeeze.1, opened, s', roots', ?_, ?_⟩, fun phase hp ↦ ?_⟩
  · have hsample : RunsWith VerifierProgram.sampleChallenge s0 [] []
        (openRoots ⟨n, 1⟩ commitment (levelAt n 0)) s0.squeeze.1 s0.squeeze.2
        (openRoots ⟨n, 1⟩ commitment (levelAt n 0)) :=
      RunsTo.of_b1 spongeOnly_sampleChallenge (runsTo_sampleE s0) _
    have hfold : (((levelsOf n).head?.map (·.whir.fold)).getD 0) = levelFold 0 := by
      have h0 := levelsOf_drop (n := n) (i := 0) (by omega)
      rw [List.drop_zero] at h0
      rw [h0]
      rfl
    have hprog : whirOpen (levelsOf n) n claim.value commitment.oodValue =
        VerifierProgram.sampleChallenge.bind fun epsilon ↦
          (whirLevelsOpen n (levelFold 0) 0 ((levelsOf n).drop 0)
            ⟨claim.value + epsilon * commitment.oodValue, [], []⟩).bind fun opened ↦
              .ret (epsilon, opened) := by
      rw [List.drop_zero, ← hfold]
      rfl
    rw [hprog]
    have hrun0 : RunsWith (whirLevelsOpen n (levelFold 0) 0 ((levelsOf n).drop 0)
        ⟨claim.value + s0.squeeze.1 * commitment.oodValue, [], []⟩) s0.squeeze.2
        (ds.flatMap (·.xs) ++ fd.xs) (ds.map (·.phase) ++ [fd.phase])
        (openRoots ⟨n, 1⟩ commitment (levelAt n 0)) opened s' roots' := hrun
    have := RunsWith.bind
      (f := fun epsilon ↦ (whirLevelsOpen n (levelFold 0) 0 ((levelsOf n).drop 0)
        ⟨claim.value + epsilon * commitment.oodValue, [], []⟩).bind fun opened ↦
          VerifierProgram.ret (epsilon, opened)) hsample
      (RunsWith.bind (f := fun opened ↦ VerifierProgram.ret (s0.squeeze.1, opened)) hrun0
        (runsWith_ret (s0.squeeze.1, opened) s' roots'))
    simpa only [List.nil_append, List.append_nil] using this
  · have hi : opened.inner = gluedTerms n fd 0 ds := by
      rw [hinner]
      exact zero_add _
    have hpt : opened.point = (tailPoint ds fd).drop (levelFold 0) ++
        (tailPoint ds fd).take (levelFold 0) := hpoint
    have ht : opened.target = cl + deficitTerms fd 0 ds := by
      rw [htarget]
      show cl + (claim.value + s0.squeeze.1 * commitment.oodValue - st0.claim) * _ + _ = _
      rw [hc0]
      ring
    show (opened.inner + batchedWeight _ _ _ opened.point) * opened.residual = opened.target
    rw [hi, hpt, hres, ht]
    exact hacc
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      exact hlev.agrees d hd
    · obtain rfl := List.mem_singleton.mp hp
      exact hfin.agrees

end LeanVM.Guest.B1.Pcs

end
