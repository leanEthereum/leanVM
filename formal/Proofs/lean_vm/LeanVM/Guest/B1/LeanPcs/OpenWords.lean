/-
  LeanVM.Guest.B1.LeanPcs.OpenWords

  The honest words of `lean_pcs_open`'s buffers on an accepted opening proof, and the facts its callees'
  placed statements ask of them.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenChainC
public import LeanVM.Guest.B1.LeanPcs.LevelAt
public import LeanVM.Guest.B1.LeanPcs.ShapePlaced
public import LeanVM.Guest.B1.Terminal.TermKids
import LeanVM.Guest.B1.LeanPcs.OpenSound
import LeanVM.Guest.B1.LeanPcs.LevelLeaves
import LeanVM.Guest.B1.Terminal.EqMath
import Mathlib.Tactic.Ring

/-!
# The words of an accepted opening proof's buffers

`lean_pcs_open` keeps seven buffers: the shape record, the stream of scalars, the closing point and its
`1 +`, the levels' chain, the running weights `acc` and the four eq chains `eqc`. On an accepted
opening proof (`ChainC`, `OpenChainC.lean`) this module gives the words of each but the chain, with
no memory and no guest code, and where each callee's words sit in them:

* `padW`: a list zero padded, which keeps its slices (`SubAt.pad`);
* `ChainC.at_level` and its corollaries: a chain's level `k`, its acceptance, and the sponge, the
  claim and the root the next level starts from;
* `streamW`, `curOff`: the scalars, zero padded to `LEAN_PCS_STREAM_CAP`, and each level's cursor;
* `ptOff`, `ChainC.pt_alphas`, `ChainC.pt_tail_eq`: where each level's fold challenges, and the
  coordinates after them, sit in the closing point `tailPoint (chainData n 0 Hs) (F.data n)`;
* `accW`, `accA0`, `accA1`, `acc_level`: the running weight and claim before each level's glued
  weights, and the four cells `lean_pcs_glued` takes at a level;
* `eqcW`, `eqcSeed`: the four eq chains' cells, and **`ChainC.terminal`**: the terminal's assertion
  on the cells `lean_pcs_open` loads, from the terminal's equation of `open_inv`;
* `LevelHonest.Ok.queries_slice`, `LevelHonest.Ok.folds_slice` and the lemmas beside them: what
  `lean_pcs_glued`'s placed statement asks of a level's record and query buffer;
* `shapeW`: the shape record's words, and its cells by level.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Whir (zeroOf zeroOf_eq_zero squeezeN_length)
open LeanVM.Guest.B1.VerifySub (eqPrefixW eqChain_length)
open _root_.LeanPcs

/-! ## Padding -/

/-- A list zero padded to `m` words. -/
def padW (m : ℕ) (W : List E) : List E := W ++ List.replicate (m - W.length) 0

theorem length_padW {m : ℕ} {W : List E} (h : W.length ≤ m) : (padW m W).length = m := by
  rw [padW, List.length_append, List.length_replicate]
  omega

/-- Cell `j` of a function's values on the first `m` numbers. -/
theorem getElem?_range_map {α : Type} (f : ℕ → α) {m j : ℕ} (hj : j < m) :
    ((List.range m).map f)[j]? = some (f j) := by
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]

/-- A zero padding keeps a list's slices. -/
theorem _root_.LeanVM.Guest.B1.SubAt.pad {W ys : List E} {k : ℕ} (h : SubAt W k ys) (m : ℕ) :
    SubAt (padW m W) k ys :=
  h.append_right _

/-! ## The chain, by index -/

/-- A level's fold challenges are its fold rounds'. -/
theorem LevelHonest.Ok.length_alphas {H : LevelHonest} {n i : ℕ} (h : H.Ok n i) :
    H.alphas.length = levelFold i :=
  (length_foldRun h.run).trans h.rounds

theorem FinalHonest.Ok.length_alphas {F : FinalHonest} {n : ℕ} (h : F.Ok n) :
    F.alphas.length = leanPcsFold :=
  (length_foldRun h.run).trans h.rounds

theorem FinalHonest.Ok.length_tail {F : FinalHonest} {n : ℕ} (h : F.Ok n) :
    F.tail.length = residualVars n :=
  (length_foldRun h.close).trans h.crounds

theorem length_chainData (n : ℕ) : ∀ (i : ℕ) (Hs : List LevelHonest),
    (chainData n i Hs).length = Hs.length
  | _, [] => rfl
  | i, _ :: Hs => congrArg (· + 1) (length_chainData n (i + 1) Hs)

/-- The record of a chain's level `k`. -/
theorem chainData_getElem (n : ℕ) : ∀ (Hs : List LevelHonest) (i k : ℕ) (hk : k < Hs.length)
    (hk' : k < (chainData n i Hs).length), (chainData n i Hs)[k] = Hs[k].data n (i + k)
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: Hs, i, k + 1, hk, hk' => by
    have := chainData_getElem n Hs (i + 1) k (Nat.lt_of_succ_lt_succ hk)
      (Nat.lt_of_succ_lt_succ hk')
    rw [show i + 1 + k = i + (k + 1) by omega] at this
    exact this

/-- The records from a chain's level `k` on start with its own. -/
theorem chainData_drop_cons (n : ℕ) : ∀ (Hs : List LevelHonest) (i k : ℕ) (hk : k < Hs.length),
    (chainData n i Hs).drop k = Hs[k].data n (i + k) :: (chainData n i Hs).drop (k + 1)
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: Hs, i, k + 1, hk => by
    have := chainData_drop_cons n Hs (i + 1) k (Nat.lt_of_succ_lt_succ hk)
    rw [show i + 1 + k = i + (k + 1) by omega] at this
    exact this

/-- **The closing point from a chain's level `k` on starts with its fold challenges.** -/
theorem tailPoint_drop_cons (n : ℕ) (Hs : List LevelHonest) (i k : ℕ) (hk : k < Hs.length)
    (fd : FinalData) :
    tailPoint ((chainData n i Hs).drop k) fd =
      Hs[k].alphas ++ tailPoint ((chainData n i Hs).drop (k + 1)) fd := by
  rw [chainData_drop_cons n Hs i k hk, tailPoint_cons]
  rfl

namespace ChainC

variable {n i : ℕ} {S : KeccakState} {g : E} {root : Digest320} {H : LevelHonest}
  {Hs : List LevelHonest} {F : FinalHonest}

/-- A chain's first level starts from the chain's sponge, claim and root. -/
theorem head (h : ChainC n i S g root (H :: Hs) F) : H.S = S ∧ H.claim = g ∧ H.root = root := by
  cases h with
  | level _ hS hg hr _ _ _ => exact ⟨hS, hg, hr⟩

/-- A chain with no level before the final one: the final level starts from the chain's sponge,
claim and root. -/
theorem nil_start (h : ChainC n i S g root [] F) : F.S = S ∧ F.claim = g ∧ F.root = root := by
  cases h with
  | final _ hS hg hr _ => exact ⟨hS, hg, hr⟩

/-- **A chain at its level `k`**: it is before the final level, accepted, the second scalar of the
root it reads has two limbs, the levels from it on are a chain from its own start, and those after
it a chain from the sponge of its `λ`, its claim plus `λ` times its out-of-domain value, and the
root it read. -/
theorem at_level (h : ChainC n i S g root Hs F) : ∀ (k : ℕ) (hk : k < Hs.length),
    i + k + 1 < levelCount n ∧ Hs[k].Ok n (i + k) ∧ Hs[k].x1.c2 = 0 ∧
      ChainC n (i + k) Hs[k].S Hs[k].claim Hs[k].root (Hs.drop k) F ∧
      ChainC n (i + k + 1) (Hs[k].S6 (levelVars n (i + k)) (levelSqueezes n (i + k)))
        (Hs[k].claim1 + Hs[k].lam (levelVars n (i + k)) (levelSqueezes n (i + k)) * Hs[k].y0)
        (rootOfScalars (Hs[k].x0, Hs[k].x1)) (Hs.drop (k + 1)) F := by
  induction h with
  | final _ _ _ _ _ => exact fun k hk ↦ absurd hk (Nat.not_lt_zero k)
  | @level i S g root H Hs F hi hS hg hr hok hx hrest ih =>
    intro k hk
    rcases k with _ | k
    · exact ⟨hi, hok, hx, .level hi rfl rfl rfl hok hx hrest, hrest⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih k (Nat.lt_of_succ_lt_succ hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at h1 h2 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩

/-- The levels before the final one, by their count. -/
theorem lt_length (h : ChainC n i S g root Hs F) {k : ℕ} :
    k < Hs.length ↔ i + k + 1 < levelCount n := by
  have := h.length
  omega

/-- **Level `k` of a chain from level `0` is accepted.** -/
theorem levelOk (h : ChainC n 0 S g root Hs F) {k : ℕ} (hk : k < Hs.length) : Hs[k].Ok n k := by
  have := (h.at_level k hk).2.1
  rwa [Nat.zero_add] at this

/-- **A chain's first level starts from the chain's sponge, claim and root.** -/
theorem first (h : ChainC n i S g root Hs F) (h0 : 0 < Hs.length) :
    Hs[0].S = S ∧ Hs[0].claim = g ∧ Hs[0].root = root := by
  rcases Hs with _ | ⟨H, Hs⟩
  · exact absurd h0 (Nat.lt_irrefl 0)
  · exact h.head

/-- **The final level starts from what the last level before it leaves.** -/
theorem final_start (h : ChainC n 0 S g root Hs F) {k : ℕ} (hk : k + 1 = Hs.length) :
    F.S = Hs[k].S6 (levelVars n k) (levelSqueezes n k) ∧
      F.claim = Hs[k].claim1 + Hs[k].lam (levelVars n k) (levelSqueezes n k) * Hs[k].y0 ∧
      F.root = rootOfScalars (Hs[k].x0, Hs[k].x1) ∧
      rootScalars F.root = (Hs[k].x0, Hs[k].x1) := by
  obtain ⟨-, -, hx, -, h5⟩ := h.at_level k (by omega)
  rw [Nat.zero_add, List.drop_eq_nil_of_le (Nat.le_of_eq hk.symm)] at h5
  obtain ⟨h1, h2, h3⟩ := h5.nil_start
  exact ⟨h1, h2, h3, by rw [h3]; exact rootScalars_rootOfScalars _ _ hx⟩

end ChainC

/-! ## The stream -/

/-- Where level `k`'s scalars start in the stream: after the levels' before it. -/
def curOff (n k : ℕ) : ℕ := ((List.range' 0 k).map (levelWordsLen n)).sum

/-- **The stream's buffer on an accepted opening proof**: the levels' scalars, the final level's,
and zeros to `LEAN_PCS_STREAM_CAP` words. -/
def streamW (n : ℕ) (Hs : List LevelHonest) (F : FinalHonest) : List E :=
  padW leanPcsStreamCap (chainWords n 0 Hs ++ F.words n)

namespace ChainC

variable {n i : ℕ} {S : KeccakState} {g : E} {root : Digest320} {Hs : List LevelHonest}
  {F : FinalHonest}

/-- A chain's level `k` reads its words after the levels' before it. -/
theorem words_at (h : ChainC n i S g root Hs F) : ∀ (k : ℕ) (hk : k < Hs.length),
    SubAt (chainWords n i Hs) ((List.range' i k).map (levelWordsLen n)).sum
      (Hs[k].words n (i + k)) := by
  induction h with
  | final _ _ _ _ _ => exact fun k hk ↦ absurd hk (Nat.not_lt_zero k)
  | @level i S g root H Hs F hi hS hg hr hok hx hrest ih =>
    intro k hk
    rcases k with _ | k
    · show SubAt (H.words n i ++ chainWords n (i + 1) Hs) 0 (H.words n i)
      exact (subAt_self _).append_right _
    · have e := (ih k (Nat.lt_of_succ_lt_succ hk)).append_left (H.words n i)
      rw [hok.length_words, show i + 1 + k = i + (k + 1) by omega] at e
      rw [List.range'_succ, List.map_cons, List.sum_cons]
      exact e

theorem length_streamW (h16 : 16 ≤ n) (h32 : n ≤ 32) (h : ChainC n 0 S g root Hs F) :
    (streamW n Hs F).length = leanPcsStreamCap :=
  length_padW (h.stream_le h16 h32)

/-- **Level `k`'s scalars sit in the stream at its cursor.** -/
theorem stream_level (h : ChainC n 0 S g root Hs F) {k : ℕ} (hk : k < Hs.length) :
    SubAt (streamW n Hs F) (curOff n k) (Hs[k].words n k) := by
  have e := h.words_at k hk
  rw [Nat.zero_add] at e
  exact (e.append_right _).pad _

/-- **The final level's scalars sit in the stream after the levels'.** -/
theorem stream_final (h : ChainC n 0 S g root Hs F) :
    SubAt (streamW n Hs F) (curOff n Hs.length) (F.words n) := by
  have e := subAt_append_right (chainWords n 0 Hs) (F.words n)
  rw [h.length_words] at e
  exact e.pad _

end ChainC

/-! ## The closing point -/

/-- Where level `k`'s fold challenges start in the closing point: level `0`'s first, then
`LEAN_PCS_FOLD` a level after level `0`'s `LEAN_PCS_FOLD_0`. -/
def ptOff : ℕ → ℕ
  | 0 => 0
  | k + 1 => leanPcsFold0 + leanPcsFold * k

/-- A level's fold challenges end where the next level's start. -/
theorem ptOff_succ (k : ℕ) : ptOff (k + 1) = ptOff k + levelFold k := by
  rcases k with _ | k
  · show leanPcsFold0 + leanPcsFold * 0 = 0 + levelFold 0
    rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    exact constTables.fold0_eq
  · show leanPcsFold0 + leanPcsFold * (k + 1) = leanPcsFold0 + leanPcsFold * k + levelFold (k + 1)
    rw [levelFold_pos (Nat.succ_ne_zero k), Nat.mul_succ, Nat.add_assoc]

/-- A level after the first starts at `1 + LEAN_PCS_FOLD · k`, as the guest computes it. -/
theorem ptOff_pos {k : ℕ} (hk : 0 < k) : ptOff k = 1 + leanPcsFold * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show leanPcsFold0 + leanPcsFold * j = 1 + leanPcsFold * (j + 1)
  rw [show leanPcsFold0 = 6 from rfl, show leanPcsFold = 5 from rfl]
  omega

namespace ChainC

variable {n i : ℕ} {S : KeccakState} {g : E} {root : Digest320} {Hs : List LevelHonest}
  {F : FinalHonest}

/-- **The closing point from a chain's first level on** has the level's fold rounds and the
variables it leaves. -/
theorem length_tailPoint (h16 : 16 ≤ n) (h32 : n ≤ 32) (h : ChainC n i S g root Hs F) :
    (tailPoint (chainData n i Hs) (F.data n)).length = levelFold i + levelVars n i := by
  induction h with
  | @final i S g root F hi _ _ _ hok =>
    have hL := levelCount_bounds h16 h32
    obtain rfl : i = levelCount n - 1 := by omega
    show (F.alphas ++ F.tail).length = _
    rw [List.length_append, hok.length_alphas, hok.length_tail, levelFold_pos (by omega),
      (levelVars_last h16 h32).1]
  | @level i S g root H Hs F hi hS hg hr hok hx hrest ih =>
    have h5 : levelFold (i + 1) = 5 := by
      rw [levelFold, ite_eq_right (Nat.succ_ne_zero i)]
      rfl
    show (tailPoint (H.data n i :: chainData n (i + 1) Hs) (F.data n)).length = _
    rw [tailPoint_cons, List.length_append, ih, show (H.data n i).alphas = H.alphas from rfl,
      hok.length_alphas, levelVars_succ, h5]
    simp only [levelVars]
    unfold levelCount at hi
    omega

/-- **The closing point has `n` coordinates.** -/
theorem length_pt (h16 : 16 ≤ n) (h32 : n ≤ 32) (h : ChainC n 0 S g root Hs F) :
    (tailPoint (chainData n 0 Hs) (F.data n)).length = n := by
  have h6 : levelFold 0 ≤ 16 := by decide
  rw [h.length_tailPoint h16 h32, levelVars_zero]
  omega

/-- **The closing point from level `k`'s fold challenges on** is the levels' from `k`, the final
level's and the closing rounds'. -/
theorem pt_drop (h : ChainC n 0 S g root Hs F) : ∀ k, k ≤ Hs.length →
    (tailPoint (chainData n 0 Hs) (F.data n)).drop (ptOff k) =
      tailPoint ((chainData n 0 Hs).drop k) (F.data n)
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < Hs.length := hk
    rw [ptOff_succ, ← List.drop_drop, pt_drop h k (Nat.le_of_lt hk'),
      tailPoint_drop_cons n Hs 0 k hk', List.drop_left' (h.levelOk hk').length_alphas]

/-- **Level `k`'s fold challenges sit in the closing point at `ptOff k`.** -/
theorem pt_alphas (h : ChainC n 0 S g root Hs F) {k : ℕ} (hk : k < Hs.length) :
    SubAt (tailPoint (chainData n 0 Hs) (F.data n)) (ptOff k) Hs[k].alphas := by
  have e := subAt_drop (tailPoint (chainData n 0 Hs) (F.data n)) (ptOff k)
  rw [h.pt_drop k (Nat.le_of_lt hk), tailPoint_drop_cons n Hs 0 k hk] at e
  exact e.trans ((subAt_self _).append_right _)

/-- **The final level's fold challenges and the closing rounds' sit after the levels'.** -/
theorem pt_final (h : ChainC n 0 S g root Hs F) :
    SubAt (tailPoint (chainData n 0 Hs) (F.data n)) (ptOff Hs.length) (F.alphas ++ F.tail) := by
  have e := subAt_drop (tailPoint (chainData n 0 Hs) (F.data n)) (ptOff Hs.length)
  rw [h.pt_drop Hs.length (Nat.le_refl _),
    List.drop_eq_nil_of_le (Nat.le_of_eq (length_chainData n 0 Hs))] at e
  exact e

/-- **The coordinates after level `k`'s folds**, what `lean_pcs_glued` reads at level `k`: the closing
point from `LEAN_PCS_FOLD_0 + LEAN_PCS_FOLD · k` on. -/
theorem pt_tail_eq (h : ChainC n 0 S g root Hs F) {k : ℕ} (hk : k < Hs.length) :
    (tailPoint (chainData n 0 Hs) (F.data n)).drop (leanPcsFold0 + leanPcsFold * k) =
      tailPoint ((chainData n 0 Hs).drop (k + 1)) (F.data n) :=
  h.pt_drop (k + 1) hk

/-- The coordinates after level `k`'s folds are the variables it leaves. -/
theorem length_pt_tail (h16 : 16 ≤ n) (h32 : n ≤ 32) (h : ChainC n 0 S g root Hs F) {k : ℕ}
    (hk : k < Hs.length) :
    (tailPoint ((chainData n 0 Hs).drop (k + 1)) (F.data n)).length = levelVars n k := by
  rw [← h.pt_tail_eq hk, List.length_drop, h.length_pt h16 h32]
  show n - (leanPcsFold0 + leanPcsFold * k) = n - 6 - 5 * k
  rw [show leanPcsFold0 = 6 from rfl, show leanPcsFold = 5 from rfl]
  omega

end ChainC

/-! ## The running weights -/

/-- **The running weight before level `k`'s glued weights**: the levels' before it. -/
def accA0 (n : ℕ) (fd : FinalData) (ds : List LevelData) (k : ℕ) : E :=
  gluedTerms n fd 0 ds - gluedTerms n fd k (ds.drop k)

/-- **The running claim before level `k`'s query batch**: the closing claim `cl` and the batches
of the levels before it. -/
def accA1 (fd : FinalData) (cl : E) (ds : List LevelData) (k : ℕ) : E :=
  cl + (deficitTerms fd 0 ds - deficitTerms fd k (ds.drop k))

/-- **The cells of `acc` on an accepted opening proof**: the running weight and claim before each
level, then after the last, two a level. -/
def accW (n : ℕ) (Hs : List LevelHonest) (F : FinalHonest) : List E :=
  (List.range (2 * (Hs.length + 1))).map fun j ↦
    if j % 2 = 0 then accA0 n (F.data n) (chainData n 0 Hs) (j / 2)
    else accA1 (F.data n) F.claimF (chainData n 0 Hs) (j / 2)

theorem accA0_zero (n : ℕ) (fd : FinalData) (ds : List LevelData) : accA0 n fd ds 0 = 0 :=
  sub_self _

theorem accA1_zero (fd : FinalData) (cl : E) (ds : List LevelData) : accA1 fd cl ds 0 = cl := by
  show cl + (deficitTerms fd 0 ds - deficitTerms fd 0 ds) = cl
  rw [sub_self, add_zero]

theorem accA0_length (n : ℕ) (fd : FinalData) (ds : List LevelData) :
    accA0 n fd ds ds.length = gluedTerms n fd 0 ds := by
  rw [accA0, List.drop_length, gluedTerms, sub_zero]

theorem accA1_length (fd : FinalData) (cl : E) (ds : List LevelData) :
    accA1 fd cl ds ds.length = cl + deficitTerms fd 0 ds := by
  rw [accA1, List.drop_length, deficitTerms, sub_zero]

/-- **A level adds its glued weights to the running weight.** -/
theorem accA0_succ (n : ℕ) (fd : FinalData) (ds : List LevelData) {k : ℕ} (hk : k < ds.length) :
    accA0 n fd ds (k + 1) =
      accA0 n fd ds k + ds[k].lam * eqEval ds[k].oodPoint (tailPoint (ds.drop (k + 1)) fd) +
        ds[k].lam * ds[k].lam * inducedWeight (levelVars n k) ds[k].queries
          (powers ds[k].lam ds[k].queries.length) (tailPoint (ds.drop (k + 1)) fd) := by
  rw [accA0, accA0, List.drop_eq_getElem_cons hk, gluedTerms]
  ring

/-- **A level adds its query batch, times the challenges after it, to the running claim.** -/
theorem accA1_succ (fd : FinalData) (cl : E) (ds : List LevelData) {k : ℕ} (hk : k < ds.length) :
    accA1 fd cl ds (k + 1) =
      accA1 fd cl ds k +
        ds[k].lam * ds[k].lam * ds[k].batched k * (tailPoint (ds.drop (k + 1)) fd).prod := by
  rw [accA1, accA1, List.drop_eq_getElem_cons hk, deficitTerms]
  ring

section Acc

variable {n : ℕ} {Hs : List LevelHonest} {F : FinalHonest}

theorem length_accW : (accW n Hs F).length = 2 * (Hs.length + 1) := by
  rw [accW, List.length_map, List.length_range]

/-- The running weight before level `k` is cell `2 k`. -/
theorem accW_even {k : ℕ} (hk : k ≤ Hs.length) :
    (accW n Hs F)[2 * k]? = some (accA0 n (F.data n) (chainData n 0 Hs) k) := by
  rw [accW, getElem?_range_map _ (by omega), ite_eq_left (Nat.mul_mod_right 2 k),
    Nat.mul_div_cancel_left k Nat.two_pos]

/-- The running claim before level `k` is cell `2 k + 1`. -/
theorem accW_odd {k : ℕ} (hk : k ≤ Hs.length) :
    (accW n Hs F)[2 * k + 1]? = some (accA1 (F.data n) F.claimF (chainData n 0 Hs) k) := by
  rw [accW, getElem?_range_map _ (by omega), ite_eq_right (by omega),
    show (2 * k + 1) / 2 = k by omega]

/-- **The running weight starts at `0`.** -/
theorem accW_zero : (accW n Hs F)[0]? = some 0 := by
  have := accW_even (n := n) (F := F) (Nat.zero_le Hs.length)
  rw [accA0_zero] at this
  exact this

/-- **The running claim starts at the closing claim.** -/
theorem accW_one : (accW n Hs F)[1]? = some F.claimF := by
  have := accW_odd (n := n) (F := F) (Nat.zero_le Hs.length)
  rw [accA1_zero] at this
  exact this

/-- **The running weight after the last level**: the chain's glued weights. -/
theorem accW_last0 :
    (accW n Hs F)[2 * Hs.length]? = some (gluedTerms n (F.data n) 0 (chainData n 0 Hs)) := by
  have e := accA0_length n (F.data n) (chainData n 0 Hs)
  rw [length_chainData] at e
  rw [accW_even (Nat.le_refl Hs.length), e]

/-- **The running claim after the last level**: the closing claim and the chain's query
batches. -/
theorem accW_last1 :
    (accW n Hs F)[2 * Hs.length + 1]? =
      some (F.claimF + deficitTerms (F.data n) 0 (chainData n 0 Hs)) := by
  have e := accA1_length (F.data n) F.claimF (chainData n 0 Hs)
  rw [length_chainData] at e
  rw [accW_odd (Nat.le_refl Hs.length), e]

/-- **The four cells of `acc` at level `k`**, as `lean_pcs_glued`'s placed statement takes them: the
running weight and claim before the level, then each plus what the level adds, at the coordinates
after its folds. -/
theorem acc_level {k : ℕ} (hk : k < Hs.length) :
    SubAt (accW n Hs F) (2 * k)
      [accA0 n (F.data n) (chainData n 0 Hs) k, accA1 (F.data n) F.claimF (chainData n 0 Hs) k,
        accA0 n (F.data n) (chainData n 0 Hs) k +
          (Hs[k].data n k).lam * eqEval (Hs[k].data n k).oodPoint
            (tailPoint ((chainData n 0 Hs).drop (k + 1)) (F.data n)) +
          (Hs[k].data n k).lam * (Hs[k].data n k).lam *
            inducedWeight (levelVars n k) (Hs[k].data n k).queries
              (powers (Hs[k].data n k).lam (Hs[k].data n k).queries.length)
              (tailPoint ((chainData n 0 Hs).drop (k + 1)) (F.data n)),
        accA1 (F.data n) F.claimF (chainData n 0 Hs) k +
          (Hs[k].data n k).lam * (Hs[k].data n k).lam * (Hs[k].data n k).batched k *
            (tailPoint ((chainData n 0 Hs).drop (k + 1)) (F.data n)).prod] := by
  have hkd : k < (chainData n 0 Hs).length := by
    rw [length_chainData]
    exact hk
  have ha0 := accA0_succ n (F.data n) (chainData n 0 Hs) hkd
  have ha1 := accA1_succ (F.data n) F.claimF (chainData n 0 Hs) hkd
  rw [chainData_getElem n Hs 0 k hk hkd, Nat.zero_add] at ha0 ha1
  refine subAt_cons.mpr ⟨accW_even (Nat.le_of_lt hk), subAt_cons.mpr
    ⟨accW_odd (Nat.le_of_lt hk), subAt_cons.mpr ⟨?_, subAt_singleton.mpr ?_⟩⟩⟩
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, accW_even (Nat.succ_le_of_lt hk)]
    exact congrArg some ha0
  · rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega, accW_odd (Nat.succ_le_of_lt hk)]
    exact congrArg some ha1

end Acc

/-! ## The eq chains -/

/-- Cell `j` of a prefix chain. -/
theorem eqPrefixW_getElem? (s : E) (as bs : List E) {j : ℕ} (hj : j ≤ as.length) :
    (eqPrefixW s as bs)[j]? = some (prefixProd s as bs j) := by
  rw [eqPrefixW]
  exact getElem?_range_map _ (Nat.lt_succ_of_le hj)

/-- **The seed of a point's second eq chain**: the last cell of its first, from the seed `s`. -/
def eqcSeed (n : ℕ) (s : E) (p P : List E) : E :=
  prefixProd s (p.take (n - leanPcsFold0)) ((P.map (1 + ·)).drop leanPcsFold0) (n - leanPcsFold0)

/-- **A point's first eq chain**: its first coordinates against the closing point's `1 +` past
level `0`'s folds, from the seed `s`. -/
def eqcA (n : ℕ) (s : E) (p P : List E) : List E :=
  eqPrefixW s (p.take (n - leanPcsFold0)) ((P.map (1 + ·)).drop leanPcsFold0)

/-- **A point's second eq chain**: its last coordinates against the first of the closing point's
`1 +`, from the last cell of its first chain. -/
def eqcB (n : ℕ) (s : E) (p P : List E) : List E :=
  eqPrefixW (eqcSeed n s p P) (p.drop (n - leanPcsFold0)) ((P.map (1 + ·)).take leanPcsFold0)

/-- A point's two chains, each zero padded to `LEAN_PCS_MAX_VARIABLES + 1` cells. -/
def eqcHalf (n : ℕ) (s : E) (p P : List E) : List E :=
  padW (leanPcsMaxVars + 1) (eqcA n s p P) ++ padW (leanPcsMaxVars + 1) (eqcB n s p P)

/-- **The cells of `eqc` on the closing point `P`**: the claim's point's two chains from `1`, then
the out-of-domain point's from `ε`. -/
def eqcW (n : ℕ) (point oodp : List E) (eps : E) (P : List E) : List E :=
  eqcHalf n 1 point P ++ eqcHalf n eps oodp P

section Eqc

variable {n : ℕ} {s eps : E} {p point oodp P : List E}

theorem length_eqcA_le (h32 : n ≤ 32) (s : E) (p P : List E) :
    (eqcA n s p P).length ≤ leanPcsMaxVars + 1 := by
  rw [eqcA, eqChain_length, List.length_take, show leanPcsMaxVars = 32 from rfl]
  omega

theorem length_eqcB_le (h32 : n ≤ 32) (hp : p.length = n) (s : E) (P : List E) :
    (eqcB n s p P).length ≤ leanPcsMaxVars + 1 := by
  rw [eqcB, eqChain_length, List.length_drop, hp, show leanPcsMaxVars = 32 from rfl]
  omega

theorem length_eqcHalf (h32 : n ≤ 32) (hp : p.length = n) :
    (eqcHalf n s p P).length = 2 * (leanPcsMaxVars + 1) := by
  rw [eqcHalf, List.length_append, length_padW (length_eqcA_le h32 s p P),
    length_padW (length_eqcB_le h32 hp s P)]
  omega

theorem length_eqcW (h32 : n ≤ 32) (hp : point.length = n) (ho : oodp.length = n) :
    (eqcW n point oodp eps P).length = 4 * (leanPcsMaxVars + 1) := by
  rw [eqcW, List.length_append, length_eqcHalf h32 hp, length_eqcHalf h32 ho]
  omega

theorem eqcHalf_A (n : ℕ) (s : E) (p P : List E) : SubAt (eqcHalf n s p P) 0 (eqcA n s p P) :=
  ((subAt_self _).pad _).append_right _

theorem eqcHalf_B (h32 : n ≤ 32) (s : E) (p P : List E) :
    SubAt (eqcHalf n s p P) (leanPcsMaxVars + 1) (eqcB n s p P) := by
  have e := ((subAt_self (eqcB n s p P)).pad (leanPcsMaxVars + 1)).append_left
    (padW (leanPcsMaxVars + 1) (eqcA n s p P))
  rw [length_padW (length_eqcA_le h32 s p P), Nat.add_zero] at e
  exact e

/-- **The first chain**: the claim's point's first coordinates, from `1`. -/
theorem eqcW_chain0 (n : ℕ) (point oodp : List E) (eps : E) (P : List E) :
    SubAt (eqcW n point oodp eps P) 0
      (eqPrefixW 1 (point.take (n - leanPcsFold0)) ((P.map (1 + ·)).drop leanPcsFold0)) :=
  (eqcHalf_A n 1 point P).append_right _

/-- **The second chain**: the claim's point's last coordinates, from the first chain's last
cell. -/
theorem eqcW_chain1 (h32 : n ≤ 32) (point oodp : List E) (eps : E) (P : List E) :
    SubAt (eqcW n point oodp eps P) (leanPcsMaxVars + 1)
      (eqPrefixW (eqcSeed n 1 point P) (point.drop (n - leanPcsFold0))
        ((P.map (1 + ·)).take leanPcsFold0)) :=
  (eqcHalf_B h32 1 point P).append_right _

/-- **The third chain**: the out-of-domain point's first coordinates, from `ε`. -/
theorem eqcW_chain2 (h32 : n ≤ 32) (hp : point.length = n) (oodp : List E) (eps : E)
    (P : List E) :
    SubAt (eqcW n point oodp eps P) (2 * (leanPcsMaxVars + 1))
      (eqPrefixW eps (oodp.take (n - leanPcsFold0)) ((P.map (1 + ·)).drop leanPcsFold0)) := by
  have e := (eqcHalf_A n eps oodp P).append_left (eqcHalf n 1 point P)
  rw [length_eqcHalf h32 hp, Nat.add_zero] at e
  exact e

/-- **The fourth chain**: the out-of-domain point's last coordinates, from the third chain's last
cell. -/
theorem eqcW_chain3 (h32 : n ≤ 32) (hp : point.length = n) (oodp : List E) (eps : E)
    (P : List E) :
    SubAt (eqcW n point oodp eps P) (3 * (leanPcsMaxVars + 1))
      (eqPrefixW (eqcSeed n eps oodp P) (oodp.drop (n - leanPcsFold0))
        ((P.map (1 + ·)).take leanPcsFold0)) := by
  have e := (eqcHalf_B h32 eps oodp P).append_left (eqcHalf n 1 point P)
  rw [length_eqcHalf h32 hp,
    show 2 * (leanPcsMaxVars + 1) + (leanPcsMaxVars + 1) = 3 * (leanPcsMaxVars + 1) by omega] at e
  exact e

/-- **A point's two eq chains end at its eq weight at the closing point rotated left by level
`0`'s folds**, times the first chain's seed. -/
theorem eqc_pair (h16 : 16 ≤ n) (hp : p.length = n) (hP : P.length = n) (s : E) :
    prefixProd (eqcSeed n s p P) (p.drop (n - leanPcsFold0)) ((P.map (1 + ·)).take leanPcsFold0)
      leanPcsFold0 = s * eqEval p (P.drop leanPcsFold0 ++ P.take leanPcsFold0) := by
  have h6 : leanPcsFold0 = 6 := rfl
  have e0 : eqcSeed n s p P = s * eqEval (p.take (n - leanPcsFold0)) (P.drop leanPcsFold0) := by
    have := prefixProd_eqEval s (p.take (n - leanPcsFold0)) (P.drop leanPcsFold0)
      (by rw [List.length_take, List.length_drop]; omega)
    rw [List.length_take, Nat.min_eq_left (by omega), List.map_drop] at this
    exact this
  have e1 : prefixProd (eqcSeed n s p P) (p.drop (n - leanPcsFold0))
      ((P.map (1 + ·)).take leanPcsFold0) leanPcsFold0 =
      eqcSeed n s p P * eqEval (p.drop (n - leanPcsFold0)) (P.take leanPcsFold0) := by
    have := prefixProd_eqEval (eqcSeed n s p P) (p.drop (n - leanPcsFold0)) (P.take leanPcsFold0)
      (by rw [List.length_take, List.length_drop]; omega)
    rw [List.length_drop, show p.length - (n - leanPcsFold0) = leanPcsFold0 by omega,
      List.map_take] at this
    exact this
  rw [e1, e0, mul_assoc, ← VerifySub.eqEval_append
    (by rw [List.length_take, List.length_drop]; omega), List.take_append_drop]

/-- **The cell the second chain is seeded with**: the first chain's last. -/
theorem eqcW_seed0 (hp : point.length = n) (oodp : List E) (eps : E) (P : List E) :
    (eqcW n point oodp eps P)[n - leanPcsFold0]? = some (eqcSeed n 1 point P) := by
  have e := (eqcW_chain0 n point oodp eps P).get (eqPrefixW_getElem? 1 _ _
    (show n - leanPcsFold0 ≤ (point.take (n - leanPcsFold0)).length by
      rw [List.length_take, hp]; omega))
  rw [Nat.zero_add] at e
  exact e

/-- **The cell the fourth chain is seeded with**: the third chain's last. -/
theorem eqcW_seed2 (h32 : n ≤ 32) (hp : point.length = n) (ho : oodp.length = n) (eps : E)
    (P : List E) :
    (eqcW n point oodp eps P)[2 * (leanPcsMaxVars + 1) + (n - leanPcsFold0)]? =
      some (eqcSeed n eps oodp P) :=
  (eqcW_chain2 h32 hp oodp eps P).get (eqPrefixW_getElem? eps _ _
    (show n - leanPcsFold0 ≤ (oodp.take (n - leanPcsFold0)).length by
      rw [List.length_take, ho]; omega))

/-- **The second chain's last cell**: the claim's point's eq weight at the rotated closing
point. -/
theorem eqcW_end1 (h16 : 16 ≤ n) (h32 : n ≤ 32) (hp : point.length = n) (oodp : List E)
    (eps : E) (hP : P.length = n) :
    (eqcW n point oodp eps P)[leanPcsMaxVars + 1 + leanPcsFold0]? =
      some (eqEval point (P.drop leanPcsFold0 ++ P.take leanPcsFold0)) := by
  have h6 : leanPcsFold0 = 6 := rfl
  have e := (eqcW_chain1 h32 point oodp eps P).get (eqPrefixW_getElem? (eqcSeed n 1 point P) _ _
    (show leanPcsFold0 ≤ (point.drop (n - leanPcsFold0)).length by
      rw [List.length_drop, hp]; omega))
  rw [eqc_pair h16 hp hP, one_mul] at e
  exact e

/-- **The fourth chain's last cell**: `ε` times the out-of-domain point's eq weight at the rotated
closing point. -/
theorem eqcW_end3 (h16 : 16 ≤ n) (h32 : n ≤ 32) (hp : point.length = n) (ho : oodp.length = n)
    (eps : E) (hP : P.length = n) :
    (eqcW n point oodp eps P)[3 * (leanPcsMaxVars + 1) + leanPcsFold0]? =
      some (eps * eqEval oodp (P.drop leanPcsFold0 ++ P.take leanPcsFold0)) := by
  have h6 : leanPcsFold0 = 6 := rfl
  have e := (eqcW_chain3 h32 hp oodp eps P).get (eqPrefixW_getElem? (eqcSeed n eps oodp P) _ _
    (show leanPcsFold0 ≤ (oodp.drop (n - leanPcsFold0)).length by
      rw [List.length_drop, ho]; omega))
  rw [eqc_pair h16 ho hP] at e
  exact e

end Eqc

/-- **The terminal's assertion holds on the honest cells**: where the terminal's equation holds of
the chain's words (as `open_inv` gives it), the running weight after the last level plus the two
last cells of the eq chains, times the final polynomial's value, is the running claim after the
last level. The four cells are those `lean_pcs_open` loads. -/
theorem ChainC.terminal {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {S : KeccakState} {g : E}
    {root : Digest320} {Hs : List LevelHonest} {F : FinalHonest} (h : ChainC n 0 S g root Hs F)
    {point oodp : List E} {eps : E} (hp : point.length = n) (ho : oodp.length = n)
    (heq : (gluedTerms n (F.data n) 0 (chainData n 0 Hs) +
        batchedWeight point oodp eps
          ((tailPoint (chainData n 0 Hs) (F.data n)).drop (levelFold 0) ++
            (tailPoint (chainData n 0 Hs) (F.data n)).take (levelFold 0))) *
      multilinearEval F.fold F.tail = F.claimF + deficitTerms (F.data n) 0 (chainData n 0 Hs)) :
    (accW n Hs F)[2 * Hs.length]? = some (gluedTerms n (F.data n) 0 (chainData n 0 Hs)) ∧
      (eqcW n point oodp eps (tailPoint (chainData n 0 Hs) (F.data n)))[leanPcsMaxVars + 1 +
          leanPcsFold0]? =
        some (eqEval point ((tailPoint (chainData n 0 Hs) (F.data n)).drop leanPcsFold0 ++
          (tailPoint (chainData n 0 Hs) (F.data n)).take leanPcsFold0)) ∧
      (eqcW n point oodp eps (tailPoint (chainData n 0 Hs) (F.data n)))[3 * (leanPcsMaxVars + 1) +
          leanPcsFold0]? =
        some (eps * eqEval oodp ((tailPoint (chainData n 0 Hs) (F.data n)).drop leanPcsFold0 ++
          (tailPoint (chainData n 0 Hs) (F.data n)).take leanPcsFold0)) ∧
      (accW n Hs F)[2 * Hs.length + 1]? =
        some (F.claimF + deficitTerms (F.data n) 0 (chainData n 0 Hs)) ∧
      (gluedTerms n (F.data n) 0 (chainData n 0 Hs) +
          eqEval point ((tailPoint (chainData n 0 Hs) (F.data n)).drop leanPcsFold0 ++
            (tailPoint (chainData n 0 Hs) (F.data n)).take leanPcsFold0) +
          eps * eqEval oodp ((tailPoint (chainData n 0 Hs) (F.data n)).drop leanPcsFold0 ++
            (tailPoint (chainData n 0 Hs) (F.data n)).take leanPcsFold0)) *
        multilinearEval F.fold F.tail =
        F.claimF + deficitTerms (F.data n) 0 (chainData n 0 Hs) := by
  have hP := h.length_pt h16 h32
  refine ⟨accW_last0, eqcW_end1 h16 h32 hp oodp eps hP, eqcW_end3 h16 h32 hp ho eps hP,
    accW_last1, ?_⟩
  rw [show levelFold 0 = leanPcsFold0 by decide] at heq
  rw [add_assoc]
  exact heq

/-! ## What the glued weights ask of a level -/

section Glue

variable {H : LevelHonest} {n i : ℕ}

/-- **The word a level stores as `λ`'s inverse is the inverse**, where `λ` is not zero. -/
theorem LevelHonest.lamInv_data (H : LevelHonest) (n i : ℕ) (h : (H.data n i).lam ≠ 0) :
    H.lamInv (levelVars n i) (levelSqueezes n i) = (H.data n i).lam⁻¹ := by
  have h' : H.lam (levelVars n i) (levelSqueezes n i) ≠ 0 := h
  show (H.lam (levelVars n i) (levelSqueezes n i) +
    zeroOf (H.lam (levelVars n i) (levelSqueezes n i)))⁻¹ =
    (H.lam (levelVars n i) (levelSqueezes n i))⁻¹
  rw [zeroOf_eq_zero h', add_zero]

/-- An accepted level's positions are its queries'. -/
theorem LevelHonest.Ok.length_queries (hok : H.Ok n i) :
    (H.data n i).queries.length = levelQueries n i := by
  show (H.openings.map _).length = _
  rw [List.length_map, hok.queries]

/-- A level's folds are a query each. -/
theorem LevelHonest.length_data_folds (H : LevelHonest) (n i : ℕ) :
    ((H.data n i).folds i).length = (H.data n i).queries.length := by
  show (H.openings.map _).length = (H.openings.map _).length
  rw [List.length_map, List.length_map]

/-- **A level's out-of-domain point has the variables it leaves**, before the final level. -/
theorem LevelHonest.length_ood (H : LevelHonest) (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (hi : i + 1 < levelCount n) : (H.data n i).oodPoint.length = levelVars n i := by
  have hmuB := (levelTables h16 h32 (Nat.lt_of_succ_lt hi)).vars_bounds
  obtain ⟨hmuMin, -⟩ := hmuB hi
  have h6 : leanPcsMuMin = 6 := rfl
  show (challengeOf _ :: ((⟨H.S2, []⟩ : Fs).squeezeN (levelVars n i - 1)).1).length = _
  rw [List.length_cons, squeezeN_length]
  omega

/-- A level's squeezes give at least its queries' positions. -/
theorem levelQueries_le_pos (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i) := by
  have hrow := levelTables h16 h32 hi
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hP1 : 1 ≤ 192 / levelDepth n i := by
    have := pairDepth_pos hPlt
    rwa [show pairDepth (levelPair n i) = levelDepth n i from hPD] at this
  unfold levelSqueezes
  generalize 192 / levelDepth n i = per at hP1 ⊢
  generalize levelQueries n i = Q
  have h1 := Nat.div_add_mod (Q + per - 1) per
  have h2 := Nat.mod_lt (Q + per - 1) (show 0 < per from hP1)
  rw [Nat.mul_comm] at h1
  omega

theorem length_levelPosW (Q : KeccakState) (n i : ℕ) :
    (levelPosW Q n i).length = levelSqueezes n i * (192 / levelDepth n i) := by
  rw [levelPosW, List.length_map, List.length_range]

/-- **A level's queries' positions head its query buffer**, as words. -/
theorem LevelHonest.Ok.queries_slice (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    (hok : H.Ok n i) (wins : List E) :
    SubAt (levelQueriesW (levelPosW (H.Q (levelVars n i)) n i) wins (levelMarksW H.openings)
      (levelFoldsW i H.alphas H.openings)) 0
      ((H.data n i).queries.map eOfNat) := by
  intro j hj
  have hl : ((H.data n i).queries.map eOfNat).length = H.openings.length := by
    show ((H.openings.map _).map eOfNat).length = _
    rw [List.length_map, List.length_map]
  have hjo : j < H.openings.length := by
    rw [← hl]
    exact hj
  have hjQ : j < levelQueries n i := by
    rw [← hok.queries]
    exact hjo
  have hjp : j < levelSqueezes n i * (192 / levelDepth n i) :=
    lt_of_lt_of_le hjQ (levelQueries_le_pos h16 h32 hi)
  have hk : j < (levelPosW (H.Q (levelVars n i)) n i).length := by
    rw [length_levelPosW]
    exact hjp
  have e : ((H.data n i).queries.map eOfNat)[j]? =
      some (eOfNat (sqPos (H.Q (levelVars n i)) (levelDepth n i) j)) := by
    show ((H.openings.map (·.leafIndex)).map eOfNat)[j]? = _
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hjo, Option.map_some,
      Option.map_some, ← hok.at_pos j hjQ, List.getD_eq_getElem _ _ hjo]
  rw [Nat.zero_add, ← List.getElem?_eq_getElem hj, e,
    levelQueriesW_pos (levelPosW (H.Q (levelVars n i)) n i) wins (levelMarksW H.openings)
      (levelFoldsW i H.alphas H.openings) hk, levelPosW]
  exact getElem?_range_map _ hjp

/-- **A level's folds sit in its query buffer from `Q_FOLD`**, whatever its windows' pointers. -/
theorem LevelHonest.Ok.folds_slice (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    (hok : H.Ok n i) {wins : List E}
    (hw : wins.length = levelSqueezes n i * (192 / levelDepth n i)) :
    SubAt (levelQueriesW (levelPosW (H.Q (levelVars n i)) n i) wins (levelMarksW H.openings)
      (levelFoldsW i H.alphas H.openings)) qFold
      ((H.data n i).folds i) := by
  intro j hj
  have hfit := levelPos_fit h16 h32 hi
  have hQ := levelQueries_le_pos h16 h32 hi
  have hml : (levelMarksW H.openings).length = levelQueries n i := by
    rw [levelMarksW, List.length_map, List.length_range, hok.queries]
  have h1 : qMark - qWins = qWins := by decide
  have h2 : qFold - qMark = qWins := by decide
  rw [levelQueriesW_folds (levelPosW (H.Q (levelVars n i)) n i) wins (levelMarksW H.openings)
    (levelFoldsW i H.alphas H.openings)
    (by rw [length_levelPosW]; exact hfit) (by rw [h1, hw]; exact hfit)
    (by rw [h2, hml]; exact le_trans hQ hfit) (by decide) (by decide) j]
  exact List.getElem?_eq_getElem hj

end Glue

/-! ## The shape record -/

/-- Whether every cell of `cells` lies below `m` and is the first at its offset. -/
def cellsFit (m : ℕ) (cells : List (ℕ × ℕ)) : Bool :=
  cells.all fun c ↦ Nat.blt c.1 m && (cells.lookup c.1 == some c.2)

/-- **The shape record's buffer for `2^n` words**: `g^e` at the offset of each cell `lean_pcs_shape`
writes, zero elsewhere. -/
def shapeW (n : ℕ) : List E :=
  (List.range shapeLen).map fun j ↦ ((shapeCells (n - leanPcsMinVars)).lookup j).elim 0 (gen ^ ·)

/-- Every size's cells lie in the record's buffer, one an offset. -/
theorem shapeCells_fit :
    ((List.range 17).all fun i ↦ cellsFit shapeLen (shapeCells i)) = true := by
  decide +kernel

theorem length_shapeW (n : ℕ) : (shapeW n).length = shapeLen := by
  rw [shapeW, List.length_map, List.length_range]

/-- **The buffer's word at a cell's offset is the cell's power of `g`.** -/
theorem shapeW_cell {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {o e : ℕ}
    (hc : (o, e) ∈ shapeCells (n - leanPcsMinVars)) : (shapeW n)[o]? = some (gen ^ e) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp shapeCells_fit (n - leanPcsMinVars)
    (List.mem_range.mpr (by show n - 16 < 17; omega))) (o, e) hc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hlt : o < shapeLen := Nat.blt_eq.mp h1
  have hl : (shapeCells (n - leanPcsMinVars)).lookup o = some e := eq_of_beq h2
  rw [shapeW, getElem?_range_map _ hlt, hl, Option.elim_some]

/-- **A memory that holds the buffer's words holds the shape record.** -/
theorem shapeAt_of_reads {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {rd : Reader} {shape : E}
    (h : ReadsAt rd shape (shapeW n)) : ShapeAt rd shape n := by
  refine (shapeAt_iff h16 h32 rd shape).mp fun c hc ↦ ?_
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (shapeW_cell h16 h32 (o := c.1) (e := c.2) hc)
  have := h c.1 hlt
  rwa [he] at this

/-- **The head's cells.** -/
theorem shapeW_head {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    (shapeW n)[shMid]? = some (gen ^ (levelCount n - 2)) ∧
      (shapeW n)[shYr]? = some (gen ^ (residualVars n - 1)) ∧
      (shapeW n)[shRest]? = some (gen ^ (n - leanPcsFold0)) := by
  have hrow := sizeTables h16 h32
  have hlev := hrow.levels_eq
  have hyr := hrow.yr_eq
  have hsl : shapeLevels (n - leanPcsMinVars) = levelCount n := hlev
  have hn : leanPcsMinVars + (n - leanPcsMinVars) = n := Nat.add_sub_cancel' h16
  have hm : ∀ c ∈ shapeHeadCells (n - leanPcsMinVars), c ∈ shapeCells (n - leanPcsMinVars) :=
    fun c hc ↦ List.mem_append_left _ hc
  have e0 := shapeW_cell h16 h32 (hm (shMid, shapeLevels (n - leanPcsMinVars) - 2) List.mem_cons_self)
  have e1 := shapeW_cell h16 h32 (hm (shYr, leanPcsTab Data.arr_LEAN_PCS_YR (n - leanPcsMinVars) - 1)
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have e2 := shapeW_cell h16 h32 (hm (shRest, leanPcsMinVars + (n - leanPcsMinVars) - leanPcsFold0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [hsl] at e0
  rw [hyr] at e1
  rw [hn] at e2
  exact ⟨e0, e1, e2⟩

/-- A level's cells are among its size's. -/
private theorem shapeW_row {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {o e : ℕ} (hc : (o, e) ∈ shapeLevelCells (n - leanPcsMinVars) i) :
    (shapeW n)[o]? = some (gen ^ e) := by
  have hlev := (sizeTables h16 h32).levels_eq
  have hsl : shapeLevels (n - leanPcsMinVars) = levelCount n := hlev
  exact shapeW_cell h16 h32 (shapeLevelCells_sub (by rw [hsl]; exact hi) hc)

/-- The cells every level has, in the body's order. -/
private theorem shapeRow_mem (n i : ℕ) :
    ∀ c ∈ [(leanPcsHead + leanPcsLs * i + lsQ, leanPcsTab Data.arr_LEAN_PCS_Q (leanPcsRow n i)),
      (leanPcsHead + leanPcsLs * i + lsQb, leanPcsTab Data.arr_LEAN_PCS_Q (leanPcsRow n i) / leanPcsResBatch),
      (leanPcsHead + leanPcsLs * i + lsQr, leanPcsTab Data.arr_LEAN_PCS_Q (leanPcsRow n i) % leanPcsResBatch),
      (leanPcsHead + leanPcsLs * i + lsSqz, leanPcsTab Data.arr_LEAN_PCS_SQZ (leanPcsRow n i) - 2),
      (leanPcsHead + leanPcsLs * i + lsGrind, leanPcsTab Data.arr_LEAN_PCS_GRIND (leanPcsRow n i)),
      (leanPcsHead + leanPcsLs * i + lsPair, leanPcsTab Data.arr_LEAN_PCS_PAIR (leanPcsRow n i)),
      (leanPcsHead + leanPcsLs * i + lsW, leanPcsTab Data.arr_LEAN_PCS_W (leanPcsRow n i) - 1),
      (leanPcsHead + leanPcsLs * i + lsCap, leanPcsTab Data.arr_LEAN_PCS_CAPD (leanPcsRow n i) - leanPcsCapMin)],
      c ∈ shapeLevelCells (n - leanPcsMinVars) i :=
  fun _ hc ↦ List.mem_append_left _ hc

/-- **A level's cells that every level's call loads**: its queries, then from `LS_SQZ` its
squeezes less two, its fold grind, its pair, its cap's depth from `LEAN_PCS_CAP_MIN` and its windows
less one. -/
theorem shapeW_level {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    SubAt (shapeW n) (leanPcsHead + leanPcsLs * i + lsQ) [gen ^ levelQueries n i] ∧
      SubAt (shapeW n) (leanPcsHead + leanPcsLs * i + lsSqz)
        [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i, gen ^ levelPair n i,
          gen ^ (levelCapDepth n i - leanPcsCapMin), gen ^ (levelWindows n i - 1)] := by
  have hrow := levelTables h16 h32 hi
  have hq := hrow.queries_eq
  have hgr := hrow.grind_eq
  have hcap := hrow.capDepth_eq
  have hw := hrow.windows_eq
  have hsq := hrow.squeezes_eq
  have hm := shapeRow_mem n i
  have cQ := shapeW_row h16 h32 hi (hm _ List.mem_cons_self)
  have cS := shapeW_row h16 h32 hi (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  have cG := shapeW_row h16 h32 hi (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have cP := shapeW_row h16 h32 hi (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))))
  have cW := shapeW_row h16 h32 hi (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have cC := shapeW_row h16 h32 hi (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  rw [hq] at cQ
  rw [hsq] at cS
  rw [hgr] at cG
  rw [hw] at cW
  rw [hcap] at cC
  exact ⟨subAt_singleton.mpr cQ, subAt_cons.mpr ⟨cS, subAt_cons.mpr ⟨cG,
    subAt_cons.mpr ⟨cP, subAt_cons.mpr ⟨cC, subAt_singleton.mpr cW⟩⟩⟩⟩⟩

/-- **A level's cells that a level before the final one also loads**: the variables it leaves,
from `LEAN_PCS_LEVEL_MU_MIN` and whole, and its queries by batches of `RES_BATCH`. -/
theorem shapeW_level_mid {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n) :
    SubAt (shapeW n) (leanPcsHead + leanPcsLs * i + lsMusel)
        [gen ^ (levelVars n i - leanPcsMuMin), gen ^ levelVars n i] ∧
      SubAt (shapeW n) (leanPcsHead + leanPcsLs * i + lsQb)
        [gen ^ (levelQueries n i / leanPcsResBatch), gen ^ (levelQueries n i % leanPcsResBatch)] := by
  have hi' : i < levelCount n := Nat.lt_of_succ_lt hi
  have hlev := (sizeTables h16 h32).levels_eq
  have hsl : shapeLevels (n - leanPcsMinVars) = levelCount n := hlev
  have hrow := levelTables h16 h32 hi'
  have hq := hrow.queries_eq
  have hmu := hrow.vars_eq
  have hb : (i + 1 == shapeLevels (n - leanPcsMinVars)) = false := by
    rw [hsl]
    exact beq_false_of_ne (Nat.ne_of_lt hi)
  have hm : ∀ c ∈ [(leanPcsHead + leanPcsLs * i + lsMusel, leanPcsTab Data.arr_LEAN_PCS_MU (leanPcsRow n i) - leanPcsMuMin),
      (leanPcsHead + leanPcsLs * i + lsMu, leanPcsTab Data.arr_LEAN_PCS_MU (leanPcsRow n i))],
      c ∈ shapeLevelCells (n - leanPcsMinVars) i := by
    intro c hc
    unfold shapeLevelCells shapeRowCells
    rw [hb]
    exact List.mem_append_right _ hc
  have hq' := shapeRow_mem n i
  have cM := shapeW_row h16 h32 hi' (hm _ List.mem_cons_self)
  have cU := shapeW_row h16 h32 hi' (hm _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have cB := shapeW_row h16 h32 hi' (hq' _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have cR := shapeW_row h16 h32 hi' (hq' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
  rw [hmu] at cM cU
  rw [hq] at cB cR
  exact ⟨subAt_cons.mpr ⟨cM, subAt_singleton.mpr cU⟩,
    subAt_cons.mpr ⟨cB, subAt_singleton.mpr cR⟩⟩

end LeanVM.Guest.B1.LeanPcs

end
