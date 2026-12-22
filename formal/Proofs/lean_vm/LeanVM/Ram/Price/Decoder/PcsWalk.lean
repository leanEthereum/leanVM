module

public import LeanVM.Guest.Pcs.Counts
public import LeanVM.Ram.Price.Decoder.PcsWalkSkel
import LeanVM.Ram.Price.Decoder.PcsWalkOpen
import LeanVM.Ram.Price.Decoder.LinkWalk
import LeanVM.Ram.Price.Decoder.LinkConst
import LeanVM.Ram.Price.Decoder.LinkKit

/-!
# The decoder compiled: a leanPCS opening's walk

The sibling of `Ram/Price/Decoder/LinkWalk.lean` for leanPCS. The walk of an opening's skeleton
over what its run read (`skelBytesK`, `Ram/Decoder/PcsWalk.lean`) within its bound, on a skeleton
that fits (`OpFit`) and phases of at most `512` openings whose leaves have at most `96` words and
positions below `2^64` (**`skelBytesK_price_le`**): `7000` an operation, `20000` a commitment,
`60000` an opening's operation, and for the openings read, `430400` each (its part of the pruned
bytes: its row and a sibling a level) and `1300` times the square of each phase's number, for the
scans that find each position's leaf and first opening.

* **`proofOfReadK_price_le`**: an opening's proof, its skeleton built from `n`;
* **`proofOfReadK_price_le_of_run`**: on what a typed run of the opening of `2^n` words read, at
  most `openWalkBound n`, which `openWalkBound_table` gives at every size and `openWalkBound_le`
  bounds.
-/

namespace LeanVM.Ram.Price.Dec.Pcs

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder.Pcs LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile (Bytes Sponge)
open LeanVM.Protocol.EndToEnd.Sound (Op)
open LeanPcs

@[expose] public section

/-! ## The walk's parts -/

/-- A commitment's root of its two scalars (`rootOfScalars`). -/
theorem rootOfScalars_le (p : E × E) : Auto.LeanPcs.rootOfScalars.c0.price p ≤ 600 := by
  rw [Auto.LeanPcs.rootOfScalars.c0.price_eq]
  link_norm
  omega

/-- The openings read, over the phases. -/
def openCount (os : List (List Opening)) : ℕ := (os.map List.length).sum

/-- The squares of the phases' numbers of openings, over the phases. -/
def openSquares (os : List (List Opening)) : ℕ :=
  (os.map fun phase ↦ phase.length * phase.length).sum

/-- The squares are at most the square of the openings read. -/
theorem openSquares_le : ∀ os : List (List Opening), openSquares os ≤ openCount os * openCount os
  | [] => by simp [openSquares, openCount]
  | phase :: os => by
    have ih := openSquares_le os
    simp only [openSquares, openCount, List.map_cons, List.sum_cons] at ih ⊢
    generalize (os.map List.length).sum = S at ih ⊢
    have h : (phase.length + S) * (phase.length + S) =
        phase.length * phase.length + 2 * (phase.length * S) + S * S := by ring
    omega

/-- What the walk reads of the openings: phases of at most `512`, leaves of at most `96` words,
positions below `2^64`. -/
def OpeningsFit (os : List (List Opening)) : Prop :=
  ∀ phase ∈ os, phase.length ≤ 512 ∧ ∀ o ∈ phase, o.leaf.length ≤ 96 ∧ o.leafIndex < 2 ^ 64

/-- What the walk reads of the roots: heights at most `27`, rows at most `96`. -/
def RootsFit (roots : List (Digest320 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ roots, x.2.1 ≤ 27 ∧ x.2.2.2 ≤ 96

/-- **A phase's pruned bytes put before the back**, against a root of height at most `27` and
row at most `96`. -/
theorem phasePruned_price_le {h r : ℕ} (hh : h ≤ 27) (hr : r ≤ 96) (phase : List Opening)
    (hn : phase.length ≤ 512)
    (hp : ∀ o ∈ phase, o.leaf.length ≤ 96 ∧ o.leafIndex < 2 ^ 64) (acc : Bytes) :
    prunedKC.price h r phase acc ≤
      phase.length * 430400 + phase.length * phase.length * 1300 + 19500 := by
  have e1 := prunedK_price_le h r (by omega) (by omega) phase hn (fun o ho ↦ (hp o ho).2)
    (fun o ho ↦ (hp o ho).1) acc
  have h2 := Nat.mul_le_mul_left phase.length
    (show phase.length * 1300 + 263000 + h * 6200 ≤ phase.length * 1300 + 430400 by omega)
  have h3 : phase.length * (phase.length * 1300 + 430400) =
      phase.length * phase.length * 1300 + phase.length * 430400 := by ring
  omega

/-! ## The walk -/

/-- **The walk of a skeleton over the scalars and the openings.** -/
theorem skelBytesK_price_le : ∀ (sk : List Op) (roots : List (Digest320 × ℕ × ℕ × ℕ))
    (xs : List E) (os : List (List Opening)) (acc : Bytes), (∀ op ∈ sk, OpFit op) →
    roots.length + (commitShapes sk).length ≤ 64 → RootsFit roots → OpeningsFit os →
      skelBytesKC.price sk roots xs os acc ≤ sk.length * 7000 + (commitShapes sk).length * 20000 +
        (queryShapes sk).length * 60000 + openCount os * 430400 + openSquares os * 1300 + 100
  | [], roots, xs, os, acc, _, _, _, _ => by
    rw [skelBytesKC.price_eq]
    simp only [List.length_nil]
    link_norm
    omega
  | op :: sk, roots, xs, os, acc, hop, hc, hr, hos => by
    have hop' : ∀ o ∈ sk, OpFit o := fun o ho ↦ hop o (List.mem_cons_of_mem _ ho)
    have hfit := hop op List.mem_cons_self
    rw [skelBytesKC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    cases op with
    | read =>
      simp only [cs_read, queryShapes_read] at hc ⊢
      rcases xs with _ | ⟨x, xs⟩
      · simp only []
        link_norm
        omega
      · have ih := skelBytesK_price_le sk roots xs os acc hop' hc hr hos
        have e1 := eBytesOnto_price x (skelBytesK sk roots xs os acc)
        simp only []
        link_norm
        omega
    | sample =>
      simp only [cs_sample, queryShapes_sample] at hc ⊢
      have ih := skelBytesK_price_le sk roots xs os acc hop' hc hr hos
      link_norm
      omega
    | grind bits =>
      simp only [cs_grind, queryShapes_grind] at hc ⊢
      rcases xs with _ | ⟨x, xs⟩
      · simp only []
        link_norm
        omega
      · have ih := skelBytesK_price_le sk roots xs os acc hop' hc hr hos
        have e1 := eBytesOnto_price x (skelBytesK sk roots xs os acc)
        simp only []
        link_norm
        omega
    | commit ht w r =>
      simp only [cs_commit, queryShapes_commit, List.length_cons] at hc ⊢
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp only []
        link_norm
        omega
      · simp only []
        link_norm
        omega
      · have ih := skelBytesK_price_le sk (roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs os
          acc hop'
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (fun x hx ↦ by
            rcases List.mem_append.1 hx with hx | hx
            · exact hr x hx
            · rw [List.mem_singleton.1 hx]
              exact hfit)
          hos
        have e1 := eBytesOnto_price x1
          (skelBytesK sk (roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs os acc)
        have e2 := eBytesOnto_price x0 (Decoder.eBytesOnto x1
          (skelBytesK sk (roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs os acc))
        have e4 := rootOfScalars_le (x0, x1)
        have e5 := append_c0_le roots [(rootOfScalars (x0, x1), ht, w, r)]
        simp only []
        link_norm
        omega
    | query i dp c =>
      simp only [cs_query, queryShapes_query, List.length_cons] at hc ⊢
      have hi : i ≤ 5 := hfit
      rcases os with _ | ⟨phase, os⟩
      · simp only []
        link_norm
        omega
      · have hos' : OpeningsFit os := fun p hp ↦ hos p (List.mem_cons_of_mem _ hp)
        obtain ⟨hlen, hph⟩ := hos phase List.mem_cons_self
        have hNe : openCount (phase :: os) = phase.length + openCount os := by
          simp [openCount]
        have hSe : openSquares (phase :: os) =
            phase.length * phase.length + openSquares os := by
          simp [openSquares]
        simp only [hNe, hSe]
        clear hNe hSe
        have hih := fun acc' ↦ skelBytesK_price_le sk roots xs os acc' hop' hc hr hos'
        have e0 := getInternal_le roots i (by omega)
        have e0' := loop_mono (c := 0) (c' := 0) (show i ≤ 5 by omega) le_rfl
        rcases hroot : roots[i]? with _ | ⟨root, h, w, r⟩
        · simp only []
          link_norm
          omega
        · obtain ⟨hh, hrr⟩ := hr _ (List.mem_of_getElem? hroot)
          have e2 := phasePruned_price_le hh hrr phase hlen hph acc
          have ih := hih (prunedK h r phase acc)
          clear hih
          simp only []
          link_norm
          omega

/-- **A leanPCS opening's proof**: the skeleton built from `n`, then the walk over the scalars
and the phases of openings. -/
theorem proofOfReadK_price_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (root : Digest320)
    (xs : List E) (os : List (List Opening)) (hos : OpeningsFit os) :
    proofOfReadKC.price n root xs os ≤
      9300000 + openCount os * 430400 + openSquares os * 1300 := by
  have hf := skOpen_fit h16 h32
  have hv : levelVars n 0 ≤ 26 := by unfold levelVars; omega
  have hrate : levelRate 0 = 1 := rfl
  have hd : levelDepth n 0 ≤ 27 := by unfold levelDepth; omega
  have e1 := skOpen_price_le h16 h32
  have e2 := skelBytesK_price_le (skOpen n) [(root, levelDepth n 0, 64, 64)] xs os [] hf.ops
    (by simpa using (by have := hf.commits; omega : 1 + (commitShapes (skOpen n)).length ≤ 64))
    (fun x hx ↦ by
      rw [List.mem_singleton.1 hx]
      exact ⟨hd, Nat.le_of_ble_eq_true rfl⟩)
    hos
  have e3 := levelVars_price_le (n := n) (i := 0) (by omega) (by omega)
  have e4 := levelRate_price_le (i := 0) (by omega)
  have h1 := Nat.mul_le_mul_right 7000 hf.len
  have h2 := Nat.mul_le_mul_right 20000 hf.commits
  have h3 := Nat.mul_le_mul_right 60000 hf.queries
  rw [proofOfReadKC.price_eq]
  dl_ops
  link_norm
  omega

/-! ## An opening of `2^n` words -/

/-- The squares of the levels' numbers of queries of an opening of `2^n` words. -/
def openSquareCount (n : ℕ) : ℕ :=
  ((List.range (levelCount n)).map fun i ↦ levelQueries n i * levelQueries n i).sum

/-- **The bound on the price of the proof of an opening of `2^n` words**: the skeleton built and
walked, `430400` a query, `1300` times the square of each level's number of queries. -/
def openWalkBound (n : ℕ) : ℕ :=
  9300000 + openQueryCount n * 430400 + openSquareCount n * 1300

/-- **The proof of an opening of `2^n` words from what its typed run read**, the phases given
being those the run opened: at most `openWalkBound n`, whatever root the program is given. -/
theorem proofOfReadK_price_le_of_run (H : Bytes → Digest320) (F : KeccakState → KeccakState)
    {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {value oodValue : E} {sponge : Sponge}
    {root root' : Digest320} {xs : List E} {os : List (List Opening)} {a : E × OpenEnd}
    {st' : TypedState}
    (hrun : runTyped (m := Id) H F (whirOpen (levelsOf n) n value oodValue)
      ⟨sponge, xs, os, [(root, levelDepth n 0, 64, 64)]⟩ = some (a, st'))
    (hlen : os.length ≤ levelCount n) :
    proofOfReadKC.price n root' xs os ≤ openWalkBound n := by
  obtain ⟨-, used, h2, h3, h4⟩ := whirOpen_reads H F h16 h32 hrun
  have hnil : st'.openings = [] := by
    have hl := congrArg List.length h2
    rw [List.length_append, h3] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil] at h2
  subst h2
  have hw : ∀ i, levelWidth i ≤ 96
    | 0 => by decide
    | i + 1 => by rw [levelWidth_succ]
  have hfit : OpeningsFit os := fun phase hp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hq, ho⟩ := h4 i hi
    obtain ⟨-, hq292, -, -, hd27⟩ := level_bounds h16 h32 (i := i) (by omega)
    refine ⟨by omega, fun o ho' ↦ ?_⟩
    obtain ⟨hwo, -, hlt⟩ := ho o ho'
    exact ⟨by rw [hwo]; exact hw i,
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hcount : openCount os = openQueryCount n :=
    congrArg List.sum (List.ext_getElem (by simp [h3]) fun i hi _ ↦ by
      have hi' : i < os.length := by simpa using hi
      rw [List.getElem_map, List.getElem_map, List.getElem_range, (h4 i hi').1])
  have hsq : openSquares os = openSquareCount n :=
    congrArg List.sum (List.ext_getElem (by simp [h3]) fun i hi _ ↦ by
      have hi' : i < os.length := by simpa using hi
      rw [List.getElem_map, List.getElem_map, List.getElem_range, (h4 i hi').1])
  have h := proofOfReadK_price_le h16 h32 root' xs os hfit
  rwa [hcount, hsq] at h

/-- **The bound at every size**, `n = 16, …, 32`. -/
theorem openWalkBound_table : (List.range' 16 17).map openWalkBound =
    [290673600, 308528900, 311287900, 312499700, 313035400, 313035400, 324113800, 325104600,
      325104600, 326282500, 326282500, 334450900, 336609200, 336609200, 338273400, 339459100,
      347934200] := by
  decide +kernel

theorem openWalkBoundCheck_all :
    (List.range' 16 17).all (fun n ↦ decide (openWalkBound n ≤ 348000000)) = true := by
  decide +kernel

/-- The bound is at most `348000000`, for `16 ≤ n ≤ 32`. -/
theorem openWalkBound_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : openWalkBound n ≤ 348000000 :=
  of_decide_eq_true
    (List.all_eq_true.mp openWalkBoundCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

end

end LeanVM.Ram.Price.Dec.Pcs
