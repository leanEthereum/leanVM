module

public import LeanVM.Ram.Price.Decoder.PcsOwed
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.ToMathlib.List

/-!
# The rebuilt openings of a raw leanPCS statement within their bounds

The readers that rebuild a level's openings from its walked paths (`Guest/DecodeR/Pcs.lean`)
compiled, under `ReadOK`: the layer `Pcs.FullOwed` of `PcsOwed.lean`.

* the cap's siblings of a path: `capDownR_le` (`capNodeM` a level), `capPathR_le` (the power of `g`
  of the position above the cap), `withCapR_le` (`capTopM` a path);
* the openings rebuilt: `fullStepP_le` (an opening, the lookups in the walked paths and in the
  openings before it by the lists' lengths), `fullFromP_le` (after any openings);
* one opening a sampled query: `queryMarksR_le`, from any query;
* the sizes: `withCapR_length`, `withCapR_fit`, `fullFromP_length`, `fullFromP_fit`,
  `queryMarksR_length`, `queryMarksR_fit`;
* **`fullOwed`**: `Pcs.FullOwed`.
-/

namespace LeanVM.Ram.Price.Dec.Pcs

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanPcs (Walked Opening Digest320 Tie)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## The sizes -/

theorem capDownR_length (d : Dict) (L : MemoryImage κ) (cap : E) (pd q : ℕ) :
    ∀ (m : ℕ) (p b : K) (acc : List Digest320),
      (capDownR d L cap pd q m p b acc).length = m + acc.length
  | 0, _, _, acc => by rw [capDownR, Nat.zero_add]
  | m + 1, p, b, acc => by
    simp only [capDownR]
    split <;> rw [capDownR_length d L cap pd q m, List.length_cons] <;> omega

/-- One sibling a level of the cap. -/
theorem capPathR_length (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd q : ℕ) :
    (capPathR d L cap pd cd q).length = cd := by
  simp only [capPathR]
  rw [capDownR_length, List.length_nil, Nat.add_zero]

/-- One pair a walked path. -/
theorem withCapR_length (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd : ℕ) :
    ∀ ws : List Walked, (withCapR d L cap pd cd ws).length = ws.length
  | [] => rfl
  | w :: ws => by
    rw [withCapR, List.length_cons, List.length_cons, withCapR_length d L cap pd cd ws]

/-- Each pair holds a walked path of the list and at most `cd` siblings. -/
theorem withCapR_fit (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd : ℕ) :
    ∀ {ws : List Walked}, (∀ w ∈ ws, WalkedFit w) →
      ∀ p ∈ withCapR d L cap pd cd ws, WalkedFit p.1 ∧ p.2.length ≤ cd
  | [], _, p, hp => by simp [withCapR] at hp
  | w :: ws, h, p, hp => by
    rw [withCapR, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨h w List.mem_cons_self, ?_⟩
      dsimp only
      split
      · exact (capPathR_length d L cap pd cd w.leafIndex).le
      · exact Nat.zero_le _
    · exact withCapR_fit d L cap pd cd (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) p hp

private theorem openingFit_default : OpeningFit default :=
  And.intro (Nat.zero_le _) (Nat.two_pow_pos 64)

/-- An opening rebuilt from a walked path that fits, after openings that fit, fits. -/
theorem fullStepP_fit {depth : ℕ} {ws : List Walked} {acc : List Opening} {w : Walked}
    (cp : List Digest320) (hw : WalkedFit w) (hacc : ∀ o ∈ acc, OpeningFit o) (t : Tie) :
    OpeningFit (fullStepP depth ws acc w cp t) := by
  cases t with
  | first => exact And.intro hw.leaf hw.index
  | cap => exact And.intro hw.leaf hw.index
  | level t => exact And.intro hw.leaf hw.index
  | same =>
    show OpeningFit (acc.getLastD default)
    rw [List.getLastD_eq_getLast?]
    cases h : acc.getLast? with
    | none => exact openingFit_default
    | some o => exact hacc o (List.mem_of_getLast? h)

/-- One opening a pair, after those of `acc`. -/
theorem fullFromP_length (depth : ℕ) (ws : List Walked) :
    ∀ (ps : List (Walked × List Digest320)) (acc : List Opening),
      (fullFromP depth ws ps acc).length = acc.length + ps.length
  | [], acc => by rw [fullFromP, List.length_nil, Nat.add_zero]
  | p :: ps, acc => by
    rw [fullFromP, fullFromP_length depth ws ps, List.length_append, List.length_singleton,
      List.length_cons]
    omega

/-- The openings rebuilt from walked paths that fit, after openings that fit, fit. -/
theorem fullFromP_fit {depth : ℕ} {ws : List Walked} :
    ∀ (ps : List (Walked × List Digest320)) (acc : List Opening), (∀ p ∈ ps, WalkedFit p.1) →
      (∀ o ∈ acc, OpeningFit o) → ∀ o ∈ fullFromP depth ws ps acc, OpeningFit o
  | [], acc, _, hacc => by rw [fullFromP]; exact hacc
  | p :: ps, acc, hps, hacc => by
    rw [fullFromP]
    refine fullFromP_fit ps _ (fun x hx ↦ hps x (List.mem_cons_of_mem _ hx)) fun o ho ↦ ?_
    rcases List.mem_append.1 ho with ho | ho
    · exact hacc o ho
    · rw [List.mem_singleton.1 ho]
      exact fullStepP_fit p.2 (hps p List.mem_cons_self) hacc _

/-- One opening a query. -/
theorem queryMarksR_length (d : Dict) (L : MemoryImage κ) (full : Array Opening) (queries : E) :
    ∀ n q, (queryMarksR d L full queries n q).length = n
  | 0, _ => rfl
  | n + 1, q => by
    rw [queryMarksR, List.length_cons, queryMarksR_length d L full queries n (q + 1)]

/-- An opening read of an array of openings that fit, or the default, fits. -/
private theorem getD_openingFit {full : Array Opening} (h : ∀ o ∈ full.toList, OpeningFit o)
    (i : ℕ) : OpeningFit (full.getD i default) := by
  have e : full.getD i default = full.toList.getD i default := by
    rw [← List.getD_toArray, Array.toArray_toList]
  rw [e]
  rcases List.getD_mem_or full.toList i default with hm | hd
  · exact h _ hm
  · rw [hd]
    exact openingFit_default

/-- Each query's opening fits, where the rebuilt ones do. -/
theorem queryMarksR_fit (d : Dict) (L : MemoryImage κ) {full : Array Opening}
    (h : ∀ o ∈ full.toList, OpeningFit o) (queries : E) :
    ∀ n q, ∀ o ∈ queryMarksR d L full queries n q, OpeningFit o
  | 0, _, o, ho => by simp [queryMarksR] at ho
  | n + 1, q, o, ho => by
    rw [queryMarksR, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact getD_openingFit h _
    · exact queryMarksR_fit d L h queries n (q + 1) o ho

/-! ## The lists' walks by their lengths -/

/-- `l[i]?`: `208` a cell of `l`. -/
private theorem getInternal_le_length {α : Type} : ∀ (l : List α) (i : ℕ), i < 2 ^ 64 →
    List.get?Internal.c0.price l i ≤ 208 * l.length + 154
  | [], i, _ => by rw [List.get?Internal.c0.price_eq]; link_norm; omega
  | a :: l, 0, _ => by
    rw [List.get?Internal.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a :: l, i + 1, hi => by
    have ih := getInternal_le_length l i (by omega)
    rw [List.get?Internal.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    omega

/-- `l.getD i x`: `208` a cell of `l`. -/
private theorem getD_le_length {α : Type} (l : List α) {i : ℕ} (hi : i < 2 ^ 64) (x : α) :
    List.getD.c0.price l i x ≤ 208 * l.length + 265 := by
  have := getInternal_le_length l i hi
  rw [List.getD.c0.price_eq]
  cases l[i]? <;> (dsimp only; link_norm; omega)

/-- `l.reverseAux acc`: `160` a cell of `l`. -/
private theorem reverseAux_le_length {α : Type} : ∀ (l acc : List α),
    List.reverseAux.c0.price l acc ≤ 160 * l.length + 54
  | [], _ => by rw [List.reverseAux.c0.price_eq]; link_norm; omega
  | x :: l, acc => by
    have ih := reverseAux_le_length l (x :: acc)
    rw [List.reverseAux.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    omega

/-! ## The cap's siblings -/

/-- A tie's code. -/
private theorem tieCode_le {t : Tie} (ht : t.code < 2 ^ 64) :
    Auto.LeanPcs.Tie.code.c0.price t ≤ 100 := by
  rw [Auto.LeanPcs.Tie.code.c0.price_eq]
  cases t with
  | level k =>
    have hk : k + 3 < 2 ^ 64 := ht
    simp only []
    bound_ops
    link_norm
    link_omega
  | _ => simp only []; link_norm; link_omega

/-- A node off its five lanes. -/
private theorem nodeOfCells_le (c0 c1 c2 : E) :
    Auto.LeanVM.Guest.B1.Pcs.nodeOfCells.c0.price c0 c1 c2 ≤ 460 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.nodeOfCells.c0.price_eq]
  link_norm
  omega

/-- **A node off its three cells**: the two next addresses by products by `g`, three memory
words. -/
theorem nodeAtR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (a : K) :
    Auto.LeanVM.Guest.DecodeR.nodeAtR.c0.price d L a ≤ 3 * cW + 1500 := by
  have h1 := h.word a
  have h2 := h.word (a * Parameters.g)
  have h3 := h.word (a * Parameters.g * Parameters.g)
  have h4 := nodeOfCells_le (wordR d L a) (wordR d L (a * Parameters.g))
    (wordR d L (a * Parameters.g * Parameters.g))
  rw [Auto.LeanVM.Guest.DecodeR.nodeAtR.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- **The cap's siblings of `m` levels**, at a position below `2^64`: `capNodeM` a level. -/
theorem capDownR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {pd q : ℕ} (hq : q < 2 ^ 64) :
    ∀ (m : ℕ) (p b : K) (acc : List Digest320), pd + m ≤ 64 →
      Auto.LeanVM.Guest.DecodeR.capDownR.c0.price d L cap pd q m p b acc ≤
        m * capNodeM cW + 100
  | 0, p, b, acc, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.capDownR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | m + 1, p, b, acc, hm => by
    have hM : capNodeM cW = 3 * cW + 6000 := rfl
    have h2 : 2 ^ (pd + m) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h3 : q / 2 ^ (pd + m) ≤ q := Nat.div_le_self _ _
    have h4 := cellPow_le_small (c := 3) (by omega)
    have hn := fun a ↦ nodeAtR_le h a
    have ih := fun p b acc ↦ capDownR_le h cap (pd := pd) hq m p b acc (by omega)
    rw [Auto.LeanVM.Guest.DecodeR.capDownR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_by [hn, ih]
    bound_ops
    rw [Nat.succ_mul]
    split_ifs <;> (link_norm; link_omega)

/-- **The cap's siblings of a position below `2^64`**: the power of `g` of the position above the
cap by squaring, then `capNodeM` a level. -/
theorem capPathR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {pd cd q : ℕ}
    (hpd : pd + cd ≤ 27) (hq : q < 2 ^ 64) :
    capPathRC.price d L cap pd cd q ≤ cd * capNodeM cW + 44000 := by
  have h2 : 2 ^ (pd + cd) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h3 : q / 2 ^ (pd + cd) ≤ q := Nat.div_le_self _ _
  have h4 := cellPow_le (c := q / 2 ^ (pd + cd)) (k := 64) (by omega) le_rfl
  have h5 := cellPow_le_small (c := 6) (by omega)
  rw [capPathRC.price_eq]
  generalize hX : Auto.LeanVM.Guest.DecodeR.capDownR.c0.price d L cap pd q cd _ _ _ = X
  have h6 : X ≤ cd * capNodeM cW + 100 := by
    rw [← hX]
    exact capDownR_le h cap hq cd _ _ _ (by omega)
  bound_ops
  link_norm
  link_omega

/-- **Each walked path with the cap's siblings of its position**: `capTopM` a path and `capNodeM`
a level of the cap. -/
theorem withCapR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {pd cd : ℕ} (hpd : pd + cd ≤ 27) :
    ∀ ws : List Walked, (∀ w ∈ ws, WalkedFit w) →
      Auto.LeanVM.Guest.DecodeR.withCapR.c0.price d L cap pd cd ws ≤
        ws.length * (cd * capNodeM cW + capTopM) + 500
  | [], _ => by
    rw [Auto.LeanVM.Guest.DecodeR.withCapR.c0.price_eq]
    simp only
    link_norm
    link_omega
  | w :: ws, hws => by
    have hw := hws w List.mem_cons_self
    have ih := withCapR_le h cap hpd ws fun x hx ↦ hws x (List.mem_cons_of_mem _ hx)
    have h1 := capPathR_le h cap hpd hw.index
    have h2 := tieCode_le hw.tie
    have ht := hw.tie
    have hT : capTopM = 45000 := rfl
    rw [Auto.LeanVM.Guest.DecodeR.withCapR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    split_ifs <;> (link_norm; link_omega)

/-! ## The openings rebuilt -/

/-- The default walked path. -/
private theorem defaultWalked_le : Auto.LeanPcs.instInhabitedWalked.default.c0.price ≤ 300 := by
  rw [Auto.LeanPcs.instInhabitedWalked.default.c0.price_eq]
  link_norm
  omega

/-- **An opening rebuilt from its walked path**, among at most `512` walked paths: its owner's
path and its owner's opening by the lists' lengths. -/
theorem fullStepP_le {depth : ℕ} (hd : depth ≤ 24) {ws : List Walked} (hws : ws.length ≤ 512)
    (acc : List Opening) {w : Walked} (hw : WalkedFit w) (cp : List Digest320) (t : Tie)
    (ht : t.code < 2 ^ 64) :
    fullStepPC.price depth ws acc w cp t ≤ 208 * acc.length + 128500 := by
  have hs := hw.siblings
  have ho := hw.owner
  have hdw := defaultWalked_le
  rw [fullStepPC.price_eq]
  cases t with
  | first => simp only []; bound_by [Closed.append_le]; link_norm; link_omega
  | cap => simp only []; bound_by [Closed.append_le]; link_norm; link_omega
  | same =>
    have h1 := reverseAux_le_length acc []
    simp only []
    generalize acc.reverse = r
    cases r <;> (simp only []; link_norm; link_omega)
  | level k =>
    have hk : k + 3 < 2 ^ 64 := ht
    simp only []
    bound_by [Closed.append_le, getD_le_length, Closed.getD_le, Ext.drop_le]
    bound_ops
    link_norm
    link_omega

/-- **The openings rebuilt from the pairs `ps`, after those of `acc`**: `fullStepM` a pair, and
`fullAccM` for each opening before it. -/
theorem fullFromP_le {depth : ℕ} (hd : depth ≤ 24) {ws : List Walked} (hws : ws.length ≤ 512) :
    ∀ (ps : List (Walked × List Digest320)) (acc : List Opening), (∀ p ∈ ps, WalkedFit p.1) →
      Auto.LeanVM.Guest.DecodeR.fullFromP.c0.price depth ws ps acc ≤
        ps.length * (fullStepM + fullAccM * (acc.length + ps.length)) + 500
  | [], acc, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.fullFromP.c0.price_eq]
    simp only
    link_norm
    link_omega
  | p :: ps, acc, hps => by
    have hp := hps p List.mem_cons_self
    have h1 := fullStepP_le hd hws acc hp p.2 p.1.tie hp.tie
    have h2 := Closed.append_le acc [fullStepP depth ws acc p.1 p.2 p.1.tie]
    have hS : fullStepM = 150000 := rfl
    have hA : fullAccM = 400 := rfl
    rw [Auto.LeanVM.Guest.DecodeR.fullFromP.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    generalize hX : Auto.LeanVM.Guest.DecodeR.fullFromP.c0.price depth ws ps _ = X
    have ih : X ≤ ps.length * (fullStepM + fullAccM * (acc.length + (ps.length + 1))) + 500 := by
      rw [← hX]
      have := fullFromP_le hd hws ps (acc ++ [fullStepP depth ws acc p.1 p.2 p.1.tie])
        fun x hx ↦ hps x (List.mem_cons_of_mem _ hx)
      rwa [List.length_append, List.length_singleton, Nat.add_assoc,
        Nat.add_comm 1 ps.length] at this
    rw [Nat.succ_mul]
    rw [hS, hA] at ih ⊢
    generalize ps.length * (150000 + 400 * (acc.length + (ps.length + 1))) = Y at ih ⊢
    link_norm
    link_omega

/-! ## One opening a sampled query -/

/-- **An exponent below `512` off the lane table**: one lookup. -/
private theorem idxLogR_price_le (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) :
    Auto.LeanVM.Guest.DecodeR.idxLogR.c0.price d x ≤ 400 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (x.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (x.limb 0))).1
  have hv := h.lanes (x.limb 0)
  rw [Auto.LeanVM.Guest.DecodeR.idxLogR.c0.price_eq]
  generalize d.get (tagKey tagLanes (Guest.Located.laneCode (x.limb 0))) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (Guest.Located.laneCode (x.limb 0)) = u at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k => simp only [ite_self]; bound_ops; dl_omega

/-- **One opening a sampled query**, queries `q, q + 1, …`, their marks' cells below `2^14`:
`markM` a query. -/
theorem queryMarksR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (full : Array Opening) (queries : E) :
    ∀ (n q : ℕ), Guest.B1.qMark + q + n ≤ 2 ^ 14 →
      Auto.LeanVM.Guest.DecodeR.queryMarksR.c0.price d L full queries n q ≤ n * markM cW + 500
  | 0, q, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.queryMarksR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, q, hq => by
    have hM : markM cW = cW + 2000 := rfl
    have ih := queryMarksR_le h full queries n (q + 1) (by omega)
    have h1 := cellPow_le_small (c := Guest.B1.qMark + q) (by omega)
    have h2 := h.word (queries.limb 0 * addressOfIndex (Guest.B1.qMark + q))
    have h3 := idxLogR_price_le h
      (wordR d L (queries.limb 0 * addressOfIndex (Guest.B1.qMark + q)))
    rw [Auto.LeanVM.Guest.DecodeR.queryMarksR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-! ## The layer -/

/-- **The rebuilt openings' prices and sizes.** -/
theorem fullOwed : FullOwed where
  withCap := by
    intro _ _ _ _ _ _ _ h cap _ _ hpd _ hws _
    exact withCapR_le h cap hpd _ hws
  capLength := by
    intro _ d L cap pd cd ws
    exact withCapR_length d L cap pd cd ws
  capFit := by
    intro _ d L cap pd cd _ hws
    exact withCapR_fit d L cap pd cd hws
  fullFrom := by
    intro _ hd _ _ hl ps hps _
    have := fullFromP_le hd hl ps [] fun p hp ↦ (hps p hp).1
    rwa [List.length_nil, Nat.zero_add] at this
  fullLength := by
    intro _ _ _
    rw [fullFromP_length, List.length_nil, Nat.zero_add]
  fullFit := by
    intro _ _ _ _ ps hps
    exact fullFromP_fit ps [] (fun p hp ↦ (hps p hp).1) (by simp)
  marks := by
    intro _ _ _ _ _ _ _ h _ _ queries n hn
    have hm : Guest.B1.qMark + 512 ≤ 2 ^ 14 := by decide
    exact queryMarksR_le h _ queries n 0 (by omega)
  marksLength := by
    intro _ d L full queries n q
    exact queryMarksR_length d L full queries n q
  marksFit := by
    intro _ d L _ h queries n q
    exact queryMarksR_fit d L h queries n q

end

end LeanVM.Ram.Price.Dec.Pcs
