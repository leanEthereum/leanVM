module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Ram.Price.Decoder.LinkWhirQuery
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a loop's positions and the openings

Under `ReadOK`: a loop's position (`loopQueryR_le`, within `loopQM`), an iteration's positions (a
level-0 iteration's two, their rows off the frame of their rows' call, `oqIter1R_le`; a deeper
one's, `oqIterDR_le`), the loop's iterations (`oqItersR_le`, a frame's lookup and an iteration
each), the cap's siblings off the memory (`capSibsR_le`, two words a level), the sampled queries'
openings (`openingsR_le`, within `openM` each: the query's position's word, the opened position
found by a scan, the cap's siblings). With them the facts the bounds read off the values: a
position is below `2^64` and its path has `pd` digests (`queryR_fst_lt`, `queryR_path`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.CostMachine (Op limbs)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## A query's values -/

theorem queryR_fst_lt (d : Dict) (L : MemoryImage κ) (pd : ℕ) (fo : Option K) (query : E)
    (row : List K) (sibC : List ℕ) : (queryR d L pd fo query row sibC).1 < 2 ^ 64 :=
  Core.Value.kToNat_lt _

theorem queryR_path (d : Dict) (L : MemoryImage κ) (pd : ℕ) (fo : Option K) (query : E)
    (row : List K) (sibC : List ℕ) : (queryR d L pd fo query row sibC).2.2.length = pd := by
  simp [queryR]

theorem length_siteRun (a : Array ℕ) (k n : ℕ) : (siteRun a k n).length = n := by
  simp [siteRun]

theorem siteRun_lt {a : Array ℕ} (ha : Small a) (k n : ℕ) : ∀ c ∈ siteRun a k n, c < 2 ^ 14 := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact siteAt_lt14 ha _

theorem fwList_siteRun_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : Small a) (k n : ℕ) :
    Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo (siteRun a k n) ≤ n * (cW + 1400) + 60 := by
  have := fwList_le h fo (siteRun a k n) (siteRun_lt ha k n)
  rwa [length_siteRun] at this

theorem fwList_siteRun_le_s (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : SmallS a) (k n : ℕ) :
    Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo (siteRun a k n) ≤ n * (cW + 5800) + 60 := by
  have := fwList_le_code h fo (siteRun a k n) fun c hc ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact siteAt_code ha _
  rwa [length_siteRun] at this

/-! ## A loop's query -/

/-- **A loop's position's bound**: its record, its path's cells' run, the position. -/
def loopQM (cW : ℕ) (s : Guest.B1.Oq) : ℕ :=
  queryM cW (2 * s.pd) s.pd + 2400 * s.pd + cW + 5000

/-- **A loop's query `q` of shape `sh`**, its row given: within `loopQM`. -/
theorem loopQueryR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (s : Guest.B1.Oq) {sh q : ℕ} (hsh : sh < 2 ^ 20) (hq : q < 2) (hD : s.pd ≤ 40)
    (fl : Option K) (row : List K) :
    Auto.LeanVM.Guest.DecodeR.loopQueryR.c0.price T d L s sh q fl row ≤ loopQM cW s := by
  have e1 := siteAt_le hT.oqLoopHeads (k := sh * 2 + q) (by omega)
  have e2 := fwR_le h fl (siteAt_lt14 hT.oqLoopHeads (sh * 2 + q))
  have e3 := siteRun_le hT.oqLoopSibs.s (k := (sh * 2 + q) * Guest.Sites.oqSibMax) (n := 2 * s.pd)
    (by unfold Guest.Sites.oqSibMax; omega)
  have e4 := queryR_le h s.pd hD fl (fwR d L fl (siteAt T.oqLoopHeads (sh * 2 + q))) row
    (siteRun_lt hT.oqLoopSibs ((sh * 2 + q) * Guest.Sites.oqSibMax) (2 * s.pd))
  rw [length_siteRun] at e4
  rw [Auto.LeanVM.Guest.DecodeR.loopQueryR.c0.price_eq]
  simp only [Guest.Sites.oqSibMax] at *
  bound_ops
  unfold loopQM
  link_norm
  link_omega

/-! ## A loop's iterations -/

theorem level0RowsFns_le : Auto.LeanVM.Guest.B1.level0RowsFns.c0.price ≤ 6000 := by
  rw [Auto.LeanVM.Guest.B1.level0RowsFns.c0.price_eq]
  decide +kernel

theorem level0RowFns_le : Auto.LeanVM.Guest.B1.level0RowFns.c0.price ≤ 6000 := by
  rw [Auto.LeanVM.Guest.B1.level0RowFns.c0.price_eq]
  decide +kernel

/-- A leaf's cell count, at most `6` folds. -/
theorem ncells_c0_le (s : Guest.B1.Oq) (hb : s.base < 2 ^ 64) (hf : s.folds ≤ 6) :
    Auto.LeanVM.Guest.B1.Oq.ncells.c0.price s ≤ 200 := by
  have hI : s.I ≤ 64 := by
    unfold Guest.B1.Oq.I
    exact (Nat.pow_le_pow_right (by omega) hf).trans (by norm_num)
  have := op_shl_one_le_word (k := s.folds) (by omega)
  have := Ext.op_le_word (o := .equal) hb (b := 1) (by decide)
  have := Ext.op_le_word (o := .divide) (a := s.I) (b := 2) (by omega) (by decide)
  have := Ext.op_le_word (o := .multiply) (a := 3) (b := s.I) (by decide) (by omega)
  have := Ext.op_le_word (o := .divide) (a := 3 * s.I) (b := 2) (by omega) (by decide)
  rw [Auto.LeanVM.Guest.B1.Oq.ncells.c0.price_eq]
  split <;> link_norm <;> link_omega

/-- A deeper iteration's bound: its row's cells and words, its query. -/
def iterDM (cW : ℕ) (s : Guest.B1.Oq) : ℕ :=
  loopQM cW s + s.ncells * (cW + 9500) + 6000

/-- **A deeper iteration's query**, its row in the loop's frame: within `iterDM`. -/
theorem oqIterDR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (s : Guest.B1.Oq) (hb : s.base < 2 ^ 64) (hf : s.folds ≤ 6) {sh : ℕ} (hsh : sh < 2 ^ 20)
    (hD : s.pd ≤ 40) (fl : Option K) :
    Auto.LeanVM.Guest.DecodeR.oqIterDR.c0.price T d L s sh fl ≤ iterDM cW s := by
  have e0 := ncells_c0_le s hb hf
  have hI : s.ncells ≤ 96 := by
    have : s.I ≤ 64 := by
      unfold Guest.B1.Oq.I
      exact (Nat.pow_le_pow_right (by omega) hf).trans (by norm_num)
    unfold Guest.B1.Oq.ncells
    split <;> omega
  have e1 := siteRun_le hT.oqLoopRows (k := sh * Guest.Sites.oqRowMax) (n := s.ncells)
    (by unfold Guest.Sites.oqRowMax; omega)
  have e2 := fwList_siteRun_le_s h fl hT.oqLoopRows (sh * Guest.Sites.oqRowMax) s.ncells
  have e3 := rowOfWords_le
    (fwList d L fl (siteRun T.oqLoopRows (sh * Guest.Sites.oqRowMax) s.ncells))
  have e4 := loopQueryR_le h hT s (q := 0) hsh (by omega) hD fl
    (rowOfWords (fwList d L fl (siteRun T.oqLoopRows (sh * Guest.Sites.oqRowMax) s.ncells)))
  rw [length_fwList, length_siteRun] at e3
  rw [Auto.LeanVM.Guest.DecodeR.oqIterDR.c0.price_eq]
  simp only [Guest.Sites.oqRowMax] at *
  bound_ops
  unfold iterDM
  link_norm
  simp only [Nat.mul_add] at *
  link_omega

/-- A level-0 iteration's bound: its eight words, its rows' call's frame, two rows of
`32` cells and their leaves' first words, two positions. -/
def iter1M (cW : ℕ) (s : Guest.B1.Oq) : ℕ :=
  2 * loopQM cW s + 138 * cW + 800000

/-- **A level-0 iteration's two queries**: within `iter1M`. -/
theorem oqIter1R_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (s : Guest.B1.Oq) {sh : ℕ} (hsh : sh < 2 ^ 20) (hD : s.pd ≤ 40) (fl : Option K) :
    Auto.LeanVM.Guest.DecodeR.oqIter1R.c0.price T d L s sh fl ≤ iter1M cW s := by
  have hlq : ∀ q row, q < 2 →
      Auto.LeanVM.Guest.DecodeR.loopQueryR.c0.price T d L s sh q fl row ≤ loopQM cW s :=
    fun q row hq ↦ loopQueryR_le h hT s hsh hq hD fl row
  have hsr : ∀ k n, k + n < 2 ^ 63 →
      Auto.LeanVM.Guest.DecodeR.siteRun.c0.price T.l0Rows k n ≤ n * 1200 + 1000 :=
    fun k n hk ↦ siteRun_le hT.l0Rows.s hk
  have hcl : ∀ fr k, Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fr (siteRun T.l0Rows k 32) ≤
      32 * (cW + 1400) + 60 := fun fr k ↦ by
    have h1 := fwList_le h fr _ (siteRun_lt hT.l0Rows k 32)
    rwa [length_siteRun] at h1
  have hrow : ∀ fr k, Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price (fwList d L fr (siteRun T.l0Rows k 32)) ≤
      32 * 2500 + 2000 := fun fr k ↦ by
    have h1 := rowOfWords_le (fwList d L fr (siteRun T.l0Rows k 32))
    rwa [length_fwList, length_siteRun] at h1
  have hfr : ∀ j (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : E),
      frRC.price d j [x₁, x₂, x₃] [x₄, x₅, x₆, x₇] ≤ 33980 :=
    fun j _ _ _ _ _ _ _ ↦ (fr_le h j _ _ (w := 7) rfl (by omega)).trans (by omega)
  have hlg : ∀ x, Auto.LeanVM.Guest.DecodeR.logGTR.c0.price d x 128 ≤ 500 :=
    fun x ↦ logGTR_le h x (by omega)
  have hgd : ∀ (l : List ℕ) i, i < 128 → List.getD.c0.price l i 1 ≤ 300 * i + 420 :=
    fun l i hi ↦ Sharp.getD_le l (by omega) 1
  have htk : ∀ (n : ℕ) (l : List K), n < 2 ^ 64 → List.take.c0.price n l ≤ loop n 0 :=
    fun n l hn ↦ Ext.take_le n l hn
  have e0 := level0RowsFns_le
  have e1 := siteRun_le hT.oqLoopL0.s (k := sh * 8) (n := 8) (by omega)
  have e2 := fwList_siteRun_le h fl hT.oqLoopL0 (sh * 8) 8
  have hz := Guest.DecodeR.logGTR_lt d
    ((fwList d L fl (siteRun T.oqLoopL0 (sh * 8) 8)).toArray.getD 0 0) (b := 128) (by omega)
  rw [Auto.LeanVM.Guest.DecodeR.oqIter1R.c0.price_eq]
  generalize Guest.DecodeR.logGTR d
    ((fwList d L fl (siteRun T.oqLoopL0 (sh * 8) 8)).toArray.getD 0 0) 128 = z at *
  have hL : Guest.B1.l0Lanes z ≤ 64 := by unfold Guest.B1.l0Lanes; omega
  have := Ext.op_le_word (o := .truncatedSubtract) (a := 64) (b := z) (by decide) (by omega)
    (by decide)
  bound_by [hlq, hsr, hrow, hcl, hfr, hlg, hgd, htk]
  bound_ops
  unfold iter1M
  simp only [length_fwList, length_siteRun] at *
  link_norm
  link_omega

/-- An iteration's bound: a level-0 iteration's (`iter1M`) or a deeper one's (`iterDM`). -/
def iterM (cW : ℕ) (s : Guest.B1.Oq) : ℕ :=
  if s.base = 1 then iter1M cW s else iterDM cW s

theorem length_oqIter1R (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Guest.B1.Oq)
    (sh : ℕ) (fl : Option K) : (oqIter1R T d L s sh fl).length = 2 := rfl

theorem length_oqIterDR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Guest.B1.Oq)
    (sh : ℕ) (fl : Option K) : (oqIterDR T d L s sh fl).length = 1 := rfl

/-- **The loop's `n` iterations**: the frame's lookup and an iteration's queries each. -/
theorem oqItersR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (c : Guest.Fast.OsCall) (s : Guest.B1.Oq) (hs : s.base < 2 ^ 64) (hf : s.folds ≤ 6)
    (hsh : c.sh < 2 ^ 20) (hD : s.pd ≤ 40) {la : List E} (hla : la.length = 9) :
    ∀ (n : ℕ) (x : E), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price T d L c s la n x ≤
        n * (iterM cW s + 52000) + 100
  | 0, x, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | n + 1, x, hn => by
    have ih := oqItersR_le h hT c s hs hf hsh hD hla n (x * Protocol.Verifier.gen) (by omega)
    have e1 := frR_le h c.loop (args := x :: la) (rets := []) (by simp [hla])
    have e2 := oqIter1R_le h hT s (sh := c.sh) hsh hD (frR d c.loop (x :: la) [])
    have e3 := oqIterDR_le h hT s hs hf (sh := c.sh) hsh hD (frR d c.loop (x :: la) [])
    simp only [List.length_cons, List.length_nil, hla] at e1
    rw [Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    have e4 := append_le (oqItersR T d L c s la n (x * Protocol.Verifier.gen))
      (if s.base = 1 then oqIter1R T d L s c.sh (frR d c.loop (x :: la) [])
      else oqIterDR T d L s c.sh (frR d c.loop (x :: la) []))
    rw [Nat.succ_mul]
    by_cases hb : s.base = 1
    · simp only [iterM, hb, ↓reduceIte, length_oqIter1R] at ih e4 ⊢
      link_norm
      link_omega
    · simp only [iterM, hb, ↓reduceIte, length_oqIterDR] at ih e4 ⊢
      link_norm
      link_omega

/-! ## The cap's siblings -/

/-- A cap's sibling's node, whatever its leaf below `2^58`. -/
theorem capSib_le {D p j : ℕ} (hD : D ≤ 40) (hp : p < 2 ^ 58) :
    Guest.B1.Whir.capSib D p j ≤ 2 ^ 59 := by
  have h1 : p / 2 ^ j ≤ p := Nat.div_le_self _ _
  have h2 : 2 ^ (D - j) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold Guest.B1.Whir.capSib
  split <;> omega

/-- A sibling's node: at most `450`. -/
theorem capSibP_le {D p j : ℕ} (hD : D ≤ 40) (hp : p < 2 ^ 58) (hj : j ≤ D) :
    Auto.LeanVM.Guest.B1.Whir.capSib.c0.price D p j ≤ 450 := by
  have h1 : p / 2 ^ j ≤ p := Nat.div_le_self _ _
  have h2 : 2 ^ (D - j) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ j ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ D ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hD
  have h5 : p / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [Auto.LeanVM.Guest.B1.Whir.capSib.c0.price_eq]
  bound_ops
  split <;> link_norm <;> link_omega

/-- **The cap's siblings, levels `j … j + n − 1` of `D ≤ 40`**, of any leaf below `2^58` (a
position is whatever word the memory holds): two words a level, each at a power of `g` by
squaring. -/
theorem capSibsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {D p : ℕ} (hD : D ≤ 40)
    (hp : p < 2 ^ 58) :
    ∀ (n j : ℕ), j + n ≤ D →
      Auto.LeanVM.Guest.DecodeR.capSibsR.c0.price d L cap D p n j ≤ n * (2 * cW + 93000) + 100
  | 0, j, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.capSibsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | n + 1, j, hj => by
    have ih := capSibsR_le h cap hD hp n (j + 1) (by omega)
    have c1 := capSibP_le hD hp (j := j) (by omega)
    have c2 := capSib_le (j := j) hD hp
    have p1 := cellPow_le (c := 2 * Guest.B1.Whir.capSib D p j) (k := 61) (by omega) (by omega)
    have p2 := cellPow_le (c := 2 * Guest.B1.Whir.capSib D p j + 1) (k := 61) (by omega)
      (by omega)
    have w1 := h.word (cap.limb 0 * addressOfIndex (2 * Guest.B1.Whir.capSib D p j))
    have w2 := h.word (cap.limb 0 * addressOfIndex (2 * Guest.B1.Whir.capSib D p j + 1))
    have dg := digestFromHalves_le (wordR d L (cap.limb 0 * addressOfIndex
      (2 * Guest.B1.Whir.capSib D p j)), wordR d L (cap.limb 0 * addressOfIndex
        (2 * Guest.B1.Whir.capSib D p j + 1)))
    rw [Auto.LeanVM.Guest.DecodeR.capSibsR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [show (n + 1) * (2 * cW + 93000) = n * (2 * cW + 93000) + (2 * cW + 93000) by ring]
    link_norm
    link_omega

/-! ## The openings -/

/-- The scan for the opened position `p`: `300` a position. -/
theorem find_opened_le (p : ℕ) (hp : p < 2 ^ 64) : ∀ ws : List Guest.B1.QW,
    (∀ w ∈ ws, w.1 < 2 ^ 64) →
      List.find?.c0.price (fun w : Guest.B1.QW ↦ decide (w.1 = p))
        (fun w ↦ Auto.LeanVM.Guest.B1.Whir.osOpenedAt.c0.lam0.price p w + capture 1) ws ≤
          ws.length * 300 + 60
  | [], _ => by
    rw [List.find?.c0.price_eq]
    link_norm
    link_omega
  | w :: ws, hw => by
    have ih := find_opened_le p hp ws fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    have := hw w List.mem_cons_self
    rw [List.find?.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Auto.LeanVM.Guest.B1.Whir.osOpenedAt.c0.lam0.price_eq, Nat.succ_mul]
    bound_ops
    cases decide (w.1 = p) <;> (simp only []; link_norm; link_omega)

/-- **The first path at `p`**: a scan. -/
theorem osOpenedAt_le (ws : List Guest.B1.QW) (hws : ∀ w ∈ ws, w.1 < 2 ^ 64) {p : ℕ}
    (hp : p < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Whir.osOpenedAt.c0.price ws p ≤ ws.length * 300 + 1000 := by
  have e1 := find_opened_le p hp ws hws
  rw [Auto.LeanVM.Guest.B1.Whir.osOpenedAt.c0.price_eq]
  cases ws.find? (fun w ↦ decide (w.1 = p)) <;> (simp only []; link_norm; link_omega)

/-- The first path at `p`: among `ws`, or `p` with no row and no path. -/
theorem osOpenedAt_spec {P : ℕ} (ws : List Guest.B1.QW)
    (hws : ∀ w ∈ ws, w.1 < 2 ^ 64 ∧ w.2.2.length ≤ P) {p : ℕ} (hp : p < 2 ^ 64) :
    (Guest.B1.Whir.osOpenedAt ws p).1 < 2 ^ 64 ∧ (Guest.B1.Whir.osOpenedAt ws p).2.2.length ≤ P := by
  unfold Guest.B1.Whir.osOpenedAt
  generalize hf : List.find? _ ws = r
  rcases r with _ | w
  · exact ⟨hp, Nat.zero_le _⟩
  · exact hws w (List.mem_of_find?_eq_some hf)

/-- **An opening's bound**: the cap's `cd` levels, the path's `P` digests appended. -/
def openM (cW cd P : ℕ) : ℕ := cd * (2 * cW + 93000) + 439 * P + 2500

/-- **An opened position's opening** at depth `depth ≤ 40`, the cap `cd` levels at least six
below it: within `openM`. -/
theorem openingR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {cd depth P : ℕ}
    (hdep : depth ≤ 40) (hcd : cd + 6 ≤ depth) {w : Guest.B1.QW}
    (hw : w.1 < 2 ^ 64 ∧ w.2.2.length ≤ P) :
    Auto.LeanVM.Guest.DecodeR.openingR.c0.price d L cap cd depth w ≤ openM cW cd P := by
  obtain ⟨h1, h2⟩ := hw
  have e3 : 2 ^ 6 ≤ 2 ^ (depth - cd) := Nat.pow_le_pow_right (by omega) (by omega)
  have e3' : 2 ^ (depth - cd) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : w.1 / 2 ^ (depth - cd) < 2 ^ 58 :=
    (Nat.div_le_div_left e3 (by omega)).trans_lt (by omega)
  have e1 := capSibsR_le h cap (D := cd) (p := w.1 / 2 ^ (depth - cd)) (by omega) hp cd 0
    (by omega)
  have e2 := append_le (capSibsR d L cap cd (w.1 / 2 ^ (depth - cd)) cd 0) w.2.2
  rw [Auto.LeanVM.Guest.DecodeR.openingR.c0.price_eq]
  bound_ops
  unfold openM
  have e5 : 439 * w.2.2.length ≤ 439 * P := Nat.mul_le_mul_left _ h2
  link_norm
  link_omega

/-- **The sampled queries' openings**, queries `j … j + n − 1`: each's position's word, the scan
of the opened positions, its opening. -/
theorem openingsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {cd depth P : ℕ}
    (hdep : depth ≤ 40) (hcd : cd + 6 ≤ depth) (ws : List Guest.B1.QW)
    (hws : ∀ w ∈ ws, w.1 < 2 ^ 64 ∧ w.2.2.length ≤ P) (qs : E) :
    ∀ (n j : ℕ), j + n < 2 ^ 32 →
      Auto.LeanVM.Guest.DecodeR.openingsR.c0.price d L cap cd depth ws qs n j ≤
        n * (openM cW cd P + ws.length * 300 + cW + 25000) + 100
  | 0, j, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.openingsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | n + 1, j, hj => by
    have ih := openingsR_le h cap hdep hcd ws hws qs n (j + 1) (by omega)
    have p1 := cellPow_le (c := j) (k := 32) (by omega) (by omega)
    have w1 := h.word (qs.limb 0 * addressOfIndex j)
    have hp := Core.Value.kToNat_lt ((wordR d L (qs.limb 0 * addressOfIndex j)).limb 0)
    have e1 := osOpenedAt_le ws (fun w hw ↦ (hws w hw).1) hp
    have e2 := openingR_le h cap hdep hcd (osOpenedAt_spec ws hws hp)
    rw [Auto.LeanVM.Guest.DecodeR.openingsR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

end

end LeanVM.Ram.Price.Dec
