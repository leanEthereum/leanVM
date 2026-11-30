module

public import LeanVM.Ram.Price.Decoder.LinkWhirQuery

/-!
# The decoder's readers within their bounds: a loop's queries and the openings

Under `ReadOK`: a loop's query (`loopQueryR_le`, within `loopQM`), the loop's iterations
(`oqItersR_le`, a frame's lookup and at most two queries each), the cap's siblings off the memory
(`capSibsR_le`, two words a level), the queries' openings (`openingsR_le`, within `openM` each).
With them the facts the bounds read off the values: a query's position is below `2^(pd + cd)` and
its path has `pd` digests (`oqQueryR_fst_lt`, `oqQueryR_path`).
-/

namespace LeanVM.Ram.Price.Whir

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Machine (Op limbs)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## A query's values -/

theorem oqQueryR_fst_lt (lanes : List ℕ) (d : Dict) (L : MemoryImage κ) (s : Guest.B1.Oq)
    (cd : ℕ) (fo : Option K) (hc : ℕ) (rowC sibC : List ℕ) :
    (oqQueryR lanes d L s cd fo hc rowC sibC).1 < 2 ^ (s.pd + cd) := by
  have := bitsB_lt ((List.range (s.pd + cd)).map (Guest.Fast.winBit
    ((wordsFromR d L ((fwR d L fo hc).limb 0) (Guest.B1.qwN (s.pd + cd) cd)).map
      (Guest.Fast.logGTWith lanes · 128)) (s.pd + cd) cd))
  simpa [oqQueryR, Guest.Fast.winPosAt] using this

theorem oqQueryR_path (lanes : List ℕ) (d : Dict) (L : MemoryImage κ) (s : Guest.B1.Oq)
    (cd : ℕ) (fo : Option K) (hc : ℕ) (rowC sibC : List ℕ) :
    (oqQueryR lanes d L s cd fo hc rowC sibC).2.2.length = s.pd := by
  simp [oqQueryR]

theorem length_siteRun (a : Array ℕ) (k n : ℕ) : (siteRun a k n).length = n := by
  simp [siteRun]

theorem siteRun_lt (a : Array ℕ) (k n : ℕ) : ∀ c ∈ siteRun a k n, c < 2 ^ 16 := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact siteAt_lt a _

/-! ## A loop's query -/

/-- **A loop's query's bound**: its cells' runs, the query. -/
def loopQM (cW : ℕ) (s : Guest.B1.Oq) (cd : ℕ) : ℕ :=
  oqQueryM cW (2 * s.pd) s.I s.pd (s.pd + cd) (Guest.B1.qwN (s.pd + cd) cd) +
    1200 * (s.I + 2 * s.pd) + 5000

/-- **A loop's query `q` of shape `sh`**: within `loopQM`. -/
theorem loopQueryR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (s : Guest.B1.Oq) (hs : s.base < 2 ^ 64)
    (hf : s.folds ≤ 6) {sh cd q : ℕ} (hsh : sh < 2 ^ 20) (hq : q < 2) (hD : s.pd + cd ≤ 40)
    (fl : Option K) :
    Auto.LeanVM.Guest.DecodeR.loopQueryR.c0.price T lanes d L s sh cd q fl ≤ loopQM cW s cd := by
  have hI : s.I ≤ 64 := by
    unfold Guest.B1.Oq.I
    exact (Nat.pow_le_pow_right (by omega) hf).trans (by norm_num)
  have e1 := siteAt_le hT.oqLoopHeads (k := sh * 2 + q) (by omega)
  have e2 := siteRun_le hT.oqLoopRows (k := (sh * 2 + q) * Guest.Sites.oqRowMax) (n := s.I)
    (by unfold Guest.Sites.oqRowMax; omega)
  have e3 := siteRun_le hT.oqLoopSibs (k := (sh * 2 + q) * Guest.Sites.oqSibMax) (n := 2 * s.pd)
    (by unfold Guest.Sites.oqSibMax; omega)
  have e4 := oqQueryR_le h hl s hs cd hD fl (siteAt_lt T.oqLoopHeads (sh * 2 + q))
    (siteRun_lt T.oqLoopRows ((sh * 2 + q) * Guest.Sites.oqRowMax) s.I)
    (siteRun_lt T.oqLoopSibs ((sh * 2 + q) * Guest.Sites.oqSibMax) (2 * s.pd))
  have e5 := op_shl_one_le_word (k := s.folds) (by omega)
  rw [length_siteRun, length_siteRun] at e4
  rw [Auto.LeanVM.Guest.DecodeR.loopQueryR.c0.price_eq]
  simp only [Guest.Sites.oqRowMax, Guest.Sites.oqSibMax] at *
  bound_ops
  unfold loopQM
  link_norm
  link_omega

/-! ## A loop's iterations -/

/-- **The loop's `n` iterations**: the frame's lookup, at most two queries each. -/
theorem oqItersR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (c : Guest.Fast.OsCall) (s : Guest.B1.Oq)
    (hs : s.base < 2 ^ 64) (hf : s.folds ≤ 6) (hsh : c.sh < 2 ^ 20) (hD : s.pd + c.cd ≤ 40)
    {la : List E} (hla : la.length = 9) :
    ∀ (n : ℕ) (x : E), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price T lanes d L c s la n x ≤
        n * (2 * loopQM cW s c.cd + 40000) + 100
  | 0, x, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | n + 1, x, hn => by
    have ih := oqItersR_le h hT hl c s hs hf hsh hD hla n (x * Protocol.Verifier.gen) (by omega)
    have e1 := frR_le h c.loop (args := x :: la) (rets := []) (by simp [hla])
    have e2 := loopQueryR_le h hT hl s hs hf (sh := c.sh) (cd := c.cd) (q := 0) hsh (by omega) hD
      (frR d c.loop (x :: la) [])
    have e3 := loopQueryR_le h hT hl s hs hf (sh := c.sh) (cd := c.cd) (q := 1) hsh (by omega) hD
      (frR d c.loop (x :: la) [])
    simp only [List.length_cons, List.length_nil, hla] at e1
    rw [Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    have e4 := append_le (oqItersR T lanes d L c s la n (x * Protocol.Verifier.gen))
      (if s.base = 1 then [loopQueryR T lanes d L s c.sh c.cd 0 (frR d c.loop (x :: la) []),
        loopQueryR T lanes d L s c.sh c.cd 1 (frR d c.loop (x :: la) [])]
      else [loopQueryR T lanes d L s c.sh c.cd 0 (frR d c.loop (x :: la) [])])
    rw [Nat.succ_mul]
    split at e4 <;> simp only [List.length_cons, List.length_nil] at e4 <;> split <;>
      link_norm <;> link_omega

/-! ## The cap's siblings -/

theorem div_lt_pow {p D j : ℕ} (hp : p < 2 ^ D) (hj : j ≤ D) : p / 2 ^ j < 2 ^ (D - j) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← pow_add, Nat.sub_add_cancel hj]
  exact hp

theorem capSib_le {D p j : ℕ} (hp : p < 2 ^ D) (hj : j ≤ D) :
    Guest.B1.Whir.capSib D p j ≤ 2 ^ (D + 1) := by
  have h1 := div_lt_pow hp hj
  have h2 : 2 ^ (D - j) ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
  unfold Guest.B1.Whir.capSib
  split <;> omega

/-- A sibling's node: at most `450`. -/
theorem capSibP_le {D p j : ℕ} (hD : D ≤ 40) (hp : p < 2 ^ D) (hj : j ≤ D) :
    Auto.LeanVM.Guest.B1.Whir.capSib.c0.price D p j ≤ 450 := by
  have h1 := div_lt_pow hp hj
  have h2 : 2 ^ (D - j) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ j ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ D ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hD
  have h5 : p / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [Auto.LeanVM.Guest.B1.Whir.capSib.c0.price_eq]
  bound_ops
  split <;> link_norm <;> link_omega

/-- **The cap's siblings, levels `j … j + n − 1` of `D ≤ 40`**: two words a level. -/
theorem capSibsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {D p : ℕ} (hD : D ≤ 40)
    (hp : p < 2 ^ D) :
    ∀ (n j : ℕ), j + n ≤ D →
      Auto.LeanVM.Guest.DecodeR.capSibsR.c0.price d L cap D p n j ≤
        n * (2 * cW + 1400 * D + 8000) + 100
  | 0, j, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.capSibsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | n + 1, j, hj => by
    have ih := capSibsR_le h cap hD hp n (j + 1) (by omega)
    have c1 := capSibP_le hD hp (j := j) (by omega)
    have c2 := capSib_le hp (j := j) (by omega)
    have c3 : 2 ^ (D + 1) ≤ 2 ^ 41 := Nat.pow_le_pow_right (by omega) (by omega)
    have p1 := powSq_le g (n := 2 * Guest.B1.Whir.capSib D p j) (k := D + 3)
      (by rw [pow_add, pow_succ] at *; omega) (by omega)
    have p2 := powSq_le g (n := 2 * Guest.B1.Whir.capSib D p j + 1) (k := D + 3)
      (by rw [pow_add, pow_succ] at *; omega) (by omega)
    have w1 := h.word (cap.limb 0 * addressOfIndex (2 * Guest.B1.Whir.capSib D p j))
    have w2 := h.word (cap.limb 0 * addressOfIndex (2 * Guest.B1.Whir.capSib D p j + 1))
    have dg := digestFromHalves_le (wordR d L (cap.limb 0 * addressOfIndex
      (2 * Guest.B1.Whir.capSib D p j)), wordR d L (cap.limb 0 * addressOfIndex
        (2 * Guest.B1.Whir.capSib D p j + 1)))
    rw [Auto.LeanVM.Guest.DecodeR.capSibsR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [show (n + 1) * (2 * cW + 1400 * D + 8000) =
      n * (2 * cW + 1400 * D + 8000) + (2 * cW + 1400 * D + 8000) by ring]
    link_norm
    link_omega

/-! ## The openings -/

/-- **An opening's bound**: the cap's `cd` levels, the path's `P` digests appended. -/
def openM (cW cd P : ℕ) : ℕ := cd * (2 * cW + 1400 * cd + 8000) + 439 * P + 2500

/-- **The queries' openings** at depth `depth ≤ 40`, cap depth `cd`: within `openM` each. -/
theorem openingsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) {cd depth P : ℕ}
    (hdep : depth ≤ 40) (hcd : cd ≤ depth) :
    ∀ ws : List Guest.B1.QW, (∀ w ∈ ws, w.1 < 2 ^ depth ∧ w.2.2.length ≤ P) →
      Auto.LeanVM.Guest.DecodeR.openingsR.c0.price d L cap cd depth ws ≤
        ws.length * openM cW cd P + 100
  | [], _ => by
    rw [Auto.LeanVM.Guest.DecodeR.openingsR.c0.price_eq]
    simp only
    link_norm
    link_omega
  | w :: ws, hw => by
    have ih := openingsR_le h cap hdep hcd ws fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)
    obtain ⟨h1, h2⟩ := hw w List.mem_cons_self
    have hp : w.1 / 2 ^ (depth - cd) < 2 ^ cd := by
      have := div_lt_pow h1 (j := depth - cd) (by omega)
      rwa [show depth - (depth - cd) = cd by omega] at this
    have e1 := capSibsR_le h cap (D := cd) (p := w.1 / 2 ^ (depth - cd)) (by omega) hp cd 0
      (by omega)
    have e2 := append_le (capSibsR d L cap cd (w.1 / 2 ^ (depth - cd)) cd 0) w.2.2
    have e3 : 2 ^ (depth - cd) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : 2 ^ depth ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hdep
    rw [Auto.LeanVM.Guest.DecodeR.openingsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    unfold openM at ih ⊢
    rw [show (ws.length + 1) * (cd * (2 * cW + 1400 * cd + 8000) + 439 * P + 2500) =
      ws.length * (cd * (2 * cW + 1400 * cd + 8000) + 439 * P + 2500) +
        (cd * (2 * cW + 1400 * cd + 8000) + 439 * P + 2500) by ring]
    have e5 : 439 * w.2.2.length ≤ 439 * P := Nat.mul_le_mul_left _ h2
    link_norm
    link_omega

end

end LeanVM.Ram.Price.Whir
