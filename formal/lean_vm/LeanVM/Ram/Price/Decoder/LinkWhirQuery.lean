module

public import LeanVM.Ram.Price.Decoder.LinkWhirRead

/-!
# The decoder's readers within their bounds: a query

A query's witness off its frame (`oqQueryR`, `Guest/DecodeR/Whir.lean`) compiled, under
`ReadOK`: its window pointer, its row's and path's cells (`siteRun_le`), their words
(`fwList_le`), the windows' words and their exponents off the lanes (`logGTWith_le`: a scan of at
most `128` lanes), the position's bits (`winBit_le`, `bitsB_le`), the row (`rowOfWords_le`), the
path's digests. **`oqQueryR_le`**: within `oqQueryM`, linear in the words read.
-/

namespace LeanVM.Ram.Price.Whir

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Machine (Op limbs)

@[expose] public section

/-- **A site's run of `n` cells from `k`**: the range, a cell each. -/
theorem siteRun_le {a : Array ℕ} (ha : Small a) {k n : ℕ} (hk : k + n < 2 ^ 63) :
    Auto.LeanVM.Guest.DecodeR.siteRun.c0.price a k n ≤ n * 1200 + 1000 := by
  have h1 := rangeLoop_le' (n := n) (by omega) []
  have h2 := map_le (fun j ↦ siteAt a (k + j))
    (fun j ↦ Auto.LeanVM.Guest.DecodeR.siteRun.c0.lam0.price a k j + capture 2) (c := 300)
    (List.range n) fun j hj ↦ by
      have := List.mem_range.1 hj
      have := siteAt_le ha (k := k + j) (by omega)
      rw [Auto.LeanVM.Guest.DecodeR.siteRun.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega
  rw [Auto.LeanVM.Guest.DecodeR.siteRun.c0.price_eq]
  rw [List.length_range] at h2
  link_norm
  link_omega

/-! ## Logarithms off the lanes -/

/-- **The index of `w` among the first `m` lanes**: `400` a lane. -/
theorem idxBelow_le {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) {w : ℕ} (hw : w < 2 ^ 64) :
    ∀ (l : List ℕ), (∀ x ∈ l, x ∈ lanes) → ∀ (i m : ℕ), i + m < 2 ^ 64 →
      Auto.LeanVM.Guest.Fast.idxBelow.c0.price w l i m ≤ m * 400 + 200
  | [], _, i, m, _ => by
    rw [Auto.LeanVM.Guest.Fast.idxBelow.c0.price_eq]
    simp only
    link_norm
    link_omega
  | x :: l, hx, i, 0, _ => by
    rw [Auto.LeanVM.Guest.Fast.idxBelow.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | x :: l, hx, i, m + 1, him => by
    have hx0 := hl x (hx x List.mem_cons_self)
    have ih := idxBelow_le hl hw l (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)) (i + 1) m
      (by omega)
    rw [Auto.LeanVM.Guest.Fast.idxBelow.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    split <;> link_norm <;> link_omega

/-- **A word's exponent off the lanes, below `b`**: `400` a lane. -/
theorem logGTWith_le {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (x : E) {b : ℕ}
    (hb : b < 2 ^ 63) : Auto.LeanVM.Guest.Fast.logGTWith.c0.price lanes x b ≤ b * 400 + 400 := by
  have := idxBelow_le hl (w := (x.limb 0).lane.toNat) (UInt64.toNat_lt_size _) lanes
    (fun _ h ↦ h) 0 b (by omega)
  rw [Auto.LeanVM.Guest.Fast.logGTWith.c0.price_eq]
  split <;> link_norm <;> link_omega

/-! ## The position's bits -/

theorem qwNp_le {d cd : ℕ} (hd : d < 2 ^ 62) (hcd : cd < 2 ^ 62) :
    Auto.LeanVM.Guest.B1.qwNp.c0.price d cd ≤ 100 := by
  have : d - cd + 5 < 2 ^ 64 := by omega
  have : (d - cd + 5) / 6 < 2 ^ 64 := by omega
  rw [Auto.LeanVM.Guest.B1.qwNp.c0.price_eq]
  bound_ops
  link_norm
  link_omega

theorem qwNp_lt {d cd : ℕ} (hd : d < 2 ^ 62) : Guest.B1.qwNp d cd < 2 ^ 62 := by
  unfold Guest.B1.qwNp; omega

/-- A bit's window. -/
theorem qwAt_le {d cd l : ℕ} (hd : d < 2 ^ 62) (hcd : cd < 2 ^ 62) (hl : l < 2 ^ 62) :
    Auto.LeanVM.Guest.B1.qwAt.c0.price d cd l ≤ 500 := by
  have h1 := qwNp_le hd hcd
  have h2 := qwNp_lt (cd := cd) hd
  rw [Auto.LeanVM.Guest.B1.qwAt.c0.price_eq]
  bound_ops
  split
  · link_norm; link_omega
  · split <;> link_norm <;> link_omega

/-- A window's first bit and its width. -/
theorem qwWin_le {d cd i : ℕ} (hd : d < 2 ^ 62) (hcd : cd < 2 ^ 62) (hi : i < 2 ^ 58) :
    Auto.LeanVM.Guest.B1.qwWin.c0.price d cd i ≤ 1200 := by
  have h1 := qwNp_le hd hcd
  have h2 := qwNp_lt (cd := cd) hd
  rw [Auto.LeanVM.Guest.B1.qwWin.c0.price_eq]
  have : cd - 1 < 2 ^ 64 := by omega
  bound_ops
  split
  · link_norm; link_omega
  · split
    · link_norm; link_omega
    · split <;> link_norm <;> link_omega

theorem qwWin_fst_le (d cd i : ℕ) : (Guest.B1.qwWin d cd i).1 ≤ d + 1 + 6 * i := by
  unfold Guest.B1.qwWin
  split
  · simp only; omega
  · split
    · simp only; omega
    · split <;> simp only <;> omega

theorem testBit_le {m n : ℕ} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    Auto.Nat.testBit.c0.price m n ≤ 150 := by
  have : m >>> n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hm
  have : 1 &&& m >>> n < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  rw [Auto.Nat.testBit.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- **A position's bit**: its window, the window's exponent, the bit. -/
theorem winBit_le {logs : List ℕ} (hl : ∀ x ∈ logs, x < 2 ^ 64) {d cd l : ℕ} (hd : d < 2 ^ 40)
    (hcd : cd < 2 ^ 40) (hl' : l < 2 ^ 40) :
    Auto.LeanVM.Guest.Fast.winBit.c0.price logs d cd l ≤ Guest.B1.qwN d cd * 439 + 3500 := by
  have h1 := qwAt_le (cd := cd) (d := d) (l := l) (by omega) (by omega) (by omega)
  have hq := Guest.Fast.qwAt_lt_qwN d cd l
  have hqn : Guest.B1.qwN d cd < 2 ^ 40 := by unfold Guest.B1.qwN Guest.B1.qwNp; omega
  have h2 := getD_le logs (i := Guest.B1.qwAt d cd l) (by omega) 0
  have h3 := qwWin_le (cd := cd) (d := d) (i := Guest.B1.qwAt d cd l) (by omega) (by omega)
    (by omega)
  have h7 := qwWin_fst_le d cd (Guest.B1.qwAt d cd l)
  have h4 : logs.getD (Guest.B1.qwAt d cd l) 0 < 2 ^ 64 := by
    rw [List.getD_eq_getElem?_getD]
    rcases h : logs[Guest.B1.qwAt d cd l]? with _ | x
    · simp
    · exact hl x (List.mem_of_getElem? h)
  have h5 := testBit_le h4 (n := l - (Guest.B1.qwWin d cd (Guest.B1.qwAt d cd l)).1) (by omega)
  have h6 : op .truncatedSubtract l (Guest.B1.qwWin d cd (Guest.B1.qwAt d cd l)).1 ≤ 30 :=
    op_le_wide (by omega) (by omega) (by decide) (by decide) (by decide)
  rw [Auto.LeanVM.Guest.Fast.winBit.c0.price_eq]
  simp only [nth] at h2
  link_norm
  link_omega

theorem bitsB_lt : ∀ bs : List Bool, Guest.Fast.bitsB bs < 2 ^ bs.length
  | [] => by simp [Guest.Fast.bitsB]
  | b :: bs => by
    have := bitsB_lt bs
    simp only [Guest.Fast.bitsB, List.length_cons, pow_succ]
    split <;> omega

/-- **A position's number off its `n ≤ 62` bits**: `200` a bit. -/
theorem bitsB_le : ∀ bs : List Bool, bs.length ≤ 62 →
    Auto.LeanVM.Guest.Fast.bitsB.c0.price bs ≤ bs.length * 200 + 60
  | [], _ => by
    rw [Auto.LeanVM.Guest.Fast.bitsB.c0.price_eq]
    simp only
    link_norm
    link_omega
  | b :: bs, hl => by
    have ih := bitsB_le bs (by simp at hl; omega)
    have hv := bitsB_lt bs
    have : 2 ^ bs.length ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by simp at hl; omega)
    rw [Auto.LeanVM.Guest.Fast.bitsB.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, ite_self]
    have : (if b = true then 1 else 0) < 2 ^ 64 := by split <;> omega
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

theorem length_flatten_limbs : ∀ row : List E,
    (row.map fun x : E ↦ [x.limb 0, x.limb 1]).flatten.length = 2 * row.length
  | [] => rfl
  | x :: row => by
    rw [List.map_cons, List.flatten_cons, List.length_append, length_flatten_limbs row]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **A row's `K` words off its words**: the low limbs, or both. -/
theorem rowOfWords_le (s : Guest.B1.Oq) (hs : s.base < 2 ^ 64) (row : List E) :
    Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price s row ≤ row.length * 2500 + 2000 := by
  have h1 := map_le (fun x : E ↦ x.limb 0)
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam0.price x + capture 0) (c := 100) row
    fun x _ ↦ by
      rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam0.price_eq]; link_norm; link_omega
  have h2 := map_le (fun x : E ↦ [x.limb 0, x.limb 1])
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam1.price x + capture 0) (c := 200) row
    fun x _ ↦ by
      rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam1.price_eq]; link_norm; link_omega
  have h3 := flatten_le (row.map fun x : E ↦ [x.limb 0, x.limb 1])
  have hf := length_flatten_limbs row
  rw [hf, List.length_map] at h3
  rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price_eq]
  bound_ops
  split <;> link_norm <;> link_omega

/-! ## A query -/

theorem digestFromHalves_le (p : E × E) :
    Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price p ≤ 500 := by
  rw [Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price_eq]
  link_norm
  link_omega

theorem length_fwList {κ : ℕ} (d : Dict) (L : MemoryImage κ) (fo : Option K) (cs : List ℕ) :
    (fwList d L fo cs).length = cs.length := by
  rw [fwList_eq, List.length_map]

/-- **A query's bound**: `ns` path cells and `nr` row cells read, `Q` windows' words, the
position's `D` bits, the path's `P` digests. -/
def oqQueryM (cW ns nr P D Q : ℕ) : ℕ :=
  ns * (cW + 13000) + nr * (cW + 15000) + Q * (cW + 53000) + D * (439 * Q + 4700) + 1900 * P +
    cW + 20000

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **A query's witness off its frame**: within `oqQueryM`. -/
theorem oqQueryR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {lanes : List ℕ}
    (hl : ∀ x ∈ lanes, x < 2 ^ 64) (s : Guest.B1.Oq) (hs : s.base < 2 ^ 64) (cd : ℕ)
    (hD : s.pd + cd ≤ 40) (fo : Option K) {hc : ℕ} (hhc : hc < 2 ^ 16) {rowC sibC : List ℕ}
    (hr : ∀ c ∈ rowC, c < 2 ^ 16) (hsb : ∀ c ∈ sibC, c < 2 ^ 16) :
    Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.price lanes d L s cd fo hc rowC sibC ≤
      oqQueryM cW sibC.length rowC.length s.pd (s.pd + cd) (Guest.B1.qwN (s.pd + cd) cd) := by
  have hQ : Guest.B1.qwN (s.pd + cd) cd ≤ 12 := by
    unfold Guest.B1.qwN Guest.B1.qwNp; omega
  have e1 := fwR_le h fo hhc
  have e2 := fwList_le h fo sibC hsb
  have e3 := fwList_le h fo rowC hr
  have e4 := qwNp_le (d := s.pd + cd) (cd := cd) (by omega) (by omega)
  have e4' := qwNp_lt (d := s.pd + cd) (cd := cd) (by omega)
  have e5 := wordsFromR_le h (Guest.B1.qwN (s.pd + cd) cd) ((fwR d L fo hc).limb 0) (by omega)
  have e6 := map_le (fun x ↦ Guest.Fast.logGTWith lanes x 128)
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.lam1.price lanes x + capture 1) (c := 51700)
    (wordsFromR d L ((fwR d L fo hc).limb 0) (Guest.B1.qwN (s.pd + cd) cd)) fun x _ ↦ by
      have := logGTWith_le hl x (b := 128) (by omega)
      rw [Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.lam1.price_eq]
      link_norm
      link_omega
  have hlogs : ∀ x ∈ (wordsFromR d L ((fwR d L fo hc).limb 0) (Guest.B1.qwN (s.pd + cd) cd)).map
      (fun x ↦ Guest.Fast.logGTWith lanes x 128), x < 2 ^ 64 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (logGTWith_lt lanes y (by omega)).trans (by omega)
  have e7 := rangeLoop_le' (n := s.pd + cd) (by omega) []
  have e8 := map_le (Guest.Fast.winBit ((wordsFromR d L ((fwR d L fo hc).limb 0)
      (Guest.B1.qwN (s.pd + cd) cd)).map (fun x ↦ Guest.Fast.logGTWith lanes x 128)) (s.pd + cd) cd)
    (fun l ↦ Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.lam0.price cd ((wordsFromR d L
      ((fwR d L fo hc).limb 0) (Guest.B1.qwN (s.pd + cd) cd)).map
        (fun x ↦ Guest.Fast.logGTWith lanes x 128)) (s.pd + cd) l + capture 3)
    (c := 439 * Guest.B1.qwN (s.pd + cd) cd + 3600) (List.range (s.pd + cd)) fun l hl' ↦ by
      have := List.mem_range.1 hl'
      have := winBit_le hlogs (d := s.pd + cd) (cd := cd) (l := l) (by omega) (by omega)
        (by omega)
      rw [Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.lam0.price_eq]
      link_norm
      link_omega
  have e9 := bitsB_le ((List.range (s.pd + cd)).map (Guest.Fast.winBit ((wordsFromR d L
    ((fwR d L fo hc).limb 0) (Guest.B1.qwN (s.pd + cd) cd)).map
      (fun x ↦ Guest.Fast.logGTWith lanes x 128)) (s.pd + cd) cd)) (by simp; omega)
  have e10 := rowOfWords_le s hs (fwList d L fo rowC)
  have e11 := rangeLoop_le' (n := s.pd) (by omega) []
  have e12 := map_le (fun l ↦ Guest.B1.digestOfCells ((fwList d L fo sibC).toArray.getD (2 * l) 0)
      ((fwList d L fo sibC).toArray.getD (2 * l + 1) 0))
    (fun l ↦ Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.lam2.price (fwList d L fo sibC).toArray l +
      capture 1) (c := 1000) (List.range s.pd) fun l hl' ↦ by
      have := List.mem_range.1 hl'
      have := digestFromHalves_le ((fwList d L fo sibC).toArray.getD (2 * l) 0,
        (fwList d L fo sibC).toArray.getD (2 * l + 1) 0)
      rw [Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.lam2.price_eq]
      bound_ops
      link_norm
      link_omega
  rw [Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.price_eq]
  simp only [List.length_map, List.length_range, length_wordsFromR, length_fwList] at *
  have hq : Guest.B1.qwN (s.pd + cd) cd = Guest.B1.qwNp (s.pd + cd) cd + 2 := rfl
  bound_ops
  unfold oqQueryM
  generalize Guest.B1.qwN (s.pd + cd) cd = Q at *
  generalize s.pd + cd = D at *
  link_norm
  simp only [Nat.mul_add] at *
  link_omega

end

end LeanVM.Ram.Price.Whir
