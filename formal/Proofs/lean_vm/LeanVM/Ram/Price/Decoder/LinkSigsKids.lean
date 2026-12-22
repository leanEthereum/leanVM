module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Extractor.LinkKeys
public import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Decoder.LinkSplit

/-!
# Compiled prices: the coverage table's searches

A child's slots are found by binary search among the region's sorted marks
(`Guest/Fast/Search.lean`): `lowerBound` a round per halving, `countIn` two of them, `slotIn` one
and a read, `kidSlotsIn` a count and a search per slot found (**`kidSlotsIn_le`**), the marks
below `2^64`, fewer than `2^40` of them (`Marks`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.Fast
open LeanVM.Guest.Fast
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-- `lowerBound t e lo hi`, `hi - lo < 2^k`: at most `k` halvings. -/
theorem lowerBound_le (t : Array ℕ) {e : ℕ} (he : e < 2 ^ 64) (k : ℕ) : ∀ (lo hi : ℕ),
    hi - lo < 2 ^ k → hi < 2 ^ 62 → lowerBound.c0.price t e lo hi ≤ k * 347 + 76 := by
  induction k with
  | zero =>
    intro lo hi hk hh
    have := op_lt_le_word (a := lo) (b := hi) (by omega)
    rw [lowerBound.c0.price_eq]
    simp only [show ¬ lo < hi by simp at hk; omega, ↓reduceIte]
    generalize op .lessThan lo hi = x1 at *
    link_norm
    omega
  | succ k ih =>
    intro lo hi hk hh
    have := op_lt_le_word (a := lo) (b := hi) (by omega)
    have := op_lt_le_word (a := t.getD ((lo + hi) / 2) 0) he
    rw [lowerBound.c0.price_eq]
    generalize op .lessThan lo hi = x1 at *
    generalize op .lessThan (t.getD ((lo + hi) / 2) 0) e = x2 at *
    by_cases hlh : lo < hi
    · have hm1 : hi - ((lo + hi) / 2 + 1) < 2 ^ k := by rw [pow_succ] at hk; omega
      have hm2 : (lo + hi) / 2 - lo < 2 ^ k := by rw [pow_succ] at hk; omega
      have ih1 := ih ((lo + hi) / 2 + 1) hi hm1 hh
      have ih2 := ih lo ((lo + hi) / 2) hm2 (by omega)
      simp only [hlh, ↓reduceIte, show hi - ((lo + hi) / 2 + 1) < hi - lo by omega,
        show (lo + hi) / 2 - lo < hi - lo by omega]
      bound_ops
      link_norm
      rw [Nat.succ_mul]
      split <;> omega
    · simp only [hlh, ↓reduceIte]
      link_norm
      omega

theorem lowerBound_le_hi (t : Array ℕ) (e : ℕ) (n : ℕ) : ∀ lo hi, hi - lo = n → lo ≤ hi →
    LeanVM.Guest.Fast.lowerBound t e lo hi ≤ hi := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlh
    rw [LeanVM.Guest.Fast.lowerBound]
    split
    · split
      · exact ih _ (by omega) _ _ rfl (by omega)
      · exact (ih _ (by omega) _ _ rfl (by omega)).trans (by omega)
    · omega

theorem countIn_lt {tm : Array ℕ} (hs : tm.size < 2 ^ 40) (a b : ℕ) :
    LeanVM.Guest.Fast.countIn tm a b < 2 ^ 40 := by
  have := lowerBound_le_hi tm b _ 0 tm.size rfl (by omega)
  unfold LeanVM.Guest.Fast.countIn
  omega

/-- The marks: below `2^64`, fewer than `2^40`. -/
structure Marks (tm : Array ℕ) : Prop where
  small : Words tm
  size : tm.size < 2 ^ 40

variable {tm : Array ℕ}

theorem lb_le (hm : Marks tm) {e : ℕ} (he : e < 2 ^ 64) :
    lowerBound.c0.price tm e 0 tm.size ≤ 13956 :=
  lowerBound_le tm he 40 0 tm.size (by have := hm.size; omega) (by have := hm.size; omega)

/-- `countIn tm a b`: two searches. -/
theorem countIn_le (hm : Marks tm) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    countIn.c0.price tm a b ≤ 28127 := by
  have := lb_le hm ha
  have := lb_le hm hb
  have := lowerBound_le_hi tm a _ 0 tm.size rfl (by omega)
  have := lowerBound_le_hi tm b _ 0 tm.size rfl (by omega)
  have := hm.size
  rw [countIn.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- `slotIn tm ts e`: a search, a read. -/
theorem slotIn_le (hm : Marks tm) (ts : Array ℕ) {e : ℕ} (he : e < 2 ^ 64) :
    slotIn.c0.price tm ts e ≤ 14210 := by
  have := lb_le hm he
  have := hm.small (LeanVM.Guest.Fast.lowerBound tm e 0 tm.size)
  rw [slotIn.c0.price_eq]
  bound_ops
  link_norm
  split <;> omega

@[simp] theorem length_kidSlotsIn (tm ts : Array ℕ) (a b : ℕ) :
    (LeanVM.Guest.Fast.kidSlotsIn tm ts a b).length = LeanVM.Guest.Fast.countIn tm a b := by
  unfold LeanVM.Guest.Fast.kidSlotsIn LeanVM.Guest.Fast.slotsIn
  split <;> simp_all

/-- **A child's slots**: two counts, then a search per slot found. -/
theorem kidSlotsIn_le (hm : Marks tm) (ts : Array ℕ) {a b : ℕ} (ha : a < 2 ^ 62)
    (hb : b < 2 ^ 64) : kidSlotsIn.c0.price tm ts a b ≤
      (LeanVM.Guest.Fast.kidSlotsIn tm ts a b).length * 15059 + 85042 := by
  have hn := countIn_lt hm.size a b
  have hn1 := countIn_lt hm.size a (a + 1)
  have := countIn_le hm (a := a) (b := b) (by omega) hb
  have := countIn_le hm (a := a) (b := a + 1) (by omega) (by omega)
  have h1 : ∀ f : ℕ → ℕ, ∀ n, n < 2 ^ 40 → List.map.c0.price f
      (fun i ↦ slotsIn.c0.lam0.price tm ts a i + capture 3) (List.range n) ≤
        n * (13995 + Ext.step) + (case + body) := fun f n hn ↦ by
    simpa using Sharp.map_le f (fun i ↦ slotsIn.c0.lam0.price tm ts a i + capture 3) (c := 13995)
      (List.range n) fun i hi ↦ by
        have := List.mem_range.1 hi
        have := lb_le hm (e := a) (by omega)
        have := lowerBound_le_hi tm a _ 0 tm.size rfl (by omega)
        have := hm.size
        rw [slotsIn.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  have h2 : ∀ f : ℕ → ℕ, ∀ n, n < 2 ^ 40 → List.map.c0.price f
      (fun j ↦ kidSlotsIn.c0.lam0.price tm ts a j + capture 3) (List.range n) ≤
        n * (14181 + Ext.step) + (case + body) := fun f n hn ↦ by
    simpa using Sharp.map_le f (fun j ↦ kidSlotsIn.c0.lam0.price tm ts a j + capture 3)
      (c := 14181) (List.range n) fun j hj ↦ by
        have := List.mem_range.1 hj
        have := slotIn_le hm ts (e := a + j) (by omega)
        rw [kidSlotsIn.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  have := h1 (fun i ↦ ts.getD (LeanVM.Guest.Fast.lowerBound tm a 0 tm.size + i) 0) _ hn1
  have := h2 (fun j ↦ LeanVM.Guest.Fast.slotIn tm ts (a + j)) _ hn
  have := Sharp.rangeLoop_le (n := LeanVM.Guest.Fast.countIn tm a b) (by omega) []
  have := Sharp.rangeLoop_le (n := LeanVM.Guest.Fast.countIn tm a (a + 1)) (by omega) []
  rw [kidSlotsIn.c0.price_eq, length_kidSlotsIn]
  bound_ops
  split
  · rename_i heq
    rw [slotsIn.c0.price_eq]
    link_norm
    rw [heq] at *
    omega
  · link_norm
    omega

end

end LeanVM.Ram.Price.Dec

/-!
# Compiled prices: a child's statement and claims

A table's claim (`claimAtR`, `Guest/DecodeR/Main.lean`) is `5` words read (`claimFromR_le`), a
leanPCS statement (`pcsAtR`) `3` words read and `40` bytes (`pcsAt_le`, `pcsList_le`); a child's
statement (`kidStmtR`) its slots found by search (`kidSlotsIn`), a claim per slot read as a key
and a message (`claimParse`) or a leanPCS statement, its DA digest, its deferred claim:
**`kidStmt_le`**, `kidClaim` a claim, `kidPcs` a leanPCS statement.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-! ## A table's claims -/

/-- **A claim's five cells from the cell at `x`**, read. -/
theorem claimFromR_le {L : MemoryImage κ} {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (x : K) :
    claimFromR.c0.price d L x ≤ 5 * cW + 2000 := by
  have := h.word x
  have := h.word (x * Parameters.g)
  have := h.word (x * Parameters.g * Parameters.g)
  have := h.word (x * Parameters.g * Parameters.g * Parameters.g)
  have := h.word (x * Parameters.g * Parameters.g * Parameters.g * Parameters.g)
  rw [claimFromR.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- **A table's claim**: its five cells, at slot `s < 2^40`, read. -/
theorem claimAt_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (a : K) {s : ℕ} (hs : s < 2 ^ 40) :
    claimAtR.c0.price d L a s ≤ 60000 := by
  have := cellPow_le (c := 5 * s) (k := 43) (by omega) (by omega)
  have := claimFromR_le (h L) (a * addressOfIndex (5 * s))
  rw [claimAtR.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- The claims of the slots `ss`, each below `2^40`. -/
theorem claims_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (∀ s ∈ ss, s < 2 ^ 40) → claimsR.c0.price d L a ss ≤ ss.length * 63200 + 54
  | [], _ => by rw [claimsR.c0.price_eq]; link_norm; omega
  | s :: ss, hs => by
    have ih := claims_le h L a ss fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    have := claimAt_le h L a (hs s List.mem_cons_self)
    rw [claimsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    rw [Nat.mul_succ]
    omega

/-! ## The leanPCS table's statements -/

/-- **A leanPCS statement's price**, but its three words: its cells' address, their bytes built
once, the first `40` taken. -/
abbrev pcsAtM : ℕ := 135000

/-- **A child's leanPCS statement**: its slot found, its statement read. -/
abbrev kidPcs : ℕ := pcsAtM + 19000

/-- A leanPCS statement off at most three cells: their bytes as an array, its first `40`. -/
theorem pcsOfCells_le (cells : List E) (hl : cells.length ≤ 3) :
    LeanVM.Ram.Auto.LeanVM.Ram.Decoder.pcsOfCells.c0.price cells ≤ 104500 := by
  have hm := Sharp.map_le (fun c : E ↦ (c.limb 0).toBytes ++ (c.limb 1).toBytes)
    (fun x ↦ LeanVM.Ram.Auto.LeanVM.Ram.Decoder.pcsOfCells.c0.lam0.price x + capture 0) (c := 17000)
    cells fun x _ ↦ by
      have hk : (x.limb 0).toBytes.length = 8 := by
        simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
      have ha := Closed.append_le (x.limb 0).toBytes (x.limb 1).toBytes
      have := wordBytes_price_le (x.limb 0).lane
      have := wordBytes_price_le (x.limb 1).lane
      rw [hk] at ha
      rw [LeanVM.Ram.Auto.LeanVM.Ram.Decoder.pcsOfCells.c0.lam0.price_eq]
      link_norm
      omega
  have hf := Ext.flatten_le (cells.map fun c ↦ (c.limb 0).toBytes ++ (c.limb 1).toBytes)
  rw [← List.flatMap_def, length_flat_cells] at hf
  have hv := vec40Of_le (cells.flatMap fun c ↦ (c.limb 0).toBytes ++ (c.limb 1).toBytes).toArray
    (e := 40) (a := 0) (b := 0) (by norm_num) (by norm_num)
  rw [LeanVM.Ram.Auto.LeanVM.Ram.Decoder.pcsOfCells.c0.price_eq, length_flat_cells]
  simp only [List.length_map] at hm hf
  link_norm
  omega

/-- **A leanPCS table's statement** at slot `s < 2^40`: its three words read, its `40` bytes. -/
theorem pcsAt_le {cW cL : ℕ} {L : MemoryImage κ} (h : ReadOK d L dl₀ pdl₀ cW cL) (a : K) {s : ℕ}
    (hs : s < 2 ^ 40) : pcsAtR.c0.price d L a s ≤ 3 * cW + pcsAtM := by
  have e3 : LeanVM.Guest.B1.Digest.pcsCells = 3 := rfl
  have := cellPow_le (c := 3 * s) (k := 42) (by omega) (by omega)
  have := wordsFromR_le h 3 (a * addressOfIndex (3 * s)) (by omega)
  have := pcsOfCells_le (wordsFromR d L (a * addressOfIndex (3 * s)) 3)
    (le_of_eq (length_wordsFromR d L _ 3))
  rw [pcsAtR.c0.price_eq]
  simp only [e3]
  unfold pcsAtM
  bound_ops
  link_norm
  omega

/-- The statements of the slots `ss`, each below `2^40`. -/
theorem pcsList_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (∀ s ∈ ss, s < 2 ^ 40) →
      pcsListR.c0.price d L a ss ≤ ss.length * (pcsAtM + 3600) + 54
  | [], _ => by rw [pcsListR.c0.price_eq]; link_norm; omega
  | s :: ss, hs => by
    have ih := pcsList_le h L a ss fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    have := pcsAt_le (h L) a (hs s List.mem_cons_self)
    rw [pcsListR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    rw [Nat.succ_mul]
    omega

/-! ## Powers in `E`, lists -/

/-- `x ^ n` in `E` by squaring, `n < 2^k`: at most `k` rounds. -/
theorem powSqE_le (a : E) : ∀ (k n : ℕ), n < 2 ^ k → k ≤ 64 →
    LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price a n ≤ k * 4900 + 130
  | 0, n, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have ih := powSqE_le (a * a) k (n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      have : n % 2 < 2 := Nat.mod_lt _ (by omega)
      bound_ops
      link_norm
      split <;> omega

/-- A child's fixed claim or a deferred claim, off `24` words (`bytecodeVars = 23`). -/
theorem fixedOfCells_le (cs : List E) :
    LeanVM.Ram.Auto.LeanVM.Guest.B1.Main.fixedOfCells.c0.price cs ≤ 11100 := by
  have e23 : LeanVM.Guest.B1.Main.bytecodeVars = 23 := rfl
  have := Closed.take_le LeanVM.Guest.B1.Main.bytecodeVars cs (by omega)
  have := Closed.getD_le cs (i := LeanVM.Guest.B1.Main.bytecodeVars) (by omega) 0
  rw [LeanVM.Ram.Auto.LeanVM.Guest.B1.Main.fixedOfCells.c0.price_eq]
  rw [e23] at *
  link_norm
  omega

/-- Slot `k < 2^34`'s DA digest: two words read. -/
theorem daDigest_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (p : E) {k : ℕ}
    (hk : k < 2 ^ 34) : daDigestR.c0.price d L p k ≤ 51700 := by
  have := cellPow_le (c := 2 * k) (k := 36) (by omega) (by omega)
  have := cellPow_le (c := 2 * k + 1) (k := 36) (by omega) (by omega)
  have := (h L).word (p.limb 0 * addressOfIndex (2 * k))
  have := (h L).word (p.limb 0 * addressOfIndex (2 * k + 1))
  have := digestOfCells_le (wordR d L (p.limb 0 * addressOfIndex (2 * k)))
    (wordR d L (p.limb 0 * addressOfIndex (2 * k + 1)))
  rw [daDigestR.c0.price_eq]
  bound_ops
  link_norm
  omega

@[simp] theorem length_claimsR {κ : ℕ} (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (claimsR d L a ss).length = ss.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (length_claimsR L a ss)

@[simp] theorem length_pcsListR {κ : ℕ} (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (pcsListR d L a ss).length = ss.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (length_pcsListR L a ss)

/-! ## A child -/

/-- **A child's claim**: its slot found, its five cells read, read as a key and a message. -/
abbrev kidClaim : ℕ := 78300 + claimParse + 1000

/-- A region's tables: its marks (`Marks`), its slots below `2^40`. -/
structure Region (r : Array ℕ × Array ℕ) : Prop where
  marks : Marks r.1
  slots : ∀ i, r.2.getD i 0 < 2 ^ 40

theorem slotIn_lt {r : Array ℕ × Array ℕ} (hr : Region r) (e : ℕ) :
    LeanVM.Guest.Fast.slotIn r.1 r.2 e < 2 ^ 40 := by
  unfold LeanVM.Guest.Fast.slotIn
  dsimp only
  split
  · exact hr.slots _
  · omega

theorem mem_kidSlotsIn_lt {r : Array ℕ × Array ℕ} (hr : Region r) {a b s : ℕ}
    (hs : s ∈ LeanVM.Guest.Fast.kidSlotsIn r.1 r.2 a b) : s < 2 ^ 40 := by
  unfold LeanVM.Guest.Fast.kidSlotsIn LeanVM.Guest.Fast.slotsIn at hs
  split at hs
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact hr.slots _
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
    exact slotIn_lt hr _

/-- **Child `c < 2^34`'s statement**: its slots by search, a claim or leanPCS statement per slot,
its DA digest, its deferred claim. -/
theorem kidStmt_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {tx ts tp : Array ℕ × Array ℕ} (hx : Region tx) (hs : Region ts)
    (hp : Region tp) {c : ℕ} (hc : c < 2 ^ 34) :
    kidStmtR.c0.price T d L dl₀ pdl₀ tx ts tp c ≤
      (kidStmtR T d L dl₀ tx ts tp c).claims.xmss.length * kidClaim +
        (kidStmtR T d L dl₀ tx ts tp c).claims.sphincs.length * kidClaim +
        (kidStmtR T d L dl₀ tx ts tp c).claims.pcs.length * kidPcs + 640000 +
        2 * Dl := by
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 1086 + 1400 := fun k hk ↦ mw_le (h L) hT.main hk
  have hgl : ∀ x, gLogRC.price d dl₀ pdl₀ x ≤ 306 + Dl + 250 := gLogR_le (h L)
  have := cellPow_le (c := c) (k := 34) (by omega) (by omega)
  have := cellPow_le (c := c + 1) (k := 35) (by omega) (by omega)
  have := cellPow_le (c := 24 * c) (k := 39) (by omega) (by omega)
  have := (h L).word ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex c)
  have := (h L).word ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex (c + 1))
  have := daDigest_le h L (mw T d L (val% «main» "da_digests")) hc
  have := wordsFromR_le (h L) 24 ((mw T d L (val% «main» "child_carried")).limb 0 * addressOfIndex (24 * c)) (by omega)
  have := deferOfCells_le (wordsFromR d L ((mw T d L (val% «main» "child_carried")).limb 0 * addressOfIndex (24 * c)) 24)
  have ha := gLogR_lt d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex c))
  have hb := gLogR_lt d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex (c + 1)))
  rw [kidStmtR.c0.price_eq]
  bound_by [hmw, hgl]
  simp only [kidStmtR, List.length_map, length_claimsR, length_pcsListR]
  generalize gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex c)) = a at *
  generalize gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "written")).limb 0 * addressOfIndex (c + 1))) = b at *
  have hn := countIn_lt hx.marks.size a b
  have := countIn_le hx.marks (a := a) (b := b) (by omega) (by omega)
  have := kidSlotsIn_le hx.marks tx.2 (a := a) (b := b) (by omega) (by omega)
  have := kidSlotsIn_le hs.marks ts.2 (a := a + LeanVM.Guest.Fast.countIn tx.1 a b) (b := b)
    (by omega) (by omega)
  have := countIn_lt hs.marks.size (a + LeanVM.Guest.Fast.countIn tx.1 a b) b
  have := countIn_le hs.marks (a := a + LeanVM.Guest.Fast.countIn tx.1 a b) (b := b)
    (by omega) (by omega)
  have := kidSlotsIn_le hp.marks tp.2 (a := a + LeanVM.Guest.Fast.countIn tx.1 a b +
    LeanVM.Guest.Fast.countIn ts.1 (a + LeanVM.Guest.Fast.countIn tx.1 a b) b) (b := b)
    (by omega) (by omega)
  have := pcsList_le h L ((mw T d L (val% «main» "pc_table")).limb 0)
    (LeanVM.Guest.Fast.kidSlotsIn tp.1 tp.2 (a + LeanVM.Guest.Fast.countIn tx.1 a b +
      LeanVM.Guest.Fast.countIn ts.1 (a + LeanVM.Guest.Fast.countIn tx.1 a b) b) b)
    fun s hs' ↦ mem_kidSlotsIn_lt hp hs'
  have := claims_le h L ((mw T d L (val% «main» "lx_table")).limb 0)
    (LeanVM.Guest.Fast.kidSlotsIn tx.1 tx.2 a b) fun s hs' ↦ mem_kidSlotsIn_lt hx hs'
  have := claims_le h L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
    (LeanVM.Guest.Fast.kidSlotsIn ts.1 ts.2 (a + LeanVM.Guest.Fast.countIn tx.1 a b) b)
    fun s hs' ↦ mem_kidSlotsIn_lt hs hs'
  have := map_le Node.LeanXmssClaim.ofClaim (fun x ↦ decStmtRC.lam0.price x + capture 0)
    (c := claimParse + 100) (claimsR d L ((mw T d L (val% «main» "lx_table")).limb 0)
      (LeanVM.Guest.Fast.kidSlotsIn tx.1 tx.2 a b)) fun x _ ↦ by
    have := xmssOfClaimR_le x
    rw [decStmtRC.lam0.price_eq]
    link_norm
    omega
  have := map_le Node.LeanSphincsClaim.ofClaim (fun x ↦ decStmtRC.lam1.price x + capture 0)
    (c := claimParse + 100) (claimsR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0)
      (LeanVM.Guest.Fast.kidSlotsIn ts.1 ts.2 (a + LeanVM.Guest.Fast.countIn tx.1 a b) b))
    fun x _ ↦ by
    have := sphincsOfClaimR_le x
    rw [decStmtRC.lam1.price_eq]
    link_norm
    omega
  simp only [length_claimsR, loop_eq] at *
  unfold kidClaim claimParse kidPcs pcsAtM at *
  bound_ops
  link_norm
  omega

/-- Child `c < 2^34`'s `verify_sub` call's words. -/
theorem subArgs_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {c : ℕ} (hc : c < 2 ^ 34) : subArgsR.c0.price T d L c ≤ 640800 := by
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 1086 + 1400 := fun k hk ↦ mw_le (h L) hT.main hk
  have := cellPow_le (c := 2 * c) (k := 36) (by omega) (by omega)
  have := cellPow_le (c := 2 * c + 1) (k := 36) (by omega) (by omega)
  have := powSqE_le gen 39 (24 * c) (by omega) (by omega)
  have := (h L).word ((mw T d L (val% «main» "child_pi")).limb 0 * addressOfIndex (2 * c))
  have := (h L).word ((mw T d L (val% «main» "child_pi")).limb 0 * addressOfIndex (2 * c + 1))
  rw [subArgsR.c0.price_eq]
  bound_by [hmw]
  bound_ops
  link_norm
  omega

/-- **Child `c < 2^34`**: its statement, its fixed claim, its proof the bytes of its walk. -/
theorem decKid_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {tx ts tp : Array ℕ × Array ℕ} (hx : Region tx) (hs : Region ts)
    (hp : Region tp) (o : List UInt8) {c : ℕ} (hc : c < 2 ^ 34) :
    decKidRC.price T d L dl₀ pdl₀ tx ts tp o c ≤
      (kidStmtR T d L dl₀ tx ts tp c).claims.xmss.length * kidClaim +
        (kidStmtR T d L dl₀ tx ts tp c).claims.sphincs.length * kidClaim +
        (kidStmtR T d L dl₀ tx ts tp c).claims.pcs.length * kidPcs + 1090000 +
        2 * Dl := by
  have := kidStmt_le h hT L hx hs hp (pdl₀ := pdl₀) hc
  have := mw_le (h L) hT.main (k := (val% «main» "child_fresh")) (by omega)
  have := cellPow_le (c := 24 * c) (k := 39) (by omega) (by omega)
  have := wordsFromR_le (h L) 24 ((mw T d L (val% «main» "child_fresh")).limb 0 * addressOfIndex (24 * c)) (by omega)
  have := fixedOfCells_le (wordsFromR d L ((mw T d L (val% «main» "child_fresh")).limb 0 * addressOfIndex (24 * c)) 24)
  rw [decKidRC.price_eq]
  bound_ops
  link_norm
  omega

/-- The children's claims: each child's leanXMSS and leanSPHINCS claims. -/
def kidClaims (ks : List Node.Child) : ℕ :=
  (ks.map fun k ↦ k.statement.claims.xmss.length + k.statement.claims.sphincs.length).sum

/-- The children's leanPCS statements. -/
def kidPcsClaims (ks : List Node.Child) : ℕ := (ks.map fun k ↦ k.statement.claims.pcs.length).sum

/-- **The children of the walks `outs`, the first one child `c`**: `kidClaim` a claim,
`kidPcs` a leanPCS statement, and each child's own. -/
theorem kids_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {tx ts tp : Array ℕ × Array ℕ} (hx : Region tx) (hs : Region ts)
    (hp : Region tp) :
    ∀ (outs : List (List UInt8)) (c : ℕ), c + outs.length ≤ 2 ^ 34 →
      kidsR.c0.price T d L dl₀ pdl₀ tx ts tp outs c ≤
        kidClaims (kidsR T d L dl₀ tx ts tp outs c) * kidClaim +
          kidPcsClaims (kidsR T d L dl₀ tx ts tp outs c) * kidPcs +
          outs.length * (1090500 + 2 * Dl) + 76
  | [], c, _ => by
    rw [kidsR.c0.price_eq]
    simp only [List.length_nil]
    link_norm
    omega
  | o :: outs, c, hc => by
    simp only [List.length_cons] at hc
    have ih := kids_le h hT L hx hs hp outs (c + 1) (by omega)
    have := decKid_le h hT L hx hs hp o (c := c) (pdl₀ := pdl₀) (by omega)
    rw [kidsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    simp only [kidsR, kidClaims, kidPcsClaims, List.map_cons, List.sum_cons, decKidR] at *
    rw [Nat.succ_mul]
    generalize outs.length * (1090500 + 2 * Dl) = Y at *
    unfold kidClaim claimParse kidPcs pcsAtM at *
    bound_ops
    link_norm
    omega

end

end LeanVM.Ram.Price.Dec

