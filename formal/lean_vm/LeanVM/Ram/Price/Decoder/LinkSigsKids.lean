module

public import LeanVM.Ram.Price.Decoder.LinkSigsSearch
public import LeanVM.Ram.Price.Decoder.LinkSigsCells

/-!
# Compiled prices: a child's statement and claims

A table's claim (`xmssAtR`, `sphincsAtR`, `Guest/DecodeR/Main.lean`) is `4` words read; a child's
statement (`kidStmtR`) its slots found by search (`kidSlotsIn`) and a claim per slot, its DA
digest, its deferred claim: **`kidStmt_le`**, linear in its claims.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Cost (PrimitiveOperation)

@[expose] public section

/-! ## Primitives on more limbs -/

theorem limbs_le_of_lt {n L : ℕ} (hL : 1 ≤ L) (h : n < 2 ^ (64 * L)) : LeanVM.Machine.limbs n ≤ L :=
  (LeanVM.Cost.limbs_le_iff hL).2 h

/-- `2^128` times a cell's number: six limb products. -/
theorem op_mul_cell_le {b : ℕ} (hb : b < 2 ^ 128) : op .multiply (2 ^ 128) b ≤ 24 := by
  have h1 := limbs_le_of_lt (n := 2 ^ 128) (L := 3) (by omega) (by norm_num)
  have h2 := limbs_le_of_lt (n := b) (L := 2) (by omega) (by simpa using hb)
  have h3 := limbs_le_of_lt (n := 2 ^ 128 * b) (L := 5) (by omega) (by
    have : 2 ^ 128 * b < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    omega)
  have := Nat.mul_le_mul h1 h2
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]
  omega

theorem op_add_cell_le {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 256) : op .add a b ≤ 23 := by
  have h1 := limbs_le_of_lt (n := a) (L := 5) (by omega) (by omega)
  have h2 := limbs_le_of_lt (n := b) (L := 5) (by omega) (by omega)
  have h3 := limbs_le_of_lt (n := a + b) (L := 5) (by omega) (by omega)
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]
  omega

theorem op_shl_128_le : op .shiftLeft 1 128 ≤ 21 := by
  have h1 := limbs_le_of_lt (n := 1 <<< 128) (L := 3) (by omega) (by norm_num)
  have h2 := LeanVM.Ram.limbs_eq_one (n := 1) (by norm_num)
  have h3 := LeanVM.Ram.limbs_eq_one (n := 128) (by norm_num)
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]
  omega

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-! ## A table's claims -/

/-- **A leanXMSS claim**, `4` words. -/
theorem xmssAt_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (x : K) :
    xmssAtR.c0.price d L x ≤ 10184 := by
  have := wordsFromR_le h L 4 x (by omega)
  have hc := fun i ↦ cellNat_lt ((wordsFromR d L x 4).getD i 0)
  have := op_mul_cell_le (hc 3)
  have := op_add_cell_le (hc 2)
    (b := 2 ^ 128 * LeanVM.Guest.B1.Sig.cellNat ((wordsFromR d L x 4).getD 3 0))
    (by have := hc 3; omega)
  have := op_shl_128_le
  rw [xmssAtR.c0.price_eq]
  bound_by [getD_le, cellNat_le]
  link_norm
  omega

/-- **A leanSPHINCS claim**, `4` words. -/
theorem sphincsAt_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (x : K) :
    sphincsAtR.c0.price d L x ≤ 10184 := by
  have := wordsFromR_le h L 4 x (by omega)
  have hc := fun i ↦ cellNat_lt ((wordsFromR d L x 4).getD i 0)
  have := op_mul_cell_le (hc 3)
  have := op_add_cell_le (hc 2)
    (b := 2 ^ 128 * LeanVM.Guest.B1.Sig.cellNat ((wordsFromR d L x 4).getD 3 0))
    (by have := hc 3; omega)
  have := op_shl_128_le
  rw [sphincsAtR.c0.price_eq]
  bound_by [getD_le, cellNat_le]
  link_norm
  omega

/-- The claims of the slots `ss`, each below `2^40`. -/
theorem xmssSlots_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (∀ s ∈ ss, s < 2 ^ 40) → xmssSlotsR.c0.price d L a ss ≤ ss.length * 38404 + 54
  | [], _ => by rw [xmssSlotsR.c0.price_eq]; link_norm; omega
  | s :: ss, hs => by
    have ih := xmssSlots_le h L a ss fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    have h0 := hs s List.mem_cons_self
    have := powSq_le g 42 (4 * s) (by omega) (by omega)
    have := xmssAt_le h L (a * addressOfIndex (4 * s))
    rw [xmssSlotsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.mul_succ]
    omega

theorem sphincsSlots_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (∀ s ∈ ss, s < 2 ^ 40) →
      sphincsSlotsR.c0.price d L a ss ≤ ss.length * 38404 + 54
  | [], _ => by rw [sphincsSlotsR.c0.price_eq]; link_norm; omega
  | s :: ss, hs => by
    have ih := sphincsSlots_le h L a ss fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    have h0 := hs s List.mem_cons_self
    have := powSq_le g 42 (4 * s) (by omega) (by omega)
    have := sphincsAt_le h L (a * addressOfIndex (4 * s))
    rw [sphincsSlotsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.mul_succ]
    omega

/-! ## Powers in `E`, lists -/

/-- `x ^ n` in `E` by squaring, `n < 2^k`: at most `k` rounds. -/
theorem powSqE_le (a : E) : ∀ (k n : ℕ), n < 2 ^ k → k ≤ 64 →
    LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.powSq.c1.price a n ≤ k * 2846 + 113
  | 0, n, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.powSq.c1.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.powSq.c1.price_eq]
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

/-- `List.take n xs`: `245` an element taken. -/
theorem take_le {α : Type} : ∀ (n : ℕ) (xs : List α), n < 2 ^ 64 →
    List.take.c0.price n xs ≤ n * 245 + 139
  | 0, xs, _ => by
    rw [List.take.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, [], _ => by
    rw [List.take.c0.price_eq]
    dsimp only
    bound_ops
    link_norm
    omega
  | n + 1, x :: xs, hn => by
    have ih := take_le n xs (by omega)
    rw [List.take.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- A child's fixed claim or a deferred claim, off `24` words (`bytecodeVars = 23`). -/
theorem fixedOfCells_le (cs : List E) :
    LeanVM.Ram.Auto.LeanVM.Guest.B1.Main.fixedOfCells.c0.price cs ≤ 11024 := by
  have e23 : LeanVM.Guest.B1.Main.bytecodeVars = 23 := rfl
  have := take_le LeanVM.Guest.B1.Main.bytecodeVars cs (by omega)
  have := getD_le cs (i := LeanVM.Guest.B1.Main.bytecodeVars) (by omega) 0
  rw [LeanVM.Ram.Auto.LeanVM.Guest.B1.Main.fixedOfCells.c0.price_eq]
  rw [e23] at *
  link_norm
  omega

theorem deferOfCells_le (cs : List E) :
    LeanVM.Ram.Auto.LeanVM.Guest.B1.Main.deferOfCells.c0.price cs ≤ 11024 := by
  have e23 : LeanVM.Guest.B1.Main.bytecodeVars = 23 := rfl
  have := take_le LeanVM.Guest.B1.Main.bytecodeVars cs (by omega)
  have := getD_le cs (i := LeanVM.Guest.B1.Main.bytecodeVars) (by omega) 0
  rw [LeanVM.Ram.Auto.LeanVM.Guest.B1.Main.deferOfCells.c0.price_eq]
  rw [e23] at *
  link_norm
  omega

/-- Slot `k < 2^34`'s DA digest: two words read. -/
theorem daDigest_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (p : E) {k : ℕ}
    (hk : k < 2 ^ 34) : daDigestR.c0.price d L p k ≤ 50807 := by
  have := powSq_le g 36 (2 * k) (by omega) (by omega)
  have := powSq_le g 36 (2 * k + 1) (by omega) (by omega)
  have := h.word L (p.limb 0 * addressOfIndex (2 * k))
  have := h.word L (p.limb 0 * addressOfIndex (2 * k + 1))
  have := digestOfCells_le (wordR d L (p.limb 0 * addressOfIndex (2 * k)))
    (wordR d L (p.limb 0 * addressOfIndex (2 * k + 1)))
  rw [daDigestR.c0.price_eq]
  bound_ops
  link_norm
  omega

@[simp] theorem length_xmssSlotsR {κ : ℕ} (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (xmssSlotsR d L a ss).length = ss.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (length_xmssSlotsR L a ss)

@[simp] theorem length_sphincsSlotsR {κ : ℕ} (L : MemoryImage κ) (a : K) :
    ∀ ss : List ℕ, (sphincsSlotsR d L a ss).length = ss.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (length_sphincsSlotsR L a ss)

/-! ## A child -/

theorem gLogR_lt (d : Dict) (dl₀ : K → Option ℕ) (x : E) : gLogR d dl₀ x < 2 ^ 34 := by
  unfold gLogR
  split
  · split <;> omega
  · omega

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

/-- **Child `c < 2^34`'s statement**: its slots by search, a claim per slot, its DA digest, its
deferred claim. -/
theorem kidStmt_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) {tx ts : Array ℕ × Array ℕ} (hx : Region tx) (hs : Region ts) {c : ℕ}
    (hc : c < 2 ^ 34) :
    kidStmtR.c0.price T d L dl₀ pdl₀ tx ts c ≤
      (kidStmtR T d L dl₀ tx ts c).claims.xmss.length * 53463 +
        (kidStmtR T d L dl₀ tx ts c).claims.sphincs.length * 53463 + 438317 + 2 * Dl := by
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 12432 := fun k hk ↦ mw_le h hT.main L hk
  have hgl : ∀ x, gLogRC.price d dl₀ pdl₀ x ≤ 520 + Dl := gLogR_le h
  have := powSq_le g 34 c (by omega) (by omega)
  have := powSq_le g 35 (c + 1) (by omega) (by omega)
  have := powSq_le g 39 (24 * c) (by omega) (by omega)
  have := h.word L ((mw T d L 398).limb 0 * addressOfIndex c)
  have := h.word L ((mw T d L 398).limb 0 * addressOfIndex (c + 1))
  have := daDigest_le h L (mw T d L 375) hc
  have := wordsFromR_le h L 24 ((mw T d L 395).limb 0 * addressOfIndex (24 * c)) (by omega)
  have := deferOfCells_le (wordsFromR d L ((mw T d L 395).limb 0 * addressOfIndex (24 * c)) 24)
  have ha := gLogR_lt d dl₀ (wordR d L ((mw T d L 398).limb 0 * addressOfIndex c))
  have hb := gLogR_lt d dl₀ (wordR d L ((mw T d L 398).limb 0 * addressOfIndex (c + 1)))
  rw [kidStmtR.c0.price_eq]
  bound_by [hmw, hgl]
  simp only [kidStmtR, length_xmssSlotsR, length_sphincsSlotsR]
  generalize gLogR d dl₀ (wordR d L ((mw T d L 398).limb 0 * addressOfIndex c)) = a at *
  generalize gLogR d dl₀ (wordR d L ((mw T d L 398).limb 0 * addressOfIndex (c + 1))) = b at *
  have hn := countIn_lt hx.marks.size a b
  have := countIn_le hx.marks (a := a) (b := b) (by omega) (by omega)
  have := kidSlotsIn_le hx.marks tx.2 (a := a) (b := b) (by omega) (by omega)
  have := kidSlotsIn_le hs.marks ts.2 (a := a + LeanVM.Guest.Fast.countIn tx.1 a b) (b := b)
    (by omega) (by omega)
  have := xmssSlots_le h L ((mw T d L 47).limb 0) (LeanVM.Guest.Fast.kidSlotsIn tx.1 tx.2 a b)
    fun s hs' ↦ mem_kidSlotsIn_lt hx hs'
  have := sphincsSlots_le h L ((mw T d L 48).limb 0)
    (LeanVM.Guest.Fast.kidSlotsIn ts.1 ts.2 (a + LeanVM.Guest.Fast.countIn tx.1 a b) b)
    fun s hs' ↦ mem_kidSlotsIn_lt hs hs'
  bound_ops
  link_norm
  omega

/-- Child `c < 2^34`'s `verify_sub` call's words. -/
theorem subArgs_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) {c : ℕ} (hc : c < 2 ^ 34) : subArgsR.c0.price T d L c ≤ 337017 := by
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 12432 := fun k hk ↦ mw_le h hT.main L hk
  have := powSq_le g 36 (2 * c) (by omega) (by omega)
  have := powSq_le g 36 (2 * c + 1) (by omega) (by omega)
  have := powSqE_le gen 39 (24 * c) (by omega) (by omega)
  have := h.word L ((mw T d L 393).limb 0 * addressOfIndex (2 * c))
  have := h.word L ((mw T d L 393).limb 0 * addressOfIndex (2 * c + 1))
  rw [subArgsR.c0.price_eq]
  bound_by [hmw]
  bound_ops
  link_norm
  omega

/-- **Child `c < 2^34`**: its statement, its fixed claim, its proof off its `verify_sub` frame
(`vsPiR`, at most `Vs`). -/
theorem decKid_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) {W : LeanVM.Guest.Fast.WhirTabs} {Vs : ℕ}
    (hvs : ∀ fo, vsPiRC.price T W d L dl₀ pdl₀ fo ≤ Vs) {tx ts : Array ℕ × Array ℕ}
    (hx : Region tx) (hs : Region ts) {c : ℕ} (hc : c < 2 ^ 34) :
    decKidRC.price T W d L dl₀ pdl₀ tx ts c ≤
      (kidStmtR T d L dl₀ tx ts c).claims.xmss.length * 53463 +
        (kidStmtR T d L dl₀ tx ts c).claims.sphincs.length * 53463 + 875305 + 2 * Dl + Vs := by
  have := kidStmt_le h hT L hx hs (pdl₀ := pdl₀) hc
  have := subArgs_le h hT L hc
  have := mw_le h hT.main L (k := 394) (by omega)
  have := powSq_le g 39 (24 * c) (by omega) (by omega)
  have := wordsFromR_le h L 24 ((mw T d L 394).limb 0 * addressOfIndex (24 * c)) (by omega)
  have := fixedOfCells_le (wordsFromR d L ((mw T d L 394).limb 0 * addressOfIndex (24 * c)) 24)
  have := fr_le h 19 (subArgsR T d L c) [] (w := 6) rfl (by omega)
  have := hvs (frR d 19 (subArgsR T d L c) [])
  rw [decKidRC.price_eq]
  bound_ops
  link_norm
  omega

/-- The children's claims: each child's leanXMSS and leanSPHINCS claims. -/
def kidClaims (ks : List Node.Child) : ℕ :=
  (ks.map fun k ↦ k.statement.claims.xmss.length + k.statement.claims.sphincs.length).sum

/-- **Children `c, c + 1, …`, `n` of them**: `53463` a claim, and each child's own. -/
theorem kids_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) {W : LeanVM.Guest.Fast.WhirTabs} {Vs : ℕ}
    (hvs : ∀ fo, vsPiRC.price T W d L dl₀ pdl₀ fo ≤ Vs) {tx ts : Array ℕ × Array ℕ}
    (hx : Region tx) (hs : Region ts) : ∀ n c, c + n ≤ 2 ^ 34 →
      kidsR.c0.price T W d L dl₀ pdl₀ tx ts n c ≤
        kidClaims (kidsR T W d L dl₀ tx ts n c) * 53463 + n * (875768 + 2 * Dl + Vs) + 76
  | 0, c, _ => by
    rw [kidsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, c, hc => by
    have ih := kids_le h hT L hvs hx hs n (c + 1) (by omega)
    have := decKid_le h hT L hvs hx hs (c := c) (by omega)
    rw [kidsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    simp only [kidsR, kidClaims, List.map_cons, List.sum_cons, decKidR] at *
    rw [Nat.succ_mul]
    generalize n * (875768 + 2 * Dl + Vs) = Y at *
    bound_ops
    link_norm
    omega

end

end LeanVM.Ram.Price.Dec
