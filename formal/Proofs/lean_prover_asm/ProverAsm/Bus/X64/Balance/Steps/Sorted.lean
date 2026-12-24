module

public import ProverAsm.Bus.X64.Balance.Steps.Slot

/-!
# `prove_balance`'s shapes: the pushes done

At the pushes' head (1605) past the last block, the buffer holds the chunked blocks' pairs (`chunk ks`, `len` of
them, at least one). With two or more the code sorts them in place: `insertion_sort_shift_left` below 21 pairs (1707,
`QSort 2 21`), else `ipnsort` (1776, `QSort 21 (2 ^ 64)`). With one the shapes are that pair: the code allocates the
groups' buffer (1654, `Q1654`), `24` bytes a shape.

The leaves to 2280, 3965 and 1817 cannot happen: they need `len = 0`, or `24 len = 0` with `len < 2 ^ 58`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq mul_eq envAt_vars)

@[expose] public section

/-! ## Conditions -/

section
variable [Kraken.Labels] {env : Env} {v w : Sym}

theorem c_eq_t (h : SBool.eval env (.cmp .eq .W64 v w) = true) : v.eval env = w.eval env := by
  simpa [SBool.eval, cmp_eq] using h

theorem c_eq_f (h : SBool.eval env (.cmp .eq .W64 v w) = false) : v.eval env ≠ w.eval env := by
  simpa [SBool.eval, cmp_eq] using h

theorem c_ne_t (h : SBool.eval env (.not (.cmp .eq .W64 v w)) = true) : v.eval env ≠ w.eval env := by
  simpa [SBool.eval, cmp_eq] using h

theorem c_ne_f (h : SBool.eval env (.not (.cmp .eq .W64 v w)) = false) : v.eval env = w.eval env := by
  simpa [SBool.eval, cmp_eq] using h

theorem c_nlt_t (h : SBool.eval env (.not (.cmp .ult .W64 v w)) = true) : ¬(v.eval env).toNat < (w.eval env).toNat := by
  simpa [SBool.eval, cmp_ult] using h

theorem c_nlt_f (h : SBool.eval env (.not (.cmp .ult .W64 v w)) = false) : (v.eval env).toNat < (w.eval env).toNat := by
  simpa [SBool.eval, cmp_ult] using h

theorem c_le_t (h : SBool.eval env (.or (.cmp .ult .W64 v w) (.cmp .eq .W64 v w)) = true) :
    (v.eval env).toNat ≤ (w.eval env).toNat := by
  simp only [SBool.eval, cmp_ult, cmp_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · exact Nat.le_of_lt h
  · rw [h]

theorem c_le_f (h : SBool.eval env (.or (.cmp .ult .W64 v w) (.cmp .eq .W64 v w)) = false) :
    (w.eval env).toNat < (v.eval env).toNat := by
  simp only [SBool.eval, cmp_ult, cmp_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) fun he => h2 (BitVec.eq_of_toNat_eq he.symm)

omit [Kraken.Labels] in
/-- `addq $-1`'s carry: the word not zero. -/
theorem addC_m1 (y : BitVec 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) y = !(y == 0) := by
  simp only [CmpOp.apply, low_W64]
  by_cases hy : y = 0
  · subst hy
    decide
  · have hy' : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq h)
    have h1 : (BitVec.ofNat 64 18446744073709551615 + y).toNat = y.toNat - 1 := by
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 from rfl,
        show 18446744073709551615 + y.toNat = (y.toNat - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := y.isLt; omega)]
    have hb : (y == 0) = false := by simpa using hy
    rw [hb]
    simp only [BitVec.unsigned, h1, Bool.not_false, bne_iff_ne, ne_eq]
    omega

/-- `addq $-1; jae`: the count reached zero. -/
theorem c_dec_t (h : SBool.eval env (.not (.cmp .addC .W64 (.lit 18446744073709551615) v)) = true) :
    v.eval env = 0 := by
  simp only [SBool.eval, Sym.eval, addC_m1, Bool.not_not, beq_iff_eq] at h
  exact h

theorem c_dec_f (h : SBool.eval env (.not (.cmp .addC .W64 (.lit 18446744073709551615) v)) = false) :
    v.eval env ≠ 0 := by
  simp only [SBool.eval, Sym.eval, addC_m1, Bool.not_not, beq_eq_false_iff_ne] at h
  exact h

/-- `24 x` as the code forms it (`leaq (,%x,8)`, `leaq (%r,%r,2)`). -/
abbrev r24 (x : Sym) : Sym :=
  .bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 x (.lit 8)) (.lit 2))

omit [Kraken.Labels] in
theorem r24_toNat {x : BitVec 64} (hb : x.toNat ≤ 384307168202282325) :
    (BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat = 24 * x.toNat := by
  rw [add_eq, mul_eq, mul_eq, BitVec.mul_assoc, ← BitVec.mul_add,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 8 * BitVec.ofNat 64 2 = BitVec.ofNat 64 24 from rfl, BitVec.toNat_mul,
    show (BitVec.ofNat 64 24).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
/-- `24 x` is not zero for `x` from 1 to `384307168202282325`. -/
theorem r24_ne {x : BitVec 64} (h0 : x.toNat ≠ 0) (hb : x.toNat ≤ 384307168202282325) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) ≠
      BitVec.ofNat 64 0 := fun he => by
  have := congrArg BitVec.toNat he
  rw [r24_toNat hb] at this
  exact h0 (by rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl] at this; omega)

theorem c_r24_t {x : Sym} (h : SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (r24 x) (r24 x)) (.lit 0)) = true)
    (h0 : (x.eval env).toNat ≠ 0) (hb : (x.eval env).toNat ≤ 384307168202282325) : False := by
  have := c_eq_t h
  simp only [Sym.eval, LayoutOf.DyingNext.and_self] at this
  exact r24_ne h0 hb this

theorem c_r24_f {x : Sym} (h : SBool.eval env (.not (.cmp .eq .W64 (.bin .and .W64 (r24 x) (r24 x)) (.lit 0))) = false)
    (h0 : (x.eval env).toNat ≠ 0) (hb : (x.eval env).toNat ≤ 384307168202282325) : False := by
  have := c_ne_f h
  simp only [Sym.eval, LayoutOf.DyingNext.and_self] at this
  exact r24_ne h0 hb this

omit [Kraken.Labels] in
/-- Below 2, within `handle_error`'s bound. -/
theorem le_bound {x : BitVec 64} (h : x.toNat < (BitVec.ofNat 64 2).toNat) : x.toNat ≤ 384307168202282325 := by
  have : (BitVec.ofNat 64 2).toNat = 2 := rfl
  omega

end

/-! ## The facts -/

/-- `shapesOf` as `dedupAdj` of the chunked pairs sorted. -/
theorem shapesOf_eq (ks : List (Nat × Nat)) : shapesOf ks = Model.Bus.Leaves.dedupAdj ((chunk ks).mergeSort
    fun a b ↦ decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) := rfl

/-- The shapes of one chunked block: its pair. -/
theorem shapesOf_one {ks : List (Nat × Nat)} (h : (chunk ks).length = 1) : shapesOf ks = chunk ks := by
  obtain ⟨x, hx⟩ : ∃ x, chunk ks = [x] := by
    match hc : chunk ks, h with
    | [x], _ => exact ⟨x, rfl⟩
  rw [shapesOf_eq, hx, List.mergeSort_singleton]
  rfl

/-- **The pairs to sort** (1707, 1776): the buffer at `672(%rsp)` (ghost 1084), of capacity `cap` (1080), holding
the chunked blocks' pairs, `lo ≤ len < hi` of them; `len` in RBX (31) and RSI (32), the buffer in RDI (33), `len - 2`
in R14 (34). The blocks' array in the older blocks `L0`, all read. -/
def QSort (lo hi : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap, L = (g 1084, 16 * cap) :: L0 ∧ Blks L0 d.dmem p ks ks.length ∧ lo ≤ (chunk ks).length ∧
    (chunk ks).length < hi ∧ (chunk ks).length ≤ cap ∧ 16 * cap < 2 ^ 63 ∧ PairsAt d.dmem (g 1084) (chunk ks) ∧
    g 1080 = BitVec.ofNat 64 cap ∧ g 31 = BitVec.ofNat 64 (chunk ks).length ∧ g 32 = g 31 ∧ g 33 = g 1084 ∧
    g 34 = BitVec.ofNat 64 ((chunk ks).length - 2) ∧ BlkG g p ks

/-- `insertion_sort_shift_left`'s call (1707): 2 to 20 pairs. -/
def Q1707 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := QSort 2 21

/-- `ipnsort`'s call (1776): 21 pairs or more. -/
def Q1776 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := QSort 21 (2 ^ 64)

/-- **The shapes** (1654), before the groups' buffer is allocated: the buffer (ghost 1084) of capacity `cap` (1080)
holds `shapesOf ks`, `w` of them (1014, `112(%rsp)`), its end at `184(%rsp)` (1023); `24 w` in R15 (31). -/
def Q1654 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap, L = (g 1084, 16 * cap) :: L0 ∧ Blks L0 d.dmem p ks ks.length ∧ 16 * cap < 2 ^ 63 ∧
    0 < (shapesOf ks).length ∧ (shapesOf ks).length ≤ cap ∧ PairsAt d.dmem (g 1084) (shapesOf ks) ∧
    g 1080 = BitVec.ofNat 64 cap ∧ g 1014 = BitVec.ofNat 64 (shapesOf ks).length ∧
    g 31 = BitVec.ofNat 64 (24 * (shapesOf ks).length) ∧ g 1023 = off (g 1084) (16 * (shapesOf ks).length) ∧
    BlkG g p ks

/-- `off p` is one to one below `2 ^ 64`. -/
theorem off_inj {p : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : off p a = off p b) : a = b := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp h)
  rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this

/-- `x + 2 = n` with `2 ≤ n`: `x = n - 2`. -/
theorem sub2 {x : BitVec 64} {n : Nat} (h : x + 2#64 = BitVec.ofNat 64 n) (hn : 2 ≤ n) :
    x = BitVec.ofNat 64 (n - 2) := by
  rw [show n = n - 2 + 2 by omega, BitVec.ofNat_add] at h
  exact (BitVec.add_left_inj _).mp h

/-- At the pushes' head, the length is from 1 to `2 ^ 59`. -/
theorem q1605_len {σ : RtState} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (hq : Q1605 σ L g d) : (g 32).toNat ≠ 0 ∧ (g 32).toNat < 2 ^ 59 := by
  obtain ⟨L0, p, ks, i, cap, ⟨-, -, h0, hc, h63, -⟩, -, -, h32, -⟩ := hq
  rw [h32, toNat_ofNat_lt (by omega)]
  omega

/-- The pushes done: past the last block. -/
theorem ShapesV.last {L L0 : List (BitVec 64 × Nat)} {d : DataMem} {b : BitVec 64} {cap : Nat} {p : BitVec 64}
    {ks : List (Nat × Nat)} {i : Nat} (h : ShapesV L L0 d b cap p ks i) (he : off p (88 * i) = off p (88 * ks.length)) :
    i = ks.length := by
  obtain ⟨-, ⟨⟨hnw, -⟩, -, hi⟩, -⟩ := h
  unfold NoWrap at hnw
  have := off_inj (by omega) (by omega) he
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **To a sort** (1605 to 1707 or 1776): past the last block, `lo ≤ len < hi`. -/
theorem e1605_sort (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st)
    {B : Cut2} (hrs : B.rs = rsF ++ []) (hpos : B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true) (hbd : B.bounds = alignF ++ [])
    (hal : B.aliases = []) {lo hi : Nat} (hlo : 2 ≤ lo)
    {lf : Leaf} (hok : leafOk c1605 (.edge B 7 (some [(31, .var 32), (33, .var 1035), (34, .var 35), (1080,
      .var 1034), (1084, .var 1035)]) (some [⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8, .var 1034⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1605.envAt k g st.data) k st') (heq : g 33 = g 34)
    (hl1 : lo ≤ (g 32).toNat) (hl2 : (g 32).toNat < hi) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B (QSort lo hi))
      (gOf (sigmaOf c1605 B lf.S) (c1605.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hlen : B.rs.length = 7 := by rw [hrs]; rfl
  have hrsA : c1605.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1605.labels = labsF := rfl
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, h31, h1034, h32, h33, h34, h35, hbg⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [hm]; rfl)
  have hV' := hV.keep hk
  obtain rfl := hV.last (h33.symm.trans (heq.trans h34))
  obtain ⟨hL, hblks, h0, hc, h63, hpr⟩ := hV'
  rw [List.take_of_length_le (Nat.le_refl _)] at h0 hc hpr h32 h35
  have hn : (g 32).toNat = (chunk ks).length := by rw [h32, toNat_ofNat_lt (by omega)]
  have g1035 : gOf (sigmaOf c1605 B lf.S) (c1605.envAt k g st.data) 1084 = g 1035 := by rw [hσ]; rfl
  refine ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim,
    (fun _ hq => by rw [hal] at hq; cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, by rw [g1035]; exact hL,
    hblks, by omega, by omega, hc, h63, by rw [g1035]; exact hpr, by rw [hσ]; exact h1034, by rw [hσ]; exact h32,
    by rw [hσ]; rfl, by rw [g1035]; rw [hσ]; rfl, ?_, hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  rw [show gOf (sigmaOf c1605 B lf.S) (c1605.envAt k g st.data) 34 = g 35 by rw [hσ]; rfl]
  exact sub2 h35 (by omega)

/-- **One shape** (1605 to 1654): past the last block, one chunked block; the shapes are its pair. -/
theorem e1605_1654 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st)
    {lf : Leaf} (hok : leafOk c1605 (.edge c1654 7 (some [(31,
      .bin .add .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.lit 2))),
      (1014, .var 32), (1023, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))), (1080, .var 1034),
      (1084, .var 1035)]) (some [⟨0, 120, 8, .var 32⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8,
      .var 1034⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1605.envAt k g st.data) k st') (heq : g 33 = g 34)
    (hl2 : (g 32).toNat < 2) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654)
      (gOf (sigmaOf c1605 c1654 lf.S) (c1605.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1605.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1605.labels = labsF := rfl
  have hrs : c1654.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1654.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1654.rs.length - 7)).all c1654.born.contains = true := by decide
  have hbd : c1654.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, h31, h1034, h32, h33, h34, -, hbg⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [hm]; rfl)
  have hV' := hV.keep hk
  obtain rfl := hV.last (h33.symm.trans (heq.trans h34))
  obtain ⟨hL, hblks, h0, hc, h63, hpr⟩ := hV'
  rw [List.take_of_length_le (Nat.le_refl _)] at h0 hc hpr h32
  have h1 : (chunk ks).length = 1 := by
    rw [h32, toNat_ofNat_lt (by omega)] at hl2
    omega
  have hsh := shapesOf_one h1
  have g1035 : gOf (sigmaOf c1605 c1654 lf.S) (c1605.envAt k g st.data) 1084 = g 1035 := by rw [hσ]; rfl
  rw [h1] at h32
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, by rw [g1035]; exact hL, hblks, h63,
    by rw [hsh, h1]; decide, by rw [hsh]; exact hc, by rw [g1035, hsh]; exact hpr, by rw [hσ]; exact h1034,
    by rw [hsh, h1]; rw [hσ]; exact h32, ?_, ?_, hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  · rw [hsh, h1, show gOf (sigmaOf c1605 c1654 lf.S) (c1605.envAt k g st.data) 31 =
      BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8))
        (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) by
      rw [hσ]; rfl, h32]
    rfl
  · rw [hsh, h1, g1035, show gOf (sigmaOf c1605 c1654 lf.S) (c1605.envAt k g st.data) 1023 =
      BinOp.apply .add .W64 (g 1035) (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 4)) by rw [hσ]; rfl, h32]
    exact slot_eq (by decide)

/-- **From the pushes' head** (`c1605`): the next block, or past the last: a sort, or one shape. -/
theorem step_c1605 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1608 (BaseB rt S σ0 m0 a c1608 Q1608) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1707 (BaseB rt S σ0 m0 a c1707 Q1707) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1776 (BaseB rt S σ0 m0 a c1776 Q1776) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654) g st) st := by
  have hw := w1605_ok
  rw [w1605] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, -, -, -, h6, h7⟩ := hw
  obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
  have hn := q1605_len hq
  have e1776 := fun st' => e1605_sort (st' := st') (B := c1776) (lo := 21) (hi := 2 ^ 64) h hS hA (List.append_nil _).symm (by decide)
    (by decide) (List.append_nil _).symm rfl (by decide) h1
  have e1707 := fun st' => e1605_sort (st' := st') (B := c1707) (lo := 2) (hi := 21) h hS hA (List.append_nil _).symm (by decide)
    (by decide) (List.append_nil _).symm rfl (Nat.le_refl _) h2
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1605
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inr (.inr (.inl (e1776 st' hl (c_eq_t hl.2.1.2.2.1)
        (Nat.le_of_not_lt (c_nlt_t hl.2.1.1)) (g 32).isLt)))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e1707 st' hl (c_eq_t hl.2.1.2.2.1) (Nat.le_of_not_lt (c_nlt_t hl.2.1.2.1))
        (c_nlt_f hl.2.1.1)))⟩,
     fun st' hl => (hn.1 (by have := congrArg BitVec.toNat (c_eq_t hl.2.1.1); exact this)).elim,
     fun st' hl => (c_r24_t hl.2.1.2.2.1 hn.1 (le_bound (c_nlt_f hl.2.1.2.2.2.1))).elim,
     fun st' hl => (c_r24_t hl.2.1.2.2.1 hn.1 (le_bound (c_nlt_f hl.2.1.2.2.2.1))).elim,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inr (e1605_1654 h hS hA h6 hl (c_eq_t hl.2.1.2.2.1)
        (c_nlt_f hl.2.1.2.1))))⟩,
     fun st' hl => .done _ ⟨_, .inl (e1605_1608 h hS hA h7 hl (c_eq_f hl.2.1.1))⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
