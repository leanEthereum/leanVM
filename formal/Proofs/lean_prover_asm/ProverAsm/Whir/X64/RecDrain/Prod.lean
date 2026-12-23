module

public import ProverAsm.Whir.X64.RecDrain.Oh
public import ProverAsm.Whir.X64.FoldRows.Out

/-!
# The trampoline: a row's product and the chunk's sum

The inner loops multiply row `i` of `p` (region 10) by row `i` of `eq` (region 11) as `fold_rows`
does (`mul_c0`, `mul_c1`, `mul_c2`), with the XOR networks in the order each loop has (`n8c0`,
`n15c0`, …), reduce it as `fold_rows` does (`red_but_z`, `red_asm`, `shuf_spill`), and add it to
the chunk's sum (`sum0S`, `sum1S`, `sum2S`). Here the networks' values, the sums', the rows as the
cuts' memory holds them (`es_rows`), the facts kept along an edge that moves only ghosts from `60`
(`front_keep`), and the counters' steps.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Whir
open ProverAsm.Whir.X64.FoldRows (add64 sub64 eq64 mul8 xor64 clmul64 clmulhi64 lw0_add lw1_add
  lw2_add zv cl ch xo zS mask2 getD_of_lt flatMap_toBytes_length)
open ProverAsm.Field.Lanes (lw0 lw1 lw2 red pl ph red_asm spill mul_c0 mul_c1 mul_c2 tabV)

set_option Elab.async false

@[expose] public section

/-! ## The networks -/

/-- Limb `o / 8` of `p`'s row, of `eq`'s. -/
def pL (o : Nat) : Sym := .load 10 o 8
def eL (o : Nat) : Sym := .load 11 o 8

/-- `c0`'s network in `.LBB677_8`: `p1 + p12 + p0 + p2`. -/
def n8c0 (f : Sym → Sym → Sym) : Sym :=
  xo (xo (f (pL 8) (eL 8)) (xo (f (xo (pL 16) (pL 8)) (xo (eL 16) (eL 8))) (f (pL 0) (eL 0))))
    (f (pL 16) (eL 16))

/-- `c1`'s in `.LBB677_8`: `p01 + p12 + p0`. -/
def n8c1 (f : Sym → Sym → Sym) : Sym :=
  xo (f (xo (pL 8) (pL 0)) (xo (eL 8) (eL 0))) (xo (f (xo (pL 16) (pL 8)) (xo (eL 16) (eL 8))) (f (pL 0) (eL 0)))

/-- `c0`'s network in `.LBB677_15`: `p2 + p1 + p0 + p12`. -/
def n15c0 (f : Sym → Sym → Sym) : Sym :=
  xo (f (pL 16) (eL 16)) (xo (f (pL 8) (eL 8)) (xo (f (pL 0) (eL 0)) (f (xo (pL 16) (pL 8)) (xo (eL 16) (eL 8)))))

/-- `c1`'s in `.LBB677_15`: `p01 + p0 + p12`. -/
def n15c1 (f : Sym → Sym → Sym) : Sym :=
  xo (f (xo (pL 8) (pL 0)) (xo (eL 8) (eL 0))) (xo (f (pL 0) (eL 0)) (f (xo (pL 16) (pL 8)) (xo (eL 16) (eL 8))))

/-- `c2`'s, in both: `p0 + p1 + p02`. -/
def nc2 (f : Sym → Sym → Sym) : Sym :=
  xo (xo (f (pL 0) (eL 0)) (f (pL 8) (eL 8))) (f (xo (pL 16) (pL 0)) (xo (eL 16) (eL 0)))

/-- The edge from `h8` to `l18`: the product's coefficients. -/
def σ18 : List (Nat × Sym) :=
  [(64, n8c0 cl), (65, n8c1 cl), (62, n8c0 ch), (63, n8c1 ch), (60, nc2 cl), (61, nc2 ch)]

/-- The edge from `h15` to `l115`. -/
def σ115 : List (Nat × Sym) :=
  [(64, n15c0 cl), (65, n15c1 cl), (62, n15c0 ch), (63, n15c1 ch), (60, nc2 cl), (61, nc2 ch)]

/-- The chunk's sum plus the row's product, as the code computes its limbs. -/
def sum0S : Sym := xo (.var 66) (xo (.var 50) (zS (.var 62)))
def sum1S : Sym := xo (.var 67) (xo (.var 51) (zS (.var 63)))
def sum2S : Sym :=
  xo (xo (xo (xo (.var 49) (.var 60)) (shufLaneSym tabV mask2 0)) (.bin .mul .W64 (zS (.var 61)) (.lit 8)))
    (zS (.var 61))

/-! ## The product's coefficients and the sum's limbs -/

/-- The product's coefficients, reduced. -/
def Red3 (x : E) (g : Nat → BitVec 64) : Prop :=
  red (g 64) (g 62) = lw0 x ∧ red (g 65) (g 63) = lw1 x ∧ red (g 60) (g 61) = lw2 x

/-- `c0, c1` reduced but for `z` (66, 67). -/
def Z3 (x : E) (g : Nat → BitVec 64) : Prop :=
  g 66 ^^^ zv (g 62) = lw0 x ∧ g 67 ^^^ zv (g 63) = lw1 x ∧ red (g 60) (g 61) = lw2 x

section
variable [Kraken.Labels] {env : Env} {x y : E}
  (p0 : env.load 10 0 8 = lw0 x) (p1 : env.load 10 8 8 = lw1 x) (p2 : env.load 10 16 8 = lw2 x)
  (e0 : env.load 11 0 8 = lw0 y) (e1 : env.load 11 8 8 = lw1 y) (e2 : env.load 11 16 8 = lw2 y)
include p0 p1 p2 e0 e1 e2

theorem n8_c0 : red ((n8c0 cl).eval env) ((n8c0 ch).eval env) = lw0 (x * y) := by
  simp only [n8c0, pL, eL, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, p0, p1, p2, e0, e1, e2]
  rw [mul_c0]
  congr 1 <;> ac_rfl

theorem n8_c1 : red ((n8c1 cl).eval env) ((n8c1 ch).eval env) = lw1 (x * y) := by
  simp only [n8c1, pL, eL, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, p0, p1, p2, e0, e1, e2]
  rw [mul_c1]
  congr 1 <;> ac_rfl

theorem n15_c0 : red ((n15c0 cl).eval env) ((n15c0 ch).eval env) = lw0 (x * y) := by
  simp only [n15c0, pL, eL, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, p0, p1, p2, e0, e1, e2]
  rw [mul_c0]
  congr 1 <;> ac_rfl

theorem n15_c1 : red ((n15c1 cl).eval env) ((n15c1 ch).eval env) = lw1 (x * y) := by
  simp only [n15c1, pL, eL, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, p0, p1, p2, e0, e1, e2]
  rw [mul_c1]
  congr 1 <;> ac_rfl

theorem n_c2 : red ((nc2 cl).eval env) ((nc2 ch).eval env) = lw2 (x * y) := by
  simp only [nc2, pL, eL, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, p0, p1, p2, e0, e1, e2]
  rw [mul_c2]
  congr 1 <;> ac_rfl

end

section
variable [Kraken.Labels] {env : Env} {a x : E}

theorem sum_limb0 (h66 : env.vars 66 ^^^ zv (env.vars 62) = lw0 x) (h50 : env.vars 50 = lw0 a) :
    sum0S.eval env = lw0 (a + x) := by
  simp only [sum0S, xo, zS, Sym.eval, xor64, add64]
  rw [lw0_add, ← h66, h50]
  simp only [zv]
  ac_rfl

theorem sum_limb1 (h67 : env.vars 67 ^^^ zv (env.vars 63) = lw1 x) (h51 : env.vars 51 = lw1 a) :
    sum1S.eval env = lw1 (a + x) := by
  simp only [sum1S, xo, zS, Sym.eval, xor64, add64]
  rw [lw1_add, ← h67, h51]
  simp only [zv]
  ac_rfl

theorem sum_limb2 (hsh : (shufLaneSym tabV mask2 0).eval env = spill (env.vars 61 >>> 60))
    (h60 : red (env.vars 60) (env.vars 61) = lw2 x) (h49 : env.vars 49 = lw2 a) :
    sum2S.eval env = lw2 (a + x) := by
  simp only [sum2S, xo, zS, Sym.eval, xor64, add64, mul8, hsh]
  rw [lw2_add, ← h60, h49, red_asm,
    show env.vars 61 ^^^ (env.vars 61 + env.vars 61) = env.vars 61 + env.vars 61 ^^^ env.vars 61 from
      BitVec.xor_comm _ _]
  ac_rfl

end

/-! ## Ghosts below `60` -/

theorem lookup_none_of_lt {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) {j : Nat}
    (hj : j < n) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    have hq := hσ q (List.mem_cons_self ..)
    rw [List.lookup_cons, show (j == q.1) = false from beq_eq_false_iff_ne.mpr (by omega)]
    exact ih fun q' h => hσ q' (List.mem_cons_of_mem _ h)

theorem gOf_lt [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) {env : Env}
    {j : Nat} (hj : j < n) : gOf σ env j = env.vars j := by
  show ((σ.lookup j).getD (.var j)).eval env = _
  rw [lookup_none_of_lt hσ hj]
  rfl

section
variable [Kraken.Labels] {P : Prm} {c : Claim} {g g' : Nat → BitVec 64}

omit [Kraken.Labels] in
/-- **The facts of the ghosts below `60`**, kept where they are. -/
theorem front_keep (h : ∀ j < 60, g' j = g j) {t j : Nat} {x : E} (hLp : Lp P c g t)
    (hRw : Rw P c g t j) (hRB : RowB P g t j) (hAcc : Acc x g) (hb : Bases P c g) :
    Lp P c g' t ∧ Rw P c g' t j ∧ RowB P g' t j ∧ Acc x g' ∧ Bases P c g' := by
  simp only [Lp, Rw, RowB, Acc, Bases, h 20 (by decide), h 21 (by decide), h 22 (by decide),
    h 23 (by decide), h 24 (by decide), h 25 (by decide), h 26 (by decide), h 30 (by decide),
    h 31 (by decide), h 32 (by decide), h 33 (by decide), h 34 (by decide), h 39 (by decide),
    h 40 (by decide), h 41 (by decide), h 42 (by decide), h 43 (by decide), h 44 (by decide),
    h 45 (by decide), h 46 (by decide), h 47 (by decide), h 48 (by decide), h 49 (by decide),
    h 50 (by decide), h 51 (by decide), h 52 (by decide), h 53 (by decide)] at *
  exact ⟨hLp, hRw, hRB, hAcc, hb⟩

omit [Kraken.Labels] in
/-- **The chunks' loop's facts**, kept where the ghosts below `45` are. -/
theorem lp_keep (h : ∀ j < 45, g' j = g j) {t : Nat} (hLp : Lp P c g t) (hb : Bases P c g) :
    Lp P c g' t ∧ Bases P c g' := by
  simp only [Lp, Bases, h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide),
    h 24 (by decide), h 25 (by decide), h 26 (by decide), h 30 (by decide), h 31 (by decide),
    h 32 (by decide), h 33 (by decide), h 34 (by decide), h 39 (by decide), h 40 (by decide),
    h 41 (by decide), h 42 (by decide), h 43 (by decide), h 44 (by decide)] at *
  exact ⟨hLp, hb⟩

theorem sl8_keep {m0 : MachineData} (h : ∀ j < 45, g' j = g j) {t : Nat} (hs : Sl8 m0 P c g t) : Sl8 m0 P c g' t := by
  obtain ⟨x, hx, h35, h36, h37, h38⟩ := hs
  exact ⟨x, hx, by rw [h 35 (by decide)]; exact h35, (h 36 (by decide)).trans h36,
    (h 37 (by decide)).trans h37, (h 38 (by decide)).trans h38⟩

end

/-! ## The counters -/

/-- The rows left, from R13. -/
theorem negToNat {R : Nat} (h : R < 2 ^ 64) : (-(-BitVec.ofNat 64 R)).toNat = R := by
  rw [BitVec.neg_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- R13 one row on. -/
theorem add_neg_one {R : Nat} (h : 1 ≤ R) :
    BinOp.apply .add .W64 (-BitVec.ofNat 64 R) (BitVec.ofNat 64 1) = -BitVec.ofNat 64 (R - 1) := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  rw [add64, BitVec.ofNat_add, Nat.add_sub_cancel]
  ring

/-- R13 at `0`: no rows left. -/
theorem negR_eq_zero {R : Nat} (h : R < 2 ^ 64) :
    CmpOp.apply .eq .W64 (-BitVec.ofNat 64 R) (BitVec.ofNat 64 0) = decide (R = 0) := by
  rw [eq64]
  by_cases hR : R = 0
  · subst hR; rfl
  · rw [decide_eq_false hR, beq_eq_false_iff_ne]
    intro h0
    have h1 := congrArg BitVec.toNat (_root_.neg_eq_zero.mp h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at h1
    exact hR (h1.trans rfl)

/-- The chunk past `t` against `stop`. -/
theorem next_eq {t n : Nat} {x : BitVec 64} (ht : t + 1 < 2 ^ 64) (hx : x.toNat = n) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1)) x =
      decide (t + 1 = n) := by
  rw [eq64, add64, ← BitVec.ofNat_add]
  by_cases h : t + 1 = n
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, h]
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht] at this
    exact h this

/-- **The chunks' multiples, one chunk on.** -/
theorem chunk_next {t s : Nat} (hst : s ≤ t) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 2048) (BitVec.ofNat 64 (2048 * (t + 1))) =
      BitVec.ofNat 64 (2048 * (t + 1 + 1)) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568) (-BitVec.ofNat 64 (2048 * t)) =
      -BitVec.ofNat 64 (2048 * (t + 1)) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709502464) (-BitVec.ofNat 64 (49152 * t)) =
      -BitVec.ofNat 64 (49152 * (t + 1)) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 49152) (BitVec.ofNat 64 (49152 * (t - s))) =
      BitVec.ofNat 64 (49152 * (t + 1 - s)) := by
  have m1 : BitVec.ofNat 64 18446744073709549568 = -BitVec.ofNat 64 2048 := by decide
  have m2 : BitVec.ofNat 64 18446744073709502464 = -BitVec.ofNat 64 49152 := by decide
  refine ⟨by rw [add64, ← BitVec.ofNat_add], ?_, ?_, ?_, ?_⟩
  · rw [add64, ← BitVec.ofNat_add, show 2048 + 2048 * (t + 1) = 2048 * (t + 1 + 1) by ring]
  · rw [add64, m1, show 2048 * (t + 1) = 2048 + 2048 * t by ring, BitVec.ofNat_add]; ring
  · rw [add64, m2, show 49152 * (t + 1) = 49152 + 49152 * t by ring, BitVec.ofNat_add]; ring
  · rw [add64, ← BitVec.ofNat_add, show 49152 + 49152 * (t - s) = 49152 * (t + 1 - s) by omega]

/-- The offset one row on. -/
theorem off_next {s j : Nat} :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (49152 * s + 16 + 24 * j)) =
      BitVec.ofNat 64 (49152 * s + 16 + 24 * (j + 1)) := by
  rw [add64, ← BitVec.ofNat_add, show 24 + (49152 * s + 16 + 24 * j) = 49152 * s + 16 + 24 * (j + 1) by ring]

/-- A row's base one row on. -/
theorem base_next (q : BitVec 64) {i : Nat} :
    BinOp.apply .add .W64 (q + BitVec.ofNat 64 (24 * i)) (BitVec.ofNat 64 24) =
      q + BitVec.ofNat 64 (24 * (i + 1)) := by
  rw [add64, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by ring]

/-- **The row's alias**: its pointer plus the offset, `16` past its base. -/
theorem alias_row (q : BitVec 64) {s t j : Nat} (h : s ≤ t) :
    q + BitVec.ofNat 64 (49152 * (t - s)) + BitVec.ofNat 64 (49152 * s + 16 + 24 * j) =
      q + BitVec.ofNat 64 (24 * (chunkLo t + j)) + BitVec.ofInt 64 16 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  congr 2
  unfold chunkLo roundChunk
  omega

private theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- **The slot's tag set** (`movb $1, %r9b`): its low bit `1`. -/
theorem tag_merge (y : BitVec 64) : (BinOp.apply .merge .W8 y (BitVec.ofNat 64 1)).toNat % 2 = 1 := by
  have h : BitVec.setWidth 8 (BinOp.apply .merge .W8 y (BitVec.ofNat 64 1)) = 1#8 := by
    show BitVec.setWidth 8 (y.replaceLow (low .W8 (BitVec.ofNat 64 1))) = _
    rw [setWidth_replaceLow]
    rfl
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at h2
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-! ## The rows in the cuts' memory -/

section
variable [Host] {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState} {m0 : MachineData}

/-- A vector of the job, at a cut whose memory there is the entry's. -/
theorem es_kept (hpre : Pre rt S P c σ0 m0) {d : DataMem} (hkr : KeptR σ0 S m0 P c d) {a : BitVec 64}
    {xs : List E} (hes : EsAt m0.dmem a xs) (hJ : ∀ j < 24 * xs.length, P.J (a + BitVec.ofNat 64 j))
    (hap : Apart a (24 * xs.length) P.base (slotBytes * P.T)) : EsAt d a xs := by
  have hnw := hes.1
  have hslnw := slot_noWrap (inv_slots hpre.2.2.2.2.2.2.1).1 hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl := slot_apart (inv_slots hpre.2.2.2.2.2.2.1).1 hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hap
  refine ⟨hnw, fun j hj => ?_⟩
  have hj' : j < 24 * xs.length := by rwa [flatMap_toBytes_length] at hj
  rw [hkr _ (mine_of hpre (hJ j hj') (by rw [hes.2 j hj]; rfl))
    fun j' hj2 => ne_of_apart hsl hnw hslnw hj' hj2]
  exact hes.2 j hj

/-- **`p` and `eq`** at a cut whose memory there is the entry's. -/
theorem es_rows (hpre : Pre rt S P c σ0 m0) {d : DataMem} (hkr : KeptR σ0 S m0 P c d) :
    EsAt d P.pp P.p ∧ EsAt d P.ep P.eq := by
  obtain ⟨-, hesp, hese, happ, hape⟩ := inv_rows hpre.2.2.2.2.2.2.1
  exact ⟨es_kept hpre hkr hesp (fun j hj => .inr (.inr (.inr (.inr (.inl
      (inRange_self (by have := hesp.1; unfold NoWrap at this; omega) hj)))))) happ,
    es_kept hpre hkr hese (fun j hj => .inr (.inr (.inr (.inr (.inr
      (inRange_self (by have := hese.1; unfold NoWrap at this; omega) hj)))))) hape⟩

end

end

end ProverAsm.Whir.X64.RecDrain
