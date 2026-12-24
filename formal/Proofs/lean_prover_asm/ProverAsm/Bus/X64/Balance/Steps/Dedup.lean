module

public import ProverAsm.Bus.X64.Balance.Steps.SortCall
public import Elf.X64.Sym.Smart

/-!
# `prove_balance`'s shapes: the dedup, its lists and its first phase

`shapes.dedup()` on the sorted pairs `ys` (`n` of them) in place. The state after `i` pairs: `zs`, the kept pairs, is
`dedupAdj (ys.take i)` and ends with `ys[i - 1]` (`DInv`); the buffer holds `zs` then `ys` from `zs.length` on.

The first phase (1720, `Q1720`, and 1714, `Q1714`) compares each pair `j` with the one before while none is a
duplicate (`zs = ys.take j`); at the first duplicate the second phase (1739) starts, or the dedup ends at the last pair.
The dedup's end is the shapes (1654, `Q1654`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq sub_eq mul_eq envAt_vars)
open Model.Bus.Leaves (dedupAdj)

@[expose] public section

/-! ## The lists -/

/-- `dedupAdj` of two more pairs. -/
theorem dedupAdj_snoc (a x : Nat × Nat) : ∀ l : List (Nat × Nat),
    dedupAdj (l ++ [a, x]) = dedupAdj (l ++ [a]) ++ if a = x then [] else [x]
  | [] => by by_cases h : a = x <;> simp [dedupAdj, h]
  | [b] => by
    have ih := dedupAdj_snoc a x []
    simp only [List.nil_append] at ih
    show dedupAdj (b :: a :: [x]) = dedupAdj [b, a] ++ _
    simp only [dedupAdj] at ih ⊢
    rw [ih]
    split <;> simp
  | b :: c :: l => by
    have ih := dedupAdj_snoc a x (c :: l)
    simp only [List.cons_append] at ih ⊢
    simp only [dedupAdj]
    rw [ih]
    split <;> simp

/-- `ys` to `i + 1`. -/
theorem take_snoc {ys : List (Nat × Nat)} {i : Nat} (h : i < ys.length) :
    ys.take (i + 1) = ys.take i ++ [ys.getD i (0, 0)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **The dedup after `i` pairs**: the kept pairs `zs`, `dedupAdj` of the first `i`, ending with pair `i - 1`. -/
def DInv (ys : List (Nat × Nat)) (i : Nat) (zs : List (Nat × Nat)) : Prop :=
  zs = dedupAdj (ys.take i) ∧ 0 < zs.length ∧ zs.getD (zs.length - 1) (0, 0) = ys.getD (i - 1) (0, 0)

theorem DInv.one {ys : List (Nat × Nat)} (h : 0 < ys.length) : DInv ys 1 [ys.getD 0 (0, 0)] := by
  refine ⟨?_, by simp, rfl⟩
  rw [take_snoc h, List.take_zero, List.nil_append]
  rfl

/-- Two pairs as the take. -/
theorem take_two {ys : List (Nat × Nat)} {i : Nat} (h1 : 1 ≤ i) (hi : i < ys.length) :
    ys.take (i + 1) = ys.take (i - 1) ++ [ys.getD (i - 1) (0, 0), ys.getD i (0, 0)] ∧
      ys.take i = ys.take (i - 1) ++ [ys.getD (i - 1) (0, 0)] := by
  have e : ys.take i = ys.take (i - 1) ++ [ys.getD (i - 1) (0, 0)] := by
    have := take_snoc (ys := ys) (i := i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  refine ⟨?_, e⟩
  rw [take_snoc hi, e, List.append_assoc]
  rfl

/-- A duplicate: the kept pairs as they were. -/
theorem DInv.dup {ys zs : List (Nat × Nat)} {i : Nat} (hd : DInv ys i zs) (h1 : 1 ≤ i) (hi : i < ys.length)
    (heq : ys.getD (i - 1) (0, 0) = ys.getD i (0, 0)) : DInv ys (i + 1) zs := by
  obtain ⟨hz, hpos, hlast⟩ := hd
  obtain ⟨e1, e2⟩ := take_two h1 hi
  refine ⟨?_, hpos, by rw [hlast, heq]; rfl⟩
  rw [e1, dedupAdj_snoc, ← e2, ← hz, ite_eq_left heq, List.append_nil]

/-- A new pair: kept. -/
theorem DInv.new {ys zs : List (Nat × Nat)} {i : Nat} (hd : DInv ys i zs) (h1 : 1 ≤ i) (hi : i < ys.length)
    (hne : ys.getD (i - 1) (0, 0) ≠ ys.getD i (0, 0)) : DInv ys (i + 1) (zs ++ [ys.getD i (0, 0)]) := by
  obtain ⟨hz, hpos, hlast⟩ := hd
  obtain ⟨e1, e2⟩ := take_two h1 hi
  refine ⟨?_, by simp, ?_⟩
  · rw [e1, dedupAdj_snoc, ← e2, ← hz, ite_eq_right hne]
  · rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

/-- At the end, the kept pairs are `dedupAdj ys`. -/
theorem DInv.last {ys zs : List (Nat × Nat)} (hd : DInv ys ys.length zs) : zs = dedupAdj ys := by
  rw [hd.1, List.take_of_length_le (Nat.le_refl _)]

/-- The buffer below the kept pairs' length. -/
theorem buf_lo {zs X : List (Nat × Nat)} {j : Nat} (hj : j < zs.length) : (zs ++ X).getD j (0, 0) = zs.getD j (0, 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- The buffer from the kept pairs' length on: `ys`. -/
theorem buf_hi {zs ys : List (Nat × Nat)} {w i : Nat} (hw : zs.length = w) (hi : w ≤ i) :
    (zs ++ ys.drop w).getD i (0, 0) = ys.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop, hw,
    show w + (i - w) = i by omega, ← List.getD_eq_getElem?_getD]

theorem buf_len {zs ys : List (Nat × Nat)} (hw : zs.length ≤ ys.length) :
    (zs ++ ys.drop zs.length).length = ys.length := by
  rw [List.length_append, List.length_drop]
  omega

/-- The buffer with pair `w` its next. -/
theorem buf_next {zs ys : List (Nat × Nat)} {w : Nat} (hw : w < ys.length) :
    zs ++ ys.drop w = (zs ++ [ys.getD w (0, 0)]) ++ ys.drop (w + 1) := by
  rw [List.drop_eq_getElem_cons hw, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
  rfl

/-- The buffer with slot `w` set to `y`. -/
theorem buf_set {zs ys : List (Nat × Nat)} {w : Nat} (hw : zs.length = w) (hwn : w < ys.length) (y : Nat × Nat) :
    (zs ++ ys.drop w).set w y = (zs ++ [y]) ++ ys.drop (w + 1) := by
  rw [List.set_append_right _ _ (by omega), hw, Nat.sub_self, List.drop_eq_getElem_cons hwn, List.set_cons_zero,
    List.append_assoc]
  rfl

/-- The pairs of a prefix. -/
theorem PairsAt.prefix {d : DataMem} {b : BitVec 64} {zs X : List (Nat × Nat)} (h : PairsAt d b (zs ++ X)) :
    PairsAt d b zs := by
  have hnw := h.1
  unfold NoWrap at hnw
  rw [List.length_append] at hnw
  refine ⟨by unfold NoWrap; omega, fun j hj => ?_⟩
  have := h.2 j (by rw [List.length_append]; omega)
  rwa [buf_lo hj] at this

/-- The pairs with slot `w` written. -/
theorem PairsAt.set {d d' : DataMem} {b : BitVec 64} {B : List (Nat × Nat)} {w : Nat} (h : PairsAt d b B)
    (hw : w < B.length) (hk : ∀ o < 16 * B.length, ¬(16 * w ≤ o ∧ o < 16 * w + 16) →
      d'.get? (b + BitVec.ofNat 64 o) = d.get? (b + BitVec.ofNat 64 o))
    {y : Nat × Nat} (h1 : UsizeAt d' (off b (16 * w)) y.1) (h2 : UsizeAt d' (off b (16 * w + 8)) y.2) :
    PairsAt d' b (B.set w y) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun j hj => ?_⟩
  rw [List.length_set] at hj
  by_cases hjw : j = w
  · subst hjw
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hw, Option.getD_some]
    exact ⟨h1, h2⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjw), ← List.getD_eq_getElem?_getD]
    obtain ⟨u1, u2⟩ := h.2 j hj
    have hne : ¬(16 * w ≤ 16 * j ∧ 16 * j < 16 * w + 16) := by omega
    exact ⟨UsizeAt.of_eq u1 fun t ht => by rw [off_add_ofNat]; exact hk _ (by omega) (by omega),
      UsizeAt.of_eq u2 fun t ht => by rw [off_add_ofNat]; exact hk _ (by omega) (by omega)⟩

/-! ## Reading pairs -/

/-- `ofNat` is one to one below `2 ^ 64`. -/
theorem ofNat_inj {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) (h : BitVec.ofNat 64 u = BitVec.ofNat 64 v) :
    u = v := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt hu, toNat_ofNat_lt hv] at this

/-- **A pair of the buffer read** through region `r` at pair `m`: pair `m + t` at offset `16 t`. -/
theorem pair_load [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {B : List (Nat × Nat)} {m t o o8 : Nat}
    (hp : PairsAt env.mem0 b B) (hb : env.base r = off b (16 * m)) (hm : m + t < B.length) (ho : o = 16 * t)
    (ho8 : o8 = 16 * t + 8) :
    env.load r o 8 = BitVec.ofNat 64 (B.getD (m + t) (0, 0)).1 ∧
      env.load r o8 8 = BitVec.ofNat 64 (B.getD (m + t) (0, 0)).2 := by
  obtain ⟨h1, h2⟩ := hp.2 (m + t) hm
  subst ho ho8
  refine ⟨ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize ?_, ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize ?_⟩
  · rw [hb, off_add_ofNat, show 16 * m + 16 * t = 16 * (m + t) by omega]
    exact h1
  · rw [hb, off_add_ofNat, show 16 * m + (16 * t + 8) = 16 * (m + t) + 8 by omega]
    exact h2

/-- Two pairs of `usize`s equal word by word. -/
theorem pair_eq {x y : Nat × Nat} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64)
    (h1 : BitVec.ofNat 64 x.1 = BitVec.ofNat 64 y.1) (h2 : BitVec.ofNat 64 x.2 = BitVec.ofNat 64 y.2) : x = y :=
  Prod.ext (ofNat_inj hx.1 hy.1 h1) (ofNat_inj hx.2 hy.2 h2)

/-- A pair of the buffer is two `usize`s. -/
theorem PairsAt.lt {d : DataMem} {b : BitVec 64} {B : List (Nat × Nat)} (h : PairsAt d b B) {j : Nat}
    (hj : j < B.length) : (B.getD j (0, 0)).1 < 2 ^ 64 ∧ (B.getD j (0, 0)).2 < 2 ^ 64 :=
  ⟨(h.2 j hj).1.1, (h.2 j hj).2.1⟩

/-- `gOf` of a stated `σ`. -/
theorem gOf_sv [Kraken.Labels] {A B : Cut2} {Sy : SState} {σl : List (Nat × Sym)} (hσ : sigmaOf A B Sy = σl)
    (env : Env) (j : Nat) : gOf (sigmaOf A B Sy) env j = (sv σl j).eval env := by
  rw [hσ]
  rfl

/-! ## The facts -/

/-- **The dedup's context**: the buffer (ghost 1084) of capacity `cap` (1080), the newest block, the blocks' array in
the older ones; `ys`, at least two and at most `cap`, `dedupAdj ys` the shapes. -/
def DCtx (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (L0 : List (BitVec 64 × Nat))
    (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat) (ys : List (Nat × Nat)) : Prop :=
  L = (g 1084, 16 * cap) :: L0 ∧ Blks L0 d.dmem p ks ks.length ∧ ys.length ≤ cap ∧ 16 * cap < 2 ^ 63 ∧
    2 ≤ ys.length ∧ dedupAdj ys = shapesOf ks ∧ g 1080 = BitVec.ofNat 64 cap ∧
    (∀ i < ys.length, (ys.getD i (0, 0)).1 < 2 ^ 64 ∧ (ys.getD i (0, 0)).2 < 2 ^ 64) ∧ BlkG g p ks

/-- **Pair `j` against pair `j - 1`** (1720), none a duplicate before: region 7 (ghost 103) at pair `j - 1`, `j` at
`112(%rsp)` (1014), `n` in RBX (31), `n - 1 - j` in R14 (32). -/
def Q1720 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap ys j zs, DCtx L g d L0 p ks cap ys ∧ 1 ≤ j ∧ j < ys.length ∧ DInv ys j zs ∧ zs.length = j ∧
    PairsAt d.dmem (g 1084) (zs ++ ys.drop j) ∧ g 103 = off (g 1084) (16 * (j - 1)) ∧ g 1014 = BitVec.ofNat 64 j ∧
    g 31 = BitVec.ofNat 64 ys.length ∧ g 32 = BitVec.ofNat 64 (ys.length - 1 - j)

/-- **Pair `i - 1` kept** (1714), none a duplicate: RAX (31) at pair `i`, `n` in RBX (32), `i` in RCX (33), `n - i`
in R14 (34). -/
def Q1714 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap ys i zs, DCtx L g d L0 p ks cap ys ∧ 2 ≤ i ∧ i ≤ ys.length ∧ DInv ys i zs ∧ zs.length = i ∧
    PairsAt d.dmem (g 1084) (zs ++ ys.drop i) ∧ g 31 = off (g 1084) (16 * i) ∧ g 32 = BitVec.ofNat 64 ys.length ∧
    g 33 = BitVec.ofNat 64 i ∧ g 34 = BitVec.ofNat 64 (ys.length - i)

/-- **Pair `i` against the last kept** (1739), after a duplicate: region 7 (ghost 104) at pair `i`, region 8 (105) at
the last kept, `w - 1`; `16 w` in RCX (41), `n - i` in R14 (31), `w` at `112(%rsp)` (1014). -/
def Q1739 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap ys i w zs, DCtx L g d L0 p ks cap ys ∧ 1 ≤ w ∧ w < i ∧ i < ys.length ∧ DInv ys i zs ∧
    zs.length = w ∧ PairsAt d.dmem (g 1084) (zs ++ ys.drop w) ∧ g 104 = off (g 1084) (16 * i) ∧
    g 105 = off (g 1084) (16 * (w - 1)) ∧ g 41 = BitVec.ofNat 64 (16 * w) ∧ g 31 = BitVec.ofNat 64 (ys.length - i) ∧
    g 1014 = BitVec.ofNat 64 w

/-- **Pair `i` done** (1732), after a duplicate: RAX (31) at pair `i`, `n - i` in R14 (32), `w` kept (1014). -/
def Q1732 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap ys i w zs, DCtx L g d L0 p ks cap ys ∧ 1 ≤ w ∧ w ≤ i ∧ i < ys.length ∧ DInv ys (i + 1) zs ∧
    zs.length = w ∧ PairsAt d.dmem (g 1084) (zs ++ ys.drop w) ∧ g 31 = off (g 1084) (16 * i) ∧
    g 32 = BitVec.ofNat 64 (ys.length - i) ∧ g 1014 = BitVec.ofNat 64 w

/-- The context with the ghosts it reads and the blocks' bytes kept. -/
theorem DCtx.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData}
    {L0 : List (BitVec 64 × Nat)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat} {ys : List (Nat × Nat)}
    (h : DCtx L g d L0 p ks cap ys) (h1084 : g' 1084 = g 1084) (h1082 : g' 1082 = g 1082)
    (h1083 : g' 1083 = g 1083) (h1080 : g' 1080 = g 1080)
    (hk : ∀ q, InBlk L0 q → d'.dmem.get? q = d.dmem.get? q) : DCtx L g' d' L0 p ks cap ys := by
  obtain ⟨hL, hblks, hc, h63, h2, hd, hcap, hlt, hbg⟩ := h
  refine ⟨by rw [h1084]; exact hL, ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ hk).1, hblks.2.1, hblks.2.2⟩,
    hc, h63, h2, hd, by rw [h1080]; exact hcap, hlt, hbg.keep h1082 h1083⟩

/-- A byte of the older blocks is one of `L`'s. -/
theorem DCtx.l0 {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    {L0 : List (BitVec 64 × Nat)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat} {ys : List (Nat × Nat)}
    (h : DCtx L g d L0 p ks cap ys) {P : BitVec 64 → Prop} (hk : ∀ q, InBlk L q → P q) : ∀ q, InBlk L0 q → P q :=
  fun q hq => hk q (h.1 ▸ InBlk.cons hq _)

/-- The buffer's pairs with the blocks' bytes kept. -/
theorem DCtx.pairs {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    {L0 : List (BitVec 64 × Nat)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat} {ys : List (Nat × Nat)}
    (h : DCtx L g d L0 p ks cap ys) (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) {B : List (Nat × Nat)}
    (hB : B.length = ys.length) (hp : PairsAt d.dmem (g 1084) B) : PairsAt d'.dmem (g 1084) B := by
  obtain ⟨hL, -, hc, -⟩ := h
  have hnw := hp.1
  unfold NoWrap at hnw
  exact hp.keep fun o ho => hk _ (InL.byte ⟨_, hL ▸ List.mem_cons_self, Nat.le_refl _, by dsimp only; omega⟩ hp.1 ho)

/-- **The shapes reached** (to 1654): the kept pairs `dedupAdj ys`, `w` of them. -/
theorem q1654_of {σ : RtState} {L : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}
    {L0 : List (BitVec 64 × Nat)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat} {ys zs X : List (Nat × Nat)}
    (hc : DCtx L g' d L0 p ks cap ys) (hz : zs = dedupAdj ys) (hpos : 0 < zs.length) (hzl : zs.length ≤ ys.length)
    (hp : PairsAt d.dmem (g' 1084) (zs ++ X)) (h1014 : g' 1014 = BitVec.ofNat 64 zs.length)
    (h31 : g' 31 = BitVec.ofNat 64 (24 * zs.length)) (h1023 : g' 1023 = off (g' 1084) (16 * zs.length)) :
    Q1654 σ L g' d := by
  obtain ⟨hL, hblks, hcap, h63, -, hd, h1080, -, hbg⟩ := hc
  rw [hd] at hz
  subst hz
  exact ⟨L0, p, ks, cap, hL, hblks, h63, hpos, by omega, hp.prefix, h1080, h1014, h31, h1023, hbg⟩

/-- `24 w` as the code forms it, a word. -/
theorem r24_ofNat {w : Nat} (hb : w ≤ 384307168202282325) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * w) := by
  apply BitVec.eq_of_toNat_eq
  rw [r24_toNat (by rw [toNat_ofNat_lt (by omega)]; exact hb), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The dedup's start** (1708 to 1720): pair 1 against pair 0. -/
theorem e1708_1720 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1708 (BaseB rt S σ0 m0 a c1708 QSorted) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write} (hok : leafOk c1708 (.edge c1720 7 (some σl) (some wl)) lf = true)
    (s103 : sv σl 103 = .bin .sub .W64 (.bin .add .W64 (.lit 32) (.var 1084)) (.lit 32)) (s1014 : sv σl 1014 = .lit 1)
    (s31 : sv σl 31 = .var 31) (s32 : sv σl 32 = .var 32) (s1080 : sv σl 1080 = .var 1080)
    (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083) (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1708.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720)
      (gOf (sigmaOf c1708 c1720 lf.S) (c1708.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1708.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1708.labels = labsF := rfl
  have hrs : c1720.rs = rsF ++ [(103, 32)] := rfl
  have hpos : c1720.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1720.rs.length - 7)).all c1720.born.contains = true := by decide
  have hbd : c1720.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1708.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, hL, hblks, hc, h63, h2, hpr, hd, h1080, h31, h32, hbg⟩ := hq
  have hctx : DCtx L g st.data L0 p ks cap ys := ⟨hL, hblks, hc, h63, h2, hd, h1080, fun i hi => hpr.lt hi, hbg⟩
  have g1084 : gOf (sigmaOf c1708 c1720 lf.S) (c1708.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  have g103 : gOf (sigmaOf c1708 c1720 lf.S) (c1708.envAt k g st.data) 103 = g 1084 := by
    rw [gv, s103]
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 1084)) (BitVec.ofNat 64 32) = _
    rw [add_eq, sub_eq, BitVec.add_comm, BitVec.add_sub_cancel]
  have hnwB : NoWrap (g 1084) (16 * cap) := (hs'.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
  unfold NoWrap at hnwB
  have hpr' := hctx.pairs hk rfl hpr
  have hys : [ys.getD 0 (0, 0)] ++ ys.drop 1 = ys := by
    have := take_snoc (ys := ys) (i := 0) (by omega)
    rw [List.take_zero, List.nil_append] at this
    rw [← this, List.take_append_drop]
  refine ⟨fun r b n h7 hb => ?_, fun r r2 b n b2 n2 h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, ys, 1, [ys.getD 0 (0, 0)],
    hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk), le_refl _, by omega, DInv.one (by omega), rfl,
    by rw [g1084, hys]; exact hpr', by rw [g103, g1084]; exact (BitVec.add_zero _).symm, by rw [gv, s1014]; rfl,
    by rw [gv, s31]; exact h31, by rw [gv, s32, show ys.length - 1 - 1 = ys.length - 2 by omega]; exact h32⟩
  obtain rfl := only7 rfl h7 hb
  rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨_, hL ▸ List.mem_cons_self, by rw [g103], by rw [g103]; dsimp only; omega⟩

/-- Pairs `j - 1` and `j` at `c1720`'s region 7. -/
theorem loads1720 {g : Nat → BitVec 64} {d : MachineData} {ys zs : List (Nat × Nat)} {j : Nat}
    (hp : PairsAt d.dmem (g 1084) (zs ++ ys.drop j)) (hzl : zs.length = j) (h1 : 1 ≤ j) (hj : j < ys.length)
    (h103 : g 103 = off (g 1084) (16 * (j - 1))) (hd : DInv ys j zs) :
    (c1720.envAt k g d).load 7 0 8 = BitVec.ofNat 64 (ys.getD (j - 1) (0, 0)).1 ∧
      (c1720.envAt k g d).load 7 8 8 = BitVec.ofNat 64 (ys.getD (j - 1) (0, 0)).2 ∧
      (c1720.envAt k g d).load 7 16 8 = BitVec.ofNat 64 (ys.getD j (0, 0)).1 ∧
      (c1720.envAt k g d).load 7 24 8 = BitVec.ofNat 64 (ys.getD j (0, 0)).2 := by
  have hb : (c1720.envAt k g d).base 7 = off (g 1084) (16 * (j - 1)) := by
    rw [Env.base_eq (region7 rfl g)]; exact h103
  have hlen : (zs ++ ys.drop j).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have e0 : (zs ++ ys.drop j).getD (j - 1 + 0) (0, 0) = ys.getD (j - 1) (0, 0) := by
    rw [Nat.add_zero, buf_lo (by omega), ← hd.2.2, hzl]
  have e1 : (zs ++ ys.drop j).getD (j - 1 + 1) (0, 0) = ys.getD j (0, 0) := by
    rw [Nat.sub_add_cancel h1, buf_hi hzl (Nat.le_refl _)]
  obtain ⟨l0, l8⟩ := pair_load (env := c1720.envAt k g d) (t := 0) (o := 0) (o8 := 8) hp hb (by omega) rfl rfl
  obtain ⟨l16, l24⟩ := pair_load (env := c1720.envAt k g d) (t := 1) (o := 16) (o8 := 24) hp hb (by omega) rfl rfl
  rw [e0] at l0 l8
  rw [e1] at l16 l24
  exact ⟨l0, l8, l16, l24⟩

/-- Pair `j` new (1720 to 1714). -/
theorem e1720_1714 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write} (hok : leafOk c1720 (.edge c1714 7 (some σl) (some wl)) lf = true)
    (s31 : sv σl 31 = .ptr 7 32) (s32 : sv σl 32 = .var 31) (s33 : sv σl 33 = .bin .add .W64 (.var 1014) (.lit 1))
    (s34 : sv σl 34 = .var 32) (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083)
    (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1720.envAt k g st.data) k st')
    (hne : (c1720.envAt k g st.data).load 7 16 8 ≠ (c1720.envAt k g st.data).load 7 0 8 ∨
      (c1720.envAt k g st.data).load 7 24 8 ≠ (c1720.envAt k g st.data).load 7 8 8) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1714 (BaseB rt S σ0 m0 a c1714 Q1714)
      (gOf (sigmaOf c1720 c1714 lf.S) (c1720.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1720.rs = rsF ++ [(103, 32)] := rfl
  have hlabA : c1720.labels = labsF := rfl
  have hrs : c1714.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1714.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1714.rs.length - 7)).all c1714.born.contains = true := by decide
  have hbd : c1714.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1720.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, j, zs, hctx, h1, hj, hd, hzl, hpr, h103, h1014, h31, h32⟩ := hq
  obtain ⟨l0, l8, l16, l24⟩ := loads1720 (k := k) (d := st.data) hpr hzl h1 hj h103 hd
  have hlen : (zs ++ ys.drop j).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have hne' : ys.getD (j - 1) (0, 0) ≠ ys.getD j (0, 0) := fun he => by
    rw [l0, l8, l16, l24, he] at hne
    exact hne.elim (· rfl) (· rfl)
  have g1084 : gOf (sigmaOf c1720 c1714 lf.S) (c1720.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  have hnwB : NoWrap (g 1084) (16 * cap) := (hs'.2.2.1.2 _ (hctx.1 ▸ List.mem_cons_self)).2.1.2.1
  unfold NoWrap at hnwB
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, ys, j + 1, zs ++ [ys.getD j (0, 0)],
    hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk), by omega, by omega, hd.new h1 hj hne',
    by rw [List.length_append, hzl]; rfl, ?_, ?_, by rw [gv, s32]; exact h31, ?_, by rw [gv, s34]; show g 32 = _; rw [h32]; congr 1; omega⟩
  · rw [g1084, ← buf_next hj]
    exact hctx.pairs hk hlen hpr
  · rw [gv, s31, g1084]
    show (c1720.envAt k g st.data).base 7 + BitVec.ofInt 64 32 = _
    rw [Env.base_eq (region7 rfl g), h103, off, off, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · rw [gv, s33]
    show BinOp.apply .add .W64 (g 1014) (BitVec.ofNat 64 1) = _
    rw [add_eq, h1014, ← BitVec.ofNat_add]

end

/-! ## Words and conditions -/

/-- `off b (o + d)` is `off b o` moved on by `d`. -/
theorem off_split (b : BitVec 64) (o d : Nat) : off b (o + d) = off b o + BitVec.ofNat 64 d :=
  (off_add_ofNat b o d).symm

/-- A word less 16, the slot before. -/
theorem off_prev (b : BitVec 64) {w : Nat} (hw : 1 ≤ w) :
    b + BitVec.ofNat 64 (16 * w) - BitVec.ofNat 64 16 = off b (16 * (w - 1)) := by
  rw [show 16 * w = 16 * (w - 1) + 16 by omega]
  exact (congrArg (· - BitVec.ofNat 64 16) (off_split b (16 * (w - 1)) 16)).trans (BitVec.add_sub_cancel _ _)

theorem xor_eq (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, low, ext]

section
variable [Kraken.Labels] {env : Env}

/-- `vpxor; vptest` of two words: equal. -/
theorem c_xz (x y : Sym) :
    SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 x y) (.bin .xor .W64 x y)) (.lit 0)) =
      (x.eval env == y.eval env) := by
  simp only [SBool.eval, Sym.eval, cmp_eq, LayoutOf.DyingNext.and_self, xor_eq]
  by_cases h : x.eval env = y.eval env
  · simp [h]
  · have : ¬(x.eval env ^^^ y.eval env = BitVec.ofNat 64 0) := fun he => h (BitVec.xor_eq_zero_iff.mp he)
    simp [h, this]

/-- `sub $1; je`. -/
theorem c_sub1_t {v : Sym} (h : SBool.eval env (.cmp .eq .W64 (.bin .sub .W64 v (.lit 1)) (.lit 0)) = true) :
    v.eval env = BitVec.ofNat 64 1 := by
  have := c_eq_t h
  simp only [Sym.eval, sub_eq] at this
  rw [← BitVec.sub_add_cancel (v.eval env) (BitVec.ofNat 64 1), this]
  rfl

theorem c_sub1_f {v : Sym} (h : SBool.eval env (.cmp .eq .W64 (.bin .sub .W64 v (.lit 1)) (.lit 0)) = false) :
    v.eval env ≠ BitVec.ofNat 64 1 := fun he => by
  have := c_eq_f h
  simp only [Sym.eval, sub_eq, he] at this
  exact this rfl

end

/-- A word `ofNat n` of a count is `1` exactly when the count is. -/
theorem ofNat_eq_one {n : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n = BitVec.ofNat 64 1 ↔ n = 1 :=
  ⟨fun h => ofNat_inj hn (by decide) h, fun h => by rw [h]⟩

/-- A count's word is zero exactly when the count is. -/
theorem ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n = BitVec.ofNat 64 0 ↔ n = 0 :=
  ⟨fun h => ofNat_inj hn (by decide) h, fun h => by rw [h]⟩

/-! ## To the second phase -/

/-- **`c1739`'s regions**: 7 at pair `i`, 8 at the last kept pair and the slot after it. -/
theorem regions1739 (g : Nat → BitVec 64) :
    (c1739.regions g)[7]? = some (g 104, 16) ∧ (c1739.regions g)[8]? = some (g 105, 32) ∧
      ∀ r, 9 ≤ r → (c1739.regions g)[r]? = none := by
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [Cut.regions_get, show c1739.rs = rsF ++ [(104, 16), (105, 32)] from rfl, rsF_eq]; rfl
  · rw [Cut.regions_get, show c1739.rs = rsF ++ [(104, 16), (105, 32)] from rfl, rsF_eq]; rfl
  · rw [Cut.regions_get, List.getElem?_eq_none (by rw [show c1739.rs.length = 9 from rfl]; omega)]; rfl

/-- **At pair `i` after a duplicate** (to 1739): `c1739`'s regions in the buffer and apart, its aliases, `Q1739`. -/
theorem to1739 [Host] {k : Nat} {σ : RtState} {L : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}
    {L0 : List (BitVec 64 × Nat)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat} {ys zs : List (Nat × Nat)}
    {i w : Nat} (hctx : DCtx L g' d L0 p ks cap ys) (hnw : NoWrap (g' 1084) (16 * cap)) (hw1 : 1 ≤ w) (hwi : w < i)
    (hi : i < ys.length) (hd : DInv ys i zs) (hzl : zs.length = w)
    (hpr : PairsAt d.dmem (g' 1084) (zs ++ ys.drop w)) (h104 : g' 104 = off (g' 1084) (16 * i))
    (h105 : g' 105 = off (g' 1084) (16 * (w - 1))) (h41 : g' 41 = BitVec.ofNat 64 (16 * w))
    (h31 : g' 31 = BitVec.ofNat 64 (ys.length - i)) (h1014 : g' 1014 = BitVec.ofNat 64 w) :
    (∀ r b n, 7 ≤ r → (c1739.regions g')[r]? = some (b, n) →
        ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b n b2 n2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (c1739.regions g')[r]? = some (b, n) →
        (c1739.regions g')[r2]? = some (b2, n2) → (r ∉ c1739.ro ∨ r2 ∉ c1739.ro) → Apart b n b2 n2) ∧
      (∀ q ∈ c1739.aliases, q.1.eval (c1739.envAt k g' d) =
        (c1739.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      Q1739 σ L g' d := by
  have hL := hctx.1
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  unfold NoWrap at hnw
  have t104 : (g' 104).toNat = (g' 1084).toNat + 16 * i := by rw [h104]; exact off_toNat (by omega)
  have t105 : (g' 105).toNat = (g' 1084).toNat + 16 * (w - 1) := by rw [h105]; exact off_toNat (by omega)
  obtain ⟨r7, r8, r9⟩ := regions1739 g'
  have hr : ∀ r b n, 7 ≤ r → (c1739.regions g')[r]? = some (b, n) → (r = 7 ∧ b = g' 104 ∧ n = 16) ∨
      (r = 8 ∧ b = g' 105 ∧ n = 32) := fun r b n h7 hb => by
    rcases Nat.lt_or_ge r 9 with h9 | h9
    · obtain rfl | rfl : r = 7 ∨ r = 8 := by omega
      · rw [r7, Option.some.injEq, Prod.mk.injEq] at hb
        exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
      · rw [r8, Option.some.injEq, Prod.mk.injEq] at hb
        exact .inr ⟨rfl, hb.1.symm, hb.2.symm⟩
    · rw [r9 r h9] at hb; cases hb
  have hal : ∀ q ∈ c1739.aliases, q.1.eval (c1739.envAt k g' d) = g' 1084 + g' 41 := by
    intro q hq
    simp only [c1739, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [Sym.eval_mkAdd64, Sym.eval_mkBin, Sym.eval, envAt_vars, mul_eq, BitVec.mul_one]
    exact BitVec.add_comm _ _
  refine ⟨fun r b n h7 hb => ?_, fun r r2 b n b2 n2 h7 h72 hne hb hb2 _ => ?_, fun q hq => ?_,
    L0, p, ks, cap, ys, i, w, zs, hctx, hw1, hwi, hi, hd, hzl, hpr, h104, h105, h41, h31, h1014⟩
  · rcases hr r b n h7 hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨_, hL ▸ List.mem_cons_self, by dsimp only; rw [t104]; omega, by dsimp only; rw [t104]; omega⟩
    · exact ⟨_, hL ▸ List.mem_cons_self, by dsimp only; rw [t105]; omega, by dsimp only; rw [t105]; omega⟩
  · unfold Apart
    rcases hr r b n h7 hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hr r2 b2 n2 h72 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · rw [t104, t105]; omega
    · rw [t104, t105]; omega
    · exact absurd rfl hne
  · rw [hal q hq]
    have h816 : q.2.1 = 8 ∧ q.2.2 = 16 := by
      simp only [c1739, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hb8 : (c1739.envAt k g' d).base 8 = g' 105 := Env.base_eq r8
    rw [h816.1, h816.2, hb8, h105, h41, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, off_add_ofNat,
      show 16 * (w - 1) + 16 = 16 * w by omega]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- A duplicate before the last pair (1720 to 1739): the second phase from pair `j + 1`. -/
theorem e1720_1739 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1720 (.edge c1739 7 (some σl) (some wl)) lf = true)
    (s104 : sv σl 104 = .ptr 7 32) (s41 : sv σl 41 = .bin .shl .W64 (.var 1014) (.lit 4)) (s31 : sv σl 31 = .var 32)
    (s105 : sv σl 105 = .bin .sub .W64 (.bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))) (.lit 16))
    (s1014 : sv σl 1014 = .var 1014) (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083)
    (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1720.envAt k g st.data) k st')
    (he1 : (c1720.envAt k g st.data).load 7 16 8 = (c1720.envAt k g st.data).load 7 0 8)
    (he2 : (c1720.envAt k g st.data).load 7 24 8 = (c1720.envAt k g st.data).load 7 8 8)
    (hmore : (BinOp.apply .add .W64 (g 1014) (BitVec.ofNat 64 1)).toNat < (g 31).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739)
      (gOf (sigmaOf c1720 c1739 lf.S) (c1720.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1720.rs = rsF ++ [(103, 32)] := rfl
  have hlabA : c1720.labels = labsF := rfl
  have hrs : c1739.rs = rsF ++ [(104, 16), (105, 32)] := rfl
  have hpos : c1739.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1739.rs.length - 7)).all c1739.born.contains = true := by decide
  have hbd : c1739.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1720.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, j, zs, hctx, h1, hj, hd, hzl, hpr, h103, h1014, h31, h32⟩ := hq
  obtain ⟨l0, l8, l16, l24⟩ := loads1720 (k := k) (d := st.data) hpr hzl h1 hj h103 hd
  have hlen : (zs ++ ys.drop j).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hlt := hctx.2.2.2.2.2.2.2.1
  have hjn : j + 1 < ys.length := by
    rw [h1014, h31, add_eq, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hmore
    exact hmore
  have heq : ys.getD (j - 1) (0, 0) = ys.getD j (0, 0) := by
    rw [l0, l16] at he1
    rw [l8, l24] at he2
    exact (pair_eq (hlt j hj) (hlt (j - 1) (by omega)) he1 he2).symm
  have g1084 : gOf (sigmaOf c1720 c1739 lf.S) (c1720.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  have hnwB : NoWrap (g 1084) (16 * cap) := (hs'.2.2.1.2 _ (hctx.1 ▸ List.mem_cons_self)).2.1.2.1
  have hnw' := hnwB
  unfold NoWrap at hnw'
  have g41 : gOf (sigmaOf c1720 c1739 lf.S) (c1720.envAt k g st.data) 41 = BitVec.ofNat 64 (16 * j) := by
    rw [gv, s41]
    show BinOp.apply .shl .W64 (g 1014) (BitVec.ofNat 64 4) = _
    rw [h1014, shl4_ofNat (by omega)]
  have g104 : gOf (sigmaOf c1720 c1739 lf.S) (c1720.envAt k g st.data) 104 = off (g 1084) (16 * (j + 1)) := by
    rw [gv, s104]
    show (c1720.envAt k g st.data).base 7 + BitVec.ofInt 64 32 = _
    rw [Env.base_eq (region7 rfl g), h103, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, off_add_ofNat]
    congr 2
    omega
  have g105 : gOf (sigmaOf c1720 c1739 lf.S) (c1720.envAt k g st.data) 105 = off (g 1084) (16 * (j - 1)) := by
    rw [gv, s105]
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 1084) (BinOp.apply .shl .W64 (g 1014) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 16) = _
    rw [h1014, shl4_ofNat (by omega), add_eq, sub_eq, off_prev _ h1]
  have g31 : gOf (sigmaOf c1720 c1739 lf.S) (c1720.envAt k g st.data) 31 = BitVec.ofNat 64 (ys.length - (j + 1)) := by
    rw [gv, s31]
    show g 32 = _
    rw [h32]
    congr 1
    omega
  obtain ⟨t1, t2, t3, t4⟩ := to1739 (k := k) (σ := σ) (hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk))
    (by rw [g1084]; exact hnwB) h1 (Nat.lt_succ_self j) hjn (hd.dup h1 hj heq) hzl
    (by rw [g1084]; exact hctx.pairs hk hlen hpr) (by rw [g1084]; exact g104) (by rw [g1084]; exact g105) g41 g31
    (by rw [gv, s1014]; exact h1014)
  exact ⟨t1, t2, t3, (fun _ hq => by cases hq), t4⟩

/-- A duplicate at the last pair (1720 to 1654): the dedup ends. -/
theorem e1720_1654 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1720 (.edge c1654 7 (some σl) (some wl)) lf = true)
    (s31 : sv σl 31 = r24 (.var 1014))
    (s1023 : sv σl 1023 = .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4)))
    (s1014 : sv σl 1014 = .var 1014) (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083)
    (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1720.envAt k g st.data) k st')
    (he1 : (c1720.envAt k g st.data).load 7 16 8 = (c1720.envAt k g st.data).load 7 0 8)
    (he2 : (c1720.envAt k g st.data).load 7 24 8 = (c1720.envAt k g st.data).load 7 8 8)
    (hend : ¬(BinOp.apply .add .W64 (g 1014) (BitVec.ofNat 64 1)).toNat < (g 31).toNat)
    (hb : (g 1014).toNat ≤ 384307168202282325) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654)
      (gOf (sigmaOf c1720 c1654 lf.S) (c1720.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1720.rs = rsF ++ [(103, 32)] := rfl
  have hlabA : c1720.labels = labsF := rfl
  have hrs : c1654.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1654.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1654.rs.length - 7)).all c1654.born.contains = true := by decide
  have hbd : c1654.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1720.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, j, zs, hctx, h1, hj, hd, hzl, hpr, h103, h1014, h31, h32⟩ := hq
  obtain ⟨l0, l8, l16, l24⟩ := loads1720 (k := k) (d := st.data) hpr hzl h1 hj h103 hd
  have hlen : (zs ++ ys.drop j).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hlt := hctx.2.2.2.2.2.2.2.1
  have hjn : j + 1 = ys.length := by
    rw [h1014, h31, add_eq, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hend
    omega
  have heq : ys.getD (j - 1) (0, 0) = ys.getD j (0, 0) := by
    rw [l0, l16] at he1
    rw [l8, l24] at he2
    exact (pair_eq (hlt j hj) (hlt (j - 1) (by omega)) he1 he2).symm
  have hd' := hd.dup h1 hj heq
  rw [hjn] at hd'
  have g1084 : gOf (sigmaOf c1720 c1654 lf.S) (c1720.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  rw [h1014, toNat_ofNat_lt (by omega)] at hb
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    q1654_of (hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk)) hd'.last (by omega) (by omega)
      (by rw [g1084]; exact hctx.pairs hk hlen hpr) (by rw [gv, s1014, hzl]; exact h1014) ?_ ?_⟩
  · rw [gv, s31, hzl]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 1014) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 1014) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    rw [h1014, r24_ofNat hb]
  · rw [gv, s1023, g1084, hzl]
    show BinOp.apply .add .W64 (g 1084) (BinOp.apply .shl .W64 (g 1014) (BitVec.ofNat 64 4)) = _
    rw [h1014]
    exact slot_eq (by omega)

/-- **Comparing pair `j`** (`c1720`): new (1714), a duplicate (1739), or the dedup's end (1654); the other leaves
cannot happen but the capacity overflow's stop. -/
theorem step_c1720 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1714 (BaseB rt S σ0 m0 a c1714 Q1714) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654) g st) st := by
  have hw := w1720_ok
  rw [w1720] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, -, -, -, h7, h8⟩ := hw
  have h7' := h7
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h7'
  obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
  have hj : (g 1014).toNat ≠ 0 := by
    obtain ⟨L0, p, ks, cap, ys, j, zs, hctx, hj1, hjn, -, -, -, -, h1014, -⟩ := hq
    have := hctx.2.2.1
    have := hctx.2.2.2.1
    rw [h1014, toNat_ofNat_lt (by omega)]
    omega
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1720
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, .inl (e1720_1714 h hS hA h1 rfl rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h1]; rfl) hl (.inl (c_ne_t hl.2.1.1)))⟩),
     fun st' hl => .done _ (.inr ⟨_, .inl (e1720_1714 h hS hA h2 rfl rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h2]; rfl) hl (.inr (c_ne_t hl.2.1.1)))⟩),
     fun st' hl => .done _ (.inr ⟨_, .inr (.inr (e1720_1654 h hS hA h3 rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h3]; rfl) hl (c_ne_f hl.2.1.2.2.2.2.1) (c_ne_f hl.2.1.2.2.2.1)
        (c_nlt_t hl.2.1.2.2.1) (c_le_t hl.2.1.2.1)))⟩),
     fun st' hl => (hj (by rw [show g 1014 = _ from c_eq_t hl.2.1.1]; rfl)).elim,
     fun st' hl => (c_r24_f hl.2.1.2.2.1 hj (c_le_t hl.2.1.2.2.2.1)).elim,
     fun st' hl => (c_r24_f hl.2.1.2.2.1 hj (c_le_t hl.2.1.2.2.2.1)).elim,
     fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h7'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, .inr (.inl (e1720_1739 h hS hA h8 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h8]; rfl) hl (c_ne_f hl.2.1.2.2.1) (c_ne_f hl.2.1.2.1)
        (c_nlt_f hl.2.1.1)))⟩), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
