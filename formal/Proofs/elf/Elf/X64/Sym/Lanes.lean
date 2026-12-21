module

public import Elf.X64.Sym.Smart

/-!
# Lanes of vector values

The executor gives a vector result as the list of its 64-bit lanes (`NativeRustcX64.Sym.Exec`,
"Vector values"); `VecOk env ls x` says that the lanes `ls` are the vector `x`'s. This module
reads Kraken's vector functions lane by lane, by their bits: a vector of lanes (`BitVec.ofLanes`,
`getLsbD_ofLanes`, which reads Kraken's lane maps and shuffles), lanes combined by a function
(`BitVec.packedBinOp`, a well-founded recursion read by its unfolding, `extractLsb'_packedBinOp`),
a bitwise function given by its truth table (`BitVec.ternaryLogic`, `getLsbD_ternaryLogic`). It
proves the builders' lanes (`VecOk.mkLanes`, `VecOk.zipL`, `VecOk.ofDwords`, `eval_ternSym`), and
the lanes of a register Kraken reads or writes at a width (`VecOk.take`, `VecOk.zeroExtend`,
`VecOk.replaceLow`).
-/

namespace NativeRustcX64.Sym

public section

/-! ## Lanes of bit vectors -/

/-- Dword `k` of a vector. -/
@[expose] def dw32 {n : Nat} (x : BitVec n) (k : Nat) : BitVec 32 := x.extractLsb' (32 * k) 32

theorem getLsbD_lane64 {n : Nat} (x : BitVec n) (j i : Nat) :
    (lane64 x j).getLsbD i = (decide (i < 64) && x.getLsbD (64 * j + i)) := by
  simp [lane64]

theorem getLsbD_dw32 {n : Nat} (x : BitVec n) (k i : Nat) :
    (dw32 x k).getLsbD i = (decide (i < 32) && x.getLsbD (32 * k + i)) := by
  simp [dw32]

/-- A lane is its two dwords. -/
theorem lane64_eq_dw32 {n : Nat} (x : BitVec n) (j : Nat) :
    lane64 x j = dw32 x (2 * j + 1) ++ dw32 x (2 * j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, BitVec.getLsbD_append, getLsbD_dw32, getLsbD_dw32]
  by_cases h : i < 32
  · simp [h, hi, show 32 * (2 * j) + i = 64 * j + i by omega]
  · simp [h, hi, show i - 32 < 32 by omega, show 32 * (2 * j + 1) + (i - 32) = 64 * j + i by omega]

theorem lane64_and {n : Nat} (x y : BitVec n) (j : Nat) :
    lane64 (x &&& y) j = lane64 x j &&& lane64 y j := by
  simp [lane64, BitVec.extractLsb'_and]

theorem lane64_or {n : Nat} (x y : BitVec n) (j : Nat) :
    lane64 (x ||| y) j = lane64 x j ||| lane64 y j := by
  simp [lane64, BitVec.extractLsb'_or]

theorem lane64_xor {n : Nat} (x y : BitVec n) (j : Nat) :
    lane64 (x ^^^ y) j = lane64 x j ^^^ lane64 y j := by
  simp [lane64, BitVec.extractLsb'_xor]

theorem lane64_not {n : Nat} (x : BitVec n) {j : Nat} (h : 64 * j + 64 ≤ n) :
    lane64 (~~~x) j = ~~~lane64 x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    show 64 * j + i < n by omega]

/-- **The lanes of a vector given lane by lane** (`BitVec.ofLanes`): bit `i` is bit `i % c` of
lane `i / c`. -/
theorem getLsbD_ofLanes (w c : Nat) (f : Nat → BitVec c) (hc : 0 < c) (i : Nat) :
    (BitVec.ofLanes w c f).getLsbD i =
      (decide (i < w) && decide (i / c < w / c) && (f (i / c)).getLsbD (i % c)) := by
  have step : ∀ (L : List Nat) (acc : BitVec w), (L.foldl
      (fun acc k => acc ||| ((f k).setWidth w <<< (c * k))) acc).getLsbD i =
      (acc.getLsbD i || L.any fun k =>
        decide (i < w) && decide (c * k ≤ i) && decide (i < c * k + c) &&
          (f k).getLsbD (i - c * k)) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons k L ih =>
      intro acc
      rw [List.foldl_cons, ih, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, List.any_cons, Bool.or_assoc]
      congr 2
      by_cases h1 : i < w
      · by_cases h2 : c * k ≤ i
        · rw [decide_eq_true h1, decide_eq_false (Nat.not_lt.mpr h2),
            decide_eq_true (show i - c * k < w by omega), decide_eq_true h2]
          by_cases h3 : i < c * k + c
          · rw [decide_eq_true h3]
            simp only [Bool.true_and, Bool.not_false, Bool.and_true]
          · rw [decide_eq_false h3, BitVec.getLsbD_of_ge (f k) (i - c * k) (by omega)]
            simp only [Bool.and_false]
        · rw [decide_eq_true (show i < c * k by omega), decide_eq_false h2]
          simp only [Bool.not_true, Bool.and_false, Bool.false_and]
      · rw [decide_eq_false h1]
        simp only [Bool.false_and]
  unfold BitVec.ofLanes
  rw [step, BitVec.getLsbD_zero, Bool.false_or]
  have hk : ∀ k, (c * k ≤ i ∧ i < c * k + c) ↔ k = i / c := by
    intro k
    constructor
    · intro ⟨h1, h2⟩
      apply Nat.le_antisymm
      · exact (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; exact h1)
      · have := (Nat.div_lt_iff_lt_mul hc).mpr
          (show i < (k + 1) * c by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact h2)
        omega
    · rintro rfl
      have h1 := Nat.mod_add_div i c
      have h2 := Nat.mod_lt i hc
      generalize c * (i / c) = t at h1 ⊢
      omega
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hkw, ⟨⟨hiw, h1⟩, h2⟩, hb⟩
    obtain rfl := (hk k).mp ⟨h1, h2⟩
    refine ⟨⟨hiw, hkw⟩, ?_⟩
    rw [Nat.mod_def]
    exact hb
  · rintro ⟨⟨hiw, hkw⟩, hb⟩
    obtain ⟨h1, h2⟩ := (hk (i / c)).mpr rfl
    refine ⟨i / c, hkw, ⟨⟨hiw, h1⟩, h2⟩, ?_⟩
    rwa [Nat.mod_def] at hb

theorem lane64_ofLanes (w : Nat) (f : Nat → BitVec 64) {j : Nat} (h : 64 * j + 64 ≤ w) :
    lane64 (BitVec.ofLanes w 64 f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, getLsbD_ofLanes w 64 f (by decide)]
  have h1 : (64 * j + i) / 64 = j := by omega
  have h2 : (64 * j + i) % 64 = i := by omega
  simp [h1, h2, hi, show 64 * j + i < w by omega, show j < w / 64 by omega]

theorem dw32_ofLanes (w : Nat) (f : Nat → BitVec 32) {k : Nat} (h : 32 * k + 32 ≤ w) :
    dw32 (BitVec.ofLanes w 32 f) k = f k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_dw32, getLsbD_ofLanes w 32 f (by decide)]
  have h1 : (32 * k + i) / 32 = k := by omega
  have h2 : (32 * k + i) % 32 = i := by omega
  simp [h1, h2, hi, show 32 * k + i < w by omega, show k < w / 32 by omega]

/-- **Kraken's lane-wise operation, lane by lane.** `BitVec.packedBinOp` is a well-founded
recursion that `simp` does not unfold; this reads it by its unfolding equation. -/
theorem extractLsb'_packedBinOp (c : Nat) (op : BitVec c → BitVec c → BitVec c) (hc : 0 < c) :
    ∀ (w : Nat) (a b : BitVec w) (k : Nat), c * k + c ≤ w →
      (BitVec.packedBinOp c op a b).extractLsb' (c * k) c =
        op (a.extractLsb' (c * k) c) (b.extractLsb' (c * k) c) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro a b k hk
    have hcw : ¬(c = 0 ∨ w < c) := by omega
    rw [BitVec.packedBinOp]
    simp only [hcw, ↓reduceDIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and]
    show (decide (c * k + i < w) && (BitVec.append _ _).getLsbD (c * k + i)) = _
    rw [show ∀ {n m} (x : BitVec n) (y : BitVec m), BitVec.append x y = x ++ y from fun _ _ => rfl,
      BitVec.getLsbD_append, decide_eq_true (by omega : c * k + i < w), Bool.true_and]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, hi, ↓reduceIte]
      simp [BitVec.take]
    | succ k =>
      rw [Nat.mul_succ] at hk ⊢
      rw [ite_neg (by omega)]
      have := ih (w - c) (by omega) (a.drop c) (b.drop c) k (by omega)
      have hb := congrArg (fun x => x.getLsbD i) this
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at hb
      rw [show c * k + c + i - c = c * k + i by omega, hb]
      have hd : ∀ x : BitVec w, (x.drop c).extractLsb' (c * k) c = x.extractLsb' (c * k + c) c := by
        intro x
        apply BitVec.eq_of_getLsbD_eq
        intro i' hi'
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.drop,
          BitVec.getLsbD_extractLsb', decide_eq_true (show c * k + i' < w - c by omega),
          Bool.true_and, show c + (c * k + i') = c * k + c + i' by omega]
      rw [hd a, hd b]

/-! ## Bitwise functions by their truth table -/

/-- The bit `BitVec.ternaryLogic` gives for the input bits `x`, `y`, `z`. -/
@[expose] def tlBit (imm : BitVec 8) (x y z : Bool) : Bool :=
  (List.range 8).foldl (fun acc k =>
    if imm.getLsbD k then
      acc || ((if k / 4 % 2 == 1 then x else !x) && (if k / 2 % 2 == 1 then y else !y) &&
        (if k % 2 == 1 then z else !z))
    else acc) false

theorem getLsbD_ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (i : Nat) :
    (BitVec.ternaryLogic a b c imm).getLsbD i =
      (decide (i < w) && tlBit imm (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)) := by
  have step : ∀ (L : List Nat) (acc : BitVec w) (β : Bool),
      acc.getLsbD i = (decide (i < w) && β) →
      (L.foldl (fun acc k =>
        if imm.getLsbD k then
          acc ||| ((if k / 4 % 2 == 1 then a else ~~~a) &&& (if k / 2 % 2 == 1 then b else ~~~b) &&&
            (if k % 2 == 1 then c else ~~~c))
        else acc) acc).getLsbD i =
      (decide (i < w) && L.foldl (fun acc k =>
        if imm.getLsbD k then
          acc || ((if k / 4 % 2 == 1 then a.getLsbD i else !a.getLsbD i) &&
            (if k / 2 % 2 == 1 then b.getLsbD i else !b.getLsbD i) &&
            (if k % 2 == 1 then c.getLsbD i else !c.getLsbD i))
        else acc) β) := by
    intro L
    induction L with
    | nil => intro acc β h; exact h
    | cons k L ih =>
      intro acc β h
      simp only [List.foldl_cons]
      apply ih
      by_cases hk : imm.getLsbD k
      · simp only [hk, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, h]
        by_cases hw : i < w
        · split <;> split <;> split <;> simp [hw]
        · simp [hw, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hw)]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, h]
  unfold BitVec.ternaryLogic tlBit
  exact step _ 0#w false (by simp)

/-- **A truth table lane by lane.** -/
theorem lane64_ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) {j : Nat}
    (h : 64 * j + 64 ≤ w) :
    lane64 (BitVec.ternaryLogic a b c imm) j =
      BitVec.ternaryLogic (lane64 a j) (lane64 b j) (lane64 c j) imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, getLsbD_ternaryLogic, hi, decide_true, Bool.true_and,
    show 64 * j + i < w by omega]

/-! ## The lanes of a list of symbolic lanes -/

variable [Labels] {env : Env}

omit [Labels] in
theorem vlaneAt_mkLanes (n : Nat) (f : Nat → Sym) (j : Nat) :
    vlaneAt (mkLanes n f) j = if j < n then f j else .lit 0 := by
  unfold vlaneAt mkLanes
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h
    rw [List.getElem?_map, List.getElem?_range h]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

omit [Labels] in
theorem vlaneAt_of_length_le {ls : List Sym} {j : Nat} (h : ls.length ≤ j) :
    vlaneAt ls j = .lit 0 := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

omit [Labels] in
theorem length_mkLanes (n : Nat) (f : Nat → Sym) : (mkLanes n f).length = n := by
  simp [mkLanes]

theorem eval_lit_zero : (Sym.lit 0).eval env = 0#64 := rfl

/-- The lanes of a vector of `n` lanes given by `f j`. -/
theorem VecOk.mkLanes {k : Nat} (n : Nat) (hk : k = 64 * n) {x : BitVec k} {f : Nat → Sym}
    (h : ∀ j < n, lane64 x j = (f j).eval env) : VecOk env (Sym.mkLanes n f) x := by
  intro j hj
  rw [vlaneAt_mkLanes, ite_pos (by omega)]
  exact h j (by omega)

/-- Lanes `ls` of a vector are its lanes restricted to its width. -/
theorem VecOk.fit {k : Nat} (n : Nat) (hk : k = 64 * n) {ls : List Sym} {x : BitVec k}
    (h : VecOk env ls x) : VecOk env (Sym.mkLanes n (vlaneAt ls)) x :=
  VecOk.mkLanes n hk fun j hj => h j (by omega)

/-- `n` lanes combined lane by lane. -/
theorem VecOk.zipL {k : Nat} (n : Nat) (hk : k = 64 * n) {a b : List Sym} {x y z : BitVec k}
    (f : Sym → Sym → Sym) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ u v, (f u v).eval env = g (u.eval env) (v.eval env))
    (hz : ∀ j < n, lane64 z j = g (lane64 x j) (lane64 y j)) (ha : VecOk env a x)
    (hb : VecOk env b y) : VecOk env (Sym.zipL n f a b) z :=
  VecOk.mkLanes n hk fun j hj => by
    rw [hz j hj, hf, ha j (by omega), hb j (by omega)]

/-- `n` lanes combined lane by lane, from three vectors. -/
theorem VecOk.zip3L {k : Nat} (n : Nat) (hk : k = 64 * n) {a b c : List Sym}
    {x y z t : BitVec k}
    (f : Sym → Sym → Sym → Sym) (g : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ u v s, (f u v s).eval env = g (u.eval env) (v.eval env) (s.eval env))
    (ht : ∀ j < n, lane64 t j = g (lane64 x j) (lane64 y j) (lane64 z j)) (ha : VecOk env a x)
    (hb : VecOk env b y) (hc : VecOk env c z) : VecOk env (Sym.zip3L n f a b c) t :=
  VecOk.mkLanes n hk fun j hj => by
    rw [ht j hj, hf, ha j (by omega), hb j (by omega), hc j (by omega)]

/-! ## Dwords -/

theorem eval_halfLane0 (x : Sym) : (halfLane x 0).eval env = ext .W32 (low .W32 (x.eval env)) := by
  simp only [halfLane, eval_mkUn, UnOp.apply]

omit [Labels] in
theorem shiftCount_32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide

theorem eval_halfLane1 (x : Sym) : (halfLane x 1).eval env = x.eval env >>> 32 := by
  simp only [halfLane, eval_mkBin, BinOp.apply, low_W64, ext_W64]
  exact congrArg (x.eval env >>> ·) shiftCount_32

/-- Dword `k` of a vector is the low 32 bits of the executor's `dword`. -/
theorem VecOk.dw32 {n : Nat} {ls : List Sym} {x : BitVec n} (h : VecOk env ls x) {k : Nat}
    (hk : 32 * k + 32 ≤ n) : Sym.dw32 x k = ((dword ls k).eval env).setWidth 32 := by
  have hl := h (k / 2) (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_dw32, BitVec.getLsbD_setWidth]
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · rw [dword, hk2, eval_halfLane0, ← hl]
    simp only [ext, low, BitVec.getLsbD_setWidth, getLsbD_lane64, hi, decide_true, Bool.true_and,
      show i < 64 by omega, show 64 * (k / 2) + i = 32 * k + i by omega]
  · rw [dword, hk2, eval_halfLane1, ← hl]
    simp only [BitVec.getLsbD_ushiftRight, getLsbD_lane64, hi, decide_true, Bool.true_and,
      show 32 + i < 64 by omega, show 64 * (k / 2) + (32 + i) = 32 * k + i by omega]

theorem eval_join32 (lo hi : Sym) :
    (join32 lo hi).eval env = ((hi.eval env).setWidth 32 ++ (lo.eval env).setWidth 32) := by
  simp only [join32, eval_mkBin, eval_mkUn, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hi64 : i < 64 := hi'
  rw [show (Sym.lit 32).eval env = BitVec.ofNat 64 32 from rfl, shiftCount_32,
    BitVec.getLsbD_append]
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi',
    decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp only [h, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
      ↓reduceIte]
  · simp only [h, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
      ↓reduceIte, show i - 32 < 32 by omega, decide_true]

/-- **Lanes given dword by dword** (`ofDwords`). -/
theorem VecOk.ofDwords {k : Nat} (n : Nat) (hk : k = 64 * n) {x : BitVec k} {f : Nat → Sym}
    (h : ∀ i < 2 * n, Sym.dw32 x i = ((f i).eval env).setWidth 32) :
    VecOk env (Sym.ofDwords n f) x :=
  VecOk.mkLanes n hk fun j hj => by
    rw [lane64_eq_dw32, eval_join32, h _ (by omega), h _ (by omega)]

/-! ## Truth tables of symbolic lanes -/

theorem eval_ternSym (imm : BitVec 8) (a b c : Sym) :
    (ternSym imm a b c).eval env = BitVec.ternaryLogic (a.eval env) (b.eval env) (c.eval env) imm := by
  have hp : ∀ (bit : Bool) (v : Sym),
      (if bit then v else mkUn .not .W64 v).eval env = if bit then v.eval env else ~~~v.eval env := by
    intro bit v
    cases bit <;> simp [UnOp.apply]
  have step : ∀ (L : List Nat) (s : Sym), (L.foldl (fun acc k =>
      if imm.getLsbD k then
        mkBin .or .W64 acc (mkBin .and .W64 (mkBin .and .W64
          (if k / 4 % 2 == 1 then a else mkUn .not .W64 a)
          (if k / 2 % 2 == 1 then b else mkUn .not .W64 b))
          (if k % 2 == 1 then c else mkUn .not .W64 c))
      else acc) s).eval env =
      L.foldl (fun acc k =>
        if imm.getLsbD k then
          acc ||| ((if k / 4 % 2 == 1 then a.eval env else ~~~a.eval env) &&&
            (if k / 2 % 2 == 1 then b.eval env else ~~~b.eval env) &&&
            (if k % 2 == 1 then c.eval env else ~~~c.eval env))
        else acc) (s.eval env) := by
    intro L
    induction L with
    | nil => intro s; rfl
    | cons k L ih =>
      intro s
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      split
      · simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64, hp]
      · rfl
  unfold ternSym BitVec.ternaryLogic
  exact step _ _

/-! ## Registers at a width -/

omit [Labels] in
theorem bits_eq_lanes (w : AvxWidth) : w.bits = 64 * vlanes w := by
  cases w <;> rfl

omit [Labels] in
theorem bytes_eq_lanes (w : AvxWidth) : w.bytes = 8 * vlanes w := by
  cases w <;> rfl

/-- The lanes of a register read at width `w` (`RegZmms.get`). -/
theorem VecOk.take {ls : List Sym} {x : BitVec 512} (h : VecOk env ls x) (w : AvxWidth) :
    VecOk env ls (x.take w.bits) := by
  intro j hj
  have hw : w.bits ≤ 512 := by cases w <;> decide
  have h64 : 64 * j + 64 ≤ w.bits := by
    have := bits_eq_lanes w
    omega
  rw [← h j (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, BitVec.take, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, Nat.zero_add, show 64 * j + i < w.bits by omega]

/-- The lanes of a value zero-extended (a VEX write): those past the value's are zero. -/
theorem VecOk.zeroExtend {w : AvxWidth} {ls : List Sym} {x : BitVec w.bits} (h : VecOk env ls x)
    (hl : ls.length ≤ vlanes w) : VecOk env ls (x.zeroExtend 512) := by
  intro j hj
  have hb := bits_eq_lanes w
  by_cases hjw : j < vlanes w
  · rw [← h j (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, show 64 * j + i < 512 by omega]
  · rw [vlaneAt_of_length_le (by omega), eval_lit_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]

omit [Labels] in
theorem vlaneAt_append_drop (a old : List Sym) (n : Nat) (ha : a.length = n) (j : Nat) :
    vlaneAt (a ++ old.drop n) j = if j < n then vlaneAt a j else vlaneAt old j := by
  unfold vlaneAt
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop, ha,
      show n + (j - n) = j by omega]

/-- The lanes of a legacy SSE write (`BitVec.replaceLow`): the value's lanes, then the old ones. -/
theorem VecOk.replaceLow {w : AvxWidth} {ls old : List Sym} {x : BitVec w.bits} {y : BitVec 512}
    (h : VecOk env ls x) (ho : VecOk env old y) :
    VecOk env (Sym.mkLanes (vlanes w) (vlaneAt ls) ++ old.drop (vlanes w)) (y.replaceLow x) := by
  intro j hj
  have hb := bits_eq_lanes w
  have hw : w.bits ≤ 512 := by cases w <;> decide
  rw [vlaneAt_append_drop _ _ _ (length_mkLanes _ _)]
  split
  · rename_i hjw
    rw [vlaneAt_mkLanes, ite_pos hjw, ← h j (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, show 64 * j + i < 512 by omega]
    rw [show ∀ {n m} (x : BitVec n) (y : BitVec m), BitVec.append x y = x ++ y from fun _ _ => rfl,
      BitVec.getLsbD_append, ite_pos (by omega)]
  · rename_i hjw
    rw [← ho j hj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, show 64 * j + i < 512 by omega]
    rw [show ∀ {n m} (x : BitVec n) (y : BitVec m), BitVec.append x y = x ++ y from fun _ _ => rfl,
      BitVec.getLsbD_append, ite_neg (by omega), BitVec.drop, BitVec.getLsbD_extractLsb',
      decide_eq_true (show 64 * j + i - w.bits < 512 - w.bits by omega), Bool.true_and,
      show w.bits + (64 * j + i - w.bits) = 64 * j + i by omega]

end

end NativeRustcX64.Sym
