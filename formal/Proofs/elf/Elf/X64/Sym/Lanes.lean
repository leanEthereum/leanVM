module

public import Elf.X64.Sym.Slots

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

/-! ## Kraken's lanes -/

/-- Component `i` of the tuple built from `f` is `f i`. -/
theorem tuple_get_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α) (i : Fin n),
    Tuple.get (Tuple.ofFn f) i = f i
  | 0, _, i => i.elim0
  | 1, f, i => by rw [Fin.fin_one_eq_zero i]; rfl
  | _ + 2, _, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ =>
    tuple_get_ofFn (n := n + 1) (fun j ↦ f j.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Lane `i` of the lanes built from `f` is `f i`. -/
theorem lanes_get_ofFn (laneW : LaneWidth) (simdW : AvxWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits < simdW.bits)
    (i : Fin (simdW.bits / laneW.bits)) : (Lanes.ofFn laneW simdW f h).get i = f i := by
  cases laneW <;> cases simdW <;> first | exact tuple_get_ofFn f i | exact absurd h (by decide)

theorem laneWidth_bits_pos (laneW : LaneWidth) : 0 < laneW.bits := by
  cases laneW <;> decide

/-- Lane `i` of the vector built from the lanes `f` (`BitVec.ofLanes`) is `f i`. -/
theorem lane_ofLanes (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits)
    (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (BitVec.ofLanes simdW laneW f h).lane laneW.bits i = f ⟨i, hi⟩ := by
  have hc := laneWidth_bits_pos laneW
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hlen : ((List.finRange (simdW.bits / laneW.bits)).map f).length =
      simdW.bits / laneW.bits := by simp
  have hidx : (laneW.bits * i + k) / laneW.bits = i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hk,
      Nat.zero_add]
  have hmod : (laneW.bits * i + k) % laneW.bits = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have hlt : laneW.bits * i + k < laneW.bits * (simdW.bits / laneW.bits) := by
    have := Nat.mul_le_mul_left laneW.bits (show i + 1 ≤ simdW.bits / laneW.bits by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.ofLanes, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList, List.length_reverse, hlen,
    hidx, hmod, hlt]
  rw [List.getElem?_reverse (by rw [hlen]; omega), hlen,
    show simdW.bits / laneW.bits - 1 - (simdW.bits / laneW.bits - 1 - i) = i by omega]
  simp [hi]

/-- Lane `i` of a lane-wise map (`BitVec.mapLanes`) is the map of lane `i`. -/
theorem lane_mapLanes {simdW : AvxWidth} (laneW : LaneWidth)
    (f : BitVec laneW.bits → BitVec laneW.bits) (a : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits) (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (a.mapLanes laneW f h).lane laneW.bits i = f (a.lane laneW.bits i) := by
  rw [BitVec.mapLanes, Lanes.toBitVec, lane_ofLanes _ _ _ _ i hi, Lanes.map, lanes_get_ofFn,
    BitVec.toLanes, lanes_get_ofFn]
  rfl

/-- **Kraken's lane-wise operation, lane by lane** (`BitVec.packedBinOp`): lane `i` is the
operation on lanes `i`. -/
theorem lane_packedBinOp {simdW : AvxWidth} (laneW : LaneWidth)
    (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits) (a b : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits) (i : Nat) (hi : i < simdW.bits / laneW.bits) :
    (BitVec.packedBinOp laneW op a b h).lane laneW.bits i =
      op (a.lane laneW.bits i) (b.lane laneW.bits i) := by
  rw [BitVec.packedBinOp, Lanes.toBitVec, lane_ofLanes _ _ _ _ i hi, Lanes.zipWith,
    lanes_get_ofFn, BitVec.toLanes, BitVec.toLanes, lanes_get_ofFn, lanes_get_ofFn]
  rfl

/-- A lane of a lane of `d · m` bits is a lane of the vector. -/
theorem lane_lane {w : Nat} (v : BitVec w) (d m i j : Nat) (hj : j < m) :
    (v.lane (d * m) i).lane d j = v.lane d (m * i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have : d * j + k < d * m := by
    have := Nat.mul_le_mul_left d (show j + 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hk, this, decide_true, Bool.true_and]
  congr 1
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem lane64_eq_lane {n : Nat} (x : BitVec n) (j : Nat) : lane64 x j = x.lane 64 j := rfl

theorem dw32_eq_lane {n : Nat} (x : BitVec n) (k : Nat) : dw32 x k = x.lane 32 k := rfl

/-- Lane `j` of a vector built from 64-bit lanes. -/
theorem lane64_ofLanes (w : AvxWidth) (f : Fin (w.bits / 64) → BitVec 64) (h : 64 ≤ w.bits)
    {j : Nat} (hj : j < w.bits / 64) :
    lane64 (BitVec.ofLanes w .W64 f h) j = f ⟨j, hj⟩ :=
  lane_ofLanes w .W64 f h j hj

/-- Dword `k` of a vector built from 32-bit lanes. -/
theorem dw32_ofLanes (w : AvxWidth) (f : Fin (w.bits / 32) → BitVec 32) (h : 32 ≤ w.bits)
    {k : Nat} (hk : k < w.bits / 32) :
    dw32 (BitVec.ofLanes w .W32 f h) k = f ⟨k, hk⟩ :=
  lane_ofLanes w .W32 f h k hk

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

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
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

omit [Kraken.Labels] in
theorem vlaneAt_of_length_le {ls : List Sym} {j : Nat} (h : ls.length ≤ j) :
    vlaneAt ls j = .lit 0 := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

omit [Kraken.Labels] in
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

omit [Kraken.Labels] in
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

omit [Kraken.Labels] in
theorem bits_eq_lanes (w : AvxWidth) : w.bits = 64 * vlanes w := by
  cases w <;> rfl

omit [Kraken.Labels] in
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

omit [Kraken.Labels] in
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


/-! ## Byte shuffles by any mask -/

/-- Byte `k` of a vector, zero-extended, is the executor's `laneByte`. -/
theorem eval_laneByte {w : Nat} {a : List Sym} {x : BitVec w} (ha : VecOk env a x) {k : Nat}
    (hk : 8 * k + 8 ≤ w) : (laneByte a k).eval env = (x.lane 8 k).setWidth 64 := by
  have hl := ha (k / 8) (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [laneByte, eval_mkBytes, bytesOf, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, ← hl, getLsbD_lane64,
    BitVec.getLsbD_setWidth, BitVec.lane, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [hi, h8, show i + 8 * (k % 8) < 64 by omega,
      show 64 * (k / 8) + (i + 8 * (k % 8)) = 8 * k + i by omega]
  · simp [h8]

/-- The chain of conditionals picks `f v`, where `v` is the value of the index, below `n`. -/
theorem eval_pickByte (idx : Sym) (f : Nat → Sym) (v : Nat) (hv : (idx.eval env).toNat = v) :
    ∀ n, n ≤ 16 → (pickByte idx f n).eval env = if v < n then (f v).eval env else 0#64
  | 0, _ => by simp [pickByte, Sym.eval]
  | n + 1, hn => by
    rw [pickByte, eval_mkIte, eval_mkCmp, eval_pickByte idx f v hv n (by omega)]
    simp only [CmpOp.apply, low_W64, Sym.eval]
    by_cases h : v = n
    · subst h
      have : idx.eval env = BitVec.ofNat 64 v := by
        apply BitVec.eq_of_toNat_eq
        rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [this]
    · have : ¬ (idx.eval env = BitVec.ofNat 64 n) := by
        intro h'
        apply h
        rw [← hv, h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [this, show (v < n + 1 ↔ v < n) by omega]

/-- Byte `p` of a byte shuffle by any mask: the executor's `shufByteSym`, zero-extended. -/
theorem eval_shufByteSym {w : AvxWidth} {la lm : List Sym} {x m : BitVec w.bits}
    (ha : VecOk env la x) (hm : VecOk env lm m) {p : Nat} (hp : 8 * p + 8 ≤ w.bits) :
    (shufByteSym la lm p).eval env = ((x.shuffleBytes m).lane 8 p).setWidth 64 := by
  have hw : w.bits % 128 = 0 := by cases w <;> rfl
  have hl : (x.shuffleBytes m).lane 8 p =
      if (m.lane 8 p).msb then 0#8 else x.lane 8 (16 * (p / 16) + (m.lane 8 p).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes w .W8 _ _ p (by simp only [LaneWidth.bits]; omega)]
  have hmb := eval_laneByte hm hp
  have hlt : (m.lane 8 p).toNat < 256 := (m.lane 8 p).isLt
  have hv : ((laneByte lm p).eval env &&& (Sym.lit 15).eval env).toNat = (m.lane 8 p).toNat % 16 := by
    rw [hmb, BitVec.toNat_and]
    have e15 : (15 : Nat) % 2 ^ 64 = 15 := Nat.mod_eq_of_lt (by decide)
    have e0 : (Sym.lit 15).eval env = BitVec.ofNat 64 15 := rfl
    have e1 : (m.lane 8 p).toNat % 2 ^ 64 = (m.lane 8 p).toNat := Nat.mod_eq_of_lt (by omega)
    have h4 : ∀ n : Nat, n &&& 15 = n % 16 := fun n => Nat.and_two_pow_sub_one_eq_mod n 4
    simp only [e0, BitVec.toNat_setWidth, BitVec.toNat_ofNat, e15, e1, h4]
  have hpick := eval_pickByte (env := env) (mkBin .and .W64 (laneByte lm p) (.lit 15))
    (fun t => laneByte la (16 * (p / 16) + t)) ((m.lane 8 p).toNat % 16)
    (by rw [eval_mkBin]; simpa [BinOp.apply] using hv) 16 (Nat.le_refl 16)
  have hidx : 16 * (p / 16) + (m.lane 8 p).toNat % 16 < w.bits / 8 := by omega
  unfold shufByteSym
  rw [eval_mkIte, eval_mkCmp, hpick, ite_pos (Nat.mod_lt _ (by decide)),
    eval_laneByte ha (k := 16 * (p / 16) + (m.lane 8 p).toNat % 16) (by omega), hl]
  have e1 : (m.lane 8 p).toNat % 2 ^ 64 = (m.lane 8 p).toNat := Nat.mod_eq_of_lt (by omega)
  have e128 : 128 % 2 ^ 64 = 128 := Nat.mod_eq_of_lt (by decide)
  simp only [CmpOp.apply, low_W64, hmb, Sym.eval, BitVec.ult, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, e1, e128]
  by_cases h : (m.lane 8 p).toNat < 128
  · have : (m.lane 8 p).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp [h, this]
  · have : (m.lane 8 p).msb = true := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp [h, this]

/-- **Lanes assembled from bytes**: if byte `p` of the vector `z` is `f p` (zero-extended), the lanes
`assembleLane f` are `z`'s. -/
theorem vecOk_assemble {w : AvxWidth} {f : Nat → Sym} {z : BitVec w.bits}
    (hf : ∀ p, 8 * p + 8 ≤ w.bits → (f p).eval env = (z.lane 8 p).setWidth 64) :
    VecOk env (mkLanes (vlanes w) (assembleLane f)) z := by
  have hk : w.bits = 64 * vlanes w := bits_eq_lanes w
  refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have step : ∀ (L : List Nat) (acc : Sym), (∀ t ∈ L, t < 8) →
      ((L.foldl (fun acc t => mkBin .or .W64 acc
        (mkBin .shl .W64 (f (8 * j + t)) (.lit (8 * t)))) acc).eval env).getLsbD i =
      ((acc.eval env).getLsbD i || L.any fun t =>
        decide (8 * t ≤ i) && decide (i - 8 * t < 8) &&
          ((z).lane 8 (8 * j + t)).getLsbD (i - 8 * t)) := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons t L ih =>
      intro acc hL
      rw [List.foldl_cons, ih _ (fun t' h => hL t' (List.mem_cons_of_mem _ h)), List.any_cons,
        ← Bool.or_assoc]
      congr 1
      have ht := hL t List.mem_cons_self
      rw [eval_mkBin, eval_mkBin]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        hf (8 * j + t) (by omega), Sym.eval, BitVec.getLsbD_setWidth]
      rw [shiftCount_lit .W64 _ (by show 8 * t < 64; omega)]
      by_cases h1 : 8 * t ≤ i
      · by_cases h2 : i - 8 * t < 8
        · simp [h1, h2, hi, show i - 8 * t < 64 by omega, show ¬ i < 8 * t by omega]
        · simp [h1, h2, hi, BitVec.getLsbD_of_ge _ _ (show 8 ≤ i - 8 * t by omega)]
      · simp [h1, hi, show i < 8 * t by omega]
  have hbit : ∀ q b, b < 8 → (z).getLsbD (8 * q + b) =
      ((z).lane 8 q).getLsbD b := by
    intro q b hb
    rw [BitVec.lane, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  symm
  unfold assembleLane
  rw [step _ _ (fun t h => List.mem_range.mp h), show (Sym.lit 0).eval env = 0#64 from rfl,
    BitVec.getLsbD_zero, Bool.false_or, getLsbD_lane64, decide_eq_true hi, Bool.true_and,
    show 64 * j + i = 8 * (8 * j + i / 8) + i % 8 by omega, hbit _ _ (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hb⟩
    have ht := List.mem_range.mp ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    rw [show i / 8 = t by omega, show i % 8 = i - 8 * t by omega]
    exact h3
  · intro hb
    refine ⟨i / 8, List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, by rw [show i - 8 * (i / 8) = i % 8 by omega]; exact hb⟩

/-- **A byte shuffle by any mask** (`VPSHUFB`): its lanes are the executor's `shufLaneSym`. -/
theorem vecOk_shuffleBytesSym {w : AvxWidth} {la lm : List Sym} {x m : BitVec w.bits}
    (ha : VecOk env la x) (hm : VecOk env lm m) :
    VecOk env (mkLanes (vlanes w) (shufLaneSym la lm)) (x.shuffleBytes m) :=
  vecOk_assemble fun _ hp => eval_shufByteSym ha hm hp

/-! ## Lanes of 64 bits -/

/-- `n` lanes, each of `a` mapped. -/
theorem VecOk.mapL {k : Nat} (n : Nat) (hk : k = 64 * n) {a : List Sym} {x z : BitVec k}
    (f : Sym → Sym) (g : BitVec 64 → BitVec 64) (hf : ∀ u, (f u).eval env = g (u.eval env))
    (hz : ∀ j < n, lane64 z j = g (lane64 x j)) (ha : VecOk env a x) :
    VecOk env (Sym.mapL n f a) z :=
  VecOk.mkLanes n hk fun j hj => by
    rw [hz j hj, hf, ha j (by omega)]

theorem eval_andnLane (x y : Sym) : (andnLane x y).eval env = ~~~x.eval env &&& y.eval env := by
  simp only [andnLane, eval_mkBin, eval_mkUn, BinOp.apply, UnOp.apply, low_W64, ext_W64]

theorem eval_shlLane (c : Nat) (x : Sym) :
    (shlLane c x).eval env = if c < 64 then x.eval env <<< c else 0#64 := by
  unfold shlLane
  split
  · rename_i hc
    simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.lit c).eval env = BitVec.ofNat 64 c from rfl, shiftCount_lit .W64 c hc]
  · rfl

theorem eval_shrLane (c : Nat) (x : Sym) :
    (shrLane c x).eval env = if c < 64 then x.eval env >>> c else 0#64 := by
  unfold shrLane
  split
  · rename_i hc
    simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.lit c).eval env = BitVec.ofNat 64 c from rfl, shiftCount_lit .W64 c hc]
    rfl
  · rfl

/-- The lanes of a xor (`VPXOR`). -/
theorem vecOk_xor {k : Nat} (n : Nat) (hk : k = 64 * n) {la lb : List Sym} {a b : BitVec k}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (zipL n (mkBin .xor .W64) la lb) (a ^^^ b) :=
  VecOk.zipL n hk _ (· ^^^ ·) (fun u v => by simp [BinOp.apply]) (fun j _ => lane64_xor a b j)
    ha hb

/-- The lanes of an and (`VPAND`). -/
theorem vecOk_and {k : Nat} (n : Nat) (hk : k = 64 * n) {la lb : List Sym} {a b : BitVec k}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (zipL n (mkBin .and .W64) la lb) (a &&& b) :=
  VecOk.zipL n hk _ (· &&& ·) (fun u v => by simp [BinOp.apply]) (fun j _ => lane64_and a b j)
    ha hb

/-- The lanes of an or (`VPOR`). -/
theorem vecOk_or {k : Nat} (n : Nat) (hk : k = 64 * n) {la lb : List Sym} {a b : BitVec k}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (zipL n (mkBin .or .W64) la lb) (a ||| b) :=
  VecOk.zipL n hk _ (· ||| ·) (fun u v => by simp [BinOp.apply]) (fun j _ => lane64_or a b j)
    ha hb

/-- The lanes of an and with a complement (`VPANDN`). -/
theorem vecOk_andn {k : Nat} (n : Nat) (hk : k = 64 * n) {la lb : List Sym} {a b : BitVec k}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (zipL n andnLane la lb) (~~~a &&& b) :=
  VecOk.zipL n hk _ (fun u v => ~~~u &&& v) eval_andnLane
    (fun j hj => by rw [lane64_and, lane64_not a (by omega)]) ha hb

/-! ## Byte shuffles -/

omit [Kraken.Labels] in
theorem litLanes_spec : ∀ {l : List Sym} {cs : List Nat}, litLanes l = some cs →
    ∀ j, vlaneAt l j = .lit (cs.getD j 0)
  | [], cs, h, j => by
    cases h
    rfl
  | x :: xs, cs, h, j => by
    simp only [litLanes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, cs', hcs, rfl⟩ := h
    cases j with
    | zero => rw [asLit_eq hc]; rfl
    | succ j => exact litLanes_spec hcs j

omit [Kraken.Labels] in
theorem testBit_byteAt (c t b : Nat) (hb : b < 8) :
    (byteAt c t).testBit b = c.testBit (8 * t + b) := by
  unfold byteAt
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hb,
    Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

omit [Kraken.Labels] in
/-- Byte `p` of a vector whose lane `p / 8` is the literal `c`. -/
theorem lane8_eq {w : Nat} (m : BitVec w) {p c : Nat}
    (hm : lane64 m (p / 8) = BitVec.ofNat 64 c) :
    m.lane 8 p = BitVec.ofNat 8 (byteAt c (p % 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have h := congrArg (fun y => y.getLsbD (8 * (p % 8) + b)) hm
  simp only [getLsbD_lane64, BitVec.getLsbD_ofNat, show 8 * (p % 8) + b < 64 by omega,
    decide_true, Bool.true_and, show 64 * (p / 8) + (8 * (p % 8) + b) = 8 * p + b by omega] at h
  rw [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, decide_eq_true hb,
    Bool.true_and, Bool.true_and, testBit_byteAt _ _ _ hb, h]

omit [Kraken.Labels] in
/-- **Kraken's byte shuffle by a mask of literal lanes, bit by bit.** -/
theorem getLsbD_shuffleBytes {w : AvxWidth} (x m : BitVec w.bits) (ms : List Nat)
    (hm : ∀ j, 64 * j + 64 ≤ w.bits → lane64 m j = BitVec.ofNat 64 (ms.getD j 0)) {p b : Nat}
    (hp : 8 * p + 8 ≤ w.bits) (hb : b < 8) :
    (x.shuffleBytes m).getLsbD (8 * p + b) =
      match shufSrc ms p with
      | some k => x.getLsbD (8 * k + b)
      | none => false := by
  have hw : w.bits % 64 = 0 := by cases w <;> rfl
  have hl : (x.shuffleBytes m).lane 8 p =
      if (m.lane 8 p).msb then 0#8 else x.lane 8 (16 * (p / 16) + (m.lane 8 p).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes w .W8 _ _ p (by simp only [LaneWidth.bits]; omega)]
  have hbit : (x.shuffleBytes m).getLsbD (8 * p + b) = ((x.shuffleBytes m).lane 8 p).getLsbD b := by
    rw [BitVec.lane, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  rw [hbit, hl, lane8_eq m (hm (p / 8) (by omega))]
  have hlt : byteAt (ms.getD (p / 8) 0) (p % 8) < 256 := Nat.mod_lt _ (by decide)
  unfold shufSrc
  dsimp only
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  by_cases h : byteAt (ms.getD (p / 8) 0) (p % 8) < 128
  · rw [decide_eq_false (show ¬(2 ^ (8 - 1) ≤ byteAt (ms.getD (p / 8) 0) (p % 8)) by
      show ¬(128 ≤ _); omega), ite_neg Bool.false_ne_true, ite_pos h]
    dsimp only
    rw [BitVec.lane, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  · rw [decide_eq_true (show 2 ^ (8 - 1) ≤ byteAt (ms.getD (p / 8) 0) (p % 8) by
      show 128 ≤ _; omega), ite_pos rfl, ite_neg h]
    exact BitVec.getLsbD_zero

/-- A source byte put in place in a lane, bit by bit. -/
theorem getLsbD_laneByte_shl {w : Nat} {a : List Sym} {x : BitVec w} (ha : VecOk env a x)
    {k : Nat} (hk : 8 * k + 8 ≤ w) (t i : Nat) (ht : t < 8) (hi : i < 64) :
    ((mkBin .shl .W64 (laneByte a k) (.lit (8 * t))).eval env).getLsbD i =
      (decide (8 * t ≤ i) && decide (i < 8 * t + 8) && x.getLsbD (8 * k + (i - 8 * t))) := by
  have hl := ha (k / 8) (by omega)
  simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64, laneByte, eval_mkBytes]
  rw [show (Sym.lit (8 * t)).eval env = BitVec.ofNat 64 (8 * t) from rfl,
    shiftCount_lit .W64 _ (by show 8 * t < 64; omega), ← hl, BitVec.getLsbD_shiftLeft,
    bytesOf, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    BitVec.testBit_toNat, getLsbD_lane64]
  by_cases h1 : 8 * t ≤ i
  · by_cases h2 : i < 8 * t + 8
    · rw [decide_eq_true hi, decide_eq_false (show ¬i < 8 * t by omega), decide_eq_true h1,
        decide_eq_true h2, decide_eq_true (show i - 8 * t < 64 by omega),
        decide_eq_true (show i - 8 * t < 8 * 1 by omega),
        decide_eq_true (show i - 8 * t + 8 * (k % 8) < 64 by omega),
        show 64 * (k / 8) + (i - 8 * t + 8 * (k % 8)) = 8 * k + (i - 8 * t) by omega]
      simp only [Bool.true_and, Bool.not_false]
    · rw [decide_eq_false h2, decide_eq_false (show ¬i - 8 * t < 8 * 1 by omega)]
      simp only [Bool.false_and, Bool.and_false]
  · rw [decide_eq_true (show i < 8 * t by omega), decide_eq_false h1]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and]

/-- A lane of a byte shuffle, its bytes put in place, bit by bit. -/
theorem getLsbD_shufBytesLane {w : Nat} {a : List Sym} {x : BitVec w} (ha : VecOk env a x)
    (ms : List Nat) (j : Nat)
    (hsrc : ∀ t < 8, ∀ k, shufSrc ms (8 * j + t) = some k → 8 * k + 8 ≤ w) {i : Nat}
    (hi : i < 64) :
    ((shufBytesLane a ms j).eval env).getLsbD i =
      match shufSrc ms (8 * j + i / 8) with
      | some k => x.getLsbD (8 * k + i % 8)
      | none => false := by
  have step : ∀ (L : List Nat) (acc : Sym), (∀ t ∈ L, t < 8) →
      ((L.foldl (shufStep a ms j) acc).eval env).getLsbD i =
      ((acc.eval env).getLsbD i || L.any fun t =>
        match shufSrc ms (8 * j + t) with
        | some k => decide (8 * t ≤ i) && decide (i < 8 * t + 8) && x.getLsbD (8 * k + (i - 8 * t))
        | none => false) := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons t L ih =>
      intro acc hL
      rw [List.foldl_cons, ih _ (fun t' h => hL t' (List.mem_cons_of_mem _ h)), List.any_cons,
        ← Bool.or_assoc]
      congr 1
      unfold shufStep
      cases hs : shufSrc ms (8 * j + t) with
      | none => simp
      | some k =>
        dsimp only
        rw [eval_mkBin]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.getLsbD_or]
        rw [getLsbD_laneByte_shl ha (hsrc t (hL t List.mem_cons_self) k hs) t i
          (hL t List.mem_cons_self) hi]
  unfold shufBytesLane
  rw [step _ _ (fun t h => List.mem_range.mp h), show (Sym.lit 0).eval env = 0#64 from rfl,
    BitVec.getLsbD_zero, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hb⟩
    have ht := List.mem_range.mp ht
    revert hb
    cases hs : shufSrc ms (8 * j + t) with
    | none => intro hb; cases hb
    | some k =>
      intro hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      rw [show i / 8 = t by omega, hs, show i % 8 = i - 8 * t by omega]
      exact h3
  · intro hb
    refine ⟨i / 8, List.mem_range.mpr (by omega), ?_⟩
    revert hb
    cases shufSrc ms (8 * j + i / 8) with
    | none => intro hb; cases hb
    | some k =>
      intro hb
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, by rw [show i - 8 * (i / 8) = i % 8 by omega]; exact hb⟩

/-- **A byte shuffle by a mask of literal lanes** (`PSHUFB`, `VPSHUFB`): its lanes are the
executor's, a rotation of a source lane where the shuffle is one. -/
theorem vecOk_shuffleBytes {w : AvxWidth} {la lm : List Sym} {x m : BitVec w.bits}
    (ha : VecOk env la x) (hmk : VecOk env lm m)
    {ms : List Nat} (hms : litLanes (mkLanes (vlanes w) (vlaneAt lm)) = some ms) :
    VecOk env (mkLanes (vlanes w) (shufLane la ms)) (x.shuffleBytes m) := by
  have hk : w.bits = 64 * vlanes w := bits_eq_lanes w
  have hn : vlanes w % 2 = 0 := by cases w <;> rfl
  generalize vlanes w = n at hk hn hms ⊢
  have hm : ∀ j, 64 * j + 64 ≤ w.bits → lane64 m j = BitVec.ofNat 64 (ms.getD j 0) := by
    intro j hj
    have := litLanes_spec hms j
    rw [vlaneAt_mkLanes, ite_pos (by omega)] at this
    rw [hmk j (by omega), this]
    rfl
  have hsrc : ∀ p, p < 8 * n → ∀ k, shufSrc ms p = some k → 8 * k + 8 ≤ w.bits := by
    intro p hp k hs
    unfold shufSrc at hs
    dsimp only at hs
    split at hs
    · cases hs
      have := Nat.mod_lt (byteAt (ms.getD (p / 8) 0) (p % 8)) (show 0 < 16 by decide)
      omega
    · cases hs
  refine VecOk.mkLanes n hk fun j hj => ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hK : (lane64 (x.shuffleBytes m) j).getLsbD i =
      match shufSrc ms (8 * j + i / 8) with
      | some k => x.getLsbD (8 * k + i % 8)
      | none => false := by
    rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and,
      show 64 * j + i = 8 * (8 * j + i / 8) + i % 8 by omega]
    exact getLsbD_shuffleBytes x m ms hm (by omega) (by omega)
  have hgen := getLsbD_shufBytesLane ha ms j (fun t ht k hs => hsrc _ (by omega) k hs) hi
  rw [hK]
  symm
  unfold shufLane
  split
  · rename_i k0 hk0
    split
    · rename_i hrot
      have hrot' : ∀ t < 8, shufSrc ms (8 * j + t) = some (8 * (k0 / 8) + (k0 % 8 + t) % 8) := by
        intro t ht
        have := List.all_eq_true.mp hrot t (List.mem_range.mpr ht)
        exact beq_iff_eq.mp this
      have hL : k0 / 8 < n := by
        have := hsrc (8 * j) (by omega) k0 hk0
        omega
      rw [hrot' (i / 8) (by omega)]
      dsimp only
      have hl := ha (k0 / 8) (by omega)
      split
      · rename_i hr
        rw [← hl, getLsbD_lane64, decide_eq_true hi, Bool.true_and]
        congr 1
        omega
      · rename_i hr
        simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64]
        rw [show (Sym.lit (8 * (k0 % 8))).eval env = BitVec.ofNat 64 (8 * (k0 % 8)) from rfl,
          shiftCount_lit .W64 _ (by show 8 * (k0 % 8) < 64; omega), ← hl,
          BitVec.getLsbD_rotateRight]
        rw [show 8 * (k0 % 8) % 64 = 8 * (k0 % 8) by omega]
        split
        · rw [getLsbD_lane64, decide_eq_true (show 8 * (k0 % 8) + i < 64 by omega), Bool.true_and]
          congr 1
          omega
        · rw [decide_eq_true hi, Bool.true_and, getLsbD_lane64,
            decide_eq_true (show i - (64 - 8 * (k0 % 8)) < 64 by omega), Bool.true_and]
          congr 1
          omega
    · exact hgen
  · exact hgen

end

end NativeRustcX64.Sym
