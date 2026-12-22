module

public import ProverAsm.Keccak.X64.HashMany.Head
public import ProverAsm.Keccak.X64.HashMany.Bridge

/-!
# The lanes a group's block loop leaves, read off a walk's state

The inner loop of a group's blocks (`.LBB203_22`) merges each input's word into a vector with
`vpblendd`, which the walk writes as `(x mod 2 ^ 32) | ((x >> 32) << 32)` of the word `x`; `unblend`
removes the merge (`eval_unblend`). At the 4-way Keccak-f's head the four states' lanes are at
`Full.inLoc`, a slot of the frame (region 9) or a vector register:

- `laneIn d a j L`: lane `j` at `L` in the machine `d`, the frame at `a`;
- `lanesChk S e L`: each lane of the walk's state `S` at `L`, `unblend`ed, is `e i j`
  (`lanesChk_spec`: the machine's lane has `e i j`'s value);
- `parChk S e P`: the column parities in the registers `P` have the normal form of the XOR of the
  lanes `e` (`parChk_spec`).

`laneOf_load`: an eight-byte load is the little-endian word of its bytes (`laneOf`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Keccak.Sponge

@[expose] public section

/-- A value with each merge of a word with itself (`vpblendd`'s) removed. -/
def unblend : Sym → Sym
  | .bin op w a b =>
    match op, w, unblend a, unblend b with
    | .or, .W64, .un .trunc .W32 x, .bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32) =>
      if x = y then x else .bin .or .W64 (.un .trunc .W32 x)
        (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32))
    | op, w, a', b' => .bin op w a' b'
  | .un op w a => .un op w (unblend a)
  | s => s

/-- Lane `j` at `L` of the walk's state `S`, the frame region 9. -/
def outSym9 (S : SState) (j : Nat) : Loc → Sym
  | .reg r => vlaneAt ((S.vreg r).getD []) j
  | .slot o => loadSym S.mem 9 (o + 8 * j) 8

/-- `S` knows the location: a vector register it has, a 32-byte slot of the 3136-byte frame. -/
def locOk9 (S : SState) : Loc → Bool
  | .reg r => (S.vreg r).isSome
  | .slot o => decide (o + 32 ≤ 3136)

/-- Lane `j` at `L` of the machine `d`, the frame at `a`. -/
def laneIn (d : MachineData) (a : BitVec 64) (j : Nat) : Loc → BitVec 64
  | .reg r => lane64 (d.zmms.get512 r) j
  | .slot o => ldOff d.dmem a (o + 8 * j) 8

/-- Each lane of `S` at `L`, `unblend`ed, is `e i j`. -/
def lanesChk (S : SState) (e : Nat → Nat → Sym) (L : Vector Loc 25) : Bool :=
  (List.finRange 25).all fun i => (List.range 4).all fun j =>
    locOk9 S L[i] && unblend (outSym9 S j L[i]) == e i j

/-- The XOR of five values. -/
def xor5S (a b c d e : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 a b) c) d) e

/-- The operands of a tree of 64-bit XORs. -/
def xorLeaves : Sym → List Sym
  | .bin op w a b => if op = .xor ∧ w = .W64 then xorLeaves a ++ xorLeaves b else [.bin op w a b]
  | s => [s]

/-- Each column parity in the registers `P` of `S` is an XOR of the operands of the XOR of its
lanes `e`, in some order. -/
def parChk (S : SState) (e : Nat → Nat → Sym) (P : Vector RegMm 5) : Bool :=
  (List.finRange 5).all fun x => (List.range 4).all fun j =>
    (S.vreg P[x]).isSome && (xorLeaves (unblend (vlaneAt ((S.vreg P[x]).getD []) j))).isPerm
      (xorLeaves (xor5S (e x j) (e (x + 5) j) (e (x + 10) j) (e (x + 15) j) (e (x + 20) j)))

theorem blend_self (v : BitVec 64) :
    (v.setWidth 32).setWidth 64 ||| (v.ushiftRight 32) <<< 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

theorem perm_xor {l1 l2 : List (BitVec 64)} (h : l1.Perm l2) :
    l1.foldr (· ^^^ ·) 0 = l2.foldr (· ^^^ ·) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr, ih]
  | swap x y l =>
    simp only [List.foldr]
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

variable [Kraken.Labels]

theorem eval_xorLeaves (env : Env) :
    ∀ s : Sym, s.eval env = ((xorLeaves s).map (·.eval env)).foldr (· ^^^ ·) 0
  | .bin op w a b => by
    unfold xorLeaves
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.map_append, List.foldr_append, ← eval_xorLeaves env b]
      have e : ∀ (l : List (BitVec 64)) (x : BitVec 64),
          l.foldr (· ^^^ ·) x = l.foldr (· ^^^ ·) 0 ^^^ x := by
        intro l x
        induction l with
        | nil => simp
        | cons y l ih => simp only [List.foldr, ih, BitVec.xor_assoc]
      rw [e, ← eval_xorLeaves env a]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    · simp
  | .un _ _ _ | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _
  | .retAddr | .vreg _ _ | .tern _ _ _ _ _ | .ite _ _ _ => by simp [xorLeaves]

theorem eval_unblend (env : Env) : ∀ s : Sym, (unblend s).eval env = s.eval env
  | .bin op w a b => by
    have ha := eval_unblend env a
    have hb := eval_unblend env b
    unfold unblend
    split
    · rename_i x y hx hy
      split
      · rename_i hxy
        subst hxy
        rw [Sym.eval, ← ha, ← hb, hx, hy]
        simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64,
          show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
        exact (blend_self _).symm
      · rw [← hx, ← hy, Sym.eval, Sym.eval, ha, hb]
    · rw [Sym.eval, Sym.eval, ha, hb]
  | .un op w a => by
    show op.apply w _ = op.apply w (a.eval env)
    rw [eval_unblend env a]
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr
  | .vreg _ _ | .tern _ _ _ _ _ | .ite _ _ _ => rfl

/-- **A lane of the machine** is its lane in the walk's state. -/
theorem laneIn_eq {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WFRo)
    {a : BitVec 64} (h9 : E.regions[9]? = some (a, 3136)) {L : Loc} (hL : locOk9 S L = true)
    {j : Nat} (hj : j < 4) : laneIn d a j L = (outSym9 S j L).eval E := by
  cases L with
  | reg r =>
    simp only [locOk9, Option.isSome_iff_exists] at hL
    obtain ⟨ls, hls⟩ := hL
    simp only [laneIn, outSym9, hls, Option.getD_some]
    exact hm.vregs r ls hls j (show 64 * j < 512 by omega)
  | slot o =>
    simp only [locOk9, decide_eq_true_eq] at hL
    show _ = (loadSym S.mem 9 (o + 8 * j) 8).eval E
    rw [← load_envOf hm hwf h9 (by omega) (by omega)]
    simp only [laneIn, ldOff, Env.load, envOf, Env.base, h9, Option.map_some, Option.getD_some]

theorem lanesChk_spec {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WFRo)
    {a : BitVec 64} (h9 : E.regions[9]? = some (a, 3136)) {e : Nat → Nat → Sym}
    {L : Vector Loc 25} (h : lanesChk S e L = true) (i : Fin 25) {j : Nat} (hj : j < 4) :
    laneIn d a j L[i] = (e i j).eval E := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
    (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [laneIn_eq hm hwf h9 this.1 hj, ← eval_unblend, this.2]

theorem parChk_spec {E : Env} {S : SState} {d : MachineData} (hm : Match E S d)
    {e : Nat → Nat → Sym} {P : Vector RegMm 5} (h : parChk S e P = true) (x : Fin 5) {j : Nat}
    (hj : j < 4) :
    lane64 (d.zmms.get512 P[x]) j = (e x j).eval E ^^^ (e (x + 5) j).eval E ^^^
      (e (x + 10) j).eval E ^^^ (e (x + 15) j).eval E ^^^ (e (x + 20) j).eval E := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) j
    (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at this
  obtain ⟨⟨ls, hls⟩, hnf⟩ := this
  rw [hls, Option.getD_some] at hnf
  rw [hm.vregs _ ls hls j (show 64 * j < 512 by omega), ← eval_unblend, eval_xorLeaves,
    perm_xor ((List.isPerm_iff.mp hnf).map _), ← eval_xorLeaves]
  rfl

omit [Kraken.Labels] in
theorem testBit_ofBytes (f : Nat → UInt8) :
    ∀ n t, (Nat.ofBytes ((List.range n).map f)).testBit t =
      (decide (t < 8 * n) && (f (t / 8)).toNat.testBit (t % 8))
  | 0, t => by simp [Nat.ofBytes]
  | n + 1, t => by
    rw [List.range_succ, List.map_append, List.map_singleton, natOfBytes_append_single,
      List.length_map, List.length_range, Nat.add_comm,
      show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul],
      Nat.testBit_two_pow_mul_add _ (by
        have := natOfBytes_lt ((List.range n).map f)
        rwa [List.length_map, List.length_range] at this)]
    by_cases h1 : t < 8 * n
    · simp [h1, testBit_ofBytes f n t, show t < 8 * (n + 1) by omega]
    · by_cases h2 : t < 8 * n + 8
      · simp [h1, show t < 8 * (n + 1) by omega, show t / 8 = n by omega,
          show t % 8 = t - 8 * n by omega]
      · simp [h1, show ¬t < 8 * (n + 1) by omega,
          ProverAsm.Model.Keccak.Sponge.testBit_byte _ (show 8 ≤ t - 8 * n by omega)]

omit [Kraken.Labels] in
/-- **An eight-byte load is the little-endian word of its bytes.** -/
theorem laneOf_load (f : Nat → UInt8) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map f))) = laneOf f := by
  refine eq_of_testBit fun t ht => ?_
  have hn := toNat_ofInt_ofBytes ((List.range 8).map f) (by simp)
  rw [ofBytes_natCast] at hn
  rw [testBit_laneOf, UInt64.toNat_ofBitVec, show (BitVec.ofInt 64 (Int.ofBytes
    ((List.range 8).map f))).toNat = Nat.ofBytes ((List.range 8).map f) by exact_mod_cast hn,
    testBit_ofBytes]

end

end ProverAsm.Keccak.X64.HashMany
