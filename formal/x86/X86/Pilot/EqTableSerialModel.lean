module

public import X86.Pilot.EqTableSerialWalks
public import X86.Cfg.Tac2Alloc
public import X86.Cfg.Tac2
public import X86.Pilot.FromElemUsize

/-!
# `multilinear::eq_table_serial`: the model, the contract and the invariants

`eq_table_serial(r)` (`crates/stable_prover/primitives/src/multilinear.rs`): `eq = vec![0; 1 << r.len()]`,
`eq[0] = 1`, then for each `r_i` and each `j < 2^i`, `eq[2^i + j] = eq[j] * r_i` and `eq[j] += eq[2^i + j]`. The
model `eqT r i` is the table after `i` levels, each entry a pair of words (`[c0, c1]`), each product `mulP l r_i`
(`LayerMulAdd.mulE`, the element first). LTO passes the output `Vec` in RDI, `r` in RSI:RDX. The binary computes
`1 << (n & 63)`: the size check traps for `n & 63 ≥ 60` or `16 << (n & 63) > isize::MAX - 7`, so the precondition
asks `n ≤ 58` (then every level's bounds check passes).
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.LayerMulAdd (mulE mulP pxor tV tVal)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- An element: its two words. -/
abbrev El := BitVec 64 × BitVec 64

/-- `l * r` (`F128`), the element first. -/
def mulEl (l r : El) : El := mulP l.1 l.2 r.1 r.2

/-- The table after `i` levels: `[1]`, then level `i` maps entry `j < 2^i` to `l + l r_i` and sets entry `2^i + j` to
`l r_i`; zero past `2^i`. -/
def eqT (r : Nat → El) : Nat → Nat → El
  | 0, j => if j = 0 then (BitVec.ofNat 64 1, 0) else (0, 0)
  | i + 1, j =>
    if j < 2 ^ i then pxor (eqT r i j) (mulEl (eqT r i j) (r i))
    else if j < 2 ^ (i + 1) then mulEl (eqT r i (j - 2 ^ i)) (r i) else (0, 0)

/-- The table within level `i` after its first `t` turns. -/
def midT (r : Nat → El) (i t j : Nat) : El :=
  if j < t ∨ (2 ^ i ≤ j ∧ j < 2 ^ i + t) then eqT r (i + 1) j else eqT r i j

theorem eqT_high (r : Nat → El) : ∀ {i j : Nat}, 2 ^ i ≤ j → eqT r i j = (0, 0)
  | 0, j, h => by simp only [eqT, show j ≠ 0 by omega, ↓reduceIte]
  | i + 1, j, h => by simp only [eqT, show ¬j < 2 ^ i by rw [Nat.pow_succ] at h; omega, ↓reduceIte,
      show ¬j < 2 ^ (i + 1) by omega]

theorem midT_zero (r : Nat → El) (i j : Nat) : midT r i 0 j = eqT r i j := by
  unfold midT
  rw [ite_eq_right (by omega)]

theorem midT_full (r : Nat → El) (i j : Nat) : midT r i (2 ^ i) j = eqT r (i + 1) j := by
  unfold midT
  split
  · rfl
  · rename_i h
    have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    rw [eqT_high r (i := i) (by omega), eqT_high r (i := i + 1) (by omega)]

/-- Entries other than the turn's two keep their values. -/
theorem midT_other (r : Nat → El) {i t j : Nat} (h1 : j ≠ t) (h2 : j ≠ 2 ^ i + t) :
    midT r i (t + 1) j = midT r i t j := by
  unfold midT
  by_cases ha : j < t ∨ (2 ^ i ≤ j ∧ j < 2 ^ i + t)
  · rw [ite_eq_left (by omega), ite_eq_left ha]
  · rw [ite_eq_right (by omega), ite_eq_right ha]

/-- The turn's low entry: `l + l r_i`. -/
theorem midT_lo (r : Nat → El) {i t : Nat} (ht : t < 2 ^ i) :
    midT r i (t + 1) t = pxor (midT r i t t) (mulEl (midT r i t t) (r i)) := by
  have e : midT r i t t = eqT r i t := by
    unfold midT
    rw [ite_eq_right (by omega)]
  rw [e]
  unfold midT
  rw [ite_eq_left (by omega)]
  simp only [eqT, ht, ↓reduceIte]

/-- The turn's high entry: `l r_i`. -/
theorem midT_hi (r : Nat → El) {i t : Nat} (ht : t < 2 ^ i) :
    midT r i (t + 1) (2 ^ i + t) = mulEl (midT r i t t) (r i) := by
  have e : midT r i t t = eqT r i t := by
    unfold midT
    rw [ite_eq_right (by omega)]
  rw [e]
  unfold midT
  rw [ite_eq_left (by omega)]
  have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  simp only [eqT, show ¬2 ^ i + t < 2 ^ i by omega, show 2 ^ i + t < 2 ^ (i + 1) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- The table's words: entry `j` at `q + 16 j`. -/
def TblAt (d : DataMem) (q : BitVec 64) (f : Nat → El) (N : Nat) : Prop :=
  ∀ j < N, word d (q + BitVec.ofNat 64 (16 * j)) = (f j).1 ∧
    word d (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) = (f j).2

/-- The output, `r`, `r.len()`. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def rP (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- `r_k`'s words. -/
def rV (m : MachineData) (k : Nat) : El :=
  (word m.dmem (rP m + BitVec.ofNat 64 (16 * k)), word m.dmem (rP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))
/-- The table's length `2^n`, its bytes. -/
def lenOf (m : MachineData) : Nat := 2 ^ nOf m
def szOf (m : MachineData) : Nat := 16 * lenOf m
/-- The vector's pointer, as the output holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes of RBX, R12, R14, R15, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r14), (40, reg m .r15), (48, word m.dmem (rspOf m))]

/-! ## Arithmetic -/

theorem ofNatTo (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

theorem shiftCnt {k : Nat} (hk : k < 64) : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
  simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shlB (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat * 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCnt hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem shrB (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCnt hk]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight k = x >>> k from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem shlR (y x : BitVec 64) (h : x.toNat < 64) :
    BinOp.apply .shl .W64 y x = BitVec.ofNat 64 (y.toNat * 2 ^ x.toNat) := by
  have e := shlB y h
  rwa [← ofNatTo x] at e

theorem addB (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `n & 63` at 32 bits is `n` for `n ≤ 58`. -/
theorem kS_val (x : BitVec 64) (h : x.toNat ≤ 58) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show Width.W32.bits = 32 from rfl]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem pow_lt {n : Nat} (h : n ≤ 58) : 16 * 2 ^ n ≤ 2 ^ 62 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have e : (2 : Nat) ^ 62 = 16 * 2 ^ 58 := by decide
  omega

section
variable [Labels]

/-- `2 << i ≤ 2^n`: the level's bounds check passes. -/
theorem c51_false {E : Env} {i n : Nat} (hsi : E.regs .rsi = BitVec.ofNat 64 2) (hdx : E.regs .rdx = BitVec.ofNat 64 i)
    (hcx : E.regs .rcx = BitVec.ofNat 64 (2 ^ n)) (h1 : i < n) (h2 : n ≤ 58) : c51.eval E = false := by
  have hp : 2 * 2 ^ i ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i + 1 ≤ n by omega)
    rw [Nat.pow_succ] at this
    omega
  have hn : 2 ^ n ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) h2
  have hs : BinOp.apply .shl .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 i) = BitVec.ofNat 64 (2 * 2 ^ i) := by
    rw [shlB _ (by omega), show (BitVec.ofNat 64 2).toNat = 2 from rfl]
  simp only [c51, SBool.eval, Sym.eval, hsi, hdx, hcx, hs]
  rcases Nat.lt_or_eq_of_le hp with hlt | heq
  · have h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 * 2 ^ i)) (BitVec.ofNat 64 (2 ^ n)) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      have e1 : 2 * 2 ^ i % 2 ^ 64 = 2 * 2 ^ i := Nat.mod_eq_of_lt (by omega)
      have e2 : 2 ^ n % 2 ^ 64 = 2 ^ n := Nat.mod_eq_of_lt (by omega)
      rw [e1, e2]
      exact hlt
    rw [h]
    rfl
  · rw [heq]
    have h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 ^ n)) (BitVec.ofNat 64 (2 ^ n)) = true := by
      simp only [CmpOp.apply, low_W64, beq_self_eq_true]
    rw [h, Bool.not_true, Bool.and_false]

omit [Labels] in
theorem ne63 {i : Nat} (h : i < 63) : (BitVec.ofNat 64 i == BitVec.ofNat 64 63) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- `i ≠ 63`. -/
theorem c63_false {E : Env} {i : Nat} (hdx : E.regs .rdx = BitVec.ofNat 64 i) (h : i < 63) : c63.eval E = false := by
  simp only [c63, SBool.eval, Sym.eval, hdx, CmpOp.apply, low_W64]
  exact ne63 h

/-- `i ≤ 59`: the level is not skipped. -/
theorem c59_false {E : Env} {i : Nat} (hdx : E.regs .rdx = BitVec.ofNat 64 i) (h : i < 59) : c59.eval E = false := by
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 59) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    have e1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    exact h
  simp only [c59, SBool.eval, Sym.eval, hdx, hu, Bool.not_true, Bool.false_and]

/-- The size check passes for `n ≤ 58`. -/
theorem okS_true {E : Env} (h : (E.regs .rdx).toNat ≤ 58) : okS.eval E = true := by
  have hk : kS.eval E = E.regs .rdx := kS_val _ h
  have hn : E.regs .rdx = BitVec.ofNat 64 (E.regs .rdx).toNat := ofNatTo _
  have hu : CmpOp.apply .ult .W64 (kS.eval E) (BitVec.ofNat 64 60) = true := by
    rw [hk]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      show Width.W64.bits = 64 from rfl]
    omega
  have hv : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 16) (kS.eval E))
      (BitVec.ofNat 64 9223372036854775801) = true := by
    rw [hk, hn, shlB _ (by omega)]
    have := pow_lt h
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      show Width.W64.bits = 64 from rfl]
    omega
  simp only [okS, SBool.eval, Sym.eval]
  rw [Bool.not_eq_true']
  refine (RustAlloc.flags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

end

section
variable [XHostV] [AllocModel]

/-- The reduction table's address. -/
def T : BitVec 64 := (Labels.label tblL).toBitVec

/-- The precondition: `r.len() ≤ 58`; the stack `calloc` and the frame use (`Stk 48`); the output's 24 bytes, `r`'s
`16 n` and the reduction table (16-byte aligned, `G_SPILL`) data memory, not wrapping, apart from the stack, the
registry and each other. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 48 m
  n58 : nOf m ≤ 58
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 48 m) (stack + 56)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rP m) (16 * nOf m)
  rNw : NoWrap (rP m) (16 * nOf m)
  rW : Apart (rP m) (16 * nOf m) (W 48 m) (stack + 56)
  rG : Apart (rP m) (16 * nOf m) base size
  rO : Apart (rP m) (16 * nOf m) (outOf m) 24
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  tAl : T.toNat % 16 = 0
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tW : Apart T 16 (W 48 m) (stack + 56)
  tG : Apart T 16 base size
  tO : Apart T 16 (outOf m) 24

/-- The postcondition: the output is `Vec { cap: 2^n, ptr, len: 2^n }`, `ptr` a fresh 16-byte aligned block of
`16 · 2^n` bytes in the registry holding `eqT r n`; every byte outside the output, the block, the registry and the stack
below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (szOf m) ∧
    Adds m.dmem m'.dmem (blk m m') (szOf m) ∧ TblAt m'.dmem (blk m m') (eqT (rV m) (nOf m)) (lenOf m) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ InRange (blk m m') (szOf m) a ∨
      InRange base size a ∨ InRange (W 48 m) (stack + 48) a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point past `calloc` keeps: the block, the header, the frame. -/
structure Com (m : MachineData) (q : BitVec 64) (d : MachineData) : Prop where
  q0 : q ≠ 0
  al : q.toNat % 16 = 0
  fresh : Fresh m.dmem d.dmem q (szOf m)
  adds : Adds m.dmem d.dmem q (szOf m)
  h0 : word d.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  h8 : word d.dmem (outOf m + BitVec.ofNat 64 8) = q
  h16 : word d.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)
  frame : SameOutside m.dmem d.dmem (fun a => InRange (outOf m) 24 a ∨ InRange q (szOf m) a ∨
    InRange base size a ∨ InRange (W 48 m) (stack + 48) a)
  cf : CallFrame m (R 48 m) (ws m) d
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r
  rsp : rspOf d = R 48 m + BitVec.ofNat 64 8
  v0 : d.zmms.get512 .mm0 = tVal

/-- The registers every head holds. -/
structure Regs (m : MachineData) (q : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  rax : reg d .rax = q + BitVec.ofNat 64 8
  rbx : reg d .rbx = rP m + BitVec.ofNat 64 (16 * nOf m)
  rcx : reg d .rcx = BitVec.ofNat 64 (lenOf m)
  rdx : reg d .rdx = BitVec.ofNat 64 i
  rsi : reg d .rsi = BitVec.ofNat 64 2
  rdi : reg d .rdi = BitVec.ofNat 64 16
  r14 : reg d .r14 = rP m + BitVec.ofNat 64 (16 * i)

/-- At the outer head, level `i` next. -/
structure OHead (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 49)
  lt : i < nOf m
  regs : Regs m q i st.data
  com : Com m q st.data
  tbl : TblAt st.data.dmem q (eqT (rV m) i) (lenOf m)

/-- `r_i` in XMM1, `r_i`'s words' XOR below its high word in XMM2. -/
def lane0 (x : BitVec 64) : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ x)).zeroExtend 512
def aVal (m : MachineData) (i : Nat) : BitVec 512 :=
  VBin.apply (.unpack 64 false) .W128 (lane0 (rV m i).1) (lane0 (rV m i).2)
def a2Val (m : MachineData) (i : Nat) : BitVec 512 := VBin.apply .xor .W128 (aVal m i) (lane0 (rV m i).2)

/-- At the inner head, turn `t` of level `i`. -/
structure IHead (k : Nat) (m : MachineData) (q : BitVec 64) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  lt : i < nOf m
  tl : t < 2 ^ i
  regs : Regs m q i st.data
  r8 : reg st.data .r8 = BitVec.ofNat 64 (16 * 2 ^ i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (2 ^ i - t)
  r10 : reg st.data .r10 = q + BitVec.ofNat 64 (16 * t + 8)
  v1 : st.data.zmms.get512 .mm1 = aVal m i
  v2 : st.data.zmms.get512 .mm2 = a2Val m i
  com : Com m q st.data
  tbl : TblAt st.data.dmem q (midT (rV m) i t) (lenOf m)

end

end

end X86.Pilot.EqTableSerial
