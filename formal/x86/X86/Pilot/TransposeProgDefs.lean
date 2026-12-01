module

public import X86.Pilot.TransposeProgWalks
public import X86.Pilot.TransposeDispatch
public import X86.Pilot.RustAllocKit
public import X86.Cfg.Tac2

/-!
# `Folded::transpose` (`Transpose`): the contract

`Folded::transpose(v, n_lanes)` (`crates/stable_prover/pcs/src/whir_lanes.rs`), the result at RDI, `v` at RSI and
RDX, `n_lanes` at RCX: `len = v.len() / n_lanes` (a zero `n_lanes` traps), `stride = len.next_multiple_of(8)`, a trap
when `16 n_lanes stride` exceeds `isize::MAX - 7`; a buffer of `n_lanes stride` words from `__rust_alloc` (the
dangling 8 when empty), its chunks of 8 words by `dispatch` over `New_call_32`, then `Folded { coefs, len, stride }`.
-/

namespace X86.Pilot.TransposeProg

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.TransposeProgWalks

@[expose] public section

/-- The arguments: the result's place, `v`'s pointer and length, `n_lanes`. -/
def outS (m : MachineData) : BitVec 64 := reg m .rdi
def srcA (m : MachineData) : BitVec 64 := reg m .rsi
def sl (m : MachineData) : Nat := (reg m .rdx).toNat
def nl (m : MachineData) : Nat := (reg m .rcx).toNat
/-- `len`, `stride / 8`, `stride`, the chunks, the words. -/
def lq (m : MachineData) : Nat := sl m / nl m
def c8 (m : MachineData) : Nat := (lq m + 7) / 8
def strd (m : MachineData) : Nat := 8 * c8 m
def chunks (m : MachineData) : Nat := c8 m * nl m
def tot (m : MachineData) : Nat := 8 * chunks m
/-- Element `t` of chunk `i`: its index in `v`, its two words (zero past `len`). -/
def idx (m : MachineData) (i t : Nat) : Nat := (8 * i % strd m + t) * nl m + 8 * i / strd m
def eLo (m : MachineData) (i t : Nat) : BitVec 64 :=
  if 8 * i % strd m + t < lq m then word m.dmem (srcA m + BitVec.ofNat 64 (16 * idx m i t)) else 0
def eHi (m : MachineData) (i t : Nat) : BitVec 64 :=
  if 8 * i % strd m + t < lq m then word m.dmem (srcA m + BitVec.ofNat 64 (16 * idx m i t + 8)) else 0

/-- The result's buffer. -/
def ptrO (m m' : MachineData) : BitVec 64 := word m'.dmem (outS m + BitVec.ofNat 64 8)

/-- Region 0's base: the frame and the call's return slot, 128 below RSP. -/
def B0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 128

/-- The frame's words: `len`, `stride`, `n_lanes`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, BitVec.ofNat 64 (lq m)), (16, BitVec.ofNat 64 (strd m)), (24, reg m .rcx), (80, reg m .rbx), (88, reg m .r12),
    (96, reg m .r13), (104, reg m .r14), (112, reg m .r15), (120, reg m .rbp), (128, word m.dmem (rspOf m))]

section
variable [AllocModel] [XHostV]

/-- The stack: `Z D` bytes below RSP, `dispatch`'s `D + 320` under the frame (`__rust_alloc`'s fits). -/
def Z (D : Nat) : Nat := stack + D + 448
def K (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Z D)

/-- The precondition: the stack data memory, not wrapping, apart from the registry, aligned as at a call; the
result's 40 bytes and `v` data memory, not wrapping, apart from the stack and the registry; `v` not at the bottom
page's first 8 bytes (the dangling buffer is 8); a nonzero `n_lanes` and `16 n_lanes stride ≤ isize::MAX - 7` (the
Rust panics otherwise); the task's label below `2 ^ 32` (`movl`); DF clear. -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  sp : Z D ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D m) (Z D + 8)
  wNw : NoWrap (K D m) (Z D + 8)
  wG : Apart (K D m) (Z D + 8) base size
  oMap : Mapped m.dmem (outS m) 40
  oNw : NoWrap (outS m) 40
  oW : Apart (outS m) 40 (K D m) (Z D + 8)
  oG : Apart (outS m) 40 base size
  sMap : Mapped m.dmem (srcA m) (16 * sl m)
  sNw : NoWrap (srcA m) (16 * sl m)
  sW : Apart (srcA m) (16 * sl m) (K D m) (Z D + 8)
  sG : Apart (srcA m) (16 * sl m) base size
  sLo : 8 ≤ (srcA m).toNat
  nz : nl m ≠ 0
  cap : 16 * tot m ≤ 9223372036854775800
  df : m.df = false
  z32 : (Labels.label taskL).toBitVec.toNat < 2 ^ 32

/-- The postcondition: `Folded { coefs: Vec { cap, ptr, len }, len, stride }` at the result, `cap` and `len` the
`n_lanes stride` words, `ptr` (for a nonzero size) fresh and live, else 8; chunk `i` element `t` of the buffer as
the Rust's; the registry kept but at the buffer; every byte outside the result, the registry and the stack that was
data memory as it was; the callee-saved registers and the data memory kept. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outS m) = BitVec.ofNat 64 (tot m) ∧
    word m'.dmem (outS m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (tot m) ∧
    word m'.dmem (outS m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (lq m) ∧
    word m'.dmem (outS m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (strd m) ∧
    (tot m ≠ 0 → ptrO m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (ptrO m m') (16 * tot m) ∧
      live m'.dmem (ptrO m m') = some (16 * tot m)) ∧
    (tot m = 0 → ptrO m m' = 8#64) ∧
    (∀ i < chunks m, ∀ t < 8,
      word m'.dmem (ptrO m m' + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * t)) = eLo m i t ∧
      word m'.dmem (ptrO m m' + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * t + 8)) = eHi m i t) ∧
    (∀ q, q ≠ ptrO m m' → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outS m) 40 q ∨ InRange base size q ∨ InRange (K D m) (Z D) q ∨
      m.dmem.get? q = none) ∧ Saved m m'

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

/-- At the join (49), the buffer `p` in RBP. -/
structure At49 (D k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 49)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outS m
  rbp : reg st.data .rbp = p
  rsi : reg st.data .rsi = srcA m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (chunks m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (chunks m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (tot m)
  r15 : reg st.data .r15 = reg m .rdx
  cf : CallFrame m (B0 m) (ws m) st.data
  own : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem st.data.dmem p (16 * tot m) ∧ live st.data.dmem p = some (16 * tot m)
  p8 : tot m = 0 → p = 8#64
  lv : ∀ q, q ≠ p → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (fun q => InRange base size q ∨ InRange (K D m) (Z D) q ∨
    m.dmem.get? q = none)

/-! ## Numbers -/

omit [AllocModel] [XHostV] in
theorem nat_mask (n : Nat) (hn : n < 2 ^ 60) : n &&& 1152921504606846968 = 8 * (n / 8) := by
  have mb : ∀ i < 64, (1152921504606846968 : Nat).testBit i = decide (3 ≤ i ∧ i < 60) := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 8 * (n / 8) = (n >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h3 : i < 3
  · rw [mb i (by omega)]; simp [show ¬3 ≤ i by omega]
  · by_cases h60 : i < 60
    · rw [mb i (by omega), show 3 + (i - 3) = i by omega]; simp [show 3 ≤ i by omega, h60]
    · have hb : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [show 3 + (i - 3) = i by omega, hb]
      simp

omit [AllocModel] [XHostV] in
theorem shlK (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat * 2 ^ k) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
    simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

omit [AllocModel] [XHostV] in
theorem shrK (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
    simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  show (x >>> k).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

omit [AllocModel] [XHostV] in
theorem ofNatT (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-- The numbers the precondition bounds. -/
structure Nums (D : Nat) (m : MachineData) : Prop where
  n1 : 1 ≤ nl m
  lqn : lq m * nl m ≤ sl m
  lqs : lq m ≤ strd m
  sl8 : strd m < lq m + 8
  ts : tot m = strd m * nl m
  st : strd m ≤ tot m
  ct : 8 * chunks m = tot m
  tb : 16 * tot m ≤ 9223372036854775800
  lq7 : lq m + 7 < 2 ^ 60
  sb : (srcA m).toNat + 16 * sl m ≤ 2 ^ 64
  kN : (K D m).toNat = (rspOf m).toNat - Z D
  bN : (B0 m).toNat = (rspOf m).toNat - 128
  zR : Z D ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem nums {D : Nat} {m : MachineData} (h : Pre D m) : Nums D m := by
  have hn := h.nz
  have hc := h.cap
  have hs := h.sNw
  have hw := h.wNw
  have hz := h.sp
  unfold NoWrap at hs hw
  have e1 : lq m * nl m ≤ sl m := Nat.div_mul_le_self _ _
  have e2 : lq m ≤ strd m := by unfold strd c8; omega
  have e3 : strd m < lq m + 8 := by unfold strd c8; omega
  have e4 : tot m = strd m * nl m := by unfold tot strd chunks; rw [Nat.mul_assoc]
  have e5 : strd m ≤ tot m := by rw [e4]; exact Nat.le_mul_of_pos_right _ (by omega)
  have kN : (K D m).toNat = (rspOf m).toNat - Z D := toNat_below hz
  refine ⟨by omega, e1, e2, e3, e4, e5, rfl, hc, by omega, hs, kN, toNat_below (by unfold Z at hz; omega), hz, ?_⟩
  rw [kN] at hw
  omega

/-! ## The values, over the entry's registers -/

section
variable {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}

omit [AllocModel] in
theorem lS_eval : lS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (lq m) := by
  show BinOp.apply .udiv .W64 (reg m .rdx) (reg m .rcx) = _
  rw [ofNatT (reg m .rdx), udivN (BitVec.isLt _)]
  rfl

theorem strS_eval {D : Nat} (hN : Nums D m) :
    strS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (strd m) := by
  have h7 := hN.lq7
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 7) (lS.eval _)) (BitVec.ofNat 64 _) = _
  rw [lS_eval, addN]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1152921504606846968 : Nat) % 2 ^ 64 = 1152921504606846968 from rfl,
    Nat.mod_eq_of_lt (show 7 + lq m < 2 ^ 64 by omega), nat_mask _ (by omega)]
  unfold strd c8
  omega

theorem totS_eval {D : Nat} (hN : Nums D m) :
    totS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (tot m) := by
  show BinOp.apply .mul .W64 (strS.eval _) (reg m .rcx) = _
  rw [strS_eval hN, ofNatT (reg m .rcx), mulN, hN.ts]
  rfl

theorem byS_eval {D : Nat} (hN : Nums D m) :
    byS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (16 * tot m) := by
  have := hN.tb
  show BinOp.apply .shl .W64 (totS.eval _) (BitVec.ofNat 64 4) = _
  rw [totS_eval hN, shlK _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

theorem chS_eval {D : Nat} (hN : Nums D m) :
    chS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (chunks m) := by
  have := hN.tb
  have := hN.ct
  show BinOp.apply .shr .W64 (totS.eval _) (BitVec.ofNat 64 3) = _
  rw [totS_eval hN, shrK _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  congr 1
  omega

end

/-! ## The stack -/

/-- A range within the stack: data memory, not wrapping, apart from the registry, the result and `v`. -/
theorem sub {D : Nat} {m : MachineData} (h : Pre D m) {b : BitVec 64} {n : Nat} (h1 : (K D m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (K D m).toNat + (Z D + 8)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size ∧ Apart b n (outS m) 40 ∧
      Apart b n (srcA m) (16 * sl m) := by
  have hw := h.wNw
  have hg := h.wG
  have ho := h.oW
  have hs := h.sW
  unfold NoWrap at hw ⊢
  unfold Apart at hg ho hs ⊢
  exact ⟨mapped_sub h.wMap h.wNw h1 h2, by omega, by omega, by omega, by omega⟩

/-- `__rust_alloc`'s stack, called with the frame and the return slot 128 bytes below RSP. -/
theorem stk {D : Nat} {m : MachineData} (h : Pre D m) : RStk 128 m := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have hW : (WR 128 m).toNat = (rspOf m).toNat - (stack + 160) := toNat_below (by unfold Z at hz; omega)
  obtain ⟨m1, n1, g1, -, -⟩ := sub h (b := WR 128 m) (n := stack + 40 + 128) (by unfold Z at hz kN; omega)
    (by unfold Z at hz kN ⊢; omega)
  exact ⟨by unfold Z at hz; omega, m1, n1, g1, h.df⟩

/-- Region 0, the frame and the call's return slot. -/
theorem reg0 {D : Nat} {m : MachineData} (h : Pre D m) :
    Mapped m.dmem (B0 m) 136 ∧ NoWrap (B0 m) 136 ∧ Apart (B0 m) 136 base size ∧ Apart (B0 m) 136 (outS m) 40 ∧
      Apart (B0 m) 136 (srcA m) (16 * sl m) := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have bN := hN.bN
  exact sub h (by unfold Z at hz kN; omega) (by unfold Z at hz kN ⊢; omega)

omit [AllocModel] [XHostV] in
theorem b0_add (m : MachineData) : B0 m + BitVec.ofNat 64 128 = rspOf m := below_add _ _

end

end

end X86.Pilot.TransposeProg
