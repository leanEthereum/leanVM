module

public import X86.Pilot.F64Inv
public import X86.Sym.LaneSimp
public import X86.Code.F.Inv_26c87f07
public meta import X86.Code.F.Inv_26c87f07
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `gf2_64x2::F128::inv`

`F128::inv` (`crates/stable_prover/primitives/src/field/gf2_64x2.rs`): the conjugate `(c0 + g c1, c1)`, the norm
(the `y^0` coefficient of the product with it, `reduce(c0 b0 + c1 c1)`), `F64::inv` of the norm, then the conjugate
times it. `c0` in RDI, `c1` in RSI, the result in RDX:RAX. Two walks joined by `F64::inv`'s contract. The norm's
reduction reads `G_SPILL` (`.LCPI311_0`) at the top nibble of the high half (`shuf_lo`, `spill_eq`); the products by
the inverse reduce by shifts (`redK`). The two loops of two turns unroll; the walk's exits after one turn are
refuted from the loop flag's bit (`flag_one`).
-/

namespace X86.Pilot.F128Inv

open X86.Sym X86.Code.F.Inv_26c87f07 X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.F64Inv (invM)

@[expose] public section

def tL : Label := ".LCPI.Leaves_4f5325c5.5"
def invL : Label := "_RNvMNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_64NtB2_3F643inv"

/-- `G_SPILL`'s bytes. -/
def gBytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]
def T0 : Nat := 7815787534036572928
def T1 : Nat := 14112292170975327407

theorem gBytes_length : gBytes.length = 16 := rfl

/-- At the entry: the stack from 120 below RSP (region 0, 16-byte aligned), `G_SPILL` (region 1). -/
def SA : SState := (((init [128, 16] [(.rsp, .ptr 0 120)] [(tL, 1)]).withAlign 0 4).withAlign 1 4).withKnownList
  [⟨1, 0, 8, .lit T0⟩, ⟨1, 8, 8, .lit T1⟩]
/-- Back from `F64::inv`. -/
def SB : SState := (init [128] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 31 SB

def l0 (x : Sym) : VSym := .lanes4 x (.lit 0) (.lit 0) (.lit 0)
/-- The conjugate's `c0`. -/
def b0S : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.reg .rsi) (.reg .rsi)) (.reg .rdi))
  (.bin .and .W32 (.bin .sar .W64 (.reg .rsi) (.lit 63)) (.lit 27))
/-- `c1 c1 + c0 b0`, unreduced. -/
def PS : VSym := .bin .xor .W128 (.bin (.clmul 17) .W128 (.un (.broadcast 64) .W128 (l0 (.reg .rsi)))
  (.un (.broadcast 64) .W128 (l0 (.reg .rsi)))) (.bin (.clmul 0) .W128 (l0 (.reg .rdi)) (l0 b0S))
def hiS : Sym := .vlane PS 1
def zS : Sym := .bin .xor .W64 (.bin .add .W64 hiS hiS) hiS
/-- The spill, `G_SPILL` at the top nibble of the high half. -/
def spS : VSym := .bin .shuffleBytes .W128 (.lanes4 (.lit T0) (.lit T1) (.lit 0) (.lit 0))
  (.un (.shrq 60) .W128 (.un (.shuffleDwords 238) .W128 PS))
/-- The norm. -/
def normS : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .mul .W64 zS (.lit 8)) (.vlane (.bin .xor .W128 PS spS) 0)) zS

/-- The reduction by shifts, as the binary orders it. -/
def vK (hi : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) hi)
  (.bin .xor .W64 (.bin .shr .W64 hi (.lit 61)) (.bin .shr .W64 hi (.lit 63)))
def redK (lo hi : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vK hi) (.lit 4))
  (.bin .mul .W64 (vK hi) (.lit 8))) (vK hi)) (.bin .xor .W64 (.bin .add .W64 (vK hi) (vK hi)) lo)
def qS (a b : Sym) (k : Nat) : Sym := .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (l0 a) (l0 b))) k
/-- `a b` in `K`, as the second loop computes it. -/
def redB (a b : Sym) : Sym := redK (qS a b 0) (qS a b 1)

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

/-! ## The model -/

/-- `mul_by_g`: the product by `x` in `K`. -/
def mulByG (c : BitVec 64) : BitVec 64 := (c <<< 1) ^^^ (BitVec.ofNat 64 27 * (c >>> 63))
/-- The conjugate's `c0`, `c0 + g c1`. -/
def conj0 (c0 c1 : BitVec 64) : BitVec 64 := c0 ^^^ mulByG c1
/-- `reduce` of a 128-bit product. -/
def red128 (p : BitVec 128) : BitVec 64 := red64 (p.extractLsb' 0 64) (p.extractLsb' 64 64)
/-- The norm, `(self * conjugate).c0 = reduce(c0 b0 + c1 c1)`. -/
def normOf (c0 c1 : BitVec 64) : BitVec 64 := red128 (BitVec.clmul c0 (conj0 c0 c1) ^^^ BitVec.clmul c1 c1)
/-- `F128::inv`: the conjugate times the norm's inverse. -/
def invF128 (c0 c1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  (mulF64 (conj0 c0 c1) (invM (normOf c0 c1)), mulF64 c1 (invM (normOf c0 c1)))

/-! ## The binary's values -/

/-- `G_SPILL`'s byte at `n`, the spill of a top nibble `n`. -/
def gB (n : Nat) : Nat := let s := n ^^^ (n >>> 1) ^^^ (n >>> 3); (s ^^^ (s <<< 1) ^^^ (s <<< 3) ^^^ (s <<< 4)) % 256

theorem shuf_bit : ∀ t < 64, ∀ k < 16,
    (if ((BitVec.ofNat 64 k).extractLsb' (8 * (t / 8)) 8).msb then 0#8 else
      (BitVec.ofNat 64 T1 ++ BitVec.ofNat 64 T0).extractLsb'
        (8 * (16 * (t / 8 / 16) + ((BitVec.ofNat 64 k).extractLsb' (8 * (t / 8)) 8).toNat % 16)) 8).getLsbD (t % 8) =
    (BitVec.ofNat 64 (gB k)).getLsbD t := by decide +kernel

theorem app_lo8 (y x : BitVec 64) {i : Nat} (hi : i < 8) : (y ++ x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
    show 8 * i + j < 64 by omega, ↓reduceIte]

/-- Lane 0 of `G_SPILL` shuffled by an index whose low qword is a nibble. -/
theorem shuf_lo (y x : BitVec 64) (hx : x.toNat < 16) :
    ((BitVec.ofNat 64 T1 ++ BitVec.ofNat 64 T0).shuffleBytes (y ++ x)).extractLsb' 0 64 =
      BitVec.ofNat 64 (gB x.toNat) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ x = BitVec.ofNat 64 k :=
    ⟨x.toNat, hx, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hl := BitVec.lane_ofLanes (w := 128) (c := 8) (fun i => if ((y ++ BitVec.ofNat 64 k).lane 8 i).msb then 0#8
    else (BitVec.ofNat 64 T1 ++ BitVec.ofNat 64 T0).lane 8 (16 * (i / 16) + ((y ++ BitVec.ofNat 64 k).lane 8 i).toNat % 16))
    (i := t / 8) (by decide) (by omega)
  have hb := congrArg (fun v => v.getLsbD (t % 8)) hl
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', show t % 8 < 8 from Nat.mod_lt _ (by decide), decide_true,
    Bool.true_and] at hb
  rw [show 8 * (t / 8) + t % 8 = t from Nat.div_add_mod t 8] at hb
  rw [BitVec.getLsbD_extractLsb', decide_eq_true ht, Bool.true_and, Nat.zero_add]
  unfold BitVec.shuffleBytes
  simp only [BitVec.lane]
  rw [hb]
  simp only [app_lo8 _ _ (show t / 8 < 8 by omega)]
  exact shuf_bit t ht k hk

theorem spill_tab : ∀ k < 16, BitVec.ofNat 64 (gB k) =
    (BitVec.ofNat 64 k ^^^ BitVec.ofNat 64 k >>> 1 ^^^ BitVec.ofNat 64 k >>> 3) ^^^
      (BitVec.ofNat 64 k ^^^ BitVec.ofNat 64 k >>> 1 ^^^ BitVec.ofNat 64 k >>> 3) <<< 1 ^^^
      (BitVec.ofNat 64 k ^^^ BitVec.ofNat 64 k >>> 1 ^^^ BitVec.ofNat 64 k >>> 3) <<< 3 ^^^
      (BitVec.ofNat 64 k ^^^ BitVec.ofNat 64 k >>> 1 ^^^ BitVec.ofNat 64 k >>> 3) <<< 4 := by decide +kernel

theorem shr_add (h : BitVec 64) (a : Nat) : h >>> (60 + a) = (h >>> 60) >>> a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

/-- The table's spill is the reduction's by shifts. -/
theorem spill_eq (h : BitVec 64) : BitVec.ofNat 64 (gB (h >>> 60).toNat) =
    (h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63) ^^^ (h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63) <<< 1 ^^^
      (h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63) <<< 3 ^^^ (h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63) <<< 4 := by
  have hn : (h >>> 60).toNat < 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := h.isLt
    omega
  rw [show h >>> 61 = (h >>> 60) >>> 1 from shr_add h 1, show h >>> 63 = (h >>> 60) >>> 3 from shr_add h 3]
  generalize h >>> 60 = n at hn ⊢
  have hn' : n = BitVec.ofNat 64 n.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt n.isLt])
  rw [hn']
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact spill_tab _ hn

theorem shifts (n : Nat) (hn : n < 64) : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
  unfold shiftCount
  simp only [low, Width.bits, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

section
variable [Labels]

theorem redK_eval (E : Env) (lo hi : Sym) : (redK lo hi).eval E = red64 (lo.eval E) (hi.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redK, vK, Sym.eval, BinOp.apply, low_W64, ext_W64, shifts 60 (by decide), shifts 61 (by decide),
    shifts 63 (by decide), shifts 4 (by decide), hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl]
  simp only [red64]
  generalize lo.eval E = l
  generalize hi.eval E = h
  rw [show h ^^^ (h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60) = h >>> 60 ^^^ h ^^^ (h >>> 61 ^^^ h >>> 63) by ac_rfl]
  generalize h >>> 60 ^^^ h ^^^ (h >>> 61 ^^^ h >>> 63) = v
  ac_rfl

theorem qS_eval (E : Env) (a b : Sym) (k : Nat) (hk : k < 2) :
    (qS a b k).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' (64 * k) 64 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
  · simp only [qS, l0, Sym.eval, VSym.eval, VUn.apply, VBin.apply]
    lane_simp

theorem redB_eval (E : Env) (a b : Sym) : (redB a b).eval E = mulF64 (a.eval E) (b.eval E) := by
  rw [redB, redK_eval, qS_eval E a b 0 (by decide), qS_eval E a b 1 (by decide)]
  rfl

theorem PS_lo (E : Env) : (Sym.vlane PS 0).eval E =
    (BitVec.clmul (E.regs .rsi) (E.regs .rsi) ^^^ BitVec.clmul (E.regs .rdi) (b0S.eval E)).extractLsb' 0 64 := by
  simp only [PS, l0, Sym.eval, VSym.eval, VUn.apply, VBin.apply]
  lane_simp

theorem PS_hi (E : Env) : (Sym.vlane PS 1).eval E =
    (BitVec.clmul (E.regs .rsi) (E.regs .rsi) ^^^ BitVec.clmul (E.regs .rdi) (b0S.eval E)).extractLsb' 64 64 := by
  simp only [PS, l0, Sym.eval, VSym.eval, VUn.apply, VBin.apply]
  lane_simp

theorem sp_lo (E : Env) : (Sym.vlane spS 0).eval E = BitVec.ofNat 64 (gB ((Sym.vlane PS 1).eval E >>> 60).toNat) := by
  simp only [spS, Sym.eval, VSym.eval, VUn.apply, VBin.apply]
  rw [lane_vext, BitVec.shuffleBytes_lanes]
  lane_simp
  exact shuf_lo _ _ (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (BitVec.extractLsb' 64 64 (VSym.eval E PS)).isLt
    omega)

theorem xor_lane0 (E : Env) (x y : VSym) :
    (Sym.vlane (.bin .xor .W128 x y) 0).eval E = (Sym.vlane x 0).eval E ^^^ (Sym.vlane y 0).eval E := by
  simp only [Sym.eval, VSym.eval, VBin.apply]
  rw [lane_vext, BitVec.extractLsb'_xor, lane_vlow _ _ _ (by decide), lane_vlow _ _ _ (by decide)]

omit [Labels] in
/-- The conjugate's carry: `R64` where `c`'s top bit is set. -/
theorem gmask (c : BitVec 64) : BinOp.apply .and .W32 (BinOp.apply .sar .W64 c (BitVec.ofNat 64 63))
    (BitVec.ofNat 64 27) = BitVec.ofNat 64 27 * (c >>> 63) := by
  have hs : BinOp.apply .sar .W64 c (BitVec.ofNat 64 63) = c.sshiftRight 63 := by
    simp only [BinOp.apply, low_W64, ext_W64, shifts 63 (by decide)]
  rw [hs]
  cases h : c.msb
  · have h1 : c >>> 63 = 0 := by
      apply BitVec.eq_of_toNat_eq
      show (c >>> 63).toNat = 0
      have := BitVec.msb_eq_false_iff_two_mul_lt.mp h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    rw [BitVec.sshiftRight_eq_of_msb_false h, h1]
    rfl
  · have h1 : c >>> 63 = 1 := by
      apply BitVec.eq_of_toNat_eq
      show (c >>> 63).toNat = 1
      have := BitVec.msb_eq_true_iff_two_mul_ge.mp h
      have := c.isLt
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    have h2 : (~~~c) >>> 63 = 0 := by
      apply BitVec.eq_of_toNat_eq
      show ((~~~c) >>> 63).toNat = 0
      have := BitVec.msb_eq_true_iff_two_mul_ge.mp h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not]
      omega
    rw [BitVec.sshiftRight_eq_of_msb_true h, h2, h1]
    rfl

theorem b0S_eval (E : Env) : b0S.eval E = conj0 (E.regs .rdi) (E.regs .rsi) := by
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .add .W64 (E.regs .rsi) (E.regs .rsi))
    (E.regs .rdi)) (BinOp.apply .and .W32 (BinOp.apply .sar .W64 (E.regs .rsi) (BitVec.ofNat 64 63))
    (BitVec.ofNat 64 27)) = _
  rw [gmask]
  simp only [BinOp.apply, low_W64, ext_W64, conj0, mulByG]
  rw [add_self_shl]
  ac_rfl

/-- The binary's norm: `reduce(c0 b0 + c1 c1)`. -/
theorem normS_eval (E : Env) : normS.eval E = normOf (E.regs .rdi) (E.regs .rsi) := by
  have h0 := PS_lo E
  have h1 := PS_hi E
  rw [b0S_eval] at h0 h1
  have hn : normS.eval E = BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .mul .W64
      (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((Sym.vlane PS 1).eval E) ((Sym.vlane PS 1).eval E))
        ((Sym.vlane PS 1).eval E)) (BitVec.ofNat 64 8))
      ((Sym.vlane PS 0).eval E ^^^ (Sym.vlane spS 0).eval E))
      (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((Sym.vlane PS 1).eval E) ((Sym.vlane PS 1).eval E))
        ((Sym.vlane PS 1).eval E)) := by
    rw [← xor_lane0]
    rfl
  rw [hn, sp_lo, h0, h1]
  unfold normOf red128
  rw [BitVec.xor_comm (BitVec.clmul (E.regs .rsi) (E.regs .rsi))]
  generalize (BitVec.clmul (E.regs .rdi) (conj0 (E.regs .rdi) (E.regs .rsi)) ^^^
    BitVec.clmul (E.regs .rsi) (E.regs .rsi)).extractLsb' 0 64 = lo
  generalize (BitVec.clmul (E.regs .rdi) (conj0 (E.regs .rdi) (E.regs .rsi)) ^^^
    BitVec.clmul (E.regs .rsi) (E.regs .rsi)).extractLsb' 64 64 = hi
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl, spill_eq]
  simp only [red64]
  rw [show hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60 = hi >>> 60 ^^^ hi >>> 61 ^^^ hi >>> 63 by ac_rfl]
  generalize hi >>> 60 ^^^ hi >>> 61 ^^^ hi >>> 63 = sp
  simp only [BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

/-- A loop flag set in a byte register: its bit test holds. -/
def flagS (x : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 x (.lit 1))) (.lit 1)) (.lit 0))

theorem flag_one (E : Env) (x : Sym) : (flagS x).eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (x.eval E)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

end

/-! ## The contract -/

section
variable [XHostV]

def c0Of (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def c1Of (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
/-- `G_SPILL`. -/
def G : BitVec 64 := (Labels.label tL).toBitVec
/-- The stack this function and `F64::inv` use: 184 bytes below the return address, and it. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 184
/-- The walks' region, 120 below the return address (16-byte aligned). -/
def B0 (m : MachineData) : BitVec 64 := W m + BitVec.ofNat 64 64

omit [XHostV] in
theorem b0_add (m : MachineData) : B0 m + BitVec.ofNat 64 120 = rspOf m := by
  unfold B0 W
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact BitVec.sub_add_cancel _ _

/-- The precondition: the stack data memory, not wrapping, aligned as at a call; `G_SPILL` (16-byte aligned) and
`F64::inv`'s `STEPS` at their labels, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  sp : 184 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) 192
  wNw : NoWrap (W m) 192
  gAt : BytesAt m.dmem G gBytes
  gNw : NoWrap G 16
  gAl : G.toNat % 16 = 0
  gW : Apart G 16 (W m) 192
  tAt : BytesAt m.dmem X86.Pilot.F64Inv.T X86.Pilot.F64Inv.stepBytes
  tNw : NoWrap X86.Pilot.F64Inv.T 128
  tW : Apart X86.Pilot.F64Inv.T 128 (W m) 192

/-- The postcondition: the inverse in RDX:RAX; every byte but the stack's below the return address kept; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = (invF128 (c0Of m) (c1Of m)).1 ∧ m'.regs.get64 .rdx = (invF128 (c0Of m) (c1Of m)).2 ∧
    SameOutside m.dmem m'.dmem (InRange (W m) 184) ∧ Saved m m'

theorem w_nat {m : MachineData} (hpre : Pre m) : (W m).toNat + 184 = (rspOf m).toNat := by
  have := hpre.sp
  unfold W
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem b0_nat {m : MachineData} (hpre : Pre m) : (B0 m).toNat = (W m).toNat + 64 := by
  have := hpre.wNw
  unfold NoWrap at this
  unfold B0
  rw [toNat_add_ofNat _ _ (by omega)]

theorem b0_al {m : MachineData} (hpre : Pre m) : (B0 m).toNat % 2 ^ 4 = 0 := by
  have := w_nat hpre
  have := b0_nat hpre
  have := hpre.al
  show (B0 m).toNat % 16 = 0
  omega

/-- `STEPS` keeps its bytes through a frame inside the stack. -/
theorem steps_keep {m : MachineData} (hpre : Pre m) {d : DataMem} {o n : Nat} (hon : o + n ≤ 192)
    (hf : SameOutside m.dmem d (InRange (W m + BitVec.ofNat 64 o) n)) :
    BytesAt d X86.Pilot.F64Inv.T X86.Pilot.F64Inv.stepBytes := by
  have w0 := hpre.wNw
  have t0 := hpre.tNw
  have tW := hpre.tW
  unfold NoWrap at w0 t0
  unfold Apart at tW
  exact hpre.tAt.of_sameOutside hf fun i hi => by
    rw [X86.Pilot.F64Inv.stepBytes_length] at hi
    range_omega

end

end

end X86.Pilot.F128Inv
