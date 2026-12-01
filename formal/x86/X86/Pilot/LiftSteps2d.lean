module

public import X86.Pilot.LiftSteps2c
public import X86.Spec.Bytes

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): `fold_row`'s byte loop

Byte `b` of the product (`bStep`: `wB`): the product's byte at frame `1760 + b` (`frame_byte`, `ldByte`, its value
the model's byte by `ext2`), the table entry at it a region of its own (`tbS`, RSI bounded by 16), its words XORed
into RCX:RAX (`foldP_succ`); the next byte, or the `out` update.
-/

namespace X86.Pilot.LiftSteps2d

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

/-- A byte of a word of a 128-bit value. -/
theorem ext2 (x : BitVec 128) {s t : Nat} (ht : t + 8 ≤ 64) :
    (x.extractLsb' s 64).extractLsb' t 8 = x.extractLsb' (s + t) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show t + i < 64 by omega,
    Nat.add_assoc]

/-- Byte `t` of a word, as `byteOf_word` gives it. -/
theorem byte_of (p : BitVec 64) (t : Nat) :
    UInt8.ofNat (p.toNat / 256 ^ t) = UInt8.ofNat (p.extractLsb' (8 * t) 8).toNat := by
  apply UInt8.toNat_inj.mp
  have e : (256 : Nat) ^ t = 2 ^ (8 * t) := by rw [Nat.pow_mul]
  simp only [UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, e]
  omega

/-- `fold_row`'s index: sixteen times the zero-extended byte, at 32 bits. -/
theorem byS_eval [Labels] {E : Env} {v : Nat} (hv : v < 256)
    (h : (Sym.loadx 0 1760 (.reg .rsi) 1).eval E = BitVec.ofNat 64 v) : byS.eval E = BitVec.ofNat 64 (16 * v) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 ((Sym.loadx 0 1760 (.reg .rsi) 1).eval E))
    (BitVec.ofNat 64 4) = _
  rw [h]
  have hs : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, UnOp.apply, hs, low, ext]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits, Nat.shiftLeft_eq]
  omega

/-- The byte at frame `1760 + b` read by `loadx`. -/
theorem ldByte [Labels] {E : Env} {d : DataMem} {B : BitVec 64} {b y : Nat} (hb0 : E.base 0 = B)
    (hmem : E.mem0 = d) (hsi : E.regs .rsi = BitVec.ofNat 64 b) (hb : b < 16)
    (hbyte : (d.get? (B + BitVec.ofNat 64 (1760 + b))).getD 0 = UInt8.ofNat y) (hy : y < 256) :
    (Sym.loadx 0 1760 (.reg .rsi) 1).eval E = BitVec.ofNat 64 y := by
  show E.load 0 (1760 + (E.regs .rsi).toNat) 1 = _
  rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Env.load
  simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Int.ofBytes_cons, Nat.add_zero, hb0,
    hmem, hbyte, show Int.ofBytes [] = 0 from rfl, Int.zero_mul, Int.zero_add, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt hy]
  rfl

section
variable [XHostV]

/-- The product's byte `b` at frame `1760 + b`. -/
theorem frame_byte {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {v : V}
    (h0 : fwd m d 1760 = v.extractLsb' 0 64) (h1 : fwd m d 1768 = v.extractLsb' 64 64) {b : Nat} (hb : b < 16) :
    (d.get? (G m + BitVec.ofNat 64 (1760 + b))).getD 0 = UInt8.ofNat (v.extractLsb' (8 * b) 8).toNat := by
  rcases Nat.lt_or_ge b 8 with hb8 | hb8
  · rw [← offA, byteOf_word (mapG hpre hk (o := 1760) (n := 8) (by decide)).1 h0 hb8, byte_of _ _,
      ext2 v (by omega), Nat.zero_add]
  · rw [show 1760 + b = 1768 + (b - 8) by omega, ← offA,
      byteOf_word (mapG hpre hk (o := 1768) (n := 8) (by decide)).1 h1 (show b - 8 < 8 by omega),
      byte_of _ _, ext2 v (by omega), show 64 + 8 * (b - 8) = 8 * b by omega]

end

end

end X86.Pilot.LiftSteps2d
