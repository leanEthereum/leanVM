module

public import X86.Pilot.MapSumsWalks
public import X86.Pilot.TransposeBytes
public import X86.Pilot.Memset
public import X86.Sym.ByteChain
import all Kraken.Mem

/-!
# `kernels::map_sums`: the model, the contract, what each cut knows

`map_sums(maps, words, stride, out)` (`crates/stable_prover/keccak_gkr/src/kernels.rs`): byte `b` of `out[n]` is
`sum over i of maps[i][b](byte n of run i)`, run `i` the eight words from `words[stride * i]` and `maps[i][b]` a
`ByteMap` (`map_bytes`, one `vgf2p8affineqb` per register): `sumByte`, bit by bit `sumBit`. The binary accumulates the
sums a quarter of the rows at a time in eight YMM registers, stores them, transposes them with `transpose_bytes` and
copies the columns out.
-/

namespace X86.Pilot.MapSums

open X86.Sym X86.Cfg X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

/-! ## The model -/

/-- The arguments: the maps and their count, the words and their count, the stride, the output. -/
def mapsA (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def nOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def wordsA (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def sOf (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
def outA (m : MachineData) : BitVec 64 := m.regs.get64 .r9
/-- The frame: 6472 bytes below the return address. -/
def Fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 6472

/-- `maps[i][r]`, the matrix of row `r` of map `i`. -/
def matW (m : MachineData) (i r : Nat) : BitVec 64 := word m.dmem (mapsA m + BitVec.ofNat 64 (128 * i + 8 * r))
/-- Byte `b` of run `i`. -/
def srcB (m : MachineData) (i b : Nat) : BitVec 8 := memByte m.dmem (wordsA m + BitVec.ofNat 64 (8 * sOf m * i + b))
/-- Bit `q` of row `r`'s sum over the first `c` maps at byte `b`. -/
def sumBit (m : MachineData) (c r b q : Nat) : Bool := xorBits (fun i => affBit (matW m i r) (srcB m i b) q) c
/-- `sum over i < c of maps[i][r](byte b of run i)`. -/
def sumByte (m : MachineData) (c r b : Nat) : BitVec 8 := BitVec.ofLanes 8 1 fun q => BitVec.ofBool (sumBit m c r b q)

/-! ## The contract -/

section
variable [XHostV]

/-- The precondition: the frame (with `memset`'s and `transpose_bytes`' stack), the maps, the words and the output
data memory, not wrapping, apart (the maps and the words may not overlap the output or each other); a nonzero stride
and a length below `2 ^ 32` (the binary divides them at 32 bits), every run inside the words; `transpose_bytes`'
tables at their labels, apart from the frame and the output; the stack aligned as at a call; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : 6472 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  fMap : Mapped m.dmem (Fb m) 6480
  fNw : NoWrap (Fb m) 6480
  mMap : Mapped m.dmem (mapsA m) (128 * nOf m)
  mNw : NoWrap (mapsA m) (128 * nOf m)
  wMap : Mapped m.dmem (wordsA m) (8 * lenOf m)
  wNw : NoWrap (wordsA m) (8 * lenOf m)
  oMap : Mapped m.dmem (outA m) 1024
  oNw : NoWrap (outA m) 1024
  mF : Apart (mapsA m) (128 * nOf m) (Fb m) 6480
  wF : Apart (wordsA m) (8 * lenOf m) (Fb m) 6480
  oF : Apart (outA m) 1024 (Fb m) 6480
  mW : Apart (mapsA m) (128 * nOf m) (wordsA m) (8 * lenOf m)
  mO : Apart (mapsA m) (128 * nOf m) (outA m) 1024
  wO : Apart (wordsA m) (8 * lenOf m) (outA m) 1024
  sPos : 0 < sOf m
  s32 : sOf m < 2 ^ 32
  l32 : lenOf m < 2 ^ 32
  inb : 0 < nOf m → sOf m * (nOf m - 1) + 8 ≤ lenOf m
  t1At : BytesAt m.dmem TransposeBytes.T1 TransposeBytes.t1Bytes
  t1Nw : NoWrap TransposeBytes.T1 32
  t1Al : TransposeBytes.T1.toNat % 32 = 0
  t1F : Apart TransposeBytes.T1 32 (Fb m) 6480
  t1O : Apart TransposeBytes.T1 32 (outA m) 1024
  t2At : BytesAt m.dmem TransposeBytes.T2 TransposeBytes.t2Bytes
  t2Nw : NoWrap TransposeBytes.T2 8
  t2F : Apart TransposeBytes.T2 8 (Fb m) 6480
  t2O : Apart TransposeBytes.T2 8 (outA m) 1024
  t12 : Apart TransposeBytes.T1 32 TransposeBytes.T2 8
  df : m.df = false

end

/-- The postcondition: byte `b` of `out[n]` is row `b`'s sum at byte `n`; every byte but the output's and the frame's
as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ n < 64, ∀ b < 16, memByte m'.dmem (outA m + BitVec.ofNat 64 (16 * n + b)) = sumByte m (nOf m) b n) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (Fb m) 6472 p ∨ InRange (outA m) 1024 p) ∧ Saved m m'

/-! ## What the cuts know -/

/-- What may have changed: the frame and the output. -/
def XM (m : MachineData) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (Fb m) 6472 a ∨ InRange (outA m) 1024 a

/-- Back from `memset`: the sums zero. -/
def PM (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j < 1024, memByte d.dmem (Fb m + BitVec.ofNat 64 (4320 + j)) = 0

/-- After the `DIV`: the quotient, some maps. -/
def P23 (m : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  (g 18).toNat = lenOf m / sOf m ∧ 0 < nOf m

/-- The turn at the inner head. -/
def iOf (g : Nat → BitVec 64) : Nat := (g 22).toNat / 128

/-- At the inner head of quarter `o`, turn `i`: the registers' values, the accumulators the sums over the first `i`
maps, the quarters before stored. -/
structure PI (m : MachineData) (o : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  q : (g 18).toNat = lenOf m / sOf m
  r8 : (g 22).toNat = 128 * iOf g
  lt : iOf g < nOf m
  rdi : g 20 = BitVec.ofNat 64 (lenOf m + sOf m - sOf m * iOf g)
  rbp : g 21 = mapsA m + BitVec.ofNat 64 (24 + 32 * o)
  r9 : g 23 = wordsA m + BitVec.ofNat 64 (32 + 8 * sOf m * iOf g)
  b2 : g 24 = wordsA m + BitVec.ofNat 64 (8 * sOf m * iOf g)
  b3 : g 25 = mapsA m + BitVec.ofNat 64 (128 * iOf g + 32 * o)
  acc : ∀ f < 4, ∀ h < 2, ∀ p < 256,
    (d.zmms.get512 (accReg f h)).getLsbD p = sumBit m (iOf g) (4 * o + f) (32 * h + p / 8) (p % 8)
  sums : ∀ r < 4 * o, ∀ b < 64, ∀ t < 8,
    (memByte d.dmem (Fb m + BitVec.ofNat 64 (4320 + 64 * r + b))).getLsbD t = sumBit m (nOf m) r b t

/-- Back from `transpose_bytes`: the columns. -/
def PT (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ n < 64, ∀ b < 16, ∀ t < 8,
    (memByte d.dmem (Fb m + BitVec.ofNat 64 (5376 + 16 * n + b))).getLsbD t = sumBit m (nOf m) b n t

/-! ## Arithmetic -/

theorem add_toNat (a b : BitVec 64) : (BinOp.apply .add .W64 a b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := by
  simp [BinOp.apply, BitVec.toNat_add]

theorem mul_toNat (a b : BitVec 64) : (BinOp.apply .mul .W64 a b).toNat = a.toNat * b.toNat % 2 ^ 64 := by
  simp [BinOp.apply, BitVec.toNat_mul]

theorem sub_toNat (a b : BitVec 64) : (BinOp.apply .sub .W64 a b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by
  simp [BinOp.apply, BitVec.toNat_sub]

theorem shl7_toNat (a : BitVec 64) : (BinOp.apply .shl .W64 a (BitVec.ofNat 64 7)).toNat = a.toNat * 128 % 2 ^ 64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]

theorem addr_add (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem memByte_same {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R) {a : BitVec 64} (ha : ¬R a) :
    memByte d' a = memByte d a := by
  unfold VecBytes.memByte
  rw [h a ha]

/-- A mapped word's bit: its byte's. -/
theorem word_bit {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) {p : Nat} (hp : p < 64) :
    (word d a).getLsbD p = (memByte d (a + BitVec.ofNat 64 (p / 8))).getLsbD (p % 8) := by
  rw [word_eq h, BitVec.getLsbD_ofNat, testBit_ofBytes, getLsbD_memByte, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]
  simp [hp]

/-- **An accumulated bit as the model's**: an `accForm` read from the matrix's and the run's bytes. -/
theorem accForm_model [Labels] {E : Env} {m : MachineData} {i r f h : Nat} {acc : RegMm} {p : Nat}
    (hp : p < 256)
    (hmat : ∀ j < 8, memByte E.mem0 (E.base 3 + BitVec.ofNat 64 (8 * f + j)) =
      memByte m.dmem (mapsA m + BitVec.ofNat 64 (128 * i + 8 * r) + BitVec.ofNat 64 j))
    (hsrc : memByte E.mem0 (E.base 2 + BitVec.ofNat 64 (32 * h + p / 8)) = srcB m i (32 * h + p / 8))
    (hmap : Mapped m.dmem (mapsA m + BitVec.ofNat 64 (128 * i + 8 * r)) 8) :
    (accForm 3 (8 * f) 2 (32 * h) acc p).eval E =
      (affBit (matW m i r) (srcB m i (32 * h + p / 8)) (p % 8) ^^ (E.zmms acc).getLsbD p) := by
  have _ := hp
  rw [accForm_eval]
  refine congrArg (· ^^ _) (xorBits_congr fun k hk => ?_)
  rw [hmat _ (by omega), hsrc, matW, word_bit hmap (by omega)]
  have e1 : (8 * (7 - p % 8) + k) / 8 = 7 - p % 8 := by omega
  have e2 : (8 * (7 - p % 8) + k) % 8 = k := by omega
  rw [e1, e2]

/-- The sum over one more map. -/
theorem sumBit_succ (m : MachineData) (c r b q : Nat) :
    sumBit m (c + 1) r b q = (sumBit m c r b q ^^ affBit (matW m c r) (srcB m c b) q) := rfl

theorem sumBit_zero (m : MachineData) (r b q : Nat) : sumBit m 0 r b q = false := rfl

end

end X86.Pilot.MapSums
