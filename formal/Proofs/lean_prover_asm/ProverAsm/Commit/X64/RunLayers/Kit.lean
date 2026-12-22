module

public import ProverAsm.Commit.X64.RunLayers.Contract
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# What the closures of `run_layers` share: the stack, transport, words

The stack from the entry RSP `r0` down: the return address and the six pushes (region `0`, from
`r0 - 48`), the padding of the realignment, the frame (region `4`, the `fsz` bytes below `fTop`, the
pushes' bottom aligned down to 32, from `fBase fsz`), then the outer memory `Out fsz S`: the stack
below the frame, down to `r0 - S`, where the callees' frames lie. `Frame smin fsz`: a closure's frame
size, picked by its bound on the stack.

`CutBase`: the facts every cut carries: the direction flag clear and memory as at the entry outside
the block and the `S` bytes below the entry RSP.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Statement.Commit
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The stack -/

/-- The pushes' bottom, aligned down to 32: the frame's top. -/
def fTop (m0 : MachineData) : BitVec 64 := (rspOf m0 - 48#64) &&& BitVec.ofNat 64 18446744073709551584

/-- The frame's base (region `4`): `fsz` bytes below its top, RSP less 8. -/
def fBase (fsz : Nat) (m0 : MachineData) : BitVec 64 := fTop m0 - BitVec.ofNat 64 fsz

/-- The outer memory: the stack below a frame of `fsz` bytes, from `S` bytes below the entry RSP. -/
def Out (fsz S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) ((fBase fsz m0).toNat - ((rspOf m0).toNat - S)) a

/-- A closure's frame of `fsz` bytes, with at least `smin` bytes of stack: `fsz` is `8` modulo `32`
(the frame's base is RSP less 8, RSP 32-aligned), and below the frame there is room for a callee's
24 bytes and the pushes' 80. A closure's precondition's bound on the stack, `smin ≤ S`, picks its
frame. -/
class Frame (smin : Nat) (fsz : outParam Nat) : Prop where
  ok : fsz % 32 = 8 ∧ fsz + 104 ≤ smin

/-- The offsets `slots` in region `4` of a frame of `fsz` bytes of its 32-byte slots, which
`vmovdqa` reads and writes: 32-aligned and in the frame. -/
class Slots (fsz : Nat) (slots : outParam (List Nat)) : Prop where
  ok : ∀ o ∈ slots, o % 32 = 8 ∧ o ≤ fsz

theorem rsp_sub {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have : n < 2 ^ 64 := by have := x.isLt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

theorem and_shift (n : Nat) (hn : n < 2 ^ 64) : n &&& ((2 ^ 59 - 1) <<< 5) = n >>> 5 <<< 5 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h5 : 5 ≤ i
  · by_cases h64 : i < 64
    · simp [h5, show i - 5 < 59 by omega, show 5 + (i - 5) = i by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h5, this, show ¬i - 5 < 59 by omega]
  · simp [h5]

/-- `x` aligned down to 32. -/
theorem and_mask (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat = x.toNat - x.toNat % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show 18446744073709551584 % 2 ^ 64 = (2 ^ 59 - 1) <<< 5 by decide, and_shift _ x.isLt,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

section
variable {m0 : MachineData} {S smin fsz : Nat}

/-- The frame's top, in numbers. -/
theorem fTop_toNat (h : 48 ≤ (rspOf m0).toNat) :
    (fTop m0).toNat = (rspOf m0).toNat - 48 - ((rspOf m0).toNat - 48) % 32 := by
  rw [fTop, and_mask, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, rsp_sub h]

/-- The frame's geometry: its base `fsz` below its top, which is at most 79 below the entry RSP. -/
theorem frame_geom (fsz : Nat) (h : fsz + 80 ≤ (rspOf m0).toNat) :
    (fBase fsz m0).toNat + fsz = (fTop m0).toNat ∧ (fTop m0).toNat + 48 ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat ≤ (fTop m0).toNat + 79 ∧ (fTop m0).toNat % 32 = 0 := by
  have ht := fTop_toNat (m0 := m0) (by omega)
  have hb : (fBase fsz m0).toNat = (fTop m0).toNat - fsz := rsp_sub (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [ht]
  omega

/-- The outer memory, in numbers. -/
theorem out_iff [hF : Frame smin fsz] (hS : S ≤ (rspOf m0).toNat) (h : smin ≤ S) {a : BitVec 64} :
    Out fsz S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (fBase fsz m0).toNat := by
  have := hF.ok
  have hg := frame_geom fsz (m0 := m0) (by omega)
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hS]; have := (fBase fsz m0).isLt; omega), rsp_sub hS]
  omega

/-- The scratch stack, in numbers. -/
theorem scratch_iff (hS : S ≤ (rspOf m0).toNat) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS]; have := (rspOf m0).isLt; omega), rsp_sub hS]
  omega

/-- Off the stack, in numbers. -/
theorem offStack_iff (hS : S ≤ (rspOf m0).toNat) {b : BitVec 64} {n : Nat} :
    OffStack m0 S b n ↔ b.toNat + n ≤ 2 ^ 64 ∧
      (b.toNat + n ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ b.toNat) := by
  unfold OffStack NoWrap Apart
  rw [rsp_sub hS]
  omega

end


/-- `x` modulo 32. -/
theorem and31 (x : BitVec 64) : (x &&& BitVec.ofNat 64 31).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

/-- A byte of a range that does not wrap and is apart from `[b, b + n)` is not in it. -/
theorem not_inRange_of {b x : BitVec 64} {n : Nat} (hnw : b.toNat + n ≤ 2 ^ 64)
    (h : x.toNat < b.toNat ∨ b.toNat + n ≤ x.toNat) : ¬InRange b n x := by
  rw [inRange_iff hnw]; omega


/-! ## Transport -/

/-- `d'` holds `d`'s `n` bytes from `a`. -/
def Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem Agree.shift {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {o m : Nat}
    (hm : o + m ≤ n) : Agree d d' (a + BitVec.ofNat 64 o) m := fun i hi => by
  rw [addr_add]; exact h (o + i) (by omega)

theorem _root_.NativeRustcX64.BytesAt.agree {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (ha : Agree d d' a bs.length) : BytesAt d' a bs := fun i hi => (ha i hi).trans (h i hi)

theorem length_wordBytes (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

theorem length_flatMap_toBytes (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, K.toBytes,
      length_wordBytes]
    omega

theorem length_nttTables (dim : Nat) : (nttTables dim).length = 768 * dim := by
  simp only [nttTables, nttTable, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem _root_.ProverAsm.Statement.Commit.UsizeAt.agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : UsizeAt d a n) (ha : Agree d d' a 8) : UsizeAt d' a n :=
  ⟨h.1, BytesAt.agree h.2 (by rw [length_wordBytes]; exact ha)⟩

theorem _root_.ProverAsm.Statement.Commit.VecAt.agree {d d' : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n)
    (ha : Agree d d' a 24) : VecAt d' a p n := by
  obtain ⟨cap, h0, h8, h16, h1, h2, h3, h4⟩ := h
  exact ⟨cap, h0.agree (fun i hi => ha i (by omega)),
    h8.agree (ha.shift (by omega)), h16.agree (ha.shift (by omega)), h1, h2, h3, h4⟩

/-- **The NTT's table where memory agrees on its three regions.** -/
theorem _root_.ProverAsm.Statement.Commit.NttAt.agree {d d' : DataMem} {p ev tb : BitVec 64} {dim : Nat} (h : NttAt d p ev tb dim)
    (ha : ∀ r ∈ nttRegions p ev tb dim, Agree d d' r.1 r.2) : NttAt d' p ev tb dim := by
  obtain ⟨⟨hv, hk1, hk2⟩, hv2, hk3, hk4⟩ := h
  have hp := ha (p, nttBytes) (by simp [nttRegions])
  have he := ha (ev, 8 * (nttEvals dim).length) (by simp [nttRegions])
  have ht := ha (tb, tableBytes * dim) (by simp [nttRegions])
  dsimp only [nttBytes] at hp he ht
  refine ⟨⟨hv.agree (fun i hi => hp i (by omega)), hk1,
      hk2.agree (by rw [length_flatMap_toBytes]; exact he)⟩,
    hv2.agree (hp.shift (by omega)), hk3, hk4.agree (by
      rw [length_flatMap_toBytes, length_nttTables]
      intro i hi; exact ht i (by simp only [tableBytes]; omega))⟩

/-! ## The facts every cut carries -/

/-- The direction flag clear; memory as at the entry outside the block, `n` bytes at `blk`, and the
`S` bytes below the entry RSP. -/
def CutBase (S : Nat) (blk : BitVec 64) (n : Nat) (m0 d : MachineData) : Prop :=
  d.df = false ∧ SameOutside m0.dmem d.dmem (fun p ↦ InRange blk n p ∨ scratch m0 S p)

/-- A cut's base, from its regions. -/
theorem base_of [Kraken.Labels] {B : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    {L : List (BitVec 64 × Nat)} (hR : B.regions g = L) (r : Nat) :
    (B.env g d ret).base r = ((L[r]?).map (·.1)).getD 0 := by
  show ((B.regions g)[r]?.map (·.1)).getD 0 = _
  rw [hR]

/-! ## Words -/

theorem ofBytes_range (f : Nat → UInt8) (n : Nat) :
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, natOfBytes_append_single, ih,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, List.length_map,
      List.length_range, Nat.mul_comm]

/-- A load of a word the memory holds. -/
theorem load_eq [Kraken.Labels] {env : Env} {r o n : Nat} :
    env.load r o n = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 o) n) := by
  unfold Env.load
  rw [ofBytes_natCast, ofBytes_range, BitVec.ofInt_natCast]
  unfold wordOf
  simp only [addr_add]

/-- `wordOf` reads only the word's bytes. -/
theorem wordOf_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    wordOf d' p n = wordOf d p n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

/-- A word below `2 ^ 64` as a `BitVec`. -/
theorem ofNat_word {v : BitVec 64} {w : Nat} (h : w = v.toNat) : BitVec.ofNat 64 w = v := by
  rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A word whose eight bytes are a value's. -/
theorem wordOf_byteOf {d : DataMem} {p v : BitVec 64}
    (h : ∀ t < 8, d.get? (p + BitVec.ofNat 64 t) = some (byteOf v t)) : wordOf d p 8 = v.toNat := by
  have hb : (List.range 8).map (fun i => (d.get? (p + BitVec.ofNat 64 i)).getD 0) =
      (List.range 8).map fun i => byteOf v (0 + i) :=
    List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi), Nat.zero_add]; rfl
  have he := ofBytes_byteOf v 0 8
  rw [← hb, ofBytes_natCast, ofBytes_range, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt v.isLt] at he
  exact Int.ofNat_inj.mp he

/-- A word as `K`, from its value. -/
theorem kAt_of_word {d : DataMem} {p v : BitVec 64} (h : wordOf d p 8 = v.toNat) :
    kAt d p = K.ofLane (UInt64.ofBitVec v) := by
  unfold kAt
  rw [h]
  apply K.ext
  simp

/-- A word whose bytes a leaf writes as a value's. -/
theorem word_write [Kraken.Labels] {env : Env} {Sy : SState} {d' : MachineData}
    (hm : Match env Sy d') {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n))
    {o : Nat} (hn : o + 8 ≤ n) {s : Sym} (hw : ∀ u < 8, findWrite r (o + u) Sy.mem = some (s, u)) :
    wordOf d'.dmem (b + BitVec.ofNat 64 o) 8 = (s.eval env).toNat := by
  have hby := hm.bytesAt_write hr (o := o) (n := 8) hn hw
  exact wordOf_byteOf fun u hu => by
    have := hby u (by simp; omega)
    simp only [List.getElem_map, List.getElem_range] at this
    exact this

/-- A word a leaf writes as a value's, or keeps from its cut's known words. -/
theorem word_known [Kraken.Labels] {env : Env} {Sy : SState} {d' : MachineData}
    (hm : Match env Sy d') {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n))
    {o : Nat} (hn : o + 8 ≤ n) {s : Sym}
    (hw : ∀ u < 8, findWrite r (o + u) (Sy.mem ++ Sy.known) = some (s, u)) :
    wordOf d'.dmem (b + BitVec.ofNat 64 o) 8 = (s.eval env).toNat := by
  refine wordOf_byteOf fun u hu => ?_
  rw [addr_add, hm.mem r b n hr (o + u) (by omega)]
  have h := hw u hu
  rw [findWrite_append] at h
  unfold memByte
  cases hf : findWrite r (o + u) Sy.mem with
  | some q =>
    rw [hf, Option.some_or] at h
    cases h
    rfl
  | none =>
    rw [hf, Option.none_or] at h
    rw [← memByte_known hm.known hr]
    unfold memByte
    rw [h]


/-! ## The executor's arithmetic at 64 bits -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem and64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp [BinOp.apply, low, ext]

theorem shr64 (x : BitVec 64) (s : Nat) (hs : s < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 s) = x >>> s := by
  have h8 : (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 s)).toNat = s := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 8)]
  have h63 : s &&& 63 = s := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  rw [h8, h63]
  rfl

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

/-- The difference of two words, in numbers. -/
theorem ofNat_sub {x y : Nat} (h : x ≤ y) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 y - BitVec.ofNat 64 x = BitVec.ofNat 64 (y - x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y - x < 2 ^ 64 by omega)]
  omega

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, low, ext]

theorem shl64 (x : BitVec 64) (s : Nat) (hs : s < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 s) = x <<< s := by
  have h8 : (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 s)).toNat = s := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 8)]
  have h63 : s &&& 63 = s := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  rw [h8, h63]

theorem or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp [BinOp.apply, low, ext]

/-- A word is zero, in numbers. -/
theorem ofNat_eq_zero {x : Nat} (hx : x < 2 ^ 64) (h : (BitVec.ofNat 64 x == 0#64) = true) : x = 0 := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

/-- A word nonzero, in numbers. -/
theorem pos_of_ne {x : Nat} (h : (BitVec.ofNat 64 x == 0#64) = false) : 0 < x :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; exact absurd h (by decide)

/-- `(x ||| y) >>> 32 = 0`: `y` below `2 ^ 32`. -/
theorem lt32_of_or (x y : BitVec 64) (h : ((x ||| y) >>> 32 == 0#64) = true) : y.toNat < 2 ^ 32 := by
  have h0 := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at h0
  have : y.toNat ≤ x.toNat ||| y.toNat := Nat.right_le_or
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0
  have := (Nat.div_eq_zero_iff_lt (by decide)).mp h0
  omega

/-- A word below `2 ^ 32`, from the code's test `(x | y) >> 32 == 0`. -/
theorem lt32 {x : BitVec 64} {y : Nat} (hy : y < 2 ^ 64)
    (h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 x (BitVec.ofNat 64 y))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true) : y < 2 ^ 32 := by
  rw [eq64, shr64 _ _ (by decide), or64] at h
  have := lt32_of_or _ _ h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy] at this

theorem low64_ne {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 64) : low .W64 (BitVec.ofNat 64 v) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv] at this
  simp at this
  omega

theorem low32_ne {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 32) : low .W32 (BitVec.ofNat 64 v) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv] at this
  simp at this
  omega

theorem low_zero (w : Width) : low w (0 : BitVec 64) = 0 := by
  simp [low]

end

end ProverAsm.Commit.X64.RunLayers
