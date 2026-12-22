module

public import ProverAsm.Commit.X64.RunLayers.Contract
public import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# What the lone-layer closure's cut proofs share

The stack from the entry RSP `r0` down: the return address and the six pushes (region `0`, from
`r0 - 48`), the padding of the realignment, the frame (region `4`, the 296 bytes below `fTop`, the
pushes' bottom aligned down to 32, from `fBase`), then the outer memory `Out`: the stack below the
frame, down to `r0 - S`, where the callees' frames lie.

`LoneBase`: the facts every cut carries: the direction flag clear and memory as at the entry outside
the block and the `S` bytes below the entry RSP. The captures' regions, the tables and `memcpy`'s
slot are neither, so they keep their entry bytes (`cell_same`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The stack -/

/-- The pushes' bottom, aligned down to 32: the frame's top. -/
def fTop (m0 : MachineData) : BitVec 64 := (rspOf m0 - 48#64) &&& BitVec.ofNat 64 18446744073709551584

/-- The frame's base (region `4`): 296 bytes below its top, RSP less 8. -/
def fBase (m0 : MachineData) : BitVec 64 := fTop m0 - BitVec.ofNat 64 296

/-- The outer memory: the stack below the frame, from `S` bytes below the entry RSP. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) ((fBase m0).toNat - ((rspOf m0).toNat - S)) a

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
variable {m0 : MachineData} {S : Nat}

/-- The frame's top, in numbers. -/
theorem fTop_toNat (h : 48 ≤ (rspOf m0).toNat) :
    (fTop m0).toNat = (rspOf m0).toNat - 48 - ((rspOf m0).toNat - 48) % 32 := by
  rw [fTop, and_mask, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, rsp_sub h]

/-- The frame's geometry: its base 296 below its top, which is at most 79 below the entry RSP. -/
theorem frame_geom (h : 400 ≤ (rspOf m0).toNat) :
    (fBase m0).toNat + 296 = (fTop m0).toNat ∧ (fTop m0).toNat + 48 ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat ≤ (fTop m0).toNat + 79 ∧ (fTop m0).toNat % 32 = 0 := by
  have ht := fTop_toNat (m0 := m0) (by omega)
  have hb : (fBase m0).toNat = (fTop m0).toNat - 296 := rsp_sub (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [ht]
  omega

/-- The outer memory, in numbers. -/
theorem out_iff (hS : S ≤ (rspOf m0).toNat) (h : 400 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (fBase m0).toNat := by
  have hg := frame_geom (m0 := m0) (by omega)
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hS]; have := (fBase m0).isLt; omega), rsp_sub hS]
  omega

/-- The scratch stack, in numbers. -/
theorem scratch_iff (hS : S ≤ (rspOf m0).toNat) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS]; have := (rspOf m0).isLt; omega), rsp_sub hS]
  omega

/-- Off the stack, in numbers. -/
theorem offStack_iff (hS : S ≤ (rspOf m0).toNat) {b : BitVec 64} {n : Nat} :
    OffStackL m0 S b n ↔ b.toNat + n ≤ 2 ^ 64 ∧
      (b.toNat + n ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ b.toNat) := by
  unfold OffStackL NoWrap Apart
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
    (ha : ∀ r ∈ nttRegionsL p ev tb dim, Agree d d' r.1 r.2) : NttAt d' p ev tb dim := by
  obtain ⟨⟨hv, hk1, hk2⟩, hv2, hk3, hk4⟩ := h
  have hp := ha (p, nttBytes) (by simp [nttRegionsL])
  have he := ha (ev, 8 * (nttEvals dim).length) (by simp [nttRegionsL])
  have ht := ha (tb, tableBytes * dim) (by simp [nttRegionsL])
  dsimp only [nttBytes] at hp he ht
  refine ⟨⟨hv.agree (fun i hi => hp i (by omega)), hk1,
      hk2.agree (by rw [length_flatMap_toBytes]; exact he)⟩,
    hv2.agree (hp.shift (by omega)), hk3, hk4.agree (by
      rw [length_flatMap_toBytes, length_nttTables]
      intro i hi; exact ht i (by simp only [tableBytes]; omega))⟩

/-! ## The facts every cut carries -/

/-- The direction flag clear; memory as at the entry outside the block and the `S` bytes below the
entry RSP. -/
def LoneBase (S : Nat) (a : LoneArgs) (m0 d : MachineData) : Prop :=
  d.df = false ∧
    SameOutside m0.dmem d.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m0 S p)

/-- The table `.LCPI637_0`'s address. -/
abbrev tabAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! ".LCPI637_0").toBitVec

/-- The ghosts from `c10` on: the label regions' bases, the frame's base, the captures' pointers. -/
def G10 [Kraken.Labels] (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = tabAddr ∧ g 20 = fBase m0 ∧ g 21 = a.pLayer ∧ g 22 = a.pGlobal ∧
    g 25 = a.pBe ∧ g 26 = a.pSrc ∧ g 27 = a.pHalf ∧ g 28 = a.pN

/-- The ghosts from `c11` on: also `sub`'s and `num_blocks`' pointers. -/
def G11 [Kraken.Labels] (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  G10 a m0 g ∧ g 23 = a.pSub ∧ g 24 = a.pNb

/-- The regions of `c10`. -/
def R10 [Kraken.Labels] (a : LoneArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32),
    (fBase m0, 296), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8), (a.pSrc, 16), (a.pHalf, 8),
    (a.pN, 8)]

/-- The regions of `c11` and the cuts after it, before a loop's rows. -/
def R13 [Kraken.Labels] (a : LoneArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  R10 a m0 ++ [(a.pSub, 8), (a.pNb, 8)]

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

end

end ProverAsm.Commit.X64.RunLayers.Lone
