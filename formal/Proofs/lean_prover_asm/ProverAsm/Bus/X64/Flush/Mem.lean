module

public import ProverAsm.Bus.X64.Flush.Entry
public import ProverAsm.Bus.X64.Flush.Prod
public import ProverAsm.Contract.Bus.Callees
public import NativeRustcX64.TreeFold.Bytes
import all Kraken.Mem
import all ProverAsm.Contract.Bus.Lanes

/-!
# `vertical::Message::flush`: the message's bytes

The contract states the message's sums (`Sum4At`), its total (`EsAt`) and its `usize`s (`UsizeAt`) as bytes; the
blocks of `flush` (`Flush.Entry`, `Flush.Reduce`, `Flush.Prod`) read and write them as loads and stores. Here:

- `toBytes_quad`, `esBytes`: the 96 bytes of four `E` words are the three 256-bit registers (`tquads`) of their
  twelve limbs (`tq`), so the total is read and written as `regBytes`;
- `loadInt_usize`, `loadInt_limb`: a `usize`, and a limb of an `E` of a vector, as an 8-byte load reads them;
- the memory after the zeroing (`zst`) and the three stores of the total (`fin`): unchanged outside the message's
  480 bytes (`get?_fin_out`), the sums zero (`get?_fin_zero`), the total's bytes the stored registers
  (`bytesAt_fin`), every byte still data memory (`kept_fin`);
- `hRes_eq`: the stored registers are the limbs of `Message.flush`'s total.
-/

namespace ProverAsm.Bus.X64.Flush

open NativeRustcX64 Kraken.X64 LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes ProverAsm.FieldE ProverAsm.FieldLanes64
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.Tactic ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Commit
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The twelve limbs of four `E` words, word `i`'s limb `c` at `3 i + c`. -/
def tq (e : Fin 4 → E) : Fin 12 → BitVec 64 :=
  ![(e 0).c0.lane.toBitVec, (e 0).c1.lane.toBitVec, (e 0).c2.lane.toBitVec,
    (e 1).c0.lane.toBitVec, (e 1).c1.lane.toBitVec, (e 1).c2.lane.toBitVec,
    (e 2).c0.lane.toBitVec, (e 2).c1.lane.toBitVec, (e 2).c2.lane.toBitVec,
    (e 3).c0.lane.toBitVec, (e 3).c1.lane.toBitVec, (e 3).c2.lane.toBitVec]

/-- Twelve qwords as three `ymm` values, four each. -/
def tquads (t : Fin 12 → BitVec 64) : Fin 3 → BitVec 256 :=
  ![quad (t 0) (t 1) (t 2) (t 3), quad (t 4) (t 5) (t 6) (t 7), quad (t 8) (t 9) (t 10) (t 11)]

/-- `fin d a V`: `d` with the 384 bytes from `a` zeroed and the three registers `V` stored from `a + 384`. -/
def fin (d : DataMem) (a : BitVec 64) (V : Fin 3 → BitVec 256) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (zst d a 12) (a + BitVec.ofNat 64 384) 32 (V 0).toInt)
    (a + BitVec.ofNat 64 416) 32 (V 1).toInt) (a + BitVec.ofNat 64 448) 32 (V 2).toInt

end

public section

/-! ## Bytes of words -/

theorem byte_lane (x : BitVec 256) (j r : Nat) (hr : r < 8) :
    x.toNat / 2 ^ (64 * j + 8 * r) % 256 = (x.lane 64 j).toNat / 2 ^ (8 * r) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h256 : ∀ n : Nat, n % 256 = n % 2 ^ 8 := fun _ ↦ rfl
  rw [h256, h256, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat, getLsbD_lane]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, show i + 8 * r < 64 by omega]
    congr 1
    omega
  · simp [hi]

/-- Eight bytes of a 256-bit value: its qword `j`'s. -/
theorem toBytes_lane (x : BitVec 256) (j : Nat) (c : Int) (hc : c = 2 ^ (64 * j)) :
    Int.toBytes 8 ((x.toNat : Int) / c) = wordBytes (UInt64.ofBitVec (x.lane 64 j)) := by
  subst hc
  rw [NativeRustcX64.Hasher.wordBytes_ofBitVec]
  apply List.ext_getElem?
  intro r
  by_cases hr : r < 8
  · rw [NativeRustcX64.Sym.toBytes_getElem? 8 _ r hr, List.getElem?_map, List.getElem?_range hr, Option.map_some,
      NativeRustcX64.Sym.byteOf_mod, Int.ediv_ediv_of_nonneg (by positivity), ← Int.pow_add,
      ← NativeRustcX64.Sym.natCast_div_mod, Int.toNat_natCast, byte_lane x j r hr]
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), List.getElem?_eq_none (by simp; omega)]

/-- **A `ymm` value's 32 bytes** are its four qwords'. -/
theorem toBytes_quad (a b c d : BitVec 64) :
    Int.toBytes 32 ((quad a b c d).toNat : Int) = wordBytes (UInt64.ofBitVec a) ++ wordBytes (UInt64.ofBitVec b) ++
      wordBytes (UInt64.ofBitVec c) ++ wordBytes (UInt64.ofBitVec d) := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, NativeRustcX64.Sym.toBytes_add,
    NativeRustcX64.Sym.toBytes_add, NativeRustcX64.Sym.toBytes_add, Int.ediv_ediv_of_nonneg (by decide),
    Int.ediv_ediv_of_nonneg (by decide), toBytes_lane _ 1 _ (by decide), toBytes_lane _ 2 _ (by decide),
    toBytes_lane _ 3 _ (by decide)]
  have h0 := toBytes_lane (quad a b c d) 0 1 (by decide)
  rw [Int.ediv_one] at h0
  rw [h0, lane_quad_0, lane_quad_1, lane_quad_2, lane_quad_3]
  simp only [List.append_assoc]

/-- **Four `E` words' 96 bytes** are the three `ymm` values of their limbs. -/
theorem esBytes (e : Fin 4 → E) : (List.ofFn e).flatMap E.toBytes = regBytes (tquads (tq e)) := by
  simp [regBytes, tquads, tq, toBytes_quad, List.ofFn_succ, E.toBytes, K.toBytes, E.limb, List.append_assoc]

/-- **A word's load.** -/
theorem loadInt_word {d : DataMem} {a : BitVec 64} {w : UInt64} (h : BytesAt d a (wordBytes w)) :
    Mem.loadInt d a 8 = some (w.toNat : Int) := by
  rw [show w = UInt64.ofBitVec w.toBitVec from rfl, NativeRustcX64.Hasher.wordBytes_ofBitVec] at h
  rw [NativeRustcX64.Sym.loadInt_of_get? d a 8 _ fun i hi ↦ by
    rw [h i (by simpa using hi), List.getElem_map, List.getElem_range]]
  have := NativeRustcX64.Sym.ofBytes_byteOf w.toBitVec 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this, Nat.mod_eq_of_lt w.toBitVec.isLt]
  rfl

/-- **A `usize`'s load.** -/
theorem loadInt_usize {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    Mem.loadInt d a 8 = some (n : Int) := by
  rw [loadInt_word h.2]
  congr 2
  exact Nat.mod_eq_of_lt h.1

theorem length_esBytes : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_esBytes xs, List.length_cons]
    simp [E.toBytes, K.toBytes, wordBytes]
    omega

/-- The middle of known bytes. -/
theorem bytesAt_mid {d : DataMem} {q : BitVec 64} {L₁ L₂ L₃ : List UInt8} (h : BytesAt d q (L₁ ++ L₂ ++ L₃)) :
    BytesAt d (q + BitVec.ofNat 64 L₁.length) L₂ := by
  intro k hk
  have := h (L₁.length + k) (by simp; omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at this
  rw [NativeRustcX64.Hasher.add_ofNat_add]
  simpa using this

/-- An `E` word's bytes around its limb `j`. -/
theorem eBytes_split (x : E) (j : Fin 3) :
    ∃ P Q, E.toBytes x = P ++ wordBytes (x.limb j).lane ++ Q ∧ P.length = 8 * j.val := by
  fin_cases j
  · exact ⟨[], K.toBytes (x.limb 1) ++ K.toBytes (x.limb 2), by simp [E.toBytes, K.toBytes], rfl⟩
  · exact ⟨K.toBytes (x.limb 0), K.toBytes (x.limb 2), by simp [E.toBytes, K.toBytes], rfl⟩
  · exact ⟨K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1), [], by simp [E.toBytes, K.toBytes],
      by simp [K.toBytes, wordBytes]⟩

/-- **A limb of a vector's `E` word**, by an 8-byte load. -/
theorem loadInt_limb {d : DataMem} {q : BitVec 64} {xs : List E} (h : BytesAt d q (xs.flatMap E.toBytes))
    {i : Nat} (hi : i < xs.length) (j : Fin 3) :
    Mem.loadInt d (q + BitVec.ofNat 64 (24 * i + 8 * j.val)) 8 = some ((xs[i].limb j).lane.toNat : Int) := by
  obtain ⟨P, Q, hx, hP⟩ := eBytes_split xs[i] j
  have hsplit : xs.flatMap E.toBytes =
      ((xs.take i).flatMap E.toBytes ++ P) ++ wordBytes (xs[i].limb j).lane ++
        (Q ++ (xs.drop (i + 1)).flatMap E.toBytes) := by
    conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons (by simpa using hi)]
    rw [List.flatMap_append, List.flatMap_cons, hx]
    simp only [List.append_assoc]
  have hl : ((xs.take i).flatMap E.toBytes ++ P).length = 24 * i + 8 * j.val := by
    rw [List.length_append, length_esBytes, List.length_take, Nat.min_eq_left hi.le, hP]
  have := bytesAt_mid (hsplit ▸ h)
  rw [hl] at this
  exact loadInt_word this

/-! ## The memory `flush` leaves -/

theorem get?_storeInt_out {d : DataMem} {a p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : n ≤ (p - a).toNat) : (Mem.storeInt d a n v).get? p = d.get? p := by
  unfold Mem.storeInt
  rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length]
  split_ifs
  · omega
  · rfl

theorem get?_storeInt_in {d : DataMem} {a p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : (p - a).toNat < n) : (Mem.storeInt d a n v).get? p = (Int.toBytes n v)[(p - a).toNat]? := by
  unfold Mem.storeInt
  rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length]
  simp only [h, ↓reduceIte]

theorem isSome_storeInt {d : DataMem} (a : BitVec 64) {p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : (d.get? p).isSome) : ((Mem.storeInt d a n v).get? p).isSome := by
  by_cases hp : (p - a).toNat < n
  · rw [get?_storeInt_in v hn hp, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hp)]
    rfl
  · rw [get?_storeInt_out v hn (by omega)]
    exact h

theorem off_sub_off (a : BitVec 64) (c e : Nat) (hc : c < 2 ^ 64) (he : e < 2 ^ 64) :
    ((a + BitVec.ofNat 64 c) - (a + BitVec.ofNat 64 e)).toNat = (c + (2 ^ 64 - e)) % 2 ^ 64 := by
  rw [ProverAsm.FieldLanes64.Tactic.add_sub_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt he]
  omega

theorem toBytes_zero : Int.toBytes 32 0 = List.replicate 32 0 := by decide

/-- The bytes of the zeroing: the `32 j` bytes from `a` zero, the others `d`'s. -/
theorem get?_zst (d : DataMem) (a p : BitVec 64) :
    ∀ j, j ≤ 12 → (zst d a j).get? p = if (p - a).toNat < 32 * j then some 0 else d.get? p
  | 0, _ => by simp [zst]
  | j + 1, hj => by
    have hX := (p - a).isLt
    have hs := NativeRustcX64.Sym.sub_add_toNat p a (32 * j) (by omega)
    by_cases h : (p - (a + BitVec.ofNat 64 (32 * j))).toNat < 32
    · rw [zst, get?_storeInt_in _ (by decide) h, toBytes_zero, List.getElem?_replicate]
      split_ifs <;> first | rfl | omega
    · rw [zst, get?_storeInt_out _ (by decide) (by omega), get?_zst d a p j (by omega)]
      split_ifs <;> first | rfl | omega

theorem get?_fin_out {d : DataMem} {a p : BitVec 64} (V : Fin 3 → BitVec 256) (h : 480 ≤ (p - a).toNat) :
    (fin d a V).get? p = d.get? p := by
  have hX := (p - a).isLt
  have h1 := NativeRustcX64.Sym.sub_add_toNat p a 384 (by decide)
  have h2 := NativeRustcX64.Sym.sub_add_toNat p a 416 (by decide)
  have h3 := NativeRustcX64.Sym.sub_add_toNat p a 448 (by decide)
  rw [fin, get?_storeInt_out _ (by decide) (by omega), get?_storeInt_out _ (by decide) (by omega),
    get?_storeInt_out _ (by decide) (by omega), get?_zst d a p 12 le_rfl]
  split_ifs <;> first | rfl | omega

theorem get?_fin_zero {d : DataMem} {a p : BitVec 64} (V : Fin 3 → BitVec 256) (h : (p - a).toNat < 384) :
    (fin d a V).get? p = some 0 := by
  have hX := (p - a).isLt
  have h1 := NativeRustcX64.Sym.sub_add_toNat p a 384 (by decide)
  have h2 := NativeRustcX64.Sym.sub_add_toNat p a 416 (by decide)
  have h3 := NativeRustcX64.Sym.sub_add_toNat p a 448 (by decide)
  rw [fin, get?_storeInt_out _ (by decide) (by omega), get?_storeInt_out _ (by decide) (by omega),
    get?_storeInt_out _ (by decide) (by omega), get?_zst d a p 12 le_rfl]
  simp only [show (p - a).toNat < 32 * 12 by omega, ↓reduceIte]

theorem kept_fin {d : DataMem} (a : BitVec 64) (V : Fin 3 → BitVec 256) : Kept d (fin d a V) := by
  intro p hp
  refine isSome_storeInt _ _ (by decide) (isSome_storeInt _ _ (by decide) (isSome_storeInt _ _ (by decide) ?_))
  rw [get?_zst d a p 12 le_rfl]
  split_ifs
  · rfl
  · exact hp

/-- A store's own bytes. -/
theorem bytesAt_storeInt (d : DataMem) (a : BitVec 64) (V : BitVec 256) :
    BytesAt (Mem.storeInt d a 32 V.toInt) a (Int.toBytes 32 (V.toNat : Int)) := by
  intro i hi
  rw [Int.toBytes_length] at hi
  have hd : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  rw [get?_storeInt_in _ (by decide) (by omega), hd, NativeRustcX64.Sym.toBytes_toInt 32 rfl,
    List.getElem?_eq_getElem]

/-- Bytes a store does not reach. -/
theorem bytesAt_storeInt_out {d : DataMem} {a b : BitVec 64} {L : List UInt8} (v : Int) (h : BytesAt d b L)
    (hs : ∀ i < L.length, 32 ≤ (b + BitVec.ofNat 64 i - a).toNat) : BytesAt (Mem.storeInt d a 32 v) b L :=
  fun i hi ↦ by rw [get?_storeInt_out _ (by decide) (hs i hi)]; exact h i hi

/-- **The total stored.** -/
theorem bytesAt_fin (d : DataMem) (a : BitVec 64) (V : Fin 3 → BitVec 256) :
    BytesAt (fin d a V) (a + BitVec.ofNat 64 384) (regBytes V) := by
  have hl : ∀ k, (Int.toBytes 32 ((V k).toNat : Int)).length = 32 := fun _ ↦ Int.toBytes_length _ _
  have hs : ∀ c e i, i < 32 → c + 32 ≤ e → e ≤ 448 → 32 ≤ (a + BitVec.ofNat 64 c + BitVec.ofNat 64 i -
      (a + BitVec.ofNat 64 e)).toNat := fun c e i hi hc he ↦ by
    rw [NativeRustcX64.Hasher.add_ofNat_add, off_sub_off _ _ _ (by omega) (by omega)]
    omega
  refine NativeRustcX64.TreeFold.bytesAt_append (NativeRustcX64.TreeFold.bytesAt_append ?_ ?_) ?_
  · exact bytesAt_storeInt_out _ (bytesAt_storeInt_out _ (bytesAt_storeInt _ _ _)
      fun i hi ↦ hs 384 416 i (by rw [hl] at hi; exact hi) (by omega) (by decide))
      fun i hi ↦ hs 384 448 i (by rw [hl] at hi; exact hi) (by omega) (by decide)
  · rw [hl, NativeRustcX64.Hasher.add_ofNat_add]
    exact bytesAt_storeInt_out _ (bytesAt_storeInt _ _ _)
      fun i hi ↦ hs 416 448 i (by rw [hl] at hi; exact hi) (by omega) (by decide)
  · rw [List.length_append, hl, hl, NativeRustcX64.Hasher.add_ofNat_add]
    exact bytesAt_storeInt _ _ _

theorem get?_zst_out {d : DataMem} {a p : BitVec 64} (h : 384 ≤ (p - a).toNat) : (zst d a 12).get? p = d.get? p := by
  rw [get?_zst d a p 12 le_rfl]
  simp only [show ¬(p - a).toNat < 32 * 12 by omega, ↓reduceIte]

theorem loadInt_congr {d d' : DataMem} {q : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) :
    Mem.loadInt d' q n = Mem.loadInt d q n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  exact List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

/-- Bytes the zeroing does not reach. -/
theorem bytesAt_zst {d : DataMem} {a b : BitVec 64} {L : List UInt8} (h : BytesAt d b L)
    (hs : ∀ i < L.length, 384 ≤ (b + BitVec.ofNat 64 i - a).toNat) : BytesAt (zst d a 12) b L :=
  fun i hi ↦ by rw [get?_zst_out (hs i hi)]; exact h i hi

/-- A load the zeroing does not reach. -/
theorem loadInt_zst {d : DataMem} {a q : BitVec 64} {n : Nat}
    (hs : ∀ i < n, 384 ≤ (q + BitVec.ofNat 64 i - a).toNat) : Mem.loadInt (zst d a 12) q n = Mem.loadInt d q n :=
  loadInt_congr fun i hi ↦ get?_zst_out (hs i hi)

theorem off_sub (a : BitVec 64) (c : Nat) : (a + BitVec.ofNat 64 c - a).toNat = c % 2 ^ 64 := by
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]

theorem off_off_sub (a : BitVec 64) (c i : Nat) :
    (a + BitVec.ofNat 64 c + BitVec.ofNat 64 i - a).toNat = (c + i) % 2 ^ 64 := by
  rw [NativeRustcX64.Hasher.add_ofNat_add, off_sub]

/-- An address of a range apart from another, from the other's start: past its end. -/
theorem le_sub_of_apart {a b : BitVec 64} {n m i : Nat} (hap : Apart a n b m) (ha : NoWrap a n) (hb : NoWrap b m)
    (hi : i < m) : n ≤ (b + BitVec.ofNat 64 i - a).toNat := by
  unfold Apart NoWrap at *
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A mapped range loads. -/
theorem loadInt_some {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : ∃ v, Mem.loadInt d a n = some v :=
  ⟨_, NativeRustcX64.Sym.loadInt_of_get? d a n (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
    rw [hb]
    rfl⟩

/-- A `ymm` value moved in a `zmm` register, read as an `xmm` value. -/
theorem take128_ze (w : BitVec 256) : (BitVec.zeroExtend 512 w).take 128 = pair (w.lane 64 0) (w.lane 64 1) := by
  conv_lhs => rw [eq_quad (x := w) rfl rfl rfl rfl]
  exact take_128_quad _ _ _ _

/-- A `ymm` value moved in a `zmm` register: its high block. -/
theorem lane1_ze (w : BitVec 256) :
    BitVec.lane 128 1 ((BitVec.zeroExtend 512 w).take 256) = pair (w.lane 64 2) (w.lane 64 3) := by
  rw [take_zeroExtend_256]
  conv_lhs => rw [eq_quad (x := w) rfl rfl rfl rfl]
  exact BitVec.extractLsb'_append_eq_left

theorem lo_of {x : BitVec 512} {w : BitVec 256} (h : x = BitVec.zeroExtend 512 w) :
    x.take 128 = pair (w.lane 64 0) (w.lane 64 1) := h ▸ take128_ze w

theorem hi_of {x : BitVec 512} {w : BitVec 256} (h : x = BitVec.zeroExtend 512 w) :
    BitVec.lane 128 1 (x.take 256) = pair (w.lane 64 2) (w.lane 64 3) := h ▸ lane1_ze w

/-- `(%rcx,%rax,8)` with RAX `3 b`: the `b`th 24-byte element, plus the displacement. -/
theorem addrIdx_eq (p b : BitVec 64) (j : Nat) (d : Int64) (hd : d.toBitVec = BitVec.ofNat 64 (8 * j)) :
    addrIdx p (b * 3) 8 d = p + BitVec.ofNat 64 (24 * b.toNat + 8 * j) := by
  rw [addrIdx, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt,
    ← Int64.toInt_toBitVec, BitVec.ofInt_toInt, hd, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_assoc,
    BitVec.ofNat_add, BitVec.mul_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show ((3 : BitVec 64) * 8#64).toNat = 24 from rfl, Nat.mul_comm]

/-- The bytes of a zero `Sum4`. -/
theorem regBytes_zero : regBytes Sum4.zero.regs = List.replicate 96 0 := by decide

/-! ## The values -/

theorem c0_add_toE (e : E) (y : F192) : (e + y.toE).c0.lane.toBitVec = e.c0.lane.toBitVec ^^^ y.c0 := rfl
theorem c1_add_toE (e : E) (y : F192) : (e + y.toE).c1.lane.toBitVec = e.c1.lane.toBitVec ^^^ y.c1 := rfl
theorem c2_add_toE (e : E) (y : F192) : (e + y.toE).c2.lane.toBitVec = e.c2.lane.toBitVec ^^^ y.c2 := rfl

/-- **The stored registers** are the limbs of the total plus the factor times the reduced sums. -/
theorem hRes_eq (x : Fin 3 → BitVec 64) (r : Fin 12 → BitVec 64) (es : Fin 4 → E) :
    hRes x r (tq es) = tquads (tq fun i ↦ es i + (hF x).toE * (rF r i).toE) := by
  have e0 : (hF x).toE * (rF r 0).toE = (mul2 (fun _ ↦ hF x) ![rF r 0, rF r 1] 0).toE := by
    rw [toE_mul2]; rfl
  have e1 : (hF x).toE * (rF r 1).toE = (mul2 (fun _ ↦ hF x) ![rF r 0, rF r 1] 1).toE := by
    rw [toE_mul2]; rfl
  have e2 : (hF x).toE * (rF r 2).toE = (mul2 (fun _ ↦ hF x) ![rF r 2, rF r 3] 0).toE := by
    rw [toE_mul2]; rfl
  have e3 : (hF x).toE * (rF r 3).toE = (mul2 (fun _ ↦ hF x) ![rF r 2, rF r 3] 1).toE := by
    rw [toE_mul2]; rfl
  funext k
  fin_cases k <;> simp only [hRes, tquads, tq, e0, e1, e2, e3, c0_add_toE, c1_add_toE, c2_add_toE] <;> rfl

theorem red_eq (w : BitVec 256) :
    ProverAsm.Field.reduceHalves (w.lane 64 2 ^^^ w.lane 64 0) (w.lane 64 3 ^^^ w.lane 64 1) =
      ProverAsm.Field.reduce (w.lane 128 0 ^^^ w.lane 128 1) := by
  rw [ProverAsm.Field.reduce, ← ProverAsm.Field.lane_zero, ← ProverAsm.Field.lane_one, lane_xor, lane_xor,
    lane_lane_128 _ 0 0 (by decide), lane_lane_128 _ 1 0 (by decide), lane_lane_128 _ 0 1 (by decide),
    lane_lane_128 _ 1 1 (by decide), BitVec.xor_comm (w.lane 64 2), BitVec.xor_comm (w.lane 64 3)]

/-- **A reduced sum**: the three coefficients `red`uces, of the qwords of the `Sum4`'s registers. -/
theorem toE_red (s : Sum4) :
    F192.toE ⟨ProverAsm.Field.reduceHalves ((s.regs 0).lane 64 2 ^^^ (s.regs 0).lane 64 0)
        ((s.regs 0).lane 64 3 ^^^ (s.regs 0).lane 64 1),
      ProverAsm.Field.reduceHalves ((s.regs 1).lane 64 2 ^^^ (s.regs 1).lane 64 0)
        ((s.regs 1).lane 64 3 ^^^ (s.regs 1).lane 64 1),
      ProverAsm.Field.reduceHalves ((s.regs 2).lane 64 2 ^^^ (s.regs 2).lane 64 0)
        ((s.regs 2).lane 64 3 ^^^ (s.regs 2).lane 64 1)⟩ = s.reduce := by
  rw [red_eq, red_eq, red_eq]
  rfl

end

end ProverAsm.Bus.X64.Flush
