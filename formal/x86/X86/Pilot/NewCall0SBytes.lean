module

public import X86.Pilot.NewCall0SModel

/-!
# `__aggregate_with`'s witness task (`New_call`): bytes of words, of `movbe` and `bswap` stores, of hash outputs

`bytes8`, `bytes16`: a mapped word's bytes are `lo8` of it. `th_bytes`, `k32_bytes`: the two (four) lanes a hash
leaves as words are `thB` (`k32`) of its input. `bytes_wordN`, `match_wordN`: a narrow load's bytes, a walk's narrow
store. `be32_swap`, `be32_bswap`: the four bytes of a `movbe` (`bswap`) of a register are `be32` of it.
-/

namespace X86.Pilot.NewCall0SBytes

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Pilot.HasherModel X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0SModel

@[expose] public section

theorem byteOf_eq (y : BitVec 64) (t : Nat) : byteOf y t = UInt8.ofBitVec (y.extractLsb' (8 * t) 8) := by
  simp only [byteOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  rfl

/-- Byte `t` of a 32-bit `movbe`'s value is byte `3 - t` of the register. -/
theorem swap_byte (x : BitVec 64) {t : Nat} (ht : t < 4) :
    byteOf (UnOp.apply .byteSwap .W32 x) t = byteOf x (3 - t) := by
  rw [byteOf_eq, byteOf_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [UnOp.apply, ext, low, Width.bits, BitVec.byteSwap, BitVec.ofLanes, BitVec.lane, List.range_succ]

/-- Byte `t` of a 32-bit `bswap`'s value, truncated, is byte `3 - t` of the register. -/
theorem bswap_byte (x : BitVec 64) {t : Nat} (ht : t < 4) :
    byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)) t = byteOf x (3 - t) := by
  rw [byteOf_eq, byteOf_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [UnOp.apply, bswapW, bswap32, ext, low, Width.bits, BitVec.take, BitVec.drop,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp

theorem be32_bytes (x : BitVec 64) (f : Nat → UInt8) (hf : ∀ t < 4, f t = byteOf x (3 - t)) :
    (List.range 4).map f = be32 x.toNat := by
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)]
  simp [byteOf, be32]

/-- **A `movbe` store's bytes**: `be32` of the register. -/
theorem be32_swap (x : BitVec 64) : (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 x)) = be32 x.toNat :=
  be32_bytes x _ fun _ ht => swap_byte x ht

/-- **A `bswap` store's bytes**: `be32` of the register. -/
theorem be32_bswap (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x))) = be32 x.toNat :=
  be32_bytes x _ fun _ ht => bswap_byte x ht

/-- The bytes of a narrow load. -/
theorem bytes_wordN {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 8) (hm : Mapped d a n) :
    bytesOf d a n = (List.range n).map (byteOf (wordN d a n)) := by
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hl : (Env.ofMachine ({ dmem := d } : MachineData) [(a, n)]).load 0 0 n = wordN d (a + BitVec.ofNat 64 0) n :=
    load_eqN (m := ({ dmem := d } : MachineData)) (R := [(a, n)]) (r := 0) rfl hm (by omega)
  rw [BitVec.add_zero] at hl
  have hb := byteOf_load (env := Env.ofMachine ({ dmem := d } : MachineData) [(a, n)]) (r := 0) (off := 0) ht' hn
  rw [hl, Nat.zero_add, show (Env.ofMachine ({ dmem := d } : MachineData) [(a, n)]).base 0 = a from rfl] at hb
  exact hb.symm

/-- **A narrow word of a region after a block**: the symbolic value the block leaves there. -/
theorem match_wordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o n sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + n ≤ sz) (hn : n ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A mapped word's bytes. -/
theorem bytes8 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) : bytesOf d a 8 = lo8 (word d a) :=
  List.map_congr_left fun t ht => by rw [get?_of_word hm (List.mem_range.mp ht)]; rfl

theorem bytesOf_add (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  simp only [bytesOf, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

theorem mapped_shift {d : DataMem} {a : BitVec 64} {n o k : Nat} (hm : Mapped d a n) (h : o + k ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o) k := fun j hj => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm (o + j) (by omega)

/-- Two mapped words' bytes. -/
theorem bytes16 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 16) :
    bytesOf d a 16 = lo8 (word d a) ++ lo8 (word d (a + BitVec.ofNat 64 8)) := by
  have h0 : Mapped d a 8 := fun j hj => hm j (by omega)
  rw [show 16 = 8 + 8 from rfl, bytesOf_add, bytes8 h0, bytes8 (mapped_shift hm (by omega))]

/-- **`th`'s output**: the two lanes as words are `thB` of the input. -/
theorem th_bytes {d : DataMem} {a : BitVec 64} {inp : List UInt8} (hm : Mapped d a 16)
    (h0 : word d a = (lane (keccak256L inp) 0).toBitVec)
    (h1 : word d (a + BitVec.ofNat 64 8) = (lane (keccak256L inp) 1).toBitVec) : bytesOf d a 16 = thB inp := by
  rw [bytes16 hm, h0, h1]
  rfl

/-- **A whole Keccak-256 output**: the four lanes as words are `k32` of the input. -/
theorem k32_bytes {d : DataMem} {a : BitVec 64} {inp : List UInt8} (hm : Mapped d a 32)
    (h : ∀ j < 4, word d (a + BitVec.ofNat 64 (8 * j)) = (lane (keccak256L inp) j).toBitVec) :
    bytesOf d a 32 = k32 inp := by
  have e : ∀ j < 4, bytesOf d (a + BitVec.ofNat 64 (8 * j)) 8 = lo8 (lane (keccak256L inp) j).toBitVec :=
    fun j hj => by rw [bytes8 (mapped_shift hm (by omega)), h j hj]
  have h0 := e 0 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at h0
  have h1 : bytesOf d (a + BitVec.ofNat 64 8) 8 = lo8 (lane (keccak256L inp) 1).toBitVec := e 1 (by decide)
  have h2 : bytesOf d (a + BitVec.ofNat 64 (8 + 8)) 8 = lo8 (lane (keccak256L inp) 2).toBitVec := e 2 (by decide)
  have h3 : bytesOf d (a + BitVec.ofNat 64 (8 + 8 + 8)) 8 = lo8 (lane (keccak256L inp) 3).toBitVec :=
    e 3 (by decide)
  rw [show 32 = 8 + 8 + 8 + 8 from rfl, bytesOf_add, bytesOf_add, bytesOf_add, h0, h1, h2, h3]
  simp only [k32, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

end

end X86.Pilot.NewCall0SBytes
