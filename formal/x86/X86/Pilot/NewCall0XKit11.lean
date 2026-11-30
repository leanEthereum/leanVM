module

public import X86.Pilot.NewCall0XKit10
public import X86.Pilot.NewCall0XW1367

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's tweaks and copies

A tweak's address from its bytes (`addr_of`), the bytes of 32-bit stores (`byteOf_trunc32`, `byteOf_mod32`, `shr_nat`),
a walk's copy between regions (`bytes_copyR`), the frame's word tables through kept bytes (`ws_keep`), the bottom
tree's node after one more level (`curB_succ`).
-/

namespace X86.Pilot.NewCall0XKit11

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4

@[expose] public section

theorem nmod32 (a j : Nat) (hj : j < 4) : a % 2 ^ 32 / 2 ^ (8 * j) % 256 = a / 2 ^ (8 * j) % 256 := by
  have e : 2 ^ 32 = 2 ^ (8 * j) * 2 ^ (32 - 8 * j) := by rw [← Nat.pow_add]; congr 1; omega
  have hd : 256 ∣ 2 ^ (32 - 8 * j) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- A byte of a 32-bit truncation. -/
theorem byteOf_trunc32 (x : BitVec 64) {j : Nat} (hj : j < 4) : byteOf (UnOp.apply .trunc .W32 x) j = byteOf x j := by
  rw [byteOf_mod, byteOf_mod]
  congr 1
  have h : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  rw [h, nmod32 _ _ hj]

/-- A byte of a value below `2 ^ 64` reduced mod `2 ^ 32`. -/
theorem byteOf_mod32 {x : Nat} (hx : x < 2 ^ 64) {j : Nat} (hj : j < 4) :
    byteOf (BitVec.ofNat 64 (x % 2 ^ 32)) j = byteOf (BitVec.ofNat 64 x) j := by
  rw [byteOf_mod, byteOf_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), nmod32 _ _ hj]

/-- A 64-bit right shift of a value below `2 ^ 64` by less than 64. -/
theorem shr_nat {e s : Nat} (he : e < 2 ^ 64) (hs : s < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (e >>> s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, shiftCount, shiftMask, ext, low, Width.bits, BitVec.ushiftRight_eq, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hs8 : s % 2 ^ 64 % 2 ^ 8 = s := by
    rw [Nat.mod_eq_of_lt (by omega_only [hs]), Nat.mod_eq_of_lt (by omega_only [hs])]
  rw [hs8, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (a := s) (by omega),
    Nat.mod_eq_of_lt (a := e) he, Nat.mod_eq_of_lt (a := e) he]

/-- **A tweak's address**: its `hi` at bytes 0..3, `lo` at 4..7, the type at 8, a zero at 9. -/
theorem addr_of {mc : MachineData} {a : BitVec 64} (ha : HashHasher.twOf mc = a) {t : UInt8} {H L : BitVec 64}
    (h0 : ∀ j < 4, mc.dmem.get? (a + BitVec.ofNat 64 j) = some (byteOf H j))
    (h1 : ∀ j < 4, mc.dmem.get? (a + BitVec.ofNat 64 (4 + j)) = some (byteOf L j))
    (h8 : mc.dmem.get? (a + BitVec.ofNat 64 8) = some t) (h9 : mc.dmem.get? (a + BitVec.ofNat 64 9) = some 0)
    (ht : t ||| (0 : UInt8) <<< 5 = t) : HashHasher.addrB mc = addrT t H L := by
  unfold HashHasher.addrB HashHasher.twB addrT
  rw [ha, h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h1 0 (by decide), h1 1 (by decide),
    h1 2 (by decide), h1 3 (by decide), h8, h9]
  simp only [Option.getD_some, ht]

/-- The bytes a walk's `n`-byte store of `v` at offset `o` of region 0 leaves, one at a time. -/
theorem wr_get [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {b : BitVec 64} {sz : Nat}
    (hb : E.regions[0]? = some (b, sz)) {o n : Nat} {v : Sym} (hw : NewCall0XW1367.wrN S 0 o n v = true)
    (hle : o + n ≤ sz) {j : Nat} (hj : j < n) :
    d.dmem.get? (b + BitVec.ofNat 64 (o + j)) = some (byteOf (v.eval E) j) := by
  have hb' := hm.bytesAt_write hb hle (v := v) fun i hi => by
    have := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
    exact beq_iff_eq.mp this
  have := hb' j (by rw [List.length_map, List.length_range]; exact hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [this, List.getElem_map, List.getElem_range]

/-- **A walk's copy** between regions, as bytes. -/
theorem bytes_copyR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {dr dO sr sO n : Nat}
    (h : NewCall0XCopy.copyX S.mem dr dO sr sO n = true) {bd bs : BitVec 64} {szd szs : Nat}
    (hd : E.regions[dr]? = some (bd, szd)) (hdn : dO + n ≤ szd) (hs : E.regions[sr]? = some (bs, szs)) :
    bytesOf d.dmem (bd + BitVec.ofNat 64 dO) n = bytesOf E.mem0 (bs + BitVec.ofNat 64 sO) n := by
  unfold bytesOf
  refine List.map_congr_left fun j hj => ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    NewCall0XCopy.Match.copyX hm h hd hdn hs (List.mem_range.mp hj)]
  rfl

/-- **A word table at `SP m` through kept frame bytes.** -/
theorem ws_keep {m : MachineData} {d d' : DataMem} {tbl : List (Nat × BitVec 64)} (h : WordsAt d (SP m) tbl)
    (hk : ∀ p ∈ tbl, ∀ j < 8, d'.get? (R m + BitVec.ofNat 64 (16 + p.1 + j)) =
      d.get? (R m + BitVec.ofNat 64 (16 + p.1 + j))) : WordsAt d' (SP m) tbl := fun p hp => by
  rw [← h p hp]
  exact word_congr fun j hj => by rw [sp_add]; exact hk p hp j hj

/-- `tbF`'s offsets. -/
theorem tbF_off {m : MachineData} {i : Nat} : ∀ p ∈ tbF m i, 16 ≤ p.1 ∧ p.1 ≤ 136 := by
  intro p hp
  simp only [tbF, tbT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **The bottom tree's node one level up.** -/
theorem curB_succ (m : MachineData) (i : Nat) {lv : Nat} (h : 1 ≤ lv) :
    curB m i lv = nodeB m.dmem (xT m i) (idxN m.dmem (xT m i)) lv (curB m i (lv - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, lv = j + 1 := ⟨lv - 1, by omega⟩
  simp only [curB, rootN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel]

end

end X86.Pilot.NewCall0XKit11
