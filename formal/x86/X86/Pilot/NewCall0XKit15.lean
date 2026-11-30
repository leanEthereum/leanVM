module

public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.NewCall0XCopy2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's nested copies

Copies decided by `copyY` (region 0 to region 0) as bytes and codeword segments, a segment of a codeword at a frame
offset, a segment through kept bytes, a 32-bit shift by 16.
-/

namespace X86.Pilot.NewCall0XKit15

open X86 X86.Sym X86.Model X86.Pilot.NewCall0Model X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XCopy2

@[expose] public section

/-- A 32-bit right shift by 16 of a value below `2 ^ 32`. -/
theorem shr32_16 {e : Nat} (he : e < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 e) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (e >>> 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, shiftCount, shiftMask, ext, low, Width.bits, BitVec.ushiftRight_eq, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have h16 : 16 % 2 ^ 64 % 2 ^ 8 &&& 31 = 16 := by decide
  have e1 : e % 2 ^ 64 = e := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he (by decide))
  have e2 : e % 2 ^ 32 = e := Nat.mod_eq_of_lt he
  rw [h16, e1, e2]

/-- A segment of a codeword at frame offset `o`. -/
theorem cw_sp {m : MachineData} {d : DataMem} {o s n : Nat} {x : BitVec 128} (h : CwAt d (SP m + BitVec.ofNat 64 o) x)
    (hs : s + n ≤ 58) : CwSeg d (R m + BitVec.ofNat 64 (16 + o + s)) x s n := fun j hj => by
  have := h (s + j) (by omega)
  rw [sp_add, Nat.zero_add] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + o + s + j = 16 + o + (s + j) by omega]
  exact this

/-- A segment through kept bytes. -/
theorem cw_keep {d d' : DataMem} {a : BitVec 64} {x : BitVec 128} {s n : Nat} (h : CwSeg d a x s n)
    (hk : ∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) : CwSeg d' a x s n :=
  fun j hj => (hk j hj).trans (h j hj)

variable [Labels]

/-- **Bytes through a walk's copy**, decided by `copyY`. -/
theorem bytes_copyY {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {b : BitVec 64} {sz : Nat}
    (hb : E.regions[0]? = some (b, sz)) {dO sO n : Nat} (h : copyY S.mem 0 dO 0 sO n = true) (hd : dO + n ≤ sz) :
    bytesOf d.dmem (b + BitVec.ofNat 64 dO) n = bytesOf E.mem0 (b + BitVec.ofNat 64 sO) n := by
  unfold bytesOf
  refine List.map_congr_left fun j hj => ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    Match.copyY hm h hb hd hb (List.mem_range.mp hj)]
  rfl

/-- **A codeword segment through a walk's copy**, decided by `copyY`. -/
theorem cw_copyY {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {b : BitVec 64} {sz : Nat}
    (hb : E.regions[0]? = some (b, sz)) {dO sO s n : Nat} (h : copyY S.mem 0 dO 0 sO n = true) (hd : dO + n ≤ sz)
    {x : BitVec 128} (hc : CwSeg E.mem0 (b + BitVec.ofNat 64 sO) x s n) :
    CwSeg d.dmem (b + BitVec.ofNat 64 dO) x s n := fun j hj => by
  have := hc j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
  rw [Match.copyY hm h hb hd hb hj, this]
  rfl

end

end X86.Pilot.NewCall0XKit15
