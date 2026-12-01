module

public import X86.Auto.PfxFacts

/-!
# `path_fold`: the hash input at a call

`th`'s input `pp | address | payload` read off the memory at the call: the tweak's bytes, the two children's words.
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

theorem uint8_congr {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  exact h

/-- A narrow one-byte load is the byte. -/
theorem byte_of_wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (d.get? a).getD 0 = UInt8.ofNat (wordN d a 1).toNat := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm 0 (by omega))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  have h := loadInt_of_get? d a 1 (fun _ => v) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hv)
  have e : wordN d a 1 = BitVec.ofNat 64 v.toNat := by
    unfold wordN
    rw [h, Option.getD_some]
    simp [Int.ofBytes]
  rw [e, hv]
  simp

/-- `bytesOf` over a concatenation. -/
theorem bytesOf_add (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  unfold bytesOf
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of a word whose value is known. -/
theorem bytes_word8 {d : DataMem} {a v : BitVec 64} (hm : Mapped d a 8) (h : word d a = v) :
    bytesOf d a 8 = leBytesOf 8 v := by
  unfold bytesOf leBytesOf
  apply List.map_congr_left
  intro i hi
  rw [byteOf_word hm h (List.mem_range.mp hi), Nat.pow_mul]

/-- A digest's 16 bytes at `a`. -/
theorem bytes_dg {d : DataMem} {a : BitVec 64} {x : Dg} (hm : Mapped d a 16) (h : dgAt d a = x) :
    bytesOf d a 16 = dgB x := by
  have h1 := bytes_word8 (a := a) (fun i hi => hm i (by omega)) (congrArg Prod.fst h)
  have h2 := bytes_word8 (a := a + BitVec.ofNat 64 8) (hm.shift (o := 8) (n' := 8) (by omega))
    (congrArg Prod.snd h)
  rw [show 16 = 8 + 8 from rfl, bytesOf_add, h1, h2]
  rfl

theorem leB {n v : Nat} (_hn : n ≤ 8) (hv : v < 2 ^ 64) :
    leBytesOf n (BitVec.ofNat 64 v) = (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i) := by
  unfold leBytesOf
  apply List.map_congr_left
  intro i hi
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

section
variable [XHostV] [AllocModel] {m d : MachineData}

theorem mapB (hpre : PreV m) (hV : VP m d.dmem) {o n : Nat} (h : o + n ≤ 176) :
    Mapped d.dmem (b0 m + BitVec.ofNat 64 o) n := by
  have hm := hV.sep.map (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  rw [← b0_eq hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm.shift (o := 1288 + o) (n' := n) (by omega)

/-- **`th`'s input at the call**: the parameter, the address of node `(z + 1, j)`, the two children. -/
theorem inpEq {z j : Nat} (hz : z < 16) (hj : j < 2 ^ 64) {l r : Dg} (hpre : PreV m) (hV : VP m d.dmem)
    (hsi : d.regs.get64 .rsi = ppOf m) (hdx : d.regs.get64 .rdx = b0 m + BitVec.ofNat 64 28)
    (hcx : d.regs.get64 .rcx = b0 m + BitVec.ofNat 64 48) (hr8 : d.regs.get64 .r8 = BitVec.ofNat 64 32)
    (hhi : ∀ i < 4, (d.dmem.get? (b0 m + BitVec.ofNat 64 (28 + i))).getD 0 = UInt8.ofNat ((z + 1) / 256 ^ i))
    (hlo : ∀ i < 4, (d.dmem.get? (b0 m + BitVec.ofNat 64 (32 + i))).getD 0 = UInt8.ofNat (j / 256 ^ i))
    (ht : (d.dmem.get? (b0 m + BitVec.ofNat 64 36)).getD 0 = 3)
    (hs : (d.dmem.get? (b0 m + BitVec.ofNat 64 37)).getD 0 = 0)
    (hl : dgAt d.dmem (b0 m + BitVec.ofNat 64 48) = l) (hr : dgAt d.dmem (b0 m + BitVec.ofNat 64 64) = r) :
    XmssTh.inp d = ppB m ++ addrNode (z + 1) j ++ dgB l ++ dgB r := by
  have hpp : HashHasher.ppB d = ppB m := by
    unfold HashHasher.ppB ppB
    have hn := hpre.sep.nw (ppOf m, 16) (List.mem_append_right _ (by simp [roP]))
    have hro := hV.ro (ppOf m, 16) (by simp [roP])
    have e : HashHasher.ppOf d = ppOf m := hsi
    rw [e]
    unfold bytesOf
    apply List.map_congr_left
    intro i hi
    have := hro _ (DispatchKit.inRange_self hn (List.mem_range.mp hi))
    simp only at this
    rw [this]
  have htw : ∀ i, HashHasher.twB d i = (d.dmem.get? (b0 m + BitVec.ofNat 64 (28 + i))).getD 0 := fun i => by
    unfold HashHasher.twB HashHasher.twOf
    rw [hdx, BitVec.add_assoc, ← BitVec.ofNat_add]
  have haddr : HashHasher.addrB d = addrNode (z + 1) j := by
    unfold HashHasher.addrB addrNode
    rw [leB (by omega) hj, leB (by omega) (by omega)]
    simp only [htw, show 28 + 4 = 32 + 0 from rfl, show 28 + 5 = 32 + 1 from rfl, show 28 + 6 = 32 + 2 from rfl,
      show 28 + 7 = 32 + 3 from rfl, show 28 + 8 = 36 from rfl, show 28 + 9 = 37 from rfl, ht, hs,
      List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
    rw [hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega)]
    rw [hhi 0 (by omega), hhi 1 (by omega), hhi 2 (by omega)]
    rfl
  have hbytes : bytesOf d.dmem (XmssTh.plOf d) (XmssTh.plLen d) = dgB l ++ dgB r := by
    have e1 : XmssTh.plOf d = b0 m + BitVec.ofNat 64 48 := hcx
    have e2 : XmssTh.plLen d = 16 + 16 := by unfold XmssTh.plLen; rw [hr8]; rfl
    rw [e2, bytesOf_add, e1, bytes_dg (mapB hpre hV (by omega)) hl, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 48 + 16 = 64 from rfl, bytes_dg (mapB hpre hV (by omega)) hr]
  unfold XmssTh.inp
  rw [hpp, haddr, hbytes]
  simp only [List.append_assoc]

end

end

end X86.Auto.Pfx
