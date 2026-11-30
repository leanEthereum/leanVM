module

public import X86.Pilot.ToBytesQKit
public import X86.Pilot.ToBytesWalksQ2

/-!
# `write_phase`: the kit of the positions, the header and the leaves

`qcvtR_ok`: the binary's `u32` conversion of a value below `2 ^ 32`. The bytes' lengths (`qidx_len`, `qflat8`) and
their bound (`qtot`: the bytes up to the current phase's leaves below `2 ^ 60`, from `Pre.lenOk`), the positions'
bytes one by one (`qb266_succ`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort
open X86.Pilot.ToBytesWalksA

@[expose] public section

/-- The conversion of a value below `2 ^ 32`: its low byte not 1, shifted back the value. -/
theorem qcvtR_ok [Labels] {E : Env} {s : Sym} {r : Reg64} (hx : (s.eval E).toNat < 2 ^ 32) :
    CmpOp.apply .eq .W8 ((cvtR s r).eval E) (BitVec.ofNat 64 1) = false ∧
      BinOp.apply .shr .W64 ((cvtR s r).eval E) (BitVec.ofNat 64 32) = s.eval E := by
  have h0 : BinOp.apply .and .W64 (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32)) = BitVec.ofNat 64 0 := by
    rw [shr32_zero hx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  have hc : (cvtR s r).eval E = BinOp.apply .shl .W64 (s.eval E) (BitVec.ofNat 64 32) := by
    show (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 0)) = true then _ else _) = _
    rw [h0]
    simp only [CmpOp.apply, low_W64, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hc]
  exact ⟨low8_shl32 _, shl_shr32 hx⟩

/-! ## The bytes -/

theorem qu32_len (v : Nat) : (u32le v).length = 4 := by simp [u32le]

theorem qflat8 : ∀ (l : List (BitVec 64)), (l.flatMap le8).length = 8 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, qflat8 l, List.length_cons]
    simp only [le8, List.length_map, List.length_range]
    omega

theorem qidx_succ (m : MachineData) (p i : Nat) : idxBytes m p (i + 1) = idxBytes m p i ++ u32le (pkey m p i) := by
  simp only [idxBytes, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem qidx_len (m : MachineData) (p : Nat) : ∀ i, (idxBytes m p i).length = 4 * i
  | 0 => rfl
  | i + 1 => by
    rw [qidx_succ, List.length_append, qidx_len m p i, qu32_len]
    omega

theorem qb266_succ (m : MachineData) (p i : Nat) : b266 m p (i + 1) = b266 m p i ++ u32le (pkey m p i) := by
  simp only [b266, qidx_succ, List.append_assoc]

theorem qb266_len (m : MachineData) (p i : Nat) : (b266 m p i).length = (bs0 m p).length + 4 + 4 * i := by
  simp only [b266, List.length_append, qu32_len, qidx_len]

theorem qleaf_take (m : MachineData) (p j : Nat) :
    (leafBytes m p ((dIdx m p).take j)).length ≤ (leafBytes m p (dIdx m p)).length := by
  conv => rhs; rw [← List.take_append_drop j (dIdx m p)]
  simp only [leafBytes, List.flatMap_append, List.length_append]
  omega

theorem qleafB_len (m : MachineData) (p z i : Nat) :
    (leafB m p z i).length = 8 * ((path m p i).leaf.length - z) := by
  simp only [leafB, qflat8, List.length_drop]

theorem qleafBytes_succ {m : MachineData} {p j : Nat} (hj : j < dN m p) :
    leafBytes m p ((dIdx m p).take (j + 1)) =
      leafBytes m p ((dIdx m p).take j) ++ leafB m p (zerosOf m p) (dAt m p j) := by
  have hj' : j < (dIdx m p).length := hj
  rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, show dAt m p j = (dIdx m p)[j] from
    getD_get hj']
  simp only [leafBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem qb314_succ {m : MachineData} {p j : Nat} (hj : j < dN m p) :
    b314 m p (j + 1) = b314 m p j ++ leafB m p (zerosOf m p) (dAt m p j) := by
  simp only [b314, qleafBytes_succ hj, List.append_assoc]

theorem qb314_len (m : MachineData) (p j : Nat) : (b314 m p j).length =
    (bs0 m p).length + 16 + 4 * phN m p + (leafBytes m p ((dIdx m p).take j)).length := by
  simp only [b314, hdrBytes, List.length_append, qb266_len, qu32_len]
  omega

theorem qb328_len {m : MachineData} {p j w : Nat} (hz : zerosOf m p ≤ w)
    (hw : w ≤ (path m p (dAt m p j)).leaf.length) :
    (b328 m p j w).length = (b314 m p j).length + 8 * (w - zerosOf m p) := by
  simp only [b328, List.length_append, qflat8, List.length_take, List.length_drop]
  omega

theorem qtake_drop_succ (l : List (BitVec 64)) {z w : Nat} (hz : z ≤ w) (hw : w < l.length) :
    ((l.drop z).take (w + 1 - z)).flatMap le8 = ((l.drop z).take (w - z)).flatMap le8 ++ le8 (l.getD w 0) := by
  have hl : w - z < (l.drop z).length := by rw [List.length_drop]; omega
  have e : z + (w - z) = w := by omega
  rw [show w + 1 - z = (w - z) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
  simp only [e]

theorem qb328_succ {m : MachineData} {p j w : Nat} (hz : zerosOf m p ≤ w)
    (hw : w < (path m p (dAt m p j)).leaf.length) :
    b328 m p j (w + 1) = b328 m p j w ++ le8 ((path m p (dAt m p j)).leaf.getD w 0) := by
  simp only [b328, List.append_assoc, qtake_drop_succ _ hz hw]

theorem qb328_full {m : MachineData} {p j : Nat} (hj : j < dN m p) :
    b328 m p j (path m p (dAt m p j)).leaf.length = b314 m p (j + 1) := by
  rw [qb314_succ hj]
  simp only [b328, leafB]
  rw [List.take_of_length_le (by simp)]

theorem qb328_zero (m : MachineData) (p j : Nat) : b328 m p j (zerosOf m p) = b314 m p j := by
  simp only [b328, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]

theorem qleafB_nil {m : MachineData} {p z i : Nat} (h : (path m p i).leaf.length ≤ z) : leafB m p z i = [] :=
  List.eq_nil_of_length_eq_zero (by rw [qleafB_len]; omega)

theorem qb351_zero (m : MachineData) (p : Nat) : b351 m p 0 = b314 m p (dN m p) := by
  simp only [b351, levelBytes, List.range_zero, List.flatMap_nil, List.append_nil]

theorem qphase_flat {m : MachineData} {p : Nat} (hn : 0 < phN m p) (hh : heightOf m p = 0) :
    bs0 m p ++ phaseBytes (phaseOf m p) = b314 m p (dN m p) := by
  rw [phaseBytes_eq m p hn, hh]
  unfold b314
  rw [show (dIdx m p).take (dN m p) = dIdx m p from List.take_of_length_le (Nat.le_refl _)]
  simp only [b266, levelBytes, List.range_zero, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Two places of one array compared. -/
theorem qcmp_ptr {q : BitVec 64} {a b : Nat} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 ^ 64) :
    CmpOp.apply .eq .W64 (q + BitVec.ofNat 64 a) (q + BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h
    simp
  · have hne : q + BitVec.ofNat 64 a ≠ q + BitVec.ofNat 64 b := fun e => h ((ptr_step_eq ha hab hb).mp e)
    rw [decide_eq_false h]
    exact beq_false_of_ne hne

theorem qstep8 (q : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 8) (q + BitVec.ofNat 64 (8 * j)) = q + BitVec.ofNat 64 (8 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * j + 8 = 8 * (j + 1) by omega]

/-- A `u32` a walk writes at `fa m 32`: its bytes. -/
theorem qbytes32 [Labels] {m d : MachineData} {E : Env} {S : SState} (hm : Match E S d) (hwf : E.WF)
    (hr0 : E.regions[0]? = some (B G m, 288)) {v : BitVec 64} (hv : v.toNat < 2 ^ 32)
    (h : (loadSym S.mem 0 32 4).eval E = UnOp.apply .trunc .W32 v) :
    bytesOf d.dmem (fa m 32) 4 = u32le v.toNat := by
  rw [show fa m 32 = B G m + BitVec.ofNat 64 32 from rfl, hm.bytesOf hwf (r := 0) (o := 32) (n := 4) hr0 (by decide),
    List.map_congr_left fun t htm => (hm.byteOf_loadSym hwf (r := 0) (o := 32) (n := 4) hr0 (by decide) (by decide)
    (List.mem_range.mp htm)).symm, h]
  exact u32le_bytes hv

section
variable [AllocModel]

/-- **The bytes up to the current phase's leaves** below `2 ^ 60`. -/
theorem qtot {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < phasesN m) :
    (bs0 m p).length + 16 + 4 * phN m p + (leafBytes m p (dIdx m p)).length ≤ 2 ^ 60 := by
  have h1 := hpre.lenOk
  rw [enc_eq] at h1
  have h2 : (donePh m (p + 1)).length ≤ ((phasesOf m).flatMap phaseBytes).length := by
    unfold donePh
    conv => rhs; rw [← List.take_append_drop (p + 1) (phasesOf m)]
    rw [List.flatMap_append, List.length_append]
    omega
  rw [donePh_succ hp, phaseBytes_eq m p (hpre.phase p hp).pos] at h2
  simp only [bs0, hdrBytes, List.length_append, qu32_len, qidx_len] at h1 h2 ⊢
  omega

end

end

end X86.Pilot.ToBytes
