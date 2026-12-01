module

public import X86.Pilot.NewCall0XKit6
public import X86.Pilot.ImageFacts

/-!
# `__aggregate_with`'s witness task (`New_call`): `g_pow`'s tables and `digit_hints`' result

`loImg`, `hiImg`, `mImg`: the sizes of `g_pow`'s three image items. `tbl_st`: their bytes as at the entry, so
`DigH.gpE` reads the same (`gpE_st`). `digN_eq`: `digit_hints`' index of a group, the model's fold over its digits.
`elV_of`: a vector's 16-byte elements from its two-word limbs.
-/

namespace X86.Pilot.NewCall0XKit8

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit4

@[expose] public section

theorem loImg : ((X86.Code.image.find GPow.loL).map fun p => usizes p.1) = some 524288 := by
  have hf : (X86.Code.image.find GPow.loL).map (fun p => p.1) =
      some [.label GPow.loL, .byteArray X86.Tables.gLow] := by rfl
  have h := congrArg (Option.map usizes) hf
  rw [Option.map_map, Option.map_some, usizes_computed, X86.Tables.gLow_size] at h
  exact h

theorem hiImg : ((X86.Code.image.find GPow.hiL).map fun p => usizes p.1) = some 524288 := by
  have hf : (X86.Code.image.find GPow.hiL).map (fun p => p.1) =
      some [.label GPow.hiL, .byteArray X86.Tables.gHigh] := by rfl
  have h := congrArg (Option.map usizes) hf
  rw [Option.map_map, Option.map_some, usizes_computed, X86.Tables.gHigh_size] at h
  exact h

theorem mImg : ((X86.Code.image.find GPow.mL).map fun p => usizes p.1) = some 8 := by decide +kernel

theorem lo_len : X86.Tables.gLow.data.toList.length = 524288 :=
  Array.length_toList.trans (ByteArray.size_data.trans X86.Tables.gLow_size)

theorem hi_len : X86.Tables.gHigh.data.toList.length = 524288 :=
  Array.length_toList.trans (ByteArray.size_data.trans X86.Tables.gHigh_size)

/-- A word inside bytes two memories agree on. -/
theorem word_bytes {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (h' : BytesAt d' a bs)
    {o : Nat} (ho : o + 8 ≤ bs.length) : word d (a + BitVec.ofNat 64 o) = word d' (a + BitVec.ofNat 64 o) :=
  word_congr fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h' _ (by omega), h _ (by omega)]

/-- **`g_pow` over two memories holding its tables.** -/
theorem gpE_eq [XHostV] {d d' : DataMem} (hl : BytesAt d GPow.loT X86.Tables.gLow.data.toList)
    (hh : BytesAt d GPow.hiT X86.Tables.gHigh.data.toList) (hl' : BytesAt d' GPow.loT X86.Tables.gLow.data.toList)
    (hh' : BytesAt d' GPow.hiT X86.Tables.gHigh.data.toList) (x : BitVec 64) : DigH.gpE d x = DigH.gpE d' x := by
  have h32 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold DigH.gpE
  split
  · next h0 =>
    exact word_bytes hl hl' (by rw [lo_len]; omega)
  · rw [word_bytes hl hl' (by rw [lo_len]; omega), word_bytes hh hh' (by rw [hi_len]; omega)]

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **`g_pow`'s tables as at the entry.** -/
theorem tbl_st (hx : PX m) {d : DataMem} (hfr : Fr m d0 d) (h0 : NewCall0XComp.M0 m i d0) :
    BytesAt d GPow.loT X86.Tables.gLow.data.toList ∧ BytesAt d GPow.hiT X86.Tables.gHigh.data.toList :=
  ⟨name_st hx hfr h0 loImg (by decide) (ImageFacts.gPow_tables hx.img).1 lo_len,
    name_st hx hfr h0 hiImg (by decide) (ImageFacts.gPow_tables hx.img).2 hi_len⟩

/-- **`g_pow` reads as at the entry.** -/
theorem gpE_st (hx : PX m) {d : DataMem} (hfr : Fr m d0 d) (h0 : NewCall0XComp.M0 m i d0) (x : BitVec 64) :
    DigH.gpE d x = DigH.gpE m.dmem x :=
  gpE_eq (tbl_st hx hfr h0).1 (tbl_st hx hfr h0).2 (ImageFacts.gPow_tables hx.img).1
    (ImageFacts.gPow_tables hx.img).2 x

omit [AllocModel] [XHostV] in
/-- **A group's index** from its digits: the fold from the last digit. -/
theorem digN_eq {d : DataMem} {p : BitVec 64} {n : Nat} {f : Nat → Nat} (hn : n ≤ 32)
    (hf : ∀ j < n, ((d.get? (p + BitVec.ofNat 64 j)).getD 0).toNat = f j) (hlt : ∀ j < n, f j < 4) :
    ∀ k ≤ n, DigH.digN d p n k = (List.range k).foldr (fun j a => a * 4 + f (n - k + j)) 0 ∧
      (List.range k).foldr (fun j a => a * 4 + f (n - k + j)) 0 < 4 ^ k
  | 0, _ => by simp [DigH.digN]
  | k + 1, hk => by
    obtain ⟨ih, hb⟩ := digN_eq hn hf hlt k (by omega)
    have e : ∀ j, n - (k + 1) + (j + 1) = n - k + j := fun j => by omega
    have hF : (List.range (k + 1)).foldr (fun j a => a * 4 + f (n - (k + 1) + j)) 0 =
        (List.range k).foldr (fun j a => a * 4 + f (n - k + j)) 0 * 4 + f (n - 1 - k) := by
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
      simp only [e, Nat.add_zero]
      congr 2
      omega
    have h4 : 4 ^ (k + 1) ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.pow_le_pow_right (n := 4) (by decide) (by omega : k + 1 ≤ 32)) (by decide)
    have hp : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
    have hfk := hlt (n - 1 - k) (by omega)
    rw [hF]
    refine ⟨?_, by omega_only [hb, hp, hfk]⟩
    simp only [DigH.digN]
    rw [hf _ (by omega), ih]
    rw [Nat.mod_eq_of_lt (by omega_only [hb, hp, hfk, h4])]
    omega

omit [AllocModel] [XHostV] in
/-- **A vector's 16-byte elements** from its two-word limbs, the high one zero. -/
theorem elV_of {d : DataMem} {p : BitVec 64} {n : Nat} {lo : Nat → BitVec 64}
    (h : ∀ t < n, PushKit.elem d p 2 t = [lo t, 0]) :
    elV d p n = (List.range n).map fun t => 0#64 ++ lo t := by
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  have e := h t (List.mem_range.mp ht)
  unfold PushKit.elem at e
  rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil] at e
  obtain ⟨e0, e'⟩ := List.cons.inj e
  obtain ⟨e1, -⟩ := List.cons.inj e'
  unfold word128
  rw [show 8 * (2 * t + 0) = 16 * t by omega] at e0
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * t + 8 = 8 * (2 * t + 1) by omega, e0, e1]
  rfl

end

end X86.Pilot.NewCall0XKit8
