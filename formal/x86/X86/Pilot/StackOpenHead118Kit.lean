module

public import X86.Pilot.StackOpenHead95
public import X86.Spec.Bytes

/-!
# `stack_open::open`'s head, loop 118: a claim's range as numbers

The length's byte (`movb`, `wordN1_eq`), the shift by it (`shlx` of one by the merged byte, `shl_merge`) and the
range's end (`rng_eval`), with the claim's words read through `Pre.ck.cl` (`cl_le`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

/-- A small word's one-byte load. -/
theorem wordN1_eq {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 256)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have h1 := X86.Sym.loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 1 = [0] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, u]
  omega

theorem shl_merge (x : BitVec 64) : ∀ n : Fin 64,
    BinOp.apply .shl .W64 1#64 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 n.val))) =
      BitVec.ofNat 64 (2 ^ n.val) := by
  simp only [BinOp.apply, shiftCount, Gf2.low8_replaceLow]
  decide +kernel

/-- **The range's end**: `offset + (1 << len)` below `2 ^ 31`. -/
theorem rng_eval (x o : BitVec 64) {len n : Nat} (h : o.toNat + 2 ^ len ≤ 2 ^ n) (hn : n ≤ 30) :
    (BinOp.apply .add .W64 o (BinOp.apply .shl .W64 1#64
      (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 len))))).toNat = o.toNat + 2 ^ len := by
  have h30 : 2 ^ n ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hn
  have hl : len < 64 := Nat.lt_of_not_le fun hc => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    have : 2 ^ 64 ≤ 2 ^ 30 := by omega
    exact absurd this (by decide)
  have e := shl_merge x ⟨len, hl⟩
  simp only at e
  have h2 : (BitVec.ofNat 64 (2 ^ len)).toNat = 2 ^ len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [e, add_toNat (by rw [h2]; omega), h2]

section
variable [XHostV] [AllocModel]

/-- A claim of `claimsOf` at `a` ends within `2 ^ log_n`, its length a word at 16. -/
theorem cl_le {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {a : BitVec 64}
    (hmem : claimAt m.dmem a ∈ claimsOf m) :
    (word m.dmem (a + BitVec.ofNat 64 24)).toNat + 2 ^ (word m.dmem (a + BitVec.ofNat 64 16)).toNat ≤ 2 ^ logN m := by
  have := hpre.ck.cl _ hmem
  simp only [claimAt, vecE_length] at this
  exact this

omit [XHostV] [AllocModel] in
/-- A claim's length is below 31. -/
theorem len_le {l o n : Nat} (h : o + 2 ^ l ≤ 2 ^ n) (hn : n ≤ 30) : l ≤ 30 := by
  refine Nat.le_of_not_lt fun hc => ?_
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have : 2 ^ 31 ≤ 2 ^ 30 := by omega
  exact absurd this (by decide)

end

end

end X86.Pilot.StackOpenHead
