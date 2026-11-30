module

public import X86.Pilot.ProjCuts
public import X86.Pilot.ProjWalks
public import X86.Sym.Gf2

/-!
# `Terms::project`: the entry's values

`n_blocks` from the `SHLX` (`nBS_eval`, the count `lane_vars + 58` modulo 64 from the byte), `n s` (`nsS_eval`),
`max(n s, 1)` from `CMP`/`ADC` (`mxS_eval`), `row` (`rowS_eval`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Pilot.ProjWalks
open X86.Sym.Gf2 (low8_replaceLow)
open X86.Cfg (ultN)

@[expose] public section

/-- A byte's one-byte load is the byte. -/
theorem wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (wordN d a 1).toNat = ((d.get? a).getD 0).toNat := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold wordN
  rw [h, hb]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  omega

theorem cnt (a v : BitVec 8) (ha : a.toNat = 58) : (a + v).toNat &&& 63 = (v.toNat + 58) % 64 := by
  rw [BitVec.toNat_add, ha, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := v.isLt
  omega

theorem shl1 (c : Nat) : BitVec.ofNat 64 1 <<< c = BitVec.ofNat 64 (2 ^ c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.one_mul]

variable [Labels]

theorem nBS_eval (E : Env) :
    nBS.eval E = BitVec.ofNat 64 (2 ^ (((low .W8 (E.load 1 72 1)).toNat + 58) % 64)) := by
  simp only [nBS, bS, Sym.eval, BinOp.apply, UnOp.apply, shiftCount, shiftMask, low_W64, ext_W64, low8_replaceLow,
    low_ext]
  rw [cnt _ _ (by rfl)]
  exact shl1 _

theorem nsS_eval (E : Env) : nsS.eval E = BitVec.ofNat 64 ((E.regs .rdx).toNat * (E.regs .rcx).toNat) := by
  simp only [nsS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem mxS_eval (E : Env) (h : (E.regs .rdx).toNat * (E.regs .rcx).toNat < 2 ^ 64) :
    mxS.eval E = BitVec.ofNat 64 (max ((E.regs .rdx).toNat * (E.regs .rcx).toNat) 1) := by
  have e : mxS.eval E = BinOp.apply .add .W64 (nsS.eval E)
      (if CmpOp.apply .ult .W64 (nsS.eval E) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) :=
    rfl
  rw [e, nsS_eval, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  generalize (E.regs .rdx).toNat * (E.regs .rcx).toNat = n at h ⊢
  by_cases hn : n = 0
  · subst hn
    rfl
  · rw [show decide (n < 1 % 2 ^ 64) = false by simp only [decide_eq_false_iff_not]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
    rw [Nat.max_eq_left (by omega)]

theorem rowS_eval (E : Env) : rowS.eval E = E.load 1 16 8 + E.load 1 64 8 * BitVec.ofNat 64 128 := by
  simp only [rowS, Sym.eval, BinOp.apply, shiftCount, shiftMask, low_W64, ext_W64]
  rw [show (low .W8 (BitVec.ofNat 64 7)).toNat &&& 63 = 7 from rfl, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

end

end X86.Pilot.Proj
