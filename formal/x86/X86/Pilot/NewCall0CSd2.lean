module

public import X86.Pilot.NewCall0CSd
public import X86.Pilot.NewCall0CKit

/-!
# `New_call`: `gen_verify`'s capacity check (1957), its pieces

`ja0_eval`, `jbe0_eval`: the unsigned compares against a constant as decides on the value. `gv_none`: a stream past
8192 scalars or a side's `mu` past 40 fails the slot. `lay_keep`: a layout `try_map` returned (`LayAt`, `LvL`) through
writes missing its 32 bytes and its offsets' block. `mu_word`: the layout's `mu` at frame `2280 + 32 t` is the
model's side's.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel

@[expose] public section

/-- `cmp $c, X; ja`: above `c`. -/
theorem ja0_eval [Labels] {E : Env} {X : Sym} {c : Nat} (hc : c < 2 ^ 64) :
    (SBool.and (SBool.not (SBool.cmp .ult .W64 X (.lit c))) (SBool.not (SBool.cmp .eq .W64 X (.lit c)))).eval E =
      decide (c < (X.eval E).toNat) := by
  show (!(CmpOp.apply .ult .W64 (X.eval E) (BitVec.ofNat 64 c)) &&
    !(CmpOp.apply .eq .W64 (X.eval E) (BitVec.ofNat 64 c))) = _
  generalize X.eval E = x
  have hc' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, CmpOp.apply, low_W64, BitVec.ult,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, hc']
  omega

/-- `cmp $c, X; jbe`: at most `c`. -/
theorem jbe0_eval [Labels] {E : Env} {X : Sym} {c : Nat} (hc : c < 2 ^ 64) :
    (SBool.or (SBool.cmp .ult .W64 X (.lit c)) (SBool.cmp .eq .W64 X (.lit c))).eval E =
      decide ((X.eval E).toNat ≤ c) := by
  show (CmpOp.apply .ult .W64 (X.eval E) (BitVec.ofNat 64 c) ||
    CmpOp.apply .eq .W64 (X.eval E) (BitVec.ofNat 64 c)) = _
  generalize X.eval E = x
  have hc' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, CmpOp.apply, low_W64, BitVec.ult, beq_iff_eq,
    ← BitVec.toNat_inj, hc']
  omega

variable [AllocModel] [XHostV]

omit [AllocModel] in
/-- **A failed capacity check fails the slot**: the stream past 8192 scalars or a side's `mu` past 40. -/
theorem gv_none {m : MachineData} {i : Nat} {pt : List E} (hrp : rpl (cIn m i) (s0 m i) = some (smOf m i pt))
    (h : 8192 < (cIn m i).z.L ∨
      ∃ t < 3, 40 < (Mso.log2Ceil (sideL ((sidesL m.dmem (kbcOf m) (smOf m i pt)).getD t [])).tot).toNat) :
    chRes m i = none := by
  have hc : 8192 < (cIn m i).z.L ∨ (sidesL m.dmem (kbcOf m) (smOf m i pt)).any
      (fun bs => decide (40 < (Mso.log2Ceil (sideL bs).tot).toNat)) = true := by
    rcases h with h | ⟨t, ht, h⟩
    · exact .inl h
    · right
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;> simp_all [sidesL]
  unfold chRes
  rw [hrp, Option.bind_some]
  unfold gv
  simp only [hc, ↓reduceIte, Option.map_none]

omit [XHostV] in
/-- **A layout through writes** missing its 32 bytes and its offsets' block, the memory kept: `LayAt`, its pointer. -/
theorem lay_keep {m2 : MachineData} {d d' : DataMem} {a : BitVec 64} {t : Nat} (h : TryMap.LayAt m2 d a t)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hA : ∀ j < 32, ¬X (a + BitVec.ofNat 64 j))
    (hB : ∀ q, X q → TryMap.nT m2 t ≠ 0 → ¬InRange (word d (a + BitVec.ofNat 64 8)) (8 * TryMap.nT m2 t) q)
    (hk : Kept d d') :
    TryMap.LayAt m2 d' a t ∧ word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8) := by
  have wa : ∀ o, o + 8 ≤ 32 → word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun b hb hx => hA (o + b) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
  have w0 : word d' a = word d a := by
    have := wa 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  obtain ⟨h0, h16, h24, hz, hnz, hw⟩ := h
  have w8 := wa 8 (by decide)
  refine ⟨⟨w0.trans h0, (wa 16 (by decide)).trans h16, (wa 24 (by decide)).trans h24, ?_, ?_, ?_⟩, w8⟩
  · rw [w8]
    exact hz
  · rw [w8]
    intro hn
    obtain ⟨p0, pa, pnw, pm, pap, pf⟩ := hnz hn
    exact ⟨p0, pa, pnw, pm.of_kept hk, pap, pf⟩
  · rw [w8]
    intro j hj
    rw [← hw j hj]
    have hn : TryMap.nT m2 t ≠ 0 := by omega
    obtain ⟨-, -, pnw, -, -, -⟩ := hnz hn
    exact hf.word fun b hb hx => hB _ hx hn (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_add pnw (by omega))

end

end X86.Pilot.NewCall0CCuts
