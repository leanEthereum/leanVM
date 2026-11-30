module

public import X86.Pilot.EqTableSerialOuter

/-!
# `multilinear::eq_table_serial`: an inner turn's stores

`eq[2^i + t] = l * r_i` and `eq[t] = l + l * r_i`, `l = eq[t]` before the turn (`EqTableSerialMul.rv_lane`,
`sv_lane`); every other byte as it was.
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial
open X86.Pilot.LayerMulAdd (mulE mulP pxor tV tVal tV_val ev4)

@[expose] public section

/-- `r_i`'s words as the inner walks' variables. -/
def rVars (m : MachineData) (i : Nat) (j : Nat) : BitVec 64 := if j = 0 then (rV m i).1 else (rV m i).2

/-- The inner turn's environment: the frame, `eq[t]`, `eq[2^i + t]`. -/
abbrev EI (m d : MachineData) (q : BitVec 64) (i t : Nat) : Env :=
  Env.ofMachine d [(R 48 m, 56), (q + BitVec.ofNat 64 (16 * t), 16), (q + BitVec.ofNat 64 (16 * (2 ^ i + t)), 16)]
    (rVars m i) 0

theorem aV_val [Labels] (m d : MachineData) (q : BitVec 64) (i t : Nat) : aV.eval (EI m d q i t) = aVal m i := by
  simp only [aV, VSym.eval, Sym.eval]
  rfl

theorem a2V_val [Labels] (m d : MachineData) (q : BitVec 64) (i t : Nat) : a2V.eval (EI m d q i t) = a2Val m i := by
  simp only [a2V, VSym.eval]
  rw [aV_val]
  rfl

/-- Two levels' entries `t < 2^i` and `2^i + t` lie in the table. -/
theorem idx_lt {m : MachineData} {i t : Nat} (hi : i < nOf m) (ht : t < 2 ^ i) : 2 ^ i + t < lenOf m := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i + 1 ≤ nOf m by omega)
  rw [Nat.pow_succ] at this
  unfold lenOf
  omega

section
variable [XHost] [AllocModel]

/-- The inner environment's well-formedness and its match. -/
theorem match_I {k : Nat} {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i t : Nat} {st : MachineState}
    (hH : IHead k m q i t st) : (EI m st.data q i t).WF ∧ Match (EI m st.data q i t) SI st.data := by
  obtain ⟨hRm, hRn, hRG, aRo, aRr, aRt⟩ := hpre.geo
  have hc := hH.com
  have hF := hc.fresh
  have hFn := hF.1
  have hsz : 16 ≤ szOf m := by have := len_pos m; unfold szOf; omega
  have aRq : Apart q (szOf m) (R 48 m) 56 := AllocZeroed.fresh_apart hF (by omega) hRm (by decide) hRn
  have hix := idx_lt hH.lt hH.tl
  have ht := hH.tl
  unfold NoWrap at hFn
  unfold Apart at aRq
  have hlt : 16 * (2 ^ i + t) + 16 ≤ szOf m := by unfold szOf; omega
  have hA1 : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  have hA2 : (q + BitVec.ofNat 64 (16 * (2 ^ i + t))).toNat = q.toNat + 16 * (2 ^ i + t) :=
    toNat_add_ofNat _ _ (by omega)
  have a1 : Apart (R 48 m) 56 (q + BitVec.ofNat 64 (16 * t)) 16 := by unfold Apart; rw [hA1]; omega
  have a2 : Apart (R 48 m) 56 (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 := by unfold Apart; rw [hA2]; omega
  have a3 : Apart (q + BitVec.ofNat 64 (16 * t)) 16 (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 := by
    unfold Apart; rw [hA1, hA2]; omega
  have hwf : (EI m st.data q i t).WF :=
    Env.wf_of ⟨⟨hRm.of_kept hc.cf.kept, hRn⟩,
      ⟨hF.2.2.1.shift (by omega), hF.1.shift (o := 16 * t) (n' := 16) (by omega) (by decide)⟩,
      ⟨hF.2.2.1.shift (by omega), hF.1.shift (o := 16 * (2 ^ i + t)) (n' := 16) (by omega) (by decide)⟩, trivial⟩
      (by simp [a1, a2, a3])
  refine ⟨hwf, ?_⟩
  have h0 : Match (EI m st.data q i t) (init [56, 16, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hc.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine ((((h0.withAlias ?_).withAlias ?_).withVReg .mm0 (v := tV) (hc.v0.trans (tV_val _).symm)).withVReg .mm1
    (v := aV) (hH.v1.trans (aV_val _ _ _ _ _).symm)).withVReg .mm2 (v := a2V) (hH.v2.trans (a2V_val _ _ _ _ _).symm)
  · show st.data.regs.get64 .r10 = _
    rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * t)) (n := 16) rfl,
      show st.data.regs.get64 .r10 = q + BitVec.ofNat 64 (16 * t + 8) from hH.r10,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (st.data.regs.get64 .r8) = _
    rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * (2 ^ i + t))) (n := 16) rfl,
      show st.data.regs.get64 .r10 = q + BitVec.ofNat 64 (16 * t + 8) from hH.r10,
      show st.data.regs.get64 .r8 = BitVec.ofNat 64 (16 * 2 ^ i) from hH.r8, addB,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    congr 2
    omega

/-- What a turn's stores leave: the turn's two entries, the block, the header, the frame. -/
theorem afterI {k : Nat} {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i t : Nat} {st : MachineState}
    (hH : IHead k m q i t st) (hwf : (EI m st.data q i t).WF) {S : SState} {st' : MachineState}
    (hm' : Match (EI m st.data q i t) S st'.data) (hS : stores S = true) :
    Fresh m.dmem st'.data.dmem q (szOf m) ∧ Adds m.dmem st'.data.dmem q (szOf m) ∧
      word st'.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = q ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
      SameOutside m.dmem st'.data.dmem (Xc m q) ∧ TblAt st'.data.dmem q (midT (rV m) i (t + 1)) (lenOf m) ∧
      CallFrame m (R 48 m) (ws m) st'.data := by
  obtain ⟨hRm, hRn, hRG, aRo, aRr, aRt⟩ := hpre.geo
  have hc := hH.com
  have hF := hc.fresh
  have hFn := hF.1
  have hsz : 16 ≤ szOf m := by have := len_pos m; unfold szOf; omega
  have aRq : Apart q (szOf m) (R 48 m) 56 := AllocZeroed.fresh_apart hF (by omega) hRm (by decide) hRn
  have aOq : Apart q (szOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF (by omega) hpre.oMap (by decide) hpre.oNw
  have hGq : Apart q (szOf m) base size := hF.2.2.2
  have hix := idx_lt hH.lt hH.tl
  have ht := hH.tl
  have hlt : 16 * (2 ^ i + t) + 16 ≤ szOf m := by unfold szOf; omega
  unfold NoWrap at hFn
  have hA1 : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  have hA2 : (q + BitVec.ofNat 64 (16 * (2 ^ i + t))).toNat = q.toNat + 16 * (2 ^ i + t) :=
    toNat_add_ofNat _ _ (by omega)
  have n1 : NoWrap (q + BitVec.ofNat 64 (16 * t)) 16 := hF.1.shift (o := 16 * t) (n' := 16) (by omega) (by decide)
  have n2 : NoWrap (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 :=
    hF.1.shift (o := 16 * (2 ^ i + t)) (n' := 16) (by omega) (by decide)
  unfold stores at hS
  ok_split hS with s20 s28 s10 s18 sww srg
  /- The turn changes only the two entries. -/
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a => InRange (q + BitVec.ofNat 64 (16 * t)) 16 a ∨
      InRange (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 a) :=
    (hm'.sameOutside_within hwf sww).mono fun a ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff n1).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff n2).mpr ⟨by omega, by omega⟩)
  have hinB : ∀ a, (InRange (q + BitVec.ofNat 64 (16 * t)) 16 a ∨
      InRange (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 a) → InRange q (szOf m) a := by
    rintro a (h | h)
    · rw [inRange_iff n1, hA1] at h
      exact (inRange_iff hF.1).mpr (by omega)
    · rw [inRange_iff n2, hA2] at h
      exact (inRange_iff hF.1).mpr (by omega)
  have hk' := hm'.kept hwf
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h =>
    not_inRange_of_apart hGq.symm base_nw hF.1 hj (hinB _ h)
  have hout : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact not_inRange_of_apart (i := o + j) aOq.symm hpre.oNw hF.1 (by omega) (hinB _ h)
  /- The loads: `l = eq[t]` before the turn. -/
  have hm1 : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * t)) 16 := hF.2.2.1.shift (by omega)
  have hm2 : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 := hF.2.2.1.shift (by omega)
  obtain ⟨lt0, lt8⟩ := hH.tbl t (by omega)
  have l0 : (EI m st.data q i t).load 1 0 8 = (midT (rV m) i t t).1 := by
    rw [load_eq (r := 1) rfl hm1 (by decide), BitVec.add_zero]
    exact lt0
  have l8 : (EI m st.data q i t).load 1 8 8 = (midT (rV m) i t t).2 := by
    rw [load_eq (r := 1) rfl hm1 (by decide)]
    exact lt8
  have hrv : ∀ c < 2, (RV.eval (EI m st.data q i t)).extractLsb' (64 * c) 64 =
      mulE (midT (rV m) i t t).1 (midT (rV m) i t t).2 (rV m i).1 (rV m i).2 c := fun c hc => by
    rw [rv_lane _ hc, l0, l8]
    rfl
  have hsv : ∀ c < 2, (SV.eval (EI m st.data q i t)).extractLsb' (64 * c) 64 =
      mulE (midT (rV m) i t t).1 (midT (rV m) i t t).2 (rV m i).1 (rV m i).2 c := fun c hc => by
    rw [sv_lane _ hc, l0, l8]
    rfl
  have w10 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 0) =
      (loadSym S.mem 1 0 8).eval (EI m st.data q i t) := hm'.word hwf (r := 1) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  have w18 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) =
      (loadSym S.mem 1 8 8).eval (EI m st.data q i t) := hm'.word hwf (r := 1) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  have w20 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * (2 ^ i + t)) + BitVec.ofNat 64 0) =
      (loadSym S.mem 2 0 8).eval (EI m st.data q i t) := hm'.word hwf (r := 2) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  have w28 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * (2 ^ i + t)) + BitVec.ofNat 64 8) =
      (loadSym S.mem 2 8 8).eval (EI m st.data q i t) := hm'.word hwf (r := 2) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  rw [BitVec.add_zero, s10] at w10
  rw [BitVec.add_zero, s20] at w20
  rw [s18] at w18
  rw [s28] at w28
  refine ⟨⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hc.adds.1, fun a ha => (hlv a).trans (hc.adds.2 a ha), hc.adds.3⟩, ?_, ?_, ?_,
    (hc.frame.trans hf).mono fun a ha => ?_, fun j hj => ?_,
    hc.cf.walk hm' hwf sww (r := 0) (sz := 56) rfl rfl fun qq hq hne b sz' hbq => ?_⟩
  · have h := hout 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h]
    exact hc.h0
  · rw [hout 8 (by decide)]
    exact hc.h8
  · rw [hout 16 (by decide)]
    exact hc.h16
  · rcases ha with ha | ha
    · exact ha
    · exact .inr (.inl (hinB _ ha))
  · by_cases e1 : j = t
    · rw [e1, midT_lo _ ht, w10, w18]
      refine ⟨?_, ?_⟩
      · show BinOp.apply .xor .W64 ((EI m st.data q i t).load 1 0 8)
          ((RV.eval (EI m st.data q i t)).extractLsb' 0 64) = _
        have e := hrv 0 (by decide)
        rw [Nat.mul_zero] at e
        rw [e, l0]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl
      · show BinOp.apply .xor .W64 ((EI m st.data q i t).load 1 8 8)
          ((RV.eval (EI m st.data q i t)).extractLsb' 64 64) = _
        have e := hrv 1 (by decide)
        rw [Nat.mul_one] at e
        rw [e, l8]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl
    by_cases e2 : j = 2 ^ i + t
    · rw [e2, midT_hi _ ht, w20, w28]
      refine ⟨?_, ?_⟩
      · show (SV.eval (EI m st.data q i t)).extractLsb' 0 64 = _
        have e := hsv 0 (by decide)
        rw [Nat.mul_zero] at e
        rw [e]
        rfl
      · show (SV.eval (EI m st.data q i t)).extractLsb' 64 64 = _
        have e := hsv 1 (by decide)
        rw [Nat.mul_one] at e
        rw [e]
        rfl
    · rw [midT_other _ e1 e2]
      have hj16 : 16 * j + 16 ≤ szOf m := by unfold szOf; omega
      have hk : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
          word st.data.dmem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := fun o ho => hf.word fun b hb h => by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
        rcases h with h | h
        · rw [inRange_iff n1, hA1, toNat_add_ofNat _ _ (by omega)] at h
          omega
        · rw [inRange_iff n2, hA2, toNat_add_ofNat _ _ (by omega)] at h
          omega
      have e0 := hk 0 (by decide)
      rw [BitVec.add_zero] at e0
      rw [e0, hk 8 (by decide)]
      exact hH.tbl j hj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold Apart at aRq
    rcases hq with rfl | rfl
    · cases hbq
      show Apart (q + BitVec.ofNat 64 (16 * t)) 16 (R 48 m) 56
      unfold Apart
      rw [hA1]
      omega
    · cases hbq
      show Apart (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 (R 48 m) 56
      unfold Apart
      rw [hA2]
      omega

end

end

end X86.Pilot.EqTableSerial
