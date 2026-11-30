module

public import X86.Pilot.EqTabKit
public import X86.Pilot.EqTableSerial

/-!
# `multilinear::eq_table`: an inner turn's stores

`low[2^i + t] = l * r_i` and `low[t] = l + l * r_i`, `l = low[t]` before the turn (`EqTabMul.rv_lane`, `sv_lane`);
every other byte as it was but the callees' return slot.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT midT TblAt outOf rP nOf rV rVars midT_lo midT_hi midT_other)
open X86.Pilot.LayerMulAdd (mulE mulP pxor tV tVal tV_val)

@[expose] public section


theorem idx10 {i t : Nat} (hi : i < 10) (ht : t < 2 ^ i) : 2 ^ i + t < 1024 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i + 1 ≤ 10 by omega)
  rw [Nat.pow_succ] at this
  have e : (2 : Nat) ^ 10 = 1024 := by decide
  omega

section
variable [XHost]

/-- The inner turn's environment: the frame, `low[t]`, `low[2^i + t]`; the recursive call's return address. -/
abbrev EI (k : Nat) (m d : MachineData) (q : BitVec 64) (i t : Nat) : Env :=
  Env.ofMachine d [(B m, 120), (q + BitVec.ofNat 64 (16 * t), 16), (q + BitVec.ofNat 64 (16 * (2 ^ i + t)), 16)]
    (rVars m i) (Host.addrOf (k + 85)).toBitVec

theorem aV_val (k : Nat) (m d : MachineData) (q : BitVec 64) (i t : Nat) : aV.eval (EI k m d q i t) = aVal m i := by
  simp only [aV, VSym.eval, Sym.eval]
  rfl

theorem a2V_val (k : Nat) (m d : MachineData) (q : BitVec 64) (i t : Nat) :
    a2V.eval (EI k m d q i t) = a2Val m i := by
  simp only [a2V, VSym.eval]
  rw [aV_val]
  rfl

end

section
variable [XHost] [AllocModel]

/-- The inner environment's well-formedness and its match. -/
theorem match_I {D k : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64} {i t : Nat} {st : MachineState}
    (hH : IHead D k m q i t st) : (EI k m st.data q i t).WF ∧ Match (EI k m st.data q i t) SI st.data := by
  obtain ⟨hBN, hBm, hBn, -⟩ := frame hpre
  have hc := hH.com
  have hF := hc.fresh
  have hFn := hF.1
  have aBq : Apart q 16384 (B m) 120 := hc.apart hBm (by decide) hBn
  have hix := idx10 hH.lt hH.tl
  have ht := hH.tl
  unfold NoWrap at hFn
  unfold Apart at aBq
  have hA1 : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  have hA2 : (q + BitVec.ofNat 64 (16 * (2 ^ i + t))).toNat = q.toNat + 16 * (2 ^ i + t) :=
    toNat_add_ofNat _ _ (by omega)
  have a1 : Apart (B m) 120 (q + BitVec.ofNat 64 (16 * t)) 16 := by unfold Apart; rw [hA1]; omega
  have a2 : Apart (B m) 120 (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 := by unfold Apart; rw [hA2]; omega
  have a3 : Apart (q + BitVec.ofNat 64 (16 * t)) 16 (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 := by
    unfold Apart; rw [hA1, hA2]; omega
  have hwf : (EI k m st.data q i t).WF :=
    Env.wf_of ⟨⟨hBm.of_kept hc.cf.kept, hBn⟩,
      ⟨hF.2.2.1.shift (by omega), hF.1.shift (o := 16 * t) (n' := 16) (by omega) (by decide)⟩,
      ⟨hF.2.2.1.shift (by omega), hF.1.shift (o := 16 * (2 ^ i + t)) (n' := 16) (by omega) (by decide)⟩, trivial⟩
      (by simp [a1, a2, a3])
  refine ⟨hwf, ?_⟩
  have h0 : Match (EI k m st.data q i t) (init [120, 16, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine ((((h0.withAlias ?_).withAlias ?_).withVReg .mm0 (v := tV) (hH.v0.trans (tV_val _).symm)).withVReg .mm1
    (v := aV) (hH.v1.trans (aV_val _ _ _ _ _ _).symm)).withVReg .mm2 (v := a2V) (hH.v2.trans (a2V_val _ _ _ _ _ _).symm)
  · show st.data.regs.get64 .r10 = _
    rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * t)) (n := 16) rfl,
      show st.data.regs.get64 .r10 = q + BitVec.ofNat 64 (16 * t + 8) from hH.r10,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (st.data.regs.get64 .r8) = _
    rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * (2 ^ i + t))) (n := 16) rfl,
      show st.data.regs.get64 .r10 = q + BitVec.ofNat 64 (16 * t + 8) from hH.r10,
      show st.data.regs.get64 .r8 = BitVec.ofNat 64 (16 * 2 ^ i) from hH.r8, EqTableSerial.addB,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    congr 2
    omega

/-- What a turn's stores leave: `low`, the registry, the frame, the table after the turn. -/
theorem afterI {D k : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64} {i t : Nat} {st : MachineState}
    (hH : IHead D k m q i t st) (hwf : (EI k m st.data q i t).WF) {S : SState} {st' : MachineState}
    (hm' : Match (EI k m st.data q i t) S st'.data) (hS : stores S = true) :
    Fresh m.dmem st'.data.dmem q 16384 ∧ live st'.data.dmem q = some 16384 ∧
      (∀ p, p ≠ q → live st'.data.dmem p = live m.dmem p) ∧ SameOutside m.dmem st'.data.dmem (Fr D m) ∧
      CallFrame m (B m) (ws m) st'.data ∧ TblAt st'.data.dmem q (midT (rV m) i (t + 1)) 1024 := by
  obtain ⟨hBN, hBm, hBn, hBG, -⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hc := hH.com
  have hF := hc.fresh
  have hFn := hF.1
  have aBq : Apart q 16384 (B m) 120 := hc.apart hBm (by decide) hBn
  have hGq : Apart q 16384 base size := hF.2.2.2
  have hix := idx10 hH.lt hH.tl
  have ht := hH.tl
  unfold NoWrap at hFn
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hA1 : (q + BitVec.ofNat 64 (16 * t)).toNat = q.toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  have hA2 : (q + BitVec.ofNat 64 (16 * (2 ^ i + t))).toNat = q.toNat + 16 * (2 ^ i + t) :=
    toNat_add_ofNat _ _ (by omega)
  have n1 : NoWrap (q + BitVec.ofNat 64 (16 * t)) 16 := hF.1.shift (o := 16 * t) (n' := 16) (by omega) (by decide)
  have n2 : NoWrap (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 :=
    hF.1.shift (o := 16 * (2 ^ i + t)) (n' := 16) (by omega) (by decide)
  unfold stores at hS
  ok_split hS with s20 s28 s10 s18 sww srg
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a => InRange (B m) 8 a ∨
      InRange (q + BitVec.ofNat 64 (16 * t)) 16 a ∨ InRange (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 a) :=
    (hm'.sameOutside_within hwf sww).mono fun a ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff (hBn.mono (by decide))).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr (.inl ((inRange_iff n1).mpr ⟨by omega, by omega⟩))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr (.inr ((inRange_iff n2).mpr ⟨by omega, by omega⟩))
  have hinB : ∀ a, (InRange (q + BitVec.ofNat 64 (16 * t)) 16 a ∨
      InRange (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 a) → InRange q 16384 a := by
    rintro a (h | h)
    · rw [inRange_iff n1, hA1] at h
      exact (inRange_iff hF.1).mpr (by omega)
    · rw [inRange_iff n2, hA2] at h
      exact (inRange_iff hF.1).mpr (by omega)
  have hk' := hm'.kept hwf
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h => by
    rcases h with h | h
    · exact not_inRange_of_apart (hBG.symm.mono (Nat.le_refl _) (by decide)) base_nw (hBn.mono (by decide)) hj h
    · exact not_inRange_of_apart hGq.symm base_nw hF.1 hj (hinB _ h)
  /- The loads: `l = low[t]` before the turn. -/
  have hm1 : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * t)) 16 := hF.2.2.1.shift (by omega)
  obtain ⟨lt0, lt8⟩ := hH.tbl t (by omega)
  have l0 : (EI k m st.data q i t).load 1 0 8 = (midT (rV m) i t t).1 := by
    rw [load_eq (r := 1) rfl hm1 (by decide), BitVec.add_zero]
    exact lt0
  have l8 : (EI k m st.data q i t).load 1 8 8 = (midT (rV m) i t t).2 := by
    rw [load_eq (r := 1) rfl hm1 (by decide)]
    exact lt8
  have hrv : ∀ c < 2, (RV.eval (EI k m st.data q i t)).extractLsb' (64 * c) 64 =
      mulE (midT (rV m) i t t).1 (midT (rV m) i t t).2 (rV m i).1 (rV m i).2 c := fun c hc => by
    rw [rv_lane _ hc, l0, l8]
    rfl
  have hsv : ∀ c < 2, (SV.eval (EI k m st.data q i t)).extractLsb' (64 * c) 64 =
      mulE (midT (rV m) i t t).1 (midT (rV m) i t t).2 (rV m i).1 (rV m i).2 c := fun c hc => by
    rw [sv_lane _ hc, l0, l8]
    rfl
  have w10 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 0) =
      (loadSym S.mem 1 0 8).eval (EI k m st.data q i t) := hm'.word hwf (r := 1) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  have w18 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) =
      (loadSym S.mem 1 8 8).eval (EI k m st.data q i t) := hm'.word hwf (r := 1) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  have w20 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * (2 ^ i + t)) + BitVec.ofNat 64 0) =
      (loadSym S.mem 2 0 8).eval (EI k m st.data q i t) := hm'.word hwf (r := 2) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  have w28 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * (2 ^ i + t)) + BitVec.ofNat 64 8) =
      (loadSym S.mem 2 8 8).eval (EI k m st.data q i t) := hm'.word hwf (r := 2) (sz := 16) (by rw [srg]; rfl) rfl
    (by decide)
  rw [BitVec.add_zero, s10] at w10
  rw [BitVec.add_zero, s20] at w20
  rw [s18] at w18
  rw [s28] at w28
  refine ⟨⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, by rw [hlv]; exact hc.lq,
    fun p hp => (hlv p).trans (hc.lv p hp), (hc.frame.trans hf).mono fun a ha => ?_,
    hc.cf.walk hm' hwf sww (r := 0) (sz := 120) rfl rfl fun qq hq hne b sz' hbq => ?_, fun j hj => ?_⟩
  · rcases ha with ha | ha | ha
    · exact ha
    · refine .inl ?_
      rw [inRange_iff (hBn.mono (by decide)), hBN] at ha
      exact (inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega)).mpr ⟨by rw [kN]; omega,
        by rw [kN]; omega⟩
    · exact .inr (.inr (fresh_none hF (hinB _ ha)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold Apart at aBq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hne
    · cases hbq
      show Apart (q + BitVec.ofNat 64 (16 * t)) 16 (B m) 120
      unfold Apart
      rw [hA1]
      omega
    · cases hbq
      show Apart (q + BitVec.ofNat 64 (16 * (2 ^ i + t))) 16 (B m) 120
      unfold Apart
      rw [hA2]
      omega
  · by_cases e1 : j = t
    · rw [e1, midT_lo _ ht, w10, w18]
      refine ⟨?_, ?_⟩
      · show BinOp.apply .xor .W64 ((EI k m st.data q i t).load 1 0 8)
          ((RV.eval (EI k m st.data q i t)).extractLsb' 0 64) = _
        have e := hrv 0 (by decide)
        rw [Nat.mul_zero] at e
        rw [e, l0]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl
      · show BinOp.apply .xor .W64 ((EI k m st.data q i t).load 1 8 8)
          ((RV.eval (EI k m st.data q i t)).extractLsb' 64 64) = _
        have e := hrv 1 (by decide)
        rw [Nat.mul_one] at e
        rw [e, l8]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl
    by_cases e2 : j = 2 ^ i + t
    · rw [e2, midT_hi _ ht, w20, w28]
      refine ⟨?_, ?_⟩
      · show (SV.eval (EI k m st.data q i t)).extractLsb' 0 64 = _
        have e := hsv 0 (by decide)
        rw [Nat.mul_zero] at e
        rw [e]
        rfl
      · show (SV.eval (EI k m st.data q i t)).extractLsb' 64 64 = _
        have e := hsv 1 (by decide)
        rw [Nat.mul_one] at e
        rw [e]
        rfl
    · rw [midT_other _ e1 e2]
      have hk : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
          word st.data.dmem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := fun o ho => hf.word fun b hb h => by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
        rcases h with h | h | h
        · have aq := aBq
          unfold Apart at aq
          rw [inRange_iff (hBn.mono (by decide)), toNat_add_ofNat _ _ (by omega)] at h
          omega
        · rw [inRange_iff n1, hA1, toNat_add_ofNat _ _ (by omega)] at h
          omega
        · rw [inRange_iff n2, hA2, toNat_add_ofNat _ _ (by omega)] at h
          omega
      have e0 := hk 0 (by decide)
      rw [BitVec.add_zero] at e0
      rw [e0, hk 8 (by decide)]
      exact hH.tbl j hj

end

end

end X86.Pilot.EqTab
