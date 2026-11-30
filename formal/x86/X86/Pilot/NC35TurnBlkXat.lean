module

public import X86.Pilot.NC35TurnBlkCall
public import X86.Pilot.XmulXAtF128

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`'s kit for `x_at`

A row `whir_lanes::row` returns is the empty slice at 8 or a part of a read-only object (`Sl`): `StackXf`'s row of
`words` (`sl_s`), `FoldedXf`'s lane of `coefs` (`sl_f`). From it `x_at`'s preconditions at a call at RSP `G - 8`
(`xa_pre`, `xa2_pre`) and its value over the call's memory as over the entry's (`xa_val`, `xa2_val`).
-/

namespace X86.Pilot.NC35TurnBlkXat

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkDefs X86.Pilot.NC35TurnBlkCall
open X86.Pilot.XmulXAt (hAt xAt tz)
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

theorem row_base8 {vb l n : BitVec 64} : vb + l * n * 8 = vb + BitVec.ofNat 64 (8 * (l * n).toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
  omega

theorem row_base16 {vb l n : BitVec 64} : vb + (l * n) <<< 4 = vb + BitVec.ofNat 64 (16 * (l * n).toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem xAt_congr {d d' : DataMem} {P T : BitVec 64} {len : Nat} (hh : ∀ k, hAt d' P len k = hAt d P len k)
    (ht : ∀ t < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * t)) = word d (T + BitVec.ofNat 64 (1024 + 8 * t)))
    (c : BitVec 64) : xAt d' P len T c = xAt d P len T c := by
  unfold xAt
  split
  · rfl
  · rename_i h0
    split
    · rw [hh, hh]
    · rw [hh, hh, ht _ (XmulXAt.ctz_lt h0)]

theorem xAt2_congr {d d' : DataMem} {P T : BitVec 64} {len : Nat} (hh : ∀ k, hAt2 d' P len k = hAt2 d P len k)
    (ht : ∀ t < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * t)) = word d (T + BitVec.ofNat 64 (1024 + 8 * t)))
    (c : BitVec 64) : xAt2 d' P len T c = xAt2 d P len T c := by
  unfold xAt2
  split
  · rfl
  · rename_i h0
    split
    · rw [hh, hh]
    · simp only [hh, ht _ (XmulXAt.ctz_lt h0)]

section
variable [XHost]

/-- A row: the empty slice at 8, or `len` elements of `w` bytes at element `a` of the nonempty object `o`. -/
def Sl (m : MachineData) (o : Ob) (w : Nat) (P : BitVec 64) (len : Nat) : Prop :=
  (P = 8 ∧ len = 0) ∨ ∃ a, P = (oAt m o).1 + BitVec.ofNat 64 (w * a) ∧ w * (a + len) ≤ (oAt m o).2 ∧
    0 < (oAt m o).2

omit [XHost] in
/-- A good row of an empty vector has length zero. -/
theorem row_ne {l n vl : BitVec 64} (hn : rowBad l n vl = false) (hx : vl = 0 → n ≠ 0) : 0 < vl.toNat := by
  have := row_in hn
  rcases Nat.eq_zero_or_pos vl.toNat with h0 | h0
  · have h1 : n.toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq (by simp [h0])) (BitVec.eq_of_toNat_eq (by simp [e]))
    omega
  · exact h0

theorem sl_s {m : MachineData} {t : Nat} (hx : sqA m 24 = 0 → sqA m 8 ≠ 0) :
    Sl m .sdat 8 (sP m t) (sN m t).toNat := by
  unfold Sl sP sN
  cases hb : rowBad (sl m t) (sqA m 8) (sqA m 24)
  · refine .inr ⟨(sl m t * sqA m 8).toNat, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact row_base8
    · have := row_in hb
      simp only [Bool.false_eq_true, ↓reduceIte, oAt]
      omega
    · have := row_ne hb hx
      simp only [oAt]
      omega
  · exact .inl ⟨rfl, rfl⟩

theorem sl_f {m : MachineData} {t : Nat} (hx : ew m (fdP m) 16 = 0 → ew m (fdP m) 32 ≠ 0) :
    Sl m .coefs 16 (fP m t) (fN m t).toNat := by
  unfold Sl fP fN
  cases hb : rowBad (sl m t) (ew m (fdP m) 32) (ew m (fdP m) 16)
  · refine .inr ⟨(sl m t * ew m (fdP m) 32).toNat, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact row_base16
    · have := row_in hb
      simp only [Bool.false_eq_true, ↓reduceIte, oAt]
      omega
    · have := row_ne hb hx
      simp only [oAt]
      omega
  · exact .inl ⟨rfl, rfl⟩

variable [AllocModel]

theorem sl_map {m : MachineData} (hP : BP m) {o : Ob} (ho : o.ok m) {w : Nat} {P : BitVec 64} {len : Nat}
    (h : Sl m o w P len) {d : DataMem} (hk : Kept m.dmem d) : Mapped d P (w * len) ∧ NoWrap P (w * len) := by
  obtain ⟨hm, hn⟩ := ro_map hP ho hk
  have hn' := hn
  unfold NoWrap at hn'
  by_cases h0 : w * len = 0
  · rw [h0]
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by unfold NoWrap; have := P.isLt; omega_only [this]⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨a, rfl, ha, -⟩
  · exact absurd (Nat.mul_zero w) h0
  · rw [Nat.mul_add] at ha
    have e : ((oAt m o).1 + BitVec.ofNat 64 (w * a)).toNat = (oAt m o).1.toNat + w * a :=
      toNat_add_ofNat _ _ (by omega_only [hn', ha, h0])
    exact ⟨mapped_sub hm hn (by rw [e]; omega_only []) (by rw [e]; omega_only [ha]),
      by unfold NoWrap; rw [e]; omega_only [hn', ha]⟩

theorem sl_apart {m : MachineData} (hP : BP m) {o : Ob} (ho : o.ok m) {w : Nat} {P : BitVec 64} {len : Nat}
    (h : Sl m o w P len) {b : BitVec 64} {n : Nat} (hap : 0 < (oAt m o).2 → Apart (oAt m o).1 (oAt m o).2 b n)
    (h8 : 8 ≤ b.toNat) : Apart P (w * len) b n := by
  unfold Apart
  rcases h with ⟨rfl, rfl⟩ | ⟨a, rfl, ha, hp⟩
  · exact .inl (by show 8 + w * 0 ≤ _; omega_only [h8])
  · have hn := (hP.ro o ho hp).2.1
    have hap := hap hp
    unfold NoWrap at hn
    unfold Apart at hap
    rw [Nat.mul_add] at ha
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (oAt m o).1.isLt
    omega_only [hap, ha, hn, this]

/-- An element's word of a row at the call, as at the entry. -/
theorem sl_word {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {w : Nat} {P : BitVec 64}
    {len : Nat} (h : Sl m o w P len) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d X)
    {lim : List (Nat × Nat)} (hX : SX m lim X) {i c : Nat} (hi : i < len) (hc : c + 8 ≤ w) :
    word d (P + BitVec.ofNat 64 (w * i + c)) = word m.dmem (P + BitVec.ofNat 64 (w * i + c)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, rfl, ha, hp⟩
  · exact absurd hi (Nat.not_lt_zero _)
  · have hn := (hP.ro o ho hp).2.1
    unfold NoWrap at hn
    have e : (oAt m o).1 + BitVec.ofNat 64 (w * a) + BitVec.ofNat 64 (w * i + c) =
        (oAt m o).1 + BitVec.ofNat 64 (w * a + w * i + c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have hj : w * a + w * i + c + 8 ≤ (oAt m o).2 := by
      have : w * (a + len) = w * a + w * len := Nat.mul_add _ _ _
      have : w * i + w ≤ w * len := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      omega
    rw [e, ro_keep hpre hP ho hf hX hj, ro_w hpre hP ho hB hj]

/-- `x_at`'s table at the call, as at the entry. -/
theorem xt_word {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc}
    {st : MachineState} (hB : Body m t d0 A st) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d X) {lim : List (Nat × Nat)} (hX : SX m lim X) {i : Nat} (hi : i < 64) :
    word d (XmulXAt.T + BitVec.ofNat 64 (1024 + 8 * i)) = word m.dmem (XmulXAt.T + BitVec.ofNat 64 (1024 + 8 * i)) := by
  have hj : 1024 + 8 * i + 8 ≤ (oAt m .xc).2 := by show _ ≤ 1536; omega_only [hi]
  exact (ro_keep hpre hP (o := .xc) trivial hf hX hj).trans (ro_w hpre hP (o := .xc) trivial hB hj)

/-- RSP at `x_at`'s call: `G - 8`. -/
theorem stk_apart {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {lo n : Nat}
    (h1 : (Z m).toNat ≤ lo) (h2 : lo + n ≤ (SA m).toNat) {b : BitVec 64} (hb : b.toNat = lo)
    (hp : 0 < (oAt m o).2 := by simp [oAt]) : Apart (oAt m o).1 (oAt m o).2 b n := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hz := (hP.ro o ho hp).2.2.1
  have hsp := hpre.sp
  unfold Apart at hz ⊢
  rw [hb]
  omega_only [hz, h1, h2, g0, g1, hsp]

/-- **`x_at::<F64>`'s precondition** at a row. -/
theorem xa_pre {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) (hox : o ≠ .xc) {P : BitVec 64}
    {len : Nat}
    (hS : Sl m o 8 P len) {d : MachineData} (hk : Kept m.dmem d.dmem) (hsp : rspOf d = F m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = P) (hsi : (d.regs.get64 .rsi).toNat = len) : XmulXAt.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
  have hsl : XmulXAt.slOf d = P := hdi
  have hln : XmulXAt.lenOf d = len := hsi
  obtain ⟨hsm, hsn⟩ := sl_map hP ho hS hk
  obtain ⟨htm, htn⟩ := ro_map hP (o := .xc) trivial hk
  have hxc := hP.xcLo
  have hR : 8 ≤ (rspOf d).toNat := by rw [hsp, hF24]; omega_only [f1]
  have aK := stk_apart hpre hP (o := .xc) trivial (lo := (F m).toNat + 24) (n := 8) (by omega_only [f1])
    (by omega_only [f2]) (hsp ▸ hF24)
  refine ⟨?_, ?_, htm, htn, ?_, ?_, ?_, ?_, aK⟩
  · rw [hsl, hln]; exact hsm
  · rw [hsl, hln]; exact hsn
  · rw [hsp]; exact mapped_sub hmF hnF (by rw [hF24]; omega_only []) (by rw [hF24]; omega_only [])
  · unfold NoWrap; rw [hsp, hF24]; omega_only [f2, (SA m).isLt]
  · rw [hsl, hln]; exact sl_apart hP ho hS (fun hp => hP.ap o .xc ho trivial hox hp)
      (by show 8 ≤ XmulXAt.T.toNat; omega_only [hxc])
  · rw [hsl, hln]
    exact sl_apart hP ho hS (fun hp => stk_apart hpre hP ho (lo := (F m).toNat + 24) (n := 8) (by omega_only [f1])
      (by omega_only [f2]) (hsp ▸ hF24) hp) hR

/-- **`x_at::<F64>`'s value** at a row, over the call's memory as over the entry's. -/
theorem xa_val {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {P : BitVec 64} {len : Nat}
    (hS : Sl m o 8 P len) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState} (hB : Body m t d0 A st)
    {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d X) {lim : List (Nat × Nat)}
    (hX : SX m lim X) (c : BitVec 64) : xAt d P len XmulXAt.T c = xAt m.dmem P len XmulXAt.T c := by
  refine xAt_congr (fun i => ?_) (fun i hi => xt_word hpre hP hB hf hX hi) c
  unfold hAt
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]
    have := sl_word hpre hP ho hS hB hf hX hi (c := 0) (by decide)
    rwa [Nat.add_zero] at this
  · simp only [hi, ↓reduceIte]

/-- **`x_at::<F128>`'s value** at a row, over the call's memory as over the entry's. -/
theorem xa2_val {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {P : BitVec 64} {len : Nat}
    (hS : Sl m o 16 P len) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState} (hB : Body m t d0 A st)
    {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d X) {lim : List (Nat × Nat)}
    (hX : SX m lim X) (c : BitVec 64) : xAt2 d P len XmulXAt.T c = xAt2 m.dmem P len XmulXAt.T c := by
  refine xAt2_congr (fun i => ?_) (fun i hi => xt_word hpre hP hB hf hX hi) c
  unfold hAt2
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]
    have h0 := sl_word hpre hP ho hS hB hf hX hi (c := 0) (by decide)
    rw [Nat.add_zero] at h0
    rw [h0, sl_word hpre hP ho hS hB hf hX hi (c := 8) (by decide)]
  · simp only [hi, ↓reduceIte]

/-- **`x_at::<F128>`'s precondition** at a row. -/
theorem xa2_pre {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) (hox : o ≠ .xc)
    {P : BitVec 64} {len : Nat} (hS : Sl m o 16 P len) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) (hdi : d.regs.get64 .rdi = P)
    (hsi : (d.regs.get64 .rsi).toNat = len) : XmulXAtF128.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
  have hsl : XmulXAtF128.slOf d = P := hdi
  have hln : XmulXAtF128.lenOf d = len := hsi
  obtain ⟨hsm, hsn⟩ := sl_map hP ho hS hk
  obtain ⟨htm, htn⟩ := ro_map hP (o := .xc) trivial hk
  have hxc := hP.xcLo
  have hSl := (SA m).isLt
  have hBt : (XmulXAtF128.B d).toNat = (F m).toNat - 96 := by
    unfold XmulXAtF128.B
    rw [BitVec.toNat_sub, hsp, hF24, BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  refine ⟨?_, ?_, htm, htn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsl, hln]; exact hsm
  · rw [hsl, hln]; exact hsn
  · rw [hsp, hF24]; omega_only [f1]
  · rw [hsp, hF24]; omega_only [f0, g2, g3]
  · exact (mapped_sub hpre.kMap hpre.kNw (by rw [hBt]; omega_only [f1]) (by rw [hBt]; omega_only [f1, f2, g0, g1]))
      |>.of_kept hk
  · unfold NoWrap; rw [hBt]; omega_only [f1, f2, hSl]
  · rw [hsl, hln]; exact sl_apart hP ho hS (fun hp => hP.ap o .xc ho trivial hox hp)
      (by show 8 ≤ XmulXAt.T.toNat; omega_only [hxc])
  · rw [hsl, hln]
    exact sl_apart hP ho hS (fun hp => stk_apart hpre hP ho (lo := (F m).toNat - 96) (n := 128) (by omega_only [f1])
      (by omega_only [f1, f2]) hBt hp) (by rw [hBt]; omega_only [f1])
  · exact stk_apart hpre hP (o := .xc) trivial (lo := (F m).toNat - 96) (n := 128) (by omega_only [f1])
      (by omega_only [f1, f2]) hBt

end

end

end X86.Pilot.NC35TurnBlkXat
