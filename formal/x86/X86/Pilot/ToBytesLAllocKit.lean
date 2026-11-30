module

public import X86.Pilot.ToBytesLFreeKit

/-!
# `write_phase`'s levels: through `__rust_alloc`

`lalloc`: through a call returning a fresh block `P` (changing the block, the registry and the call's window just below
the frame), `Mid`, `distinct` and the frame survive, the block is owned (`Buf`) and apart from `distinct`'s.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

theorem ltrunc32 {n : Nat} (h : n < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem land63 {a : Nat} (ha : a < 64) : BinOp.apply .and .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable [AllocModel]

/-- **Through a fresh allocation.** -/
theorem lalloc {m d d' : MachineData} (hwin : Win G m) {ws : List (Nat × BitVec 64)} {bs : List UInt8}
    (hM : Mid G ws m bs d) (hws : WsOk G ws) {P Wr : BitVec 64} {n : Nat} (hn : 0 < n)
    (hP0 : P ≠ 0) (hF : Fresh d.dmem d'.dmem P n) (hadd : Adds d.dmem d'.dmem P n)
    (hfr : SameOutside d.dmem d'.dmem (fun q => InRange P n q ∨ InRange base size q ∨ InRange Wr (stack + 32) q))
    (hWr : Wr.toNat + stack + 24 = (B G m).toNat) (hsv : Saved d d') {p : Nat} {c q : BitVec 64} {dl : List Nat}
    (hdv : DV m p c q dl d.dmem) :
    Mid G ws m bs d' ∧ Buf m d'.dmem P n ∧ DV m p c q dl d'.dmem ∧
      (c.toNat ≠ 0 → Apart P n q (c.toNat * 8)) := by
  obtain ⟨hB, hWc, hE, -, hV⟩ := gT hwin
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have b0 := base_nw (self := ‹AllocModel›)
  have hv := hM.vec
  have hd := hv.hdr
  have hsN := hd.sNw
  have hPN := hF.1
  have hPf := hF.2.1
  have gh : G.h = 104 := rfl
  have gc : G.c = 264 := rfl
  have wM := hwin.wMap
  have wN := hwin.wNw
  rw [gc] at wM wN
  unfold NoWrap at wN
  -- the call's window: data memory at the entry, below the frame's words
  have hwS : ∀ x, InRange Wr (stack + 32) x → (m.dmem.get? x).isSome ∧ x.toNat < (B G m).toNat + 8 ∧
      (Wc G m).toNat ≤ x.toNat := fun x hx => by
    rw [inRange_iff (by omega)] at hx
    refine ⟨?_, by omega, by omega⟩
    have := wM (x.toNat - (Wc G m).toNat) (by omega)
    rwa [show Wc G m + BitVec.ofNat 64 (x.toNat - (Wc G m).toNat) = x from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)] at this
  have hkm : ∀ x, (d.dmem.get? x).isSome → ¬InRange P n x := fun x hx => fresh_not hPf hx
  have hXV : ∀ x, (InRange P n x ∨ InRange base size x ∨ InRange Wr (stack + 32) x) → ¬InRange (V G m) 24 x :=
    fun x hx hxV => by
      obtain ⟨j, hj, rfl⟩ := of_inRange hxV
      rcases hx with hx | hx | hx
      · exact hkm _ (hd.sMap j hj) hx
      · exact lnot_in hd.sG hsN b0 (lin_self hsN hj) hx
      · have := (hwS _ hx).2.1
        unfold NoWrap at hsN
        rw [toNat_add_ofNat _ _ (by omega), hV] at this
        omega
  have hcf : CallFrame m (B G m) ws d' := hM.cf.call hsv hfr fun w hw j hj hx => by
    have hw' := hws w hw
    rw [← add_ofNat_add] at hx
    have e : (B G m + BitVec.ofNat 64 (w.1 + j)).toNat = (B G m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hB, hE, hw', hj, gh, gc])
    rcases hx with hx | hx | hx
    · exact hkm _ (fM _ (by omega_only [hw', hj, gh, gc])) hx
    · unfold NoWrap at b0
      unfold Apart at fG
      rw [inRange_iff b0, e] at hx
      omega_only [hx, fG, hw', hj, gh, gc]
    · have := (hwS _ hx).2.1
      rw [e] at this
      omega_only [this, hw', hj, gh, gc]
  have hlvq : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x := fun x hx =>
    hadd.2 x fun e => by
      subst e; have := hPf 0 hn; rw [BitVec.add_zero] at this; rw [this] at hx; exact absurd hx (by decide)
  have hv' : VecOk G m d'.dmem bs := by
    refine lvec_keep hv hfr hXV (fun h0 x hx hxP => ?_) fun h0 => ?_
    · obtain ⟨-, -, o3, o4, o5, -, -⟩ := hd.own h0
      simp only [Nat.mul_one] at o3 o4 o5
      rcases hx with hx | hx | hx
      · obtain ⟨j, hj, rfl⟩ := of_inRange hxP
        exact hkm _ (o3 j hj) hx
      · exact lnot_in o5 o4 b0 hxP hx
      · exact fresh_not hv.fresh (hwS _ hx).1 hxP
    · obtain ⟨-, -, o3, -, -, -, -⟩ := hd.own h0
      have := o3 0 (by rw [Nat.mul_one]; omega)
      rw [BitVec.add_zero] at this
      exact hlvq _ this
  have hfr' : SameOutside m.dmem d'.dmem (Xf G m) := (hM.fr.trans hfr).mono fun x hx => hx.elim id fun hx => by
    rcases hx with hx | hx | hx
    · refine .inr (.inr ?_)
      cases h : m.dmem.get? x with
      | none => rfl
      | some _ => exact absurd (hk x (by rw [h]; rfl)) fun h' => hkm x h' hx
    · exact .inr (.inl hx)
    · have := hwS _ hx
      have h' : InRange (Wc G m) (stack + G.c + 256) x := by
        rw [gc, inRange_iff (by omega_only [wN])]
        omega_only [this, hB, hWc, hWr]
      exact .inl h'
  have hVw : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (V G m + BitVec.ofNat 64 o) = word d.dmem (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hfr.word fun j hj hx => hXV _ hx (by rw [← add_ofNat_add]; exact lin_self hsN (by omega))
  have hcap : capW d'.dmem (V G m) = capW d.dmem (V G m) := by
    have := hVw 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW
    rw [this]
  have hptr : ptrW d'.dmem (V G m) = ptrW d.dmem (V G m) := hVw 8 (by decide)
  have hbuf : Buf m d'.dmem P n := by
    refine ⟨hP0, hadd.1, hF.2.2.1, hPN, hF.2.2.2, fun i hi => ?_, fun h0 => ?_⟩
    · cases h : m.dmem.get? (P + BitVec.ofNat 64 i) with
      | none => rfl
      | some _ =>
        have := hk _ (by rw [h]; rfl)
        rw [hPf i hi] at this
        exact absurd this (by decide)
    · rw [hcap] at h0 ⊢
      rw [hptr]
      obtain ⟨-, -, o3, -, -, -, -⟩ := hd.own h0
      simp only [Nat.mul_one] at o3
      exact fresh_apart hPf hPN o3 hn (by omega)
  refine ⟨Mid.ofLv ⟨hcf, hv', hfr'⟩ hM (fun q hq => hlvq q (hk q hq)), hbuf, ?_, fun h0 => ?_⟩
  · refine hdv.lchg hwin hfr (fun h0 i hi hx => ?_) hXV fun h0 => ?_
    · have hq := hdv.buf h0
      rcases hx with hx | hx | hx
      · exact hkm _ (hq.map i hi) hx
      · exact lnot_in hq.reg hq.nw b0 (lin_self hq.nw hi) hx
      · have := (hwS _ hx).1
        rw [hq.fresh i hi] at this
        exact absurd this (by decide)
    · have hq := hdv.buf h0
      have := hq.map 0 (by omega)
      rw [BitVec.add_zero] at this
      exact hlvq _ this
  · have hq := hdv.buf h0
    exact fresh_apart hPf hPN hq.map hn (by omega)

end

end

end X86.Pilot.ToBytes
