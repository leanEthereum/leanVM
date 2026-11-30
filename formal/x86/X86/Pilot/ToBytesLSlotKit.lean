module

public import X86.Pilot.ToBytesLFreeKit

/-!
# `write_phase`'s levels: writes into `nodes`

`lslot`: through a change at the frame's scratch bytes `[32, 64)` and at bytes of `nodes` (`col`'s and `cmp`'s
walks), `Mid`, `nodes`' ownership and `distinct` survive, and every byte of `nodes` the change misses is kept.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel]

/-- **Writes into the frame's scratch and `nodes`.** -/
theorem lslot {m d d' : MachineData} (hwin : Win G m) {ws : List (Nat × BitVec 64)} {bs : List UInt8}
    (hM : Mid G ws m bs d) (hws : WsOk G ws) (hwsA : ∀ w ∈ ws, w.1 + 8 ≤ 32 ∨ 64 ≤ w.1)
    {nb : BitVec 64} {n : Nat}
    (hb : Buf m d.dmem nb n) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ x, X x → ((B G m).toNat + 32 ≤ x.toNat ∧ x.toNat < (B G m).toNat + 64) ∨ InRange nb n x)
    (hk' : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {p : Nat} {c q : BitVec 64} {dl : List Nat}
    (hdv : DV m p c q dl d.dmem) (hap : c.toNat ≠ 0 → Apart nb n q (c.toNat * 8)) :
    Mid G ws m bs d' ∧ Buf m d'.dmem nb n ∧ DV m p c q dl d'.dmem := by
  obtain ⟨hB, hWc, hE, -, hV⟩ := gT hwin
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at fG
  have hnw := hb.nw
  have hv := hM.vec
  have hd := hv.hdr
  have hsN := hd.sNw
  unfold NoWrap at hsN
  have gh : G.h = 104 := rfl
  have gc : G.c = 264 := rfl
  -- a frame byte of the change: data memory at the entry, in the window
  have hfx : ∀ x, (B G m).toNat + 32 ≤ x.toNat → x.toNat < (B G m).toNat + 64 → (m.dmem.get? x).isSome := by
    intro x h1 h2
    have := fM0 (x.toNat - (B G m).toNat) (by omega)
    rwa [show B G m + BitVec.ofNat 64 (x.toNat - (B G m).toNat) = x from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)] at this
  have hXV : ∀ x, X x → ¬InRange (V G m) 24 x := fun x hx hxV => by
    rw [inRange_iff (by omega)] at hxV
    rcases hX x hx with h | h
    · omega
    · obtain ⟨j, hj, rfl⟩ := of_inRange h
      have hm := hdr_mapped hwin ((nb + BitVec.ofNat 64 j).toNat - (V G m).toNat) (by omega)
      rw [show V G m + BitVec.ofNat 64 ((nb + BitVec.ofNat 64 j).toNat - (V G m).toNat) = nb + BitVec.ofNat 64 j
        from BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega), hb.fresh j hj] at hm
      exact absurd hm (by decide)
  have hXG : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rcases hX _ hx with h | h
    · rw [toNat_add_ofNat _ _ (by omega)] at h
      omega
    · exact lnot_in hb.reg hnw base_nw h (lin_self base_nw hi)
  have hlv : ∀ a, live d'.dmem a = live d.dmem a := fun a => by
    rw [live_congr (d := d.dmem) (d' := d'.dmem) fun i hi => hf _ (hXG i hi)]
  have hcf : CallFrame m (B G m) ws d' := hM.cf.keep hf (fun w hw j hj hx => by
    have hw' := hws w hw
    have hwa := hwsA w hw
    rw [← add_ofNat_add] at hx
    have e : (B G m + BitVec.ofNat 64 (w.1 + j)).toNat = (B G m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hB, hE, hw', hj, gh, gc])
    rcases hX _ hx with h | h
    · rw [e] at h
      omega_only [h, hwa, hj]
    · exact fresh_not hb.fresh (fM0 _ (by omega_only [hw', hj, gh, gc])) h) hdf hk'
  have hv' : VecOk G m d'.dmem bs := by
    refine lvec_keep hv hf hXV (fun h0 x hx hxP => ?_) fun _ => hlv _
    rcases hX x hx with h | h
    · exact fresh_not hv.fresh (hfx x h.1 h.2) hxP
    · obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
      simp only [Nat.mul_one] at o4
      exact lnot_in (hb.out h0) hnw o4 h hxP
  have hfr : SameOutside m.dmem d'.dmem (Xf G m) := (hM.fr.trans hf).mono fun x hx => hx.elim id fun hx => by
    rcases hX x hx with h | h
    · exact xf_frame hwin (by omega) (by omega)
    · exact .inr (.inr (none_of_in hb.fresh h))
  refine ⟨Mid.ofLv ⟨hcf, hv', hfr⟩ hM fun q _ => hlv q, ?_, ?_⟩
  · refine ⟨hb.nz, by rw [hlv]; exact hb.lv, fun i hi => ?_, hnw, hb.reg, hb.fresh, fun h0 => ?_⟩
    · cases h : d'.dmem.get? (nb + BitVec.ofNat 64 i) with
      | some _ => rfl
      | none => exact absurd (hk' _ (hb.map i hi)) (by rw [h]; decide)
    · have hw : ∀ o, o + 8 ≤ 24 →
          word d'.dmem (V G m + BitVec.ofNat 64 o) = word d.dmem (V G m + BitVec.ofNat 64 o) :=
        fun o ho => hf.word fun j hj hx => hXV _ hx (by rw [← add_ofNat_add]; exact lin_self (lvNw hwin) (by omega))
      have hc0 : capW d'.dmem (V G m) = capW d.dmem (V G m) := by
        have := hw 0 (by decide)
        rw [BitVec.add_zero] at this
        unfold capW
        rw [this]
      have hp0 : ptrW d'.dmem (V G m) = ptrW d.dmem (V G m) := hw 8 (by decide)
      rw [hc0] at h0 ⊢
      rw [hp0]
      exact hb.out h0
  · refine hdv.lchg hwin hf (fun h0 i hi hx => ?_) hXV fun _ => hlv _
    have hq := hdv.buf h0
    rcases hX _ hx with h | h
    · have := hfx _ h.1 h.2
      rw [hq.fresh i hi] at this
      exact absurd this (by decide)
    · exact lnot_in (hap h0).symm hq.nw hnw (lin_self hq.nw hi) h

end

end

end X86.Pilot.ToBytes
