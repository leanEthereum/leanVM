module

public import X86.Pilot.ToBytesInsRoom

/-!
# `write_phase`: past `grow_one` on `distinct`

`afterGrow`: from `grow_one`'s postcondition at a full `distinct`, `Mid` over the slots but `distinct`'s capacity and
pointer, the header's new words, and `distinct` at its moved block (`DV`) with room for one more.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort
open X86.Pilot.GrowKit

@[expose] public section

section
variable [AllocModel]

/-- **Past `grow_one`** on a full `distinct`. -/
theorem afterGrow {m d d' : MachineData} {bs : List UInt8} {c q : BitVec 64} {p i : Nat} (h : Win G m)
    (hM : Mid G (ws131 m p c q (dlI m p i).length) m bs d) (hdv : DV m p c q (dlI m p i) d.dmem)
    (hfull : (dlI m p i).length = c.toNat) (hc256 : c.toNat ≤ 256) (hsp : rspOf d = fa m 8)
    (hdi : d.regs.get64 .rdi = fa m 144)
    (hQ : GrowOne.Post 8 8 d d') :
    Mid G (ws131o m p (dlI m p i).length) m bs d' ∧
      word d'.dmem (fa m 144) = BitVec.ofNat 64 (GrowOne.newCap 8 d) ∧
      DV m p (BitVec.ofNat 64 (GrowOne.newCap 8 d)) (word d'.dmem (fa m 152)) (dlI m p i) d'.dmem ∧
      (dlI m p i).length < GrowOne.newCap 8 d ∧ GrowOne.newCap 8 d ≤ 2 * c.toNat + 8 := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  have hk := hM.cf.kept
  have hv := hM.vec
  obtain ⟨fM, fN, fG⟩ := frameT h (Kept.refl m.dmem)
  obtain ⟨fM1, -, -⟩ := frameT h hk
  obtain ⟨eW, hWd⟩ := growW h hsp
  have hs := h.sp
  have wN := h.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at hs wN
  unfold Apart at fG
  unfold NoWrap at wN fN
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have w144 : word d.dmem (fa m 144) = c := hM.cf.word_at (o := 144) (v := c) (by simp [ws131, wsQ])
  have w152 : word d.dmem (fa m 152) = q := hM.cf.word_at (o := 152) (v := q) (by simp [ws131, wsQ])
  have hself : GrowOne.selfOf d = fa m 144 := hdi
  have hcap : GrowOne.capOf d = c.toNat := by unfold GrowOne.capOf; rw [hself, w144]
  have hptr : GrowOne.ptrOf d = q := by unfold GrowOne.ptrOf; rw [hself, ← add_ofNat_add]; exact w152
  have hosz : GrowOne.osz 8 d = if c.toNat = 0 then 0 else c.toNat * 8 := by unfold GrowOne.osz; rw [hcap]
  generalize hnc : GrowOne.newCap 8 d = nc
  have hnc1 : c.toNat + 1 ≤ nc ∧ nc ≤ 2 * c.toNat + 8 := by
    rw [← hnc]; unfold GrowOne.newCap; rw [hcap]; have := GrowAmortized.minNZ_le 8; omega
  obtain ⟨hcap2, hmv, hso, hsvo⟩ := hQ
  rw [hself, hnc] at hcap2
  rw [hptr, hosz, hnc, hself, ← add_ofNat_add] at hmv
  rw [hself, hptr, hosz, hnc, ← add_ofNat_add] at hso
  rw [hptr, hosz] at hsvo
  generalize hq' : word d'.dmem (fa m 152) = q' at hmv hso
  obtain ⟨m1, m2, m3, m4, -, m6, m7, -, m9, -, m11⟩ := hmv
  -- the old block's bytes: none at the entry
  have hold : ∀ x, InRange q (if c.toNat = 0 then 0 else c.toNat * 8) x → m.dmem.get? x = none := by
    intro x hx
    by_cases h0 : c.toNat = 0
    · simp only [h0, ↓reduceIte] at hx; unfold InRange at hx; omega
    · simp only [h0, ↓reduceIte] at hx; exact none_of_in (hdv.buf h0).fresh hx
  -- a new block's byte: in the old block, or not data memory before
  have hnew : ∀ x, InRange q' (nc * 8) x → InRange q (if c.toNat = 0 then 0 else c.toNat * 8) x ∨
      d.dmem.get? x = none := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := of_inRange hx
    by_cases hin : InRange q (if c.toNat = 0 then 0 else c.toNat * 8) (q' + BitVec.ofNat 64 j)
    · exact .inl hin
    · exact .inr (m7 j hj hin)
  have hd := hv.hdr
  have hmapV : ∀ x, d.dmem.get? x = none → ¬InRange (V G m) 24 x := fun x hx hin => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hin
    have := hd.sMap j hj
    rw [hx] at this
    exact absurd this (by decide)
  have hmapP : capW d.dmem (V G m) ≠ 0 → ∀ x, d.dmem.get? x = none →
      ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x := fun h0 x hx hin => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hin
    obtain ⟨-, -, o3, -, -, -, -⟩ := hd.own h0
    have := o3 j (by simpa using hj)
    rw [hx] at this
    exact absurd this (by decide)
  have hentP : ∀ x, (m.dmem.get? x).isSome → capW d.dmem (V G m) ≠ 0 →
      ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x := fun x hx _ => fresh_not hv.fresh hx
  have hoxf : ∀ x, InRange q (if c.toNat = 0 then 0 else c.toNat * 8) x → Xf G m x ∧ ¬InRange (V G m) 24 x ∧
      (capW d.dmem (V G m) ≠ 0 → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x) := by
    intro x hx
    by_cases h0 : c.toNat = 0
    · simp only [h0, ↓reduceIte] at hx; unfold InRange at hx; omega
    · simp only [h0, ↓reduceIte] at hx; exact (hdv.buf h0).xf h hv hx
  have wM := h.wMap
  rw [gc] at wM
  have hWW : (GrowOne.W d).toNat + (stack + 216) ≤ 2 ^ 64 := by rw [hWd]; omega_only [hB, hE, hs]
  have hX : ∀ x, (InRange (fa m 144) 16 x ∨ InRange q (if c.toNat = 0 then 0 else c.toNat * 8) x ∨
      InRange q' (nc * 8) x ∨ InRange base size x ∨ InRange (GrowOne.W d) (stack + 216) x) →
      Xf G m x ∧ ¬InRange (V G m) 24 x ∧
        (capW d.dmem (V G m) ≠ 0 → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x) := by
    intro x hx
    rcases hx with hx | hx | hx | hx | hx
    · obtain ⟨j, hj, rfl⟩ := of_inRange hx
      rw [← add_ofNat_add]
      have e := toNat_add_ofNat (B G m) (144 + j) (by omega_only [hB, hE, hj])
      refine ⟨xf_frame h (by rw [e]; omega_only []) (by rw [e]; omega_only [hj]), fun hv' => ?_,
        hentP _ (fM _ (by omega))⟩
      rw [inRange_iff hd.sNw, e, hV] at hv'
      omega_only [hv', hj]
    · exact hoxf x hx
    · rcases hnew x hx with hx' | hx'
      · exact hoxf x hx'
      · exact ⟨.inr (.inr (none_of_kept hk hx')), hmapV x hx', fun h0 => hmapP h0 x hx'⟩
    · refine ⟨.inr (.inl hx), fun hv' => ?_, fun h0 hp => ?_⟩
      · rw [inRange_iff hd.sNw, hV] at hv'
        rw [inRange_iff b0] at hx
        omega_only [hv', hx, fG]
      · obtain ⟨-, -, -, o4, o5, -, -⟩ := hd.own h0
        simp only [Nat.mul_one] at o4 o5
        obtain ⟨j, hj, rfl⟩ := of_inRange hx
        exact not_inRange_of_apart (Apart.symm o5) (by unfold NoWrap; omega) o4 hj hp
    · rw [inRange_iff hWW, hWd] at hx
      refine ⟨.inl ?_, fun hv' => ?_, fun h0 => ?_⟩
      · rw [gc, inRange_iff (by omega_only [wN])]
        omega_only [hx, hB, hW]
      · rw [inRange_iff hd.sNw, hV] at hv'
        omega_only [hv', hx, hB, hs]
      · refine hentP x ?_ h0
        have := wM (x.toNat - (Wc G m).toNat) (by omega_only [hx, hB, hW, hs])
        rwa [show Wc G m + BitVec.ofNat 64 (x.toNat - (Wc G m).toNat) = x from BitVec.eq_of_toNat_eq
          (by rw [toNat_add_ofNat _ _ (by omega_only [hx, hB, hW, hE])]; omega_only [hx, hB, hW, hs])] at this
  have hws : ∀ x ∈ ws131o m p (dlI m p i).length, ∀ j < 8, ¬(InRange (fa m 144) 16
      (B G m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 j) ∨ InRange q (if c.toNat = 0 then 0 else c.toNat * 8)
      (B G m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 j) ∨ InRange q' (nc * 8)
      (B G m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 j) ∨ InRange base size
      (B G m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 j) ∨ InRange (GrowOne.W d) (stack + 216)
      (B G m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 j)) := by
    intro x hx j hj hin
    obtain ⟨o1, o2, o3⟩ := ws131o_off m p _ x hx
    rw [← add_ofNat_add] at hin
    have e := toNat_add_ofNat (B G m) (x.1 + j) (by omega_only [hB, hE, o2, hj])
    have hmx : (m.dmem.get? (B G m + BitVec.ofNat 64 (x.1 + j))).isSome := fM _ (by omega)
    have hmx1 := hk _ hmx
    rcases hin with hin | hin | hin | hin | hin
    · obtain ⟨sM, sN, se⟩ := fpart h hk (o := 144) (l := 16) (by decide) (by decide)
      rw [inRange_iff sN, e, se] at hin
      omega_only [hin, o3, hj]
    · rw [hold _ hin] at hmx; exact absurd hmx (by decide)
    · rcases hnew _ hin with h' | h'
      · rw [hold _ h'] at hmx; exact absurd hmx (by decide)
      · rw [h'] at hmx1; exact absurd hmx1 (by decide)
    · rw [inRange_iff b0, e] at hin; omega_only [hin, fG, o2, hj]
    · rw [inRange_iff hWW, hWd, e] at hin; omega_only [hin, hB, hs, o1]
  have hk' : Kept m.dmem d'.dmem := kept_out hk hsvo hold
  have hvin : capW d.dmem (V G m) ≠ 0 → ∀ x, (InRange q (if c.toNat = 0 then 0 else c.toNat * 8) x ∨
      d.dmem.get? x = none) → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x := fun h0 x hx =>
    hx.elim (fun hx => (hoxf x hx).2.2 h0) (fun hx => hmapP h0 x hx)
  have hlv : capW d.dmem (V G m) ≠ 0 → live d'.dmem (ptrW d.dmem (V G m)) = live d.dmem (ptrW d.dmem (V G m)) := by
    intro h0
    obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
    simp only [Nat.mul_one] at o4
    have hself' := inRange_self (i := 0) o4 (by omega)
    rw [BitVec.add_zero] at hself'
    refine m11 _ (fun hc0 he => ?_) (fun he => ?_)
    · refine hvin h0 _ (.inl ?_) hself'
      rw [he]
      have hc' : c.toNat ≠ 0 := fun e => by simp [e] at hc0
      have := inRange_self (i := 0) (hdv.buf hc').nw (by omega)
      rw [BitVec.add_zero] at this
      simpa [hc'] using this
    · have hq0 := inRange_self (i := 0) m2 (by omega)
      rw [BitVec.add_zero] at hq0
      have h2 := hnew _ hq0
      rw [← he] at h2
      exact hvin h0 _ h2 hself'
  have hl : ∀ x, (m.dmem.get? x).isSome → live d'.dmem x = live d.dmem x := fun x hx => by
    refine m11 x (fun hc0 he => ?_) (fun he => ?_)
    · have hc' : c.toNat ≠ 0 := fun e => by simp [e] at hc0
      have := inRange_self (i := 0) (hdv.buf hc').nw (by omega)
      rw [BitVec.add_zero] at this
      rw [he, hold q (by simpa [hc'] using this)] at hx
      exact absurd hx (by decide)
    · have hq0 := inRange_self (i := 0) m2 (by omega)
      rw [BitVec.add_zero] at hq0
      rw [he] at hx
      rcases hnew _ hq0 with h' | h'
      · rw [hold _ h'] at hx
        exact absurd hx (by decide)
      · have := hk _ hx
        rw [h'] at this
        exact absurd this (by decide)
  have hM' := Mid.keepG (Mid.sub hM (ws131o_sub m p c q _)) hso hk' hsvo.2.2 hX hlv hws hl
  have hwV : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (V G m + BitVec.ofNat 64 o) = word d.dmem (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hso.word fun j hj hx => (hX _ hx).2.1 (by rw [← add_ofNat_add]; exact inRange_self hd.sNw (by omega))
  have hcw : capW d'.dmem (V G m) = capW d.dmem (V G m) := by
    have := hwV 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW; rw [this]
  have hpw : ptrW d'.dmem (V G m) = ptrW d.dmem (V G m) := hwV 8 (by decide)
  have hnc64 : (BitVec.ofNat 64 nc).toNat = nc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hM', hcap2, ⟨by rw [hnc64]; omega, by rw [hnc64]; omega, fun _ => ?_, fun j hj => ?_⟩, by omega,
    hnc1.2⟩
  · rw [hnc64]
    refine ⟨m1, m9, m3, m2, m4, fun t ht => ?_, fun h0 => ?_⟩
    · rcases hnew _ (inRange_self m2 ht) with h' | h'
      · exact hold _ h'
      · exact none_of_kept hk h'
    · rw [hcw] at h0
      rw [hcw, hpw]
      obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
      simp only [Nat.mul_one] at o4
      exact apart_out m2 (by omega) (by omega) fun t ht hin => hvin h0 _ (hnew _ hin) (inRange_self o4 ht)
  · have hc0 : c.toNat ≠ 0 := by omega
    have hb := hdv.buf hc0
    have hcopy : bytesOf d'.dmem q' (c.toNat * 8) = bytesOf d.dmem q (c.toNat * 8) :=
      Memmove.bytes_of_copied fun t ht => m6 t (by simp only [hc0, ↓reduceIte]; omega)
    rw [word_of_bytesOf hcopy hb.map (m3.mono (by omega)) (by omega)]
    exact hdv.el j hj

end

end

end X86.Pilot.ToBytes
