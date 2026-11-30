module

public import X86.Pilot.ToBytesInsGrow
public import X86.Sym

/-!
# `write_phase`: freeing an owned block

`freeBase`: an allocator call's stack at RSP `fa m 8`. `afterFree`: `Mid` (over frame words at offsets 16 and up)
through `free` of an owned block, what was data memory at the entry kept.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- The allocator's window at RSP `fa m 8`. -/
theorem freeWin {m d : MachineData} (h : Win G m) (hsp : rspOf d = fa m 8) :
    win d = Wc G m + BitVec.ofNat 64 248 ∧ (win d).toNat = (B G m).toNat + 8 - stack := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  have hs := h.sp
  have gc : G.c = 264 := rfl
  rw [gc] at hs
  have e8 : (fa m 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  have hw : (win d).toNat = (B G m).toNat + 8 - stack := by
    unfold win
    rw [toNat_below (by rw [hsp, e8]; omega_only [hB, hs]), hsp, e8]
  refine ⟨BitVec.eq_of_toNat_eq ?_, hw⟩
  rw [hw, toNat_add_ofNat _ _ (by omega_only [hW, hE])]
  omega_only [hB, hW, hs]

theorem freeBase {m d : MachineData} (h : Win G m) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hsp : rspOf d = fa m 8) : Base d := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  obtain ⟨eW, hw⟩ := freeWin h hsp
  have hs := h.sp
  have wM := h.wMap
  have wN := h.wNw
  have wG := h.wG
  have gc : G.c = 264 := rfl
  rw [gc] at hs wM wN wG
  have e8 : (fa m 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  refine ⟨by rw [hsp, e8]; omega_only [hB, hs], by rw [eW]; exact (wM.shift (by omega_only [])).of_kept hk,
    by rw [eW]; exact wN.shift (by omega_only []) (by omega_only []), ?_, by rw [hdf]; exact h.df⟩
  rw [eW]
  unfold Apart at wG ⊢
  rw [toNat_add_ofNat _ _ (by unfold NoWrap at wN; omega_only [wN])]
  omega_only [wG]

/-- **Past `free`** of an owned block `b` (`n` bytes, nonzero), `Mid` over frame words at offsets 16 and up. -/
theorem afterFree {m d d' : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} {b : BitVec 64} {n : Nat}
    (h : Win G m) (hM : Mid G ws m bs d) (hb : Buf m d.dmem b n) (hn : n ≠ 0) (hsp : rspOf d = fa m 8)
    (hdi : reg d .rdi = b) (hws : ∀ x ∈ ws, 16 ≤ x.1 ∧ x.1 + 8 ≤ 288) (hQ : FreePost d d') :
    Mid G ws m bs d' := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  have hk := hM.cf.kept
  have hv := hM.vec
  have hd := hv.hdr
  obtain ⟨fM, fN, fG⟩ := frameT h (Kept.refl m.dmem)
  obtain ⟨-, hwd⟩ := freeWin h hsp
  have hs := h.sp
  have wM := h.wMap
  have wN := h.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at hs wM wN
  unfold Apart at fG
  unfold NoWrap at wN fN
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  obtain ⟨-, hgo, hoth, hafr, hsvo⟩ := (hQ.2 n (by rw [hdi]; exact hb.lv) (by rw [hdi]; exact hb.nz))
  rw [hdi] at hgo hoth hafr hsvo
  have hentP : ∀ x, (m.dmem.get? x).isSome → capW d.dmem (V G m) ≠ 0 →
      ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x := fun x hx _ => fresh_not hv.fresh hx
  have hWW : (win d).toNat + stack ≤ 2 ^ 64 := by rw [hwd]; omega_only [hB, hE, hs]
  have hX : ∀ x, (InRange b n x ∨ InRange base size x ∨ InRange (win d) stack x) →
      Xf G m x ∧ ¬InRange (V G m) 24 x ∧
        (capW d.dmem (V G m) ≠ 0 → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x) := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact hb.xf h hv hx
    · refine ⟨.inr (.inl hx), fun hv' => ?_, fun h0 hp => ?_⟩
      · rw [inRange_iff hd.sNw, hV] at hv'
        rw [inRange_iff b0] at hx
        omega_only [hv', hx, fG]
      · obtain ⟨-, -, -, o4, o5, -, -⟩ := hd.own h0
        simp only [Nat.mul_one] at o4 o5
        obtain ⟨j, hj, rfl⟩ := of_inRange hx
        exact not_inRange_of_apart (Apart.symm o5) (by unfold NoWrap; omega) o4 hj hp
    · rw [inRange_iff hWW, hwd] at hx
      refine ⟨.inl ?_, fun hv' => ?_, fun h0 => ?_⟩
      · rw [gc, inRange_iff (by omega_only [wN])]
        omega_only [hx, hB, hW, hs]
      · rw [inRange_iff hd.sNw, hV] at hv'
        omega_only [hv', hx, hB, hs]
      · refine hentP x ?_ h0
        have := wM (x.toNat - (Wc G m).toNat) (by omega_only [hx, hB, hW, hs])
        rwa [show Wc G m + BitVec.ofNat 64 (x.toNat - (Wc G m).toNat) = x from BitVec.eq_of_toNat_eq
          (by rw [toNat_add_ofNat _ _ (by omega_only [hx, hB, hW, hE])]; omega_only [hx, hB, hW, hs])] at this
  have hk' : Kept m.dmem d'.dmem := kept_out hk hsvo fun x hx => none_of_in hb.fresh hx
  have hlv : capW d.dmem (V G m) ≠ 0 → live d'.dmem (ptrW d.dmem (V G m)) = live d.dmem (ptrW d.dmem (V G m)) :=
    fun h0 => hoth _ fun he => by
      obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
      simp only [Nat.mul_one] at o4
      have h1 := inRange_self (i := 0) hb.nw (by omega)
      rw [BitVec.add_zero] at h1
      have h3 := (hb.xf h hv h1).2.2 h0
      rw [← he] at h3
      have h2 := inRange_self (i := 0) o4 (by omega)
      rw [BitVec.add_zero] at h2
      exact h3 h2
  refine Mid.keepG (hl := fun q hq => hoth q fun e => by
    have h0 := hb.fresh 0 (by omega)
    rw [BitVec.add_zero, ← e] at h0
    rw [h0] at hq
    exact absurd hq (by decide)) hM hafr hk' hsvo.2.2 hX hlv fun x hx j hj hin => ?_
  obtain ⟨o1, o2⟩ := hws x hx
  rw [← add_ofNat_add] at hin
  have e := toNat_add_ofNat (B G m) (x.1 + j) (by omega_only [hB, hE, o2, hj])
  have hmx : (m.dmem.get? (B G m + BitVec.ofNat 64 (x.1 + j))).isSome := fM _ (by omega)
  rcases hin with hin | hin | hin
  · rw [none_of_in hb.fresh hin] at hmx; exact absurd hmx (by decide)
  · rw [inRange_iff b0, e] at hin; omega_only [hin, fG, o2, hj]
  · rw [inRange_iff hWW, hwd, e] at hin; omega_only [hin, hB, hs, o1]

end

end

end X86.Pilot.ToBytes
