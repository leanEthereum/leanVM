module

public import X86.Pilot.AHxLc690
public import X86.Pilot.AHxWhKit

/-!
# `apply_hint`, arm 8: the reference memory after `bits_base`

`refOk`: back from `bits_base` with its `Ok` byte, the reference memory `e` and base `K` the rest runs from (the
entry's memory and `fp + off` for a stack destination, `log_at`'s return and its result for a heap one): the loop's
fixed facts (`LC`), `K` in the frame, memory since `e` changed in the window only, and `OkQ` from `e` giving `Q`.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWe (TabQ TabAt tlo_len thi_len)

@[expose] public section

variable [AllocModel] [XHostV]

theorem refOk {k : Nat} {m : MachineData} (hb : BP m) {st : MachineState} (hA : A603 k m st)
    (h0 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0) :
    ∃ (e : DataMem) (K : Nat), LC m e K ∧
      wordN st.data.dmem (R 240 m + BitVec.ofNat 64 108) 4 = BitVec.ofNat 64 K ∧
      SameOutside e st.data.dmem (WinN N m) ∧ Kept e st.data.dmem ∧ ∀ s, ORet m e K s → Ret m s := by
  have h4m : Mapped st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 :=
    (frame_part hA.mp (AHxBd.fr240 hb.mem rfl (Kept.refl _)).2 (Kept.refl _) (o := 104) (n := 4) (by decide)
      (by decide)).1
  have t1b : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 = 1 → False := fun h => by
    rw [AHxWh.wordN1_of_wordN4 h4m (v := 1) (by decide) h] at h0
    exact absurd h0 (by decide)
  have tabM : TabAt m m.dmem := ⟨hb.tab.pLo, hb.tab.pHi, hb.tab.pM, fun q hq => (hb.tab.sep q hq).2.1⟩
  have hlNw : NoWrap MemCell.lab 24 := by have := hb.lab.l32; unfold NoWrap; omega
  by_cases ht : tgOf m = 1
  · -- heap: from `log_at`'s return `e'`
    obtain ⟨b, dl, e', hBB, hat, hpost, hMA, hO, hHF, hso, eB⟩ := hA.heap ht
    have hH := hb.heap ht
    have t0 : wordN e'.dmem (R 320 m) 4 = 0 := hHF.1.elim id fun h => (t1b (hHF.2.2.2 h).1).elim
    have hle : (wordN e'.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + nbOf m ≤ 2 ^ 28 :=
      Nat.le_of_not_lt fun hgt => t1b (hHF.2.2.1 t0 hgt).1
    obtain ⟨-, hv, so, kp⟩ := hHF.2.1 t0 hle
    -- what `log_at` keeps: bytes outside its change set
    have kAY : ∀ q, ¬AHxBh.AY m m (reg m .rcx) q → e'.dmem.get? q = m.dmem.get? q := fun q hq => hso q hq
    have hdr : ∀ i < 144, e'.dmem.get? (MOf m + BitVec.ofNat 64 i) = m.dmem.get? (MOf m + BitVec.ofNat 64 i) :=
      fun i hi => kAY _ fun h => by
        have hin := AHxBh.inRn (MOf m) hi
        rcases h with h | h | h | h | h
        · exact not_inRange_of_apart hb.mem.hW hb.mem.hNw hb.mem.stk.wNw hi h
        · exact (hH.sep _ (.inl h)).1 hin
        · exact (hH.sep _ (.inr h)).1 hin
        · exact not_inRange_of_apart hb.mem.hG hb.mem.hNw base_nw hi h
        · have := hb.mem.hMap i hi
          rw [h] at this
          exact absurd this (by decide)
    have hlab : BytesAt e'.dmem MemCell.lab (List.replicate 24 0) := fun i hi => by
      have hi' : i < 24 := by simpa using hi
      refine (kAY _ fun h => ?_).trans (hb.lab.lab i hi)
      have hin := AHxBh.inRn MemCell.lab hi'
      rcases h with h | h | h | h | h
      · exact not_inRange_of_apart hb.lab.lW hlNw hb.mem.stk.wNw hi' h
      · exact (hH.lsep _ hin).1 h
      · exact (hH.lsep _ hin).2.1 h
      · exact (hH.lsep _ hin).2.2 h
      · rw [hb.lab.lab i hi] at h; simp at h
    have hpt : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → NoWrap a bs.length →
        Apart a bs.length (W N m) (stack + N + 8) → (∀ i < bs.length, TabQ (a + BitVec.ofNat 64 i)) →
        BytesAt e'.dmem a bs := fun hB hnw hW hq i hi => by
      refine (kAY _ fun h => ?_).trans (hB i hi)
      have hs := hb.tab.sep _ (hq i hi)
      rcases h with h | h | h | h | h
      · exact not_inRange_of_apart hW hnw hb.mem.stk.wNw hi h
      · exact hs.2.2.2.1 h
      · exact hs.2.2.2.2 h
      · exact hs.2.2.1 h
      · rw [hB i hi] at h; simp at h
    have tabE : TabAt m e'.dmem :=
      ⟨hpt hb.tab.pLo (by rw [tlo_len]; exact hb.tab.lNw) (by rw [tlo_len]; exact hb.tab.lW)
        fun i hi => .inl (AHxBh.inRn _ (by rw [tlo_len] at hi; exact hi)),
      hpt hb.tab.pHi (by rw [thi_len]; exact hb.tab.hNw) (by rw [thi_len]; exact hb.tab.hW)
        fun i hi => .inr (.inl (AHxBh.inRn _ (by rw [thi_len] at hi; exact hi))),
      hpt hb.tab.pM hb.tab.mNw hb.tab.mW fun i hi => .inr (.inr (AHxBh.inRn _ hi)),
      fun q hq => by unfold InMem; rw [eB]; exact (hb.tab.sep q hq).2.1⟩
    have hw : ∀ o, o + 8 ≤ 144 →
        word e'.dmem (MOf m + BitVec.ofNat 64 o) = word m.dmem (MOf m + BitVec.ofNat 64 o) :=
      fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hdr _ (by omega)
    refine ⟨e'.dmem, _, ⟨hMA, hO, by omega, hw 8 (by decide), hw 16 (by decide), hlab, tabE, hH.fit _ hle⟩, hv,
      so,
      kp, fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd ht h, fun h => absurd ht h, fun _ =>
        ⟨b, dl, e', hBB, hat, hpost, hO, fun t1 => absurd (t0.symm.trans t1) (by decide),
          fun _ => ⟨fun hgt => absurd hle (Nat.not_le.mpr hgt), fun _ => h3⟩⟩, h4⟩⟩
  · -- stack: from the entry
    have hle : bS m + nbOf m ≤ 2 ^ 28 := Nat.le_of_not_lt fun hgt => t1b ((hA.stack ht).2 hgt).1
    obtain ⟨-, hv, so, kp⟩ := (hA.stack ht).1 hle
    refine ⟨m.dmem, bS m, ⟨hb.mem, rfl, by omega, rfl, rfl, hb.lab.lab, tabM, hb.fit ht hle⟩, hv, so, kp,
      fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun _ hgt => absurd hle (Nat.not_le.mpr hgt), fun _ _ => h3,
        fun h => absurd h ht, h4⟩⟩

end

end X86.Pilot.AHxLc
