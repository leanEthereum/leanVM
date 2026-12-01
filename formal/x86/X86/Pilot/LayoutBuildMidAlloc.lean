module

public import X86.Pilot.LayoutBuildMidKit
public import X86.Pilot.AllocZeroed

/-!
# `cpu::layout::build`: a `__rust_alloc` from the frame

`MK.alloc`: through a nonnull `__rust_alloc` of `n > 0` bytes called from the frame (RSP at `B0 m`), `MK` gains the
block, the frame's words stay, the callee-saved registers are kept.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Through `__rust_alloc`** from the frame. -/
theorem MK.alloc {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q : BitVec 64}
    {bs : List (BitVec 64 × Nat)} {d d' : MachineData} {L : List (Nat × BitVec 64)} (hk : MK D m G Q bs d)
    (hG : (G, 8 * gpn m) ∈ bs) (hQ : (Q, 8 * qn m) ∈ bs) (hL : WordsAt d.dmem (F m) L)
    (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (hsp : rspOf d = R 752 m)
    {n : Nat} (hn : RustAlloc.sizeOf d = n) (hn0 : n ≠ 0) (hq : NonNull RustAlloc.Post d d') :
    MK D m G Q (bs ++ [(reg d' .rax, n)]) d' ∧ WordsAt d'.dmem (F m) L ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  rw [hn] at hF hadd hfr
  rw [(rstk h).atCall hsp] at hfr
  have hk2 := hk.cf.kept
  have hPm : ∀ i < n, m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases hmq : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk2 _ (by rw [hmq]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  have hP0 : m.dmem.get? (reg d' .rax) = none := by
    have := hPm 0 (by omega)
    rwa [BitVec.add_zero] at this
  -- An existing nonempty buffer: apart from the new block, its address another.
  have hB : ∀ b ∈ bs, b.2 ≠ 0 → reg d' .rax ≠ b.1 ∧ Apart b.1 b.2 (reg d' .rax) n := by
    intro b hb hn'
    obtain ⟨-, -, bm, bnw, -, -⟩ := (hk.own b hb).2 hn'
    refine ⟨fun e => ?_, (AllocZeroed.fresh_apart hF (by omega) bm (by omega) bnw).symm⟩
    have g0 := bm 0 (by omega)
    have q0 := hF.2.1 0 (by omega)
    rw [e] at q0
    rw [q0] at g0
    exact absurd g0 (by decide)
  -- A word of an existing buffer is kept.
  have keepW : ∀ b ∈ bs, ∀ i, 8 * i + 8 ≤ b.2 →
      word d'.dmem (b.1 + BitVec.ofNat 64 (8 * i)) = word d.dmem (b.1 + BitVec.ofNat 64 (8 * i)) := by
    intro b hb i hi
    have hn' : b.2 ≠ 0 := by omega
    obtain ⟨-, -, bm, bnw, bg, bnone⟩ := (hk.own b hb).2 hn'
    refine hfr.word fun j hj hx => ?_
    have hjj : 8 * i + j < b.2 := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (bm _ hjj) hx
    · exact not_inRange_of_apart bg bnw base_nw hjj hx
    · have hm' := mapAt (h.wMap.mono (by omega)) (wrW h hx)
      rw [bnone _ hjj] at hm'
      exact absurd hm' (by decide)
  have cfL : CallFrame m (F m) (ws m ++ L) d' :=
    (⟨fun p hp => (List.mem_append.mp hp).elim (hk.cf.words p) (hL p), hk.cf.df, hk.cf.kept⟩ :
      CallFrame m (F m) (ws m ++ L) d).call hsv hfr fun p hp i hi hx => by
        have ho : 16 ≤ p.1 ∧ p.1 ≤ 744 := by
          rcases List.mem_append.mp hp with hp | hp
          · exact wsx_off p (List.mem_append_left _ hp)
          · exact hLo p hp
        obtain ⟨hs, hg, hw⟩ := frameByteR h ho hi
        rcases hx with hx | hx | hx
        · exact RustAlloc.not_fresh hF (hk2 _ hs) hx
        · exact hg hx
        · exact hw hx
  refine ⟨⟨⟨fun p hp => cfL.words p (List.mem_append_left _ hp), cfL.df, cfL.kept⟩, fun b hb => ?_, ?_,
    fun i hi => ?_, fun j hj => ?_, ⟨(hk.kp.fr.trans hfr).mono fun a ha => ha.elim id fun hx => ?_, fun q hq => ?_⟩⟩,
    fun p hp => cfL.words p (List.mem_append_right _ hp), hsv.1⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hk.own b hb).keep (fun hn' => hadd.2 _ (hB b hb hn').1.symm) hsv.2.1
    · rw [List.mem_singleton] at hb
      subst hb
      exact ⟨fun h0' => absurd h0' hn0, fun _ => ⟨h0, hadd.1, hF.2.2.1, hF.1, hF.2.2.2, hPm⟩⟩
  · refine List.pairwise_append.mpr ⟨hk.dj, List.pairwise_singleton _ _, fun a ha b hb h1 _ => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact (hB a ha h1).2
  · rw [keepW _ hG i (by omega)]
    exact hk.gV i hi
  · rw [keepW _ hQ j (by omega)]
    exact hk.qZ j hj
  · rcases hx with hx | hx | hx
    · exact .inr (.inr (by rw [inR_eq (p := reg d' .rax) (a := a)]; exact hPm _ hx))
    · exact .inr (.inl hx)
    · exact .inl (wrW h hx)
  · have hne : q ≠ reg d' .rax := by
      rintro rfl
      rw [hP0] at hq
      exact absurd hq (by decide)
    exact (hadd.2 q hne).trans (hk.kp.lv q hq)

end

end

end X86.Pilot.LayoutBuild
