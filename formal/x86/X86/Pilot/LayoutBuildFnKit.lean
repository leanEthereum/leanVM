module

public import X86.Pilot.LayoutBuildFnVals
public import X86.Pilot.LayoutBuildFnIface
public import X86.Pilot.LayoutBuildCnStep

/-!
# `cpu::layout::build`: what `FinPreOk` needs

`wl4`: `q_keccak`'s window is `50 steps` words. `BodyF.malloc`: through a nonnull `malloc` of `n > 0` bytes from the
frame's base, `BodyF`, the columns, the frame's words and bytes kept, the block owned and apart from the buffers.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem win4 (m : MachineData) : winOf m 4 = .q (wpos0 (nv m) (ncol m) 4) (slots * steps m) := by
  unfold winOf win
  split
  · rename_i hc
    exfalso
    unfold outCol at hc
    omega
  · split
    · rename_i hc
      exfalso
      obtain ⟨k, -, hk⟩ := hc
      unfold kBase at hk
      omega
    · split
      · rfl
      · rename_i hc
        exact absurd rfl hc

theorem wl4 (m : MachineData) : wl m 4 = slots * steps m := by
  unfold wl
  rw [win4]

section
variable [AllocModel] [XHostV]

/-- **Through a nonnull `malloc`** of `n > 0` bytes from the frame's base. -/
theorem BodyF.malloc {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {done : Nat → Prop} {L : List (Nat × BitVec 64)} {d d' : MachineData} (hb : BodyF D V m B d)
    (hL : WordsAt d.dmem (F m) L) (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (cols : ColsP done V m d.dmem B)
    (hsp : rspOf d = R 752 m) {n : Nat} (hn : (reg d .rdi).toNat = n) (hn0 : n ≠ 0)
    (hq : NonNull MallocPost d d') :
    BodyF D V m B d' ∧ WordsAt d'.dmem (F m) L ∧ ColsP done V m d'.dmem B ∧ Own m d'.dmem (reg d' .rax) n ∧
      Disj (B.listF m ++ [(reg d' .rax, n)]) ∧ (∀ r, calleeSaved r = true → reg d' r = reg d r) ∧
      ∀ o j, 16 ≤ o → o ≤ 744 → j < 8 → d'.dmem.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        d.dmem.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  rw [hn] at hF hadd hfr
  have hk2 := hb.cf.kept
  obtain ⟨-, -, hWx⟩ := freeBase h hk2 hb.cf.df hsp
  have hPm : ∀ i < n, m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases hmq : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk2 _ (by rw [hmq]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  have hP0 : m.dmem.get? (reg d' .rax) = none := by
    have := hPm 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hB : ∀ b ∈ B.listF m, b.2 ≠ 0 → reg d' .rax ≠ b.1 ∧ Apart b.1 b.2 (reg d' .rax) n := by
    intro b hb' hn'
    obtain ⟨-, -, bm, bnw, -, -⟩ := (hb.own b hb').2 hn'
    refine ⟨fun e => ?_, (AllocZeroed.fresh_apart hF (by omega) bm (by omega) bnw).symm⟩
    have g0 := bm 0 (by omega)
    have q0 := hF.2.1 0 (by omega)
    rw [e] at q0
    rw [q0] at g0
    exact absurd g0 (by decide)
  -- A frame byte is not written.
  have fX : ∀ o j, 16 ≤ o → o ≤ 744 → j < 8 →
      ¬(InRange (reg d' .rax) n (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange (Alloc.win d) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o j h1 h2 hj hx => by
    obtain ⟨hs, hg, hw⟩ := frameByteR h ⟨h1, h2⟩ hj
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hk2 _ hs) hx
    · exact hg hx
    · exact hw (hWx _ hx)
  have cf' : CallFrame m (F m) (ws m ++ L) d' :=
    (⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hL p), hb.cf.df, hk2⟩ :
      CallFrame m (F m) (ws m ++ L) d).call hsv hfr fun p hp i hi => by
        have ho : 16 ≤ p.1 ∧ p.1 ≤ 744 := by
          rcases List.mem_append.mp hp with hp | hp
          · exact wsx_off p (List.mem_append_left _ hp)
          · exact hLo p hp
        exact fX p.1 i ho.1 ho.2 hi
  have hX : BodyX m d.dmem (fun q => InRange (reg d' .rax) n q ∨ InRange base size q ∨
      InRange (Alloc.win d) stack q) := fun a hx => by
    rcases hx with hx | hx | hx
    · exact .inr (.inr (by obtain ⟨i, hi, rfl⟩ := lbOff hx; exact hF.2.1 i hi))
    · exact .inr (.inl hx)
    · exact .inl (mapAt (h.wMap.mono (by omega)) (wrW h (hWx _ hx)))
  have kp : Keep D m d'.dmem := ⟨(hb.kp.fr.trans hfr).mono fun a ha => ha.elim id fun hx => by
      rcases hx with hx | hx | hx
      · exact .inr (.inr (by rw [inR_eq (p := reg d' .rax) (a := a)]; exact hPm _ hx))
      · exact .inr (.inl hx)
      · exact .inl (wrW h (hWx _ hx)), fun q hq => by
      have hne : q ≠ reg d' .rax := by
        rintro rfl
        rw [hP0] at hq
        exact absurd hq (by decide)
      exact (hadd.2 q hne).trans (hb.kp.lv q hq)⟩
  have bd := BodyF.keep h hb ⟨fun p hp => cf'.words p (List.mem_append_left _ hp), cf'.df, cf'.kept⟩ hsv.2.1 hfr hX
    (fun b hb' hn' => hadd.2 _ (hB b hb' hn').1.symm) kp
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m d.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hpc := hb.pc
  refine ⟨bd, fun p hp => cf'.words p (List.mem_append_right _ hp),
    ColsP.keep h cols (fun j hj => qO.word hfr hX (by omega)) (fun x hx => pO.word hfr hX (by omega)),
    ⟨fun h0' => absurd h0' hn0, fun _ => ⟨h0, hadd.1, hF.2.2.1, hF.1, hF.2.2.2, hPm⟩⟩, ?_, hsv.1,
    fun o j h1 h2 hj => hfr _ (fX o j h1 h2 hj)⟩
  refine List.pairwise_append.mpr ⟨hb.dj, List.pairwise_singleton _ _, fun a ha b hb' h1 h2 => ?_⟩
  rw [List.mem_singleton] at hb'
  subst hb'
  exact (hB a ha h1).2

end

end

end X86.Pilot.LayoutBuild
