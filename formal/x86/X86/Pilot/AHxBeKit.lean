module

public import X86.Pilot.AHxBeCall

/-!
# `apply_hint`, arm 10: `dlog_at`'s call against the arm's entry

`cD_eq`, `nbD_eq`, `cell_eq`: `dlog_at`'s cell, `nbits` and words are the arm's (`AHxInv.c1`, `nbOf`, `AHxInv.vE`).
`after`: from the entry to `dlog_at`'s return, memory changed only in `Zm` (the arm's window, the `GPow`'s box word,
the registry, bytes that were not data memory), data memory and its registry entries kept. `boxG_of`, `boxG_ofM`: a
box `dlog_at` or a later callee made, at the arm's return.
-/

namespace X86.Pilot.AHxBe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)

@[expose] public section

/-- The arm's changes up to `dlog_at`'s return. -/
def Zm [AllocModel] (m : MachineData) (q : BitVec 64) : Prop :=
  WinN N m q ∨ GW m q ∨ InRange base size q ∨ m.dmem.get? q = none

variable [AllocModel] {m d : MachineData}

/-- `R 240` lies in `Mem::put`'s window at the entry. -/
theorem r240_win (hM : MemAt N m (MOf m)) {q : BitVec 64} (hq : InRange (R 240 m) 248 q) : Win m q := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hM (rfl : rspOf m = rspOf m)
  obtain ⟨e1, e2, e3⟩ := AHxLimb.geo8 (AHxLimb.mem8 hM)
  have hc' : cStk = 4096 := rfl
  unfold Win
  rw [X86.Sym.inRange_iff (by omega_only [e3, hc']), e1]
  rw [X86.Sym.inRange_iff (by rw [g1]; omega_only [g3, g4, g2, hc]), g1] at hq
  omega_only [hq, g3, hc, hc']

variable [XHostV]

theorem cD_eq (hb : BP m) (hD : DCall m d) : ExecDlogAt.cD d = c1 m := by
  unfold ExecDlogAt.cD c1
  rw [hD.r8, hD.r9, BitVec.toNat_ofNat]
  have h1 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (valOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
  omega

theorem nbD_eq (hb : BP m) (hD : DCall m d) : ExecDlogAt.nbD d = nbOf m := by
  have hF := fr240 hb.mem (rfl : rspOf m = rspOf m) hD.kp
  have hnb : (nbW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have e : nbW m = BitVec.ofNat 64 (nbW m).toNat := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  unfold ExecDlogAt.nbD nbOf
  rw [hD.rsp, wordN4_of_word (frame_part hF.1 hF.2 (Kept.refl _) (o := 8) (n := 8) (by decide) (by decide)).1 hnb
    (hD.nb.trans e), BitVec.toNat_ofNat]
  omega

/-- Bytes apart from `Mem::put`'s window are the entry's at `dlog_at`'s call. -/
theorem keep_of (hb : BP m) (hD : DCall m d) {a : BitVec 64} {n : Nat} (ha : NoWrap a n)
    (hA : Apart a n (W (cStk - 8) m) (stack + cStk)) {o : Nat} (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by
    have h := (AHxLimb.mem8 hb.mem).stk.wNw; rwa [PBits.cstk8] at h
  exact word_congr fun i hi => hD.so _ fun hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart hA ha wn (by omega) (r240_win hb.mem hx)

theorem cell_eq (hb : BP m) (hD : DCall m d) (hlt : c1 m < 2 ^ 28) :
    ExecDlogAt.loD d = (vE m).1 ∧ ExecDlogAt.hiD d = (vE m).2 := by
  have cp := hb.cell hlt
  have hc := cD_eq hb hD
  have hseg : ExecDlogAt.segD d = segE m := by unfold ExecDlogAt.segD segE; rw [hc]
  have hoff : ExecDlogAt.offD d = offE m := by unfold ExecDlogAt.offD offE; rw [hc]
  have hpage : ExecDlogAt.pageD d = pageE m := by unfold ExecDlogAt.pageD pageE; rw [hseg, hD.rsi]
  have hsrc : ExecDlogAt.srcD d = srcE m := by
    unfold ExecDlogAt.srcD srcE
    rw [hseg, hpage, hoff, hD.rdx]
    by_cases hl : segE m < lenE m
    · have hl' : segE m < (word m.dmem (MOf m + BitVec.ofNat 64 16)).toNat := hl
      simp only [hl', hl, ↓reduceIte]
      obtain ⟨-, pn, pW, -⟩ := cp.page hl
      rw [keep_of hb hD pn pW (o := 8) (by decide)]
    · have hl' : ¬segE m < (word m.dmem (MOf m + BitVec.ofNat 64 16)).toNat := hl
      simp only [hl', hl, ↓reduceIte]
  unfold ExecDlogAt.loD ExecDlogAt.hiD vE
  rw [hsrc]
  have s0 := keep_of hb hD cp.sNw cp.sW (o := 0) (by decide)
  rw [BitVec.add_zero] at s0
  exact ⟨s0, keep_of hb hD cp.sNw cp.sW (o := 8) (by decide)⟩

/-- **The arm's memory at `dlog_at`'s return**: see the module doc. -/
theorem after (hb : BP m) (hD : DCall m d) {e : MachineData} (hq : ExecDlogAt.Post d e) :
    SameOutside m.dmem e.dmem (Zm m) ∧ (∀ q, (m.dmem.get? q).isSome → live e.dmem q = live m.dmem q) ∧
      Kept m.dmem e.dmem := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra hD.kp
  have hR : ∀ q, InRange (R 240 m) 248 q → WinN N m q := fun q h => by
    rw [← inR_eq (p := R 240 m) (q := q)]
    exact win240 hb.mem hra h
  have l400 : (W 400 d).toNat = (rspOf m).toNat - 240 - (stack + 400) := by
    unfold W; rw [hD.rsp, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have hl0 : ∀ q, live d.dmem q = live m.dmem q :=
    live_eq hD.so fun i hi h => base_notWinN hb.mem hra i hi (hR _ h)
  refine ⟨(hD.so.trans hq.2.2.1).mono fun q h => ?_, fun q hq' => ?_, hD.kp.trans hq.2.2.2.2.2.1⟩
  · rcases h with h | (h | h | h | h) | h
    · exact .inl (hR q h)
    · refine .inl ?_
      unfold WinN
      rw [X86.Sym.inRange_iff (by rw [l400]; omega_only [g3, g4, g2, hc]), l400] at h
      rw [X86.Sym.inRange_iff g4, g2]
      omega_only [h, g3, hc]
    · unfold ExecDlogAt.outOf at h
      rw [hD.rdi] at h
      refine .inl ?_
      rw [← inR_eq (p := R 240 m + BitVec.ofNat 64 104) (q := q), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win240 hb.mem hra (by have := h; unfold InRange at this; omega)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ?_))
      rcases ha : m.dmem.get? q with _ | x
      · rfl
      · have := hD.kp q (by rw [ha]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · unfold ExecDlogAt.gOf at h
      rw [hD.rcx] at h
      exact .inr (.inl h)
  · rw [hq.2.2.2.1 q (hD.kp q hq'), hl0]

/-- A box `dlog_at` made, after a walk that kept memory. -/
theorem boxG_of (hb : BP m) (hD : DCall m d) {e s : MachineData} (hq : ExecDlogAt.Post d e) {b : BitVec 64} {t : Nat}
    (hbx : ExecDlogAt.BoxD d.dmem e.dmem b t) (hf : SameOutside e.dmem s.dmem (fun _ => False))
    (hk : Kept e.dmem s.dmem) : BoxG m s b t := by
  obtain ⟨hso, hlv, hke⟩ := after hb hD hq
  obtain ⟨b0, b16, bF, bL, b4⟩ := hbx
  have bF' := KWordAt.fresh_of hD.kp bF
  have hl : ∀ q, live s.dmem q = live e.dmem q := live_eq hf fun _ _ h => h
  exact ⟨⟨b0, b16, ⟨bF'.1, bF'.2.1, bF'.2.2.1.of_kept hk, bF'.2.2.2⟩, by rw [hl]; exact bL,
    by rw [hf.wordN fun _ _ h => h]; exact b4⟩, (hso.trans hf).mono fun q h => h.elim id False.elim,
    fun q hq' => by rw [hl, hlv q hq']⟩

/-- A box made after `a`, whose memory is `dlog_at`'s return. -/
theorem boxG_ofM (hb : BP m) (hD : DCall m d) {e s : MachineData} (hq : ExecDlogAt.Post d e) {b : BitVec 64}
    {t : Nat} (h : BoxM m (withMem m e.dmem) s b t) : BoxG m s b t := by
  obtain ⟨hso, hlv, hke⟩ := after hb hD hq
  obtain ⟨⟨b0, b16, bF, bL, b4⟩, hf, hl⟩ := h
  have bF' := KWordAt.fresh_of hke bF
  refine ⟨⟨b0, b16, bF', bL, b4⟩, (hso.trans hf).mono fun q h => ?_, fun q hq' =>
    (hl q (hke q hq')).trans (hlv q hq')⟩
  rcases h with h | (h | h | h)
  · exact h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ?_))
    rcases ha : m.dmem.get? q with _ | x
    · rfl
    · have := hke q (by rw [ha]; rfl)
      change e.dmem.get? q = none at h
      rw [h] at this
      exact absurd this (by decide)

end

end X86.Pilot.AHxBe
