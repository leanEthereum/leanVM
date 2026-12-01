module

public import X86.Pilot.AHxBdTail
public import X86.Pilot.AHxBdMem

/-!
# `apply_hint`, arms 9 and 10, heap destination: the `Mem` through `log_at`

`log_eff`: `log_at` from its call `d` changes memory only in its window, its result, the `GPow`'s 96 bytes, the blocks
`note` may free (`GPowN.FrN`), the registry and bytes that were not data memory; data memory outside those blocks stays
data memory with its registry entry. `log_tag`: its result's tag is 0 or 1. `frN_same`: the blocks of a `GPow` whose
96 bytes are unchanged. `memLog`: the `Mem`'s facts (`MemAt`) and its model through `log_at`, the `GPow`'s bytes and
blocks apart from the `Mem` and the arm's window.
-/

namespace X86.Pilot.AHxBh

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX X86.Pilot.ExtKit
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts
  X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecDlogAt (cD hiD)
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

theorem inRn (s : BitVec 64) {i n : Nat} (hi : i < n) : InRange s n (s + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem inR96 (s : BitVec 64) {i : Nat} (hi : i < 96) : InRange s 96 (s + BitVec.ofNat 64 i) := inRn s hi

theorem hdrW {d d' : DataMem} {X : BitVec 64 → Prop} {s : BitVec 64} (hf : SameOutside d d' X)
    (hs : ∀ i < 96, ¬X (s + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ 96) :
    word d' (s + BitVec.ofNat 64 o) = word d (s + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)

/-- The blocks of a `GPow` whose 96 bytes are unchanged. -/
theorem frN_same {d d' : DataMem} {X : BitVec 64 → Prop} {s : BitVec 64} (hf : SameOutside d d' X)
    (hs : ∀ i < 96, ¬X (s + BitVec.ofNat 64 i)) {q : BitVec 64} : GPowN.FrN d' s q ↔ GPowN.FrN d s q := by
  have e8 : ptrW d' s = ptrW d s := hdrW hf hs (o := 8) (by decide)
  have ec : capW d' s = capW d s := by
    have h := hdrW hf hs (o := 0) (by decide)
    rw [BitVec.add_zero] at h
    unfold capW; rw [h]
  have hiP : mP d' (s + BitVec.ofNat 64 24) = mP d (s + BitVec.ofNat 64 24) := by
    unfold mP; rw [← add_ofNat_add]; exact hdrW hf hs (by decide)
  have hiN : mN d' (s + BitVec.ofNat 64 24) = mN d (s + BitVec.ofNat 64 24) := by
    unfold mN; rw [← add_ofNat_add, hdrW hf hs (by decide)]
  have hcP : mP d' (s + BitVec.ofNat 64 56) = mP d (s + BitVec.ofNat 64 56) := by
    unfold mP; rw [← add_ofNat_add]; exact hdrW hf hs (by decide)
  have hcN : mN d' (s + BitVec.ofNat 64 56) = mN d (s + BitVec.ofNat 64 56) := by
    unfold mN; rw [← add_ofNat_add, hdrW hf hs (by decide)]
  exact ⟨GPowN.frN_congr e8 ec hiP hiN hcP hcN,
    GPowN.frN_congr e8.symm ec.symm hiP.symm hiN.symm hcP.symm hcN.symm⟩

variable [AllocModel] [XHostV]

/-- `log_at`'s result's tag is 0 or 1. -/
theorem log_tag {d d' : MachineData} (hq : ExecLogAt.Post d d') :
    wordN d'.dmem (ExecLogAt.outOf d) 4 = 0 ∨ wordN d'.dmem (ExecLogAt.outOf d) 4 = 1 := by
  obtain ⟨h6, h2, -, hc, -, -⟩ := hq
  by_cases c1 : cD d < 2 ^ 28
  · by_cases c2 : hiD d = 0
    · obtain ⟨d0, d0', -, hf⟩ := hc c1 c2
      rcases hr : LogBelow.resM d0 with _ | K
      · exact .inr (hf.2 hr).1
      · exact .inl (hf.1 K hr).1
    · exact .inr (h2 c1 c2).1
  · exact .inr (h6 (Nat.le_of_not_lt c1)).1

/-- What `log_at` may change. -/
def LY (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (W 536 d) (stack + 536) q ∨ InRange (ExecLogAt.outOf d) 16 q ∨ InRange (ExecLogAt.gOf d) 96 q ∨
    GPowN.FrN d.dmem (ExecLogAt.gOf d) q ∨ InRange base size q ∨ d.dmem.get? q = none

/-- **Through `log_at`**: see the module doc. -/
theorem log_eff {d d' : MachineData} (hpre : ExecLogAt.Pre d) (hq : ExecLogAt.Post d d')
    (hOd : Mapped d'.dmem (ExecLogAt.outOf d) 16) :
    SameOutside d.dmem d'.dmem (LY d) ∧ ∀ q, ¬GPowN.FrN d.dmem (ExecLogAt.gOf d) q → (d.dmem.get? q).isSome →
      (d'.dmem.get? q).isSome ∧ live d'.dmem q = live d.dmem q := by
  obtain ⟨-, -, hnot, hhit, -, -⟩ := hq
  have wn : NoWrap (W 536 d) (stack + 536) := hpre.wNw.mono (by omega)
  have hWb : ∀ i < size, ¬InRange (W 536 d) (stack + 536) (base + BitVec.ofNat 64 i) := fun i hi =>
    not_inRange_of_apart (hpre.wG.mono (by omega) (Nat.le_refl _)).symm base_nw wn hi
  by_cases hc : cD d < 2 ^ 28 ∧ hiD d = 0
  · obtain ⟨d0, d0', hcall, hfin⟩ := hhit hc.1 hc.2
    have gl0 := hcall.post.2.2.1.gl
    have hself : selfOf d0 = ExecLogAt.gOf d := hcall.rdi
    rw [hself, ExecLogAt.wl_eq hpre hcall.rsp] at gl0
    have s96 : ∀ i < 96, ¬InRange (W 536 d) (stack + 536) (ExecLogAt.gOf d + BitVec.ofNat 64 i) := fun i hi =>
      not_inRange_of_apart (hpre.sW.mono (Nat.le_refl _) (by omega)) hpre.sNw wn hi
    have fr0 : ∀ q, GPowN.FrN d0.dmem (ExecLogAt.gOf d) q ↔ GPowN.FrN d.dmem (ExecLogAt.gOf d) q :=
      fun q => frN_same hcall.so s96
    have lv0 : ∀ q, live d0.dmem q = live d.dmem q := live_eq hcall.so hWb
    have nd : ∀ q, d0.dmem.get? q = none → d.dmem.get? q = none := fun q h => by
      rcases hd : d.dmem.get? q with _ | x
      · rfl
      · have := hcall.kp q (by rw [hd]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    have so0 : SameOutside d.dmem d0'.dmem (LY d) := (hcall.so.trans gl0.so).mono fun q h => by
      rcases h with h | (h | h | h | h | h) | h
      · exact .inl h
      · exact .inr (.inr (.inl (h.mono (by decide))))
      · exact .inr (.inr (.inr (.inl ((fr0 q).1 h))))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inl (h.mono (by omega))
      · exact .inr (.inr (.inr (.inr (.inr (nd q h)))))
      · refine .inr (.inr (.inl ?_))
        obtain ⟨e, hlt⟩ := Dlog.inRange_at h
        rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inR96 _ (by omega)
    have mp0 : ∀ q, ¬GPowN.FrN d.dmem (ExecLogAt.gOf d) q → (d.dmem.get? q).isSome →
        (d0'.dmem.get? q).isSome ∧ live d0'.dmem q = live d.dmem q := fun q hn hs => by
      have hn0 : ¬GPowN.FrN d0.dmem (ExecLogAt.gOf d) q := fun h => hn ((fr0 q).1 h)
      have hs0 := hcall.kp q hs
      exact ⟨gl0.mp q hn0 hs0, (gl0.lv q hn0 hs0).trans (lv0 q)⟩
    rcases hr : LogBelow.resM d0 with _ | K
    · obtain ⟨-, -, hso, hk, hlv⟩ := hfin.2 hr
      refine ⟨(so0.trans hso).mono fun q h => ?_, fun q hn hs => ?_⟩
      · rcases h with h | h | h | h | h
        · exact h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · by_cases hF : GPowN.FrN d.dmem (ExecLogAt.gOf d) q
          · exact .inr (.inr (.inr (.inl hF)))
          · refine .inr (.inr (.inr (.inr (.inr ?_))))
            rcases hd : d.dmem.get? q with _ | x
            · rfl
            · have := (mp0 q hF (by rw [hd]; rfl)).1
              rw [h] at this
              exact absurd this (by decide)
      · obtain ⟨a1, a2⟩ := mp0 q hn hs
        exact ⟨hk q a1, (hlv q a1).trans a2⟩
    · obtain ⟨-, -, hso⟩ := hfin.1 K hr
      have hOb : ∀ i < size, ¬InRange (ExecLogAt.outOf d) 8 (base + BitVec.ofNat 64 i) := fun i hi =>
        not_inRange_of_apart (hpre.oG.mono (by decide) (Nat.le_refl _)).symm base_nw (hpre.oNw.mono (by decide)) hi
      refine ⟨(so0.trans hso).mono fun q h => h.elim id fun h => .inr (.inl (h.mono (by decide))),
        fun q hn hs => ?_⟩
      obtain ⟨a1, a2⟩ := mp0 q hn hs
      refine ⟨?_, (live_eq hso hOb q).trans a2⟩
      by_cases hx : InRange (ExecLogAt.outOf d) 8 q
      · obtain ⟨e, hlt⟩ := Dlog.inRange_at hx
        rw [e]
        exact hOd _ (by omega)
      · rw [hso q hx]
        exact a1
  · obtain ⟨hso, hk, hlv⟩ := hnot hc
    refine ⟨hso.mono fun q h => ?_, fun q _ hs => ⟨hk q hs, hlv q hs⟩⟩
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

/-- What the arm's memory may change through `log_at`, from `a`. -/
def AY (m a : MachineData) (s q : BitVec 64) : Prop :=
  WinN N m q ∨ InRange s 96 q ∨ GPowN.FrN a.dmem s q ∨ InRange base size q ∨ a.dmem.get? q = none

/-- **The `Mem` through `log_at`**: see the module doc. -/
theorem memLog {m a d d' : MachineData} {M s : BitVec 64} (h : MemAt N a M) (ra : rspOf a = rspOf m)
    (hf : SameOutside a.dmem d.dmem (WinN N m)) (hk : Kept a.dmem d.dmem) (hpre : ExecLogAt.Pre d)
    (hq : ExecLogAt.Post d d') (hOd : Mapped d'.dmem (ExecLogAt.outOf d) 16)
    (hW : ∀ q, InRange (W 536 d) (stack + 536) q ∨ InRange (ExecLogAt.outOf d) 16 q → WinN N m q)
    (hs : ExecLogAt.gOf d = s)
    (sep : ∀ q, InRange s 96 q ∨ GPowN.FrN a.dmem s q → ¬InRange M 144 q ∧ ¬InMem a.dmem M q ∧ ¬WinN N m q) :
    MemAt N (withMem a d'.dmem) M ∧ memOf d'.dmem M = memOf a.dmem M ∧ SameOutside a.dmem d'.dmem (AY m a s) ∧
      ∀ q, ¬GPowN.FrN a.dmem s q → (a.dmem.get? q).isSome →
        (d'.dmem.get? q).isSome ∧ live d'.dmem q = live a.dmem q := by
  subst hs
  obtain ⟨e1, e2⟩ := log_eff hpre hq hOd
  have fra : ∀ q, GPowN.FrN d.dmem (ExecLogAt.gOf d) q ↔ GPowN.FrN a.dmem (ExecLogAt.gOf d) q :=
    fun q => frN_same hf fun i hi => (sep _ (.inl (inR96 _ hi))).2.2
  have wb : ∀ i < size, ¬WinN N m (base + BitVec.ofNat 64 i) := AHxBd.base_notWinN h ra
  have hso : SameOutside a.dmem d'.dmem (AY m a (ExecLogAt.gOf d)) := (hf.trans e1).mono fun q h => by
    rcases h with h | h | h | h | h | h | h
    · exact .inl h
    · exact .inl (hW q (.inl h))
    · exact .inl (hW q (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((fra q).1 h)))
    · exact .inr (.inr (.inr (.inl h)))
    · refine .inr (.inr (.inr (.inr ?_)))
      rcases hd : a.dmem.get? q with _ | x
      · rfl
      · have := hk q (by rw [hd]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  have hmp : ∀ q, ¬GPowN.FrN a.dmem (ExecLogAt.gOf d) q → (a.dmem.get? q).isSome →
      (d'.dmem.get? q).isSome ∧ live d'.dmem q = live a.dmem q := fun q hn hq' => by
    obtain ⟨b1, b2⟩ := e2 q (fun h => hn ((fra q).1 h)) (hk q hq')
    exact ⟨b1, b2.trans (live_eq hf wb q)⟩
  have hY : ∀ q, AY m a (ExecLogAt.gOf d) q → ¬InRange M 144 q ∧ ¬InMem a.dmem M q := fun q hq' => by
    rcases hq' with hq' | hq' | hq' | hq'
    · refine ⟨fun hh => ?_, h.notMemQ (by rw [AHxBd.winEq ra]; exact hq')⟩
      obtain ⟨i, hi, e⟩ : ∃ i, i < 144 ∧ q = M + BitVec.ofNat 64 i :=
        ⟨_, (inRange_eq hh).1, (inRange_eq hh).2.symm⟩
      subst e
      rw [← AHxBd.winEq ra] at hq'
      unfold WinN at hq'
      exact not_inRange_of_apart h.hW h.hNw h.stk.wNw hi hq'
    · exact ⟨(sep q (.inl hq')).1, (sep q (.inl hq')).2.1⟩
    · exact ⟨(sep q (.inr hq')).1, (sep q (.inr hq')).2.1⟩
    · refine ⟨fun hh => ?_, AHxBd.notMem_reg h.inv hq'⟩
      rcases hq' with hq' | hq'
      · obtain ⟨i, hi, e⟩ : ∃ i, i < 144 ∧ q = M + BitVec.ofNat 64 i :=
          ⟨_, (inRange_eq hh).1, (inRange_eq hh).2.symm⟩
        subst e
        exact not_inRange_of_apart h.hG h.hNw base_nw hi hq'
      · have := h.hMap _ (inRange_eq hh).1
        rw [(inRange_eq hh).2, hq'] at this
        exact absurd this (by decide)
  have nFm : ∀ q, InMem a.dmem M q → ¬GPowN.FrN a.dmem (ExecLogAt.gOf d) q := fun q hm hF =>
    (sep q (.inr hF)).2.1 hm
  have nFh : ∀ q, InRange M 144 q → ¬GPowN.FrN a.dmem (ExecLogAt.gOf d) q := fun q hm hF =>
    (sep q (.inr hF)).1 hm
  have nFw : ∀ q, WinN N m q → ¬GPowN.FrN a.dmem (ExecLogAt.gOf d) q := fun q hm hF =>
    (sep q (.inr hF)).2.2 hm
  have hl : ∀ b ∈ memBlocks a.dmem M, b.2 ≠ 0 → live d'.dmem b.1 = live a.dmem b.1 := fun b hb h0 => by
    have hin := Put.inMem_of h.inv hb (i := 0) (by omega)
    rw [BitVec.add_zero] at hin
    have hd := (h.inv.own b hb h0).1 0 (by omega)
    rw [BitVec.add_zero] at hd
    exact (hmp _ (nFm _ hin) hd).2
  have hkb : ∀ b ∈ memBlocks a.dmem M, b.2 ≠ 0 → Mapped d'.dmem b.1 b.2 := fun b hb h0 i hi =>
    (hmp _ (nFm _ (Put.inMem_of h.inv hb hi)) ((h.inv.own b hb h0).1 i hi)).1
  have hwm : Mapped d'.dmem (W N a) (stack + N + 8) := fun i hi => by
    refine (hmp _ (nFw _ ?_) (h.stk.wMap i hi)).1
    rw [← AHxBd.winEq ra]
    exact inRn _ hi
  have hhm : Mapped d'.dmem M 144 := fun i hi =>
    (hmp _ (nFh _ (inRn _ hi)) (h.hMap i hi)).1
  obtain ⟨hA, hO⟩ := AHx.MemAt.foreign h (d := withMem a d'.dmem) rfl rfl hso hY hl hkb hwm hhm
  exact ⟨hA, hO, hso, hmp⟩

end

end X86.Pilot.AHxBh
