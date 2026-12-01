module

public import X86.Pilot.NC6TWPPre

/-!
# `New_call_6` under `write_pairs`' dispatch: the task's precondition (`pre_of`)

The read-only inputs from `write_pairs`' frame and `eq` (`mkRo`), each `pair_values` call a `CallAt` (`callAt_of`).
-/

namespace X86.Pilot.NC6TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.Cfg (lt64)
open X86.End (stackWin)
open X86.Pilot.TransposeProg (mapped_in)
open X86.Pilot.TWP (Ix fam DAt nC nT blk rowA rowN len outP B0 clW nums b0add)

@[expose] public section

variable [AllocModel] [XHostV] {D : Nat} {X : Ix} {m md m1 : MachineData} {q : BitVec 64} {s e : Nat}

theorem stackOk1 (hA : Adapt D X) (hi : TaskIn (fam X m q) md s e m1) : StackOk m1 12528 := by
  have h := hi.stack
  rw [show (fam X m q).S = X.S from rfl, hA.S] at h
  exact h

/-- A slot byte of the range was no data memory at `write_pairs`' entry. -/
theorem slot1_none (hD : DAt D X m q md) (hs : s < e) (he : e ≤ nOf md) {p : BitVec 64}
    (hp : InRange (q + BitVec.ofNat 64 (64 * s)) (64 * (e - s)) p) : m.dmem.get? p = none :=
  TWP.slot_none hD hs (by rw [← hD.n]; exact he) hp

/-- **A read-only input** of the task: mapped at its entry, apart from its stack, data memory at `write_pairs`' entry
(so not a slot), outside `out`. -/
theorem mkRo (h : TWP.Pre D X m) (hD : DAt D X m q md) (hs : s < e) (he : e ≤ nOf md) (hv : View m q s e m1)
    {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hmap : Mapped m1.dmem a n) (hnw : NoWrap a n) (hk : Apart a n (NC6Model.K m1) 12536)
    (hsm : ∀ p, InRange a n p → (m.dmem.get? p).isSome)
    (ho : ∀ p, InRange a n p → ¬InRange (outP m) (16 * len m) p) : NC6Model.Ro m1 a n := by
  have hN := nums h
  have hT : 0 < nT m := by rw [← hD.n]; omega
  have hl : 0 < len m := by
    rcases Nat.eq_zero_or_pos (len m) with h0 | h0
    · have := hN.t0 h0; omega
    · exact h0
  refine ⟨hmap, hnw, hk, ?_, ?_⟩
  · rw [hv.s, hv.e, hv.slotA]
    exact apart_of_notIn hn (by omega) fun p hp hq => by
      have := hsm p hp
      rw [slot1_none hD hs he hq] at this
      exact absurd this (by decide)
  · rw [hv.oP, hv.oLen]
    exact apart_of_notIn hn (by omega) fun p hp hq => ho p hp hq

/-- A part of `write_pairs`' frame words the task reads, as an input. -/
theorem roF (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    (hs : s < e) (he : e ≤ nOf md) (hv : View m q s e m1) {o n : Nat} (h1 : 120 ≤ o) (h2 : o + n ≤ 256)
    (hn : 0 < n) : NC6Model.Ro m1 (B0 m + BitVec.ofNat 64 o) n := by
  have hN := nums h
  have r16 := hN.r16
  have bN := hN.bN
  have zR := hN.zR
  have z336 := hN.z336
  have eo : (B0 m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + o := b0add h (by omega)
  have e120 : (B0 m + BitVec.ofNat 64 120).toNat = (B0 m).toNat + 120 := b0add h (by omega)
  have hnw : NoWrap (B0 m + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [eo]; omega
  have hin : ∀ p, InRange (B0 m + BitVec.ofNat 64 o) n p → InRange (B0 m + BitVec.ofNat 64 120) 136 p :=
    fun p hp => by
      rw [inRange_iff hnw, eo] at hp
      rw [inRange_iff (by rw [e120]; omega), e120]
      omega
  have hst : ∀ p, InRange (B0 m + BitVec.ofNat 64 o) n p →
      (m.dmem.get? p).isSome ∧ InRange (TWP.K D X m) (TWP.Z D X + 16) p ∧ ¬InRange (outP m) (16 * len m) p :=
    fun p hp => by
      have := TWP.b120 h (hin p hp)
      exact TWP.inStk h (by omega) (by omega)
  refine mkRo h hD hs he hv hn (fun j hj => ?_) hnw ?_ (fun p hp => (hst p hp).1) fun p hp => (hst p hp).2.2
  · have hp : InRange (B0 m + BitVec.ofNat 64 o) n (B0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      inRange_add hnw hj
    rw [hi.shared _ (.inl (.inl (hin _ hp)))]
    exact hD.kept _ (hst _ hp).1
  · exact apart_of_notIn hn (by decide) fun p hp hk => hi.apart p (win hA hk) (.inl (.inl (hin p hp)))

/-- `eq`, as an input. -/
theorem roE (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    (hs : s < e) (he : e ≤ nOf md) (hv : View m q s e m1) :
    NC6Model.Ro m1 (NC6Model.eqP m1) (16 * NC6Model.eqN m1) := by
  have hN := nums h
  have hT : 0 < nT m := by rw [← hD.n]; omega
  have hn : 0 < 16 * (TWP.eqN m).toNat := by have := hA.eqLen m h; have := hN.tc; omega
  have hnw := hA.eqNw m h
  rw [hv.eqP, hv.eqN]
  refine mkRo h hD hs he hv hn (fun j hj => ?_) hnw ?_ (fun p hp => (h.ro p (hA.eqRo m h p hp)).1)
    fun p hp => (h.ro p (hA.eqRo m h p hp)).2.2
  · have hp := hA.eqRo m h _ (inRange_add hnw hj)
    rw [ro_agree hA h hD hi hp]
    exact (h.ro _ hp).1
  · exact apart_of_notIn hn (by decide) fun p hp hk => hi.apart p (win hA hk) (.inl (.inr (hA.eqRo m h p hp)))

end

end X86.Pilot.NC6TWP
