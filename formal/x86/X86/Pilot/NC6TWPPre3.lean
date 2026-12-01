module

public import X86.Pilot.NC6TWPCall

/-!
# `New_call_6` under `write_pairs`' dispatch: the task's precondition at every range's entry
-/

namespace X86.Pilot.NC6TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.End (stackWin)
open X86.Pilot.TransposeProg (mapped_in)
open X86.Pilot.TWP (Ix fam DAt nC nT blk rowA rowN len outP B0 clW nums b0add)

@[expose] public section

variable [AllocModel] [XHostV] {D : Nat} {X : Ix} {m md m1 : MachineData} {q : BitVec 64} {s e : Nat}

/-- A part of `write_pairs`' frame words and `eq` are apart. -/
theorem frame_eq (hA : Adapt D X) (h : TWP.Pre D X m) {o n : Nat} (h1 : 120 ≤ o) (h2 : o + n ≤ 256) (hn : 0 < n)
    (hT : 0 < nT m) : Apart (B0 m + BitVec.ofNat 64 o) n (reg m .r9) (16 * (TWP.eqN m).toNat) := by
  have hN := nums h
  have r16 := hN.r16
  have bN := hN.bN
  have zR := hN.zR
  have z336 := hN.z336
  have eo : (B0 m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + o := b0add h (by omega)
  have hnw : NoWrap (B0 m + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [eo]; omega
  have hE : 0 < 16 * (TWP.eqN m).toNat := by have := hA.eqLen m h; have := hN.tc; omega
  refine apart_of_notIn hn hE fun p hp hq => (h.ro p (hA.eqRo m h p hq)).2.1 ?_
  rw [inRange_iff hnw, eo] at hp
  exact (TWP.inStk h (p := p) (by omega) (by omega)).2.1

/-- **`New_call_6`'s precondition** at every range's entry, the pairs' semantics from `X`. -/
theorem pre_of (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    (hs : s < e) (he : e ≤ nOf md) : NC6Model.Pre (pvOf X m) m1 := by
  have hv := view h hD hi hs he
  have hN := nums h
  have oN := hN.oN
  have c2 := hN.c2
  have c57 := hN.c57
  have t128 := hN.t128
  have hT : e ≤ nT m := by rw [← hD.n]; exact he
  have hT0 : 0 < nT m := by omega
  have hl : 0 < len m := by
    rcases Nat.eq_zero_or_pos (len m) with h0 | h0
    · have := hN.t0 h0; omega
    · exact h0
  have heC : blk m e ≤ nC m := by rw [← TWP.blk_top hT0]; exact TWP.blk_mono m hT
  obtain ⟨k1, k2, k3⟩ := stackOk1 hA hi
  have hq := TWP.slotsQ hD hT0
  obtain ⟨-, hF, -⟩ := hD.slots hT0
  have eS : (q + BitVec.ofNat 64 (64 * s)).toNat = q.toNat + 64 * s := toNat_add_ofNat _ _ (by omega)
  have sNw : NoWrap (q + BitVec.ofNat 64 (64 * s)) (64 * (e - s)) := by unfold NoWrap; rw [eS]; omega
  have hB : ∀ {o n : Nat}, 120 ≤ o → o + n ≤ 256 → 0 < n → NC6Model.Ro m1 (B0 m + BitVec.ofNat 64 o) n :=
    fun h1 h2 hn => roF hA h hD hi hs he hv h1 h2 hn
  have hap : ∀ {o o' : Nat}, o + 8 ≤ 256 → o' + 8 ≤ 256 → ∀ {n n' : Nat}, o + n ≤ o' ∨ o' + n' ≤ o →
      o + n ≤ 256 → o' + n' ≤ 256 → Apart (B0 m + BitVec.ofNat 64 o) n (B0 m + BitVec.ofNat 64 o') n' :=
    fun h1 h2 _ _ h3 h4 h5 => by
      unfold Apart
      rw [b0add h (by omega), b0add h (by omega)]
      omega
  have eK : (NC6Model.K m1).toNat = (rspOf m1).toNat - 12528 := toNat_below k1
  refine ⟨k1, k3, by unfold NoWrap; rw [eK]; omega, hi.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hv.cl]; exact hB (by decide) (by decide) (by decide),
    by rw [hv.nP]; exact hB (by decide) (by decide) (by decide),
    by rw [hv.bP]; exact hB (by decide) (by decide) (by decide),
    by rw [hv.fc]; exact hB (by decide) (by decide) (by decide),
    by rw [hv.vP]; exact hB (by decide) (by decide) (by decide),
    by rw [hv.cP]; exact hB (by decide) (by decide) (by decide), roE hA h hD hi hs he hv,
    by rw [hv.nP, hv.bP]; exact hap (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hv.fc, hv.vP]; exact hap (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hv.fc, hv.cP]; exact hap (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hv.fc, hv.eqP, hv.eqN]; exact frame_eq hA h (by decide) (by decide) (by decide) hT0,
    by rw [hv.vP, hv.cP]; exact hap (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hv.vP, hv.eqP, hv.eqN]; exact frame_eq hA h (by decide) (by decide) (by decide) hT0,
    by rw [hv.cP, hv.eqP, hv.eqN]; exact frame_eq hA h (by decide) (by decide) (by decide) hT0,
    by rw [hv.bN]; omega, ?_, by rw [hv.lo, hv.e, hv.cnt]; exact heC,
    by rw [hv.lo, hv.e, hv.eqN]; exact Nat.le_trans heC (hA.eqLen m h), ?_, ?_, ?_⟩
  · rw [hv.s, hv.e, hv.slotA]
    intro j hj
    rw [hi.shared _ (.inr (.inl (inRange_add sNw hj))), ← add_ofNat_add]
    exact hF.2.2.1 _ (by omega)
  · rw [hv.s, hv.e, hv.slotA]; exact sNw
  · rw [hv.sl, hv.e]; omega
  · rw [hv.s, hv.e, hv.slotA]
    exact apart_of_notIn (by omega) (by decide) fun p hp hk => hi.apart p (win hA hk) (.inr (.inl hp))
  · rw [hv.oP, hv.oLen]; exact h.oNw
  · intro i i1 i2 p hp hk
    rw [hv.s, hv.lo] at i1
    rw [hv.e, hv.lo] at i2
    rw [hv.rowsA, hv.rowsL] at hp
    exact hi.apart p (win hA hk) (.inr (.inr (chunk_in h i1 i2 hp)))
  · rw [hv.oP, hv.oLen, hv.s, hv.e, hv.slotA]
    exact apart_of_notIn (by omega) (by omega) fun p ho hq' => by
      have := mapped_in h.oMap ho
      rw [slot1_none hD hs he hq'] at this
      exact absurd this (by decide)
  · rw [hv.nN, hv.e]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (show e ≤ 128 by omega)) (by omega)
  · intro i hi'
    rw [hv.lo, hv.e] at hi'
    rw [hv.wd, hv.oLen]
    omega
  · intro i i1 i2 c hsh hk hfr
    rw [hv.s, hv.lo] at i1
    rw [hv.e, hv.lo] at i2
    obtain ⟨hP, hQ⟩ := hA.pv m h i (by omega) c (callAt_of hA h hD hi hs he hv i1 i2 hsh hk hfr)
    refine ⟨hP, fun r hr => ?_⟩
    obtain ⟨ha, hb⟩ := hQ r hr
    refine ⟨fun j hj => ?_, hb⟩
    rw [← hsh.rsp]
    exact ha j hj
  · intro i _ _ d d' hag hr
    exact X.loc m i d d' (fun p hp => hag p (by rw [hv.rowsA, hv.rowsL, ← rL_rowN]; exact hp)) hr

end

end X86.Pilot.NC6TWP
