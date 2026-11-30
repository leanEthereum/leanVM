module

public import X86.Pilot.PutCuts

/-!
# `Mem::put`: after the first `store`

`stepB`: `w19` from `A19`: the `Err` return, the return when the cell was not linked, or `malloc(4)` to `A28`. Also:
a byte test as the walks read it (`cmpB`), the frame mapped at a cut (`fr_kept`), `Mm` through writes in the window
and the work list (`Mm.keepWB`), what `store` keeps of the model (`store_fields`).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

theorem cmpB (x : BitVec 64) (hx : x.toNat < 256) (n : Nat) (hn : n < 256) :
    CmpOp.apply .eq .W8 x (BitVec.ofNat 64 n) = decide (x = BitVec.ofNat 64 n) := by
  simp only [CmpOp.apply]
  by_cases h : x = BitVec.ofNat 64 n
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h2
    apply h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h2
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    omega

/-- What `store` keeps of the model. -/
theorem store_fields {m m' : MemW} {p : Nat} {v : W2} {lk : Bool} (h : m.store p v = .ok (lk, m')) :
    m'.links = m.links ∧ m'.chains = m.chains ∧ m'.nch = m.nch ∧ m'.edges = m.edges ∧ m'.ned = m.ned := by
  unfold MemW.store at h
  simp only at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable [AllocModel] {m : MachineData}

/-- A window byte is not the entry's `Mem`. -/
theorem win_notMemQ (hpre : Pre m) {q : BitVec 64} (hq : Win m q) : ¬InMem m.dmem (MOf m) q := by
  obtain ⟨hk, he⟩ := inRange_eq hq
  rw [← he]
  exact win_notMem hpre (by unfold cStk at hk ⊢; omega)

/-- The frame mapped at a cut. -/
theorem fr_kept (hpre : Pre m) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (F m) 120 := fun i hi => hk _ (win_notMemQ hpre (fr_win hpre hi)) ((fr_map hpre).1 i hi)

/-- **`Mm` through writes in the window and the work list's block.** -/
theorem Mm.keepWB (hpre : Pre m) {d d' : DataMem} {P : BitVec 64} {cap n n' : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Win m q ∨ ∃ i < cap * 4, q = P + BitVec.ofNat 64 i) (hk : Kept d d') (hn : n' ≤ cap)
    (hlc : n' + lc mw ≤ 2 ^ 32 + 1) : Mm m d' P cap n' mw := by
  have hYN : ∀ q, Y q → ¬Near d (MOf m) q := fun q h => by
    rcases hY q h with h | ⟨i, hi, rfl⟩
    · exact win_near hpre hM.eff h
    · rintro (h | h | h)
      · rcases hM.pold i hi with h' | h'
        · obtain ⟨b, hb, hin⟩ := h'
          have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
          obtain ⟨hk', he⟩ := inRange_eq hin
          exact not_inRange_of_apart (hpre.hdr b hb h0) (hpre.call.inv.own b hb h0).2 hpre.call.hNw hk'
            (by rw [he]; exact h)
        · obtain ⟨hk', he⟩ := inRange_eq h
          have := hpre.call.hMap _ hk'
          rw [he, h'] at this
          exact absurd this (by decide)
      · exact hM.paway i hi h
      · exact not_inRange_of_apart hM.pg hM.pnw base_nw hi h
  obtain ⟨hi', eB, eD⟩ := inv_keep hM.inv hf hYN hpre.call.hNw hk
  have hl : ∀ q, live d' q = live d q := fun q => congrFun (live_congr fun i hi => hf _ fun h =>
    hYN _ h (.inr (.inr (inRange_self base_nw hi)))) q
  have hIM : ∀ q, InMem d' (MOf m) q ↔ InMem d (MOf m) q := fun q => by unfold InMem; rw [eB]
  refine ⟨hi', fun b hb => by rw [eB] at hb; exact hM.hdr b hb,
    hM.eff.trans (eff_keep hM.inv hf hYN (fun q h => ?_) hpre.call.hNw hk), by rw [eD]; exact hM.dec,
    hM.ned, hM.pnz, by rw [hl]; exact hM.plive, hM.pmap.of_kept hk, hM.pnw, hM.pg, hM.pold,
    fun i hi h => hM.paway i hi ((hIM _).mp h), hn, hM.c1, hM.cB, hlc⟩
  rcases hY q h with h | ⟨i, hi, rfl⟩
  · exact .inl h
  · rcases hM.pold i hi with h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)

end

end X86.Pilot.Put
