module

public import X86.Pilot.PutDefs
public import X86.Pilot.PutStoreEff
public import X86.Pilot.PutWalks
public import X86.Cfg.Tac2Kit

/-!
# `Mem::put`: what the loop keeps

`Mm m d P cap n mw`: at a cut, the `Mem` in `d` decodes to the model's `mw`, keeps its invariant, its blocks apart
from the header, and is an effect from the entry (`Eff`, the window and bytes fresh at the entry the extra writes);
the work list's block at `P` (`cap` `u32`s, `n` of them used) is live, fresh at the entry or the entry's `Mem`'s,
and missing the `Mem`; the
linked cells bound the list (`nlc`). `Mm.keepW`: through writes in the window. `win_away`: the window misses the
`Mem` and the list.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel]

/-- The extra writes of the loop's effect: the window, bytes fresh at the entry or the entry's `Mem`'s. -/
def X0 (m : MachineData) (q : BitVec 64) : Prop := Win m q ∨ m.dmem.get? q = none ∨ InMem m.dmem (MOf m) q

/-- **The `Mem` and the work list at a cut**: see the module doc. -/
structure Mm (m : MachineData) (d : DataMem) (P : BitVec 64) (cap n : Nat) (mw : MemW) : Prop where
  inv : MemInv d (MOf m)
  hdr : HdrApart d (MOf m)
  eff : Eff m.dmem d (MOf m) (X0 m)
  dec : memOf d (MOf m) = mw
  ned : mw.ned = (memOf m.dmem (MOf m)).ned
  pnz : P ≠ 0
  plive : live d P = some (cap * 4)
  pmap : Mapped d P (cap * 4)
  pnw : NoWrap P (cap * 4)
  pg : Apart P (cap * 4) base size
  pold : ∀ i < cap * 4, InMem m.dmem (MOf m) (P + BitVec.ofNat 64 i) ∨ m.dmem.get? (P + BitVec.ofNat 64 i) = none
  paway : ∀ i < cap * 4, ¬InMem d (MOf m) (P + BitVec.ofNat 64 i)
  le : n ≤ cap
  c1 : 1 ≤ cap
  cB : cap ≤ 2 ^ 34
  nlc : n + lc mw ≤ 2 ^ 32 + 1

/-- The stack as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (W (cStk - 8) m).toNat = (rspOf m).toNat - (stack + 4088) ∧ (F m).toNat = (rspOf m).toNat - 112 ∧
      stack + 4088 ≤ (rspOf m).toNat ∧ (W (cStk - 8) m).toNat + (stack + 4096) ≤ 2 ^ 64 := by
  have hs := hpre.call.stk
  have h := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  have hc : cStk = 4096 := rfl
  exact ⟨by rw [h1, hc], toNat_below (by omega_only [h, hc]), by omega_only [h, hc], by omega_only [w, hc]⟩

/-- A byte of the window was data memory at the entry. -/
theorem win_some {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : Win m q) : (m.dmem.get? q).isSome := by
  obtain ⟨hk, he⟩ := inRange_eq hq
  rw [← he]
  exact hpre.call.stk.wMap _ (by unfold cStk at hk ⊢; omega)

/-- The window is not the `Mem` at the entry. -/
theorem win_notMem' {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < stack + cStk) :
    ¬InMem m.dmem (MOf m) (W (cStk - 8) m + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ => by
  have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
  have hc := hpre.call
  exact not_inRange_of_apart (apart_symm (hc.win b hb h0)) hc.stk.wNw (hc.inv.own b hb h0).2 hi hin

/-- **The window misses the `Mem` and the work list.** -/
theorem win_away {m : MachineData} (hpre : Pre m) {d : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {q : BitVec 64} (hq : Win m q) :
    ¬Near d (MOf m) q ∧ ∀ i < cap * 4, q ≠ P + BitVec.ofNat 64 i := by
  have hs := win_some hpre hq
  have hc := hpre.call
  refine ⟨fun h => ?_, fun i hi he => ?_⟩
  · rcases h with h | h | h
    · exact not_inRange_of_apart hc.hW hc.hNw hc.stk.wNw (inRange_eq h).1 (by rw [(inRange_eq h).2]; exact hq)
    · rcases hM.eff.inMem h with h | h
      · obtain ⟨b, hb, hin⟩ := h
        have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
        obtain ⟨hk, he⟩ := inRange_eq hin
        exact not_inRange_of_apart (hc.win b hb h0) (hc.inv.own b hb h0).2 hc.stk.wNw hk (by rw [he]; exact hq)
      · rw [h] at hs; exact absurd hs (by decide)
    · obtain ⟨hk, he⟩ := inRange_eq h
      exact not_inRange_of_apart (apart_symm hc.stk.wG) base_nw hc.stk.wNw hk (by rw [he]; exact hq)
  · rcases hM.pold i hi with h | h
    · rw [← he] at h
      obtain ⟨hk, he'⟩ := inRange_eq hq
      exact win_notMem' hpre hk (by rw [he']; exact h)
    · rw [← he] at h
      rw [h] at hs
      exact absurd hs (by decide)

/-- **Through writes in the window**, data memory kept. -/
theorem Mm.keepW {m : MachineData} (hpre : Pre m) {d d' : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, Y q → Win m q)
    (hk : Kept d d') : Mm m d' P cap n mw := by
  have hYN : ∀ q, Y q → ¬Near d (MOf m) q := fun q h => (win_away hpre hM (hY q h)).1
  obtain ⟨hi', eB, eD⟩ := inv_keep hM.inv hf hYN hpre.call.hNw hk
  have hl : ∀ q, live d' q = live d q := fun q => congrFun (live_congr fun i hi => hf _ fun h =>
    hYN _ h (.inr (.inr (inRange_self base_nw hi)))) q
  have hIM : ∀ q, InMem d' (MOf m) q ↔ InMem d (MOf m) q := fun q => by unfold InMem; rw [eB]
  exact ⟨hi', fun b hb => by rw [eB] at hb; exact hM.hdr b hb,
    hM.eff.trans (eff_keep hM.inv hf hYN (fun q h => .inl (hY q h)) hpre.call.hNw hk), by rw [eD]; exact hM.dec,
    hM.ned, hM.pnz, by rw [hl]; exact hM.plive, hM.pmap.of_kept hk, hM.pnw, hM.pg, hM.pold,
    fun i hi h => hM.paway i hi ((hIM _).mp h), hM.le, hM.c1, hM.cB, hM.nlc⟩

end

end X86.Pilot.Put
