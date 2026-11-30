module

public import X86.Pilot.PutKit
public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.LogBelowEntry

/-!
# `Mem` callees called from a function with a frame of its own

`MemAt n m M`: `ExecScalarsMemSpec.MemCallAt` with `n` bytes of stack below RSP (`MemCallAt` is `n = cStk - 8`,
`MemAt.toCall`), its window `WinN n m`. `MemAt.sub`: the same facts for a callee at RSP `k` bytes lower, the `Mem` an
effect from the entry. `memEff_trans`: effects compose. `MemAt.walk`: an effect through writes in the window.
`MemAt.keep`: a window byte outside a callee's writes is kept.
-/

namespace X86.Pilot.PBits

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.Put

@[expose] public section

variable [AllocModel]

/-- What a function calling `Mem` callees may assume at its entry with the `Mem` at `M` and `n` bytes of stack below
RSP: `MemCallAt`'s facts over that window. -/
structure MemAt (n : Nat) (m : MachineData) (M : BitVec 64) : Prop where
  stk : Stk n m
  inv : MemInv m.dmem M
  hMap : Mapped m.dmem M 144
  hNw : NoWrap M 144
  hW : Apart M 144 (W n m) (stack + n + 8)
  hG : Apart M 144 base size
  win : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Apart b.1 b.2 (W n m) (stack + n + 8)
  hdr : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Apart b.1 b.2 M 144
  al : (rspOf m).toNat % 16 = 8

/-- The window: the stack below RSP and the return address. -/
def WinN (n : Nat) (m : MachineData) (q : BitVec 64) : Prop := InRange (W n m) (stack + n + 8) q

theorem cstk8 : stack + (cStk - 8) + 8 = stack + cStk := by unfold cStk; omega

theorem MemAt.toCall {m : MachineData} {M : BitVec 64} (h : MemAt (cStk - 8) m M) : MemCallAt m M :=
  ⟨h.stk, h.inv, h.hMap, h.hNw, by rw [← cstk8]; exact h.hW, h.hG, by rw [← cstk8]; exact h.win, h.hdr, h.al⟩

theorem MemAt.ofCall {m : MachineData} {M : BitVec 64} (h : MemCallAt m M) : MemAt (cStk - 8) m M :=
  ⟨h.stk, h.inv, h.hMap, h.hNw, by rw [cstk8]; exact h.hW, h.hG, by rw [cstk8]; exact h.win, h.hdr, h.al⟩

theorem winN_call (m : MachineData) : WinN (cStk - 8) m = Win m := by
  funext q; unfold WinN Win; rw [cstk8]

theorem effOf {d d' : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} {mw : MemW}
    (he : MemEff d d' M X mw) : Eff d d' M X := ⟨he.same, he.new, he.live, he.kept⟩

/-- **Effects compose.** -/
theorem memEff_trans {d0 d1 d2 : DataMem} {M : BitVec 64} {X Y : BitVec 64 → Prop} {mw1 mw2 : MemW}
    (h1 : MemEff d0 d1 M X mw1) (h2 : MemEff d1 d2 M Y mw2) (hY : ∀ q, Y q → X q) : MemEff d0 d2 M X mw2 := by
  have h := ((effOf h1).trans ((effOf h2).monoX hY)).mem h2.inv (X' := X) fun q h => .inr (.inr (.inl h))
  rw [h2.dec] at h
  exact h

section
variable {n : Nat} {m : MachineData} {M : BitVec 64} (h : MemAt n m M)
include h

theorem MemAt.notMem {i : Nat} (hi : i < stack + n + 8) : ¬InMem m.dmem M (W n m + BitVec.ofNat 64 i) :=
  fun ⟨b, hb, hin⟩ => by
    have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
    exact not_inRange_of_apart (apart_symm (h.win b hb h0)) h.stk.wNw (h.inv.own b hb h0).2 hi hin

theorem MemAt.notMemQ {q : BitVec 64} (hq : WinN n m q) : ¬InMem m.dmem M q := by
  obtain ⟨hk, he⟩ := inRange_eq hq
  rw [← he]
  exact h.notMem hk

theorem MemAt.winSome {q : BitVec 64} (hq : WinN n m q) : (m.dmem.get? q).isSome := by
  obtain ⟨hk, he⟩ := inRange_eq hq
  rw [← he]
  exact h.stk.wMap _ hk

theorem MemAt.hdrNotMem {i : Nat} (hi : i < 144) : ¬InMem m.dmem M (M + BitVec.ofNat 64 i) :=
  fun ⟨b, hb, hin⟩ => by
    have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
    exact not_inRange_of_apart (apart_symm (h.hdr b hb h0)) h.hNw (h.inv.own b hb h0).2 hi hin

/-- **The window misses the `Mem`** at any effect from the entry. -/
theorem MemAt.winNear {d : DataMem} {X : BitVec 64 → Prop} (he : Eff m.dmem d M X) {q : BitVec 64}
    (hq : WinN n m q) : ¬Near d M q := by
  have hs := h.winSome hq
  intro h'
  rcases h' with h' | h' | h'
  · exact not_inRange_of_apart h.hW h.hNw h.stk.wNw (inRange_eq h').1 (by rw [(inRange_eq h').2]; exact hq)
  · rcases he.inMem h' with h' | h'
    · exact h.notMemQ hq h'
    · rw [h'] at hs; exact absurd hs (by decide)
  · obtain ⟨hk, he'⟩ := inRange_eq h'
    exact not_inRange_of_apart (apart_symm h.stk.wG) base_nw h.stk.wNw hk (by rw [he']; exact hq)

theorem MemAt.winMap {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem M)) : Mapped d (W n m) (stack + n + 8) :=
  fun i hi => hk _ (h.notMem hi) (h.stk.wMap i hi)

theorem MemAt.hdrMap {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem M)) : Mapped d M 144 :=
  fun i hi => hk _ (h.hdrNotMem hi) (h.hMap i hi)

/-- No effect yet. -/
theorem MemAt.refl {X : BitVec 64 → Prop} : MemEff m.dmem m.dmem M X (memOf m.dmem M) :=
  ⟨rfl, h.inv, fun _ _ => rfl, fun _ hb _ hi' => .inl (inMem_of h.inv hb hi'), fun _ _ _ hq _ _ => hq,
    fun _ _ hs => hs⟩

/-- **An effect through writes in the window**, data memory kept. -/
theorem MemAt.walk {d d' : DataMem} {mw : MemW} (he : MemEff m.dmem d M (WinN n m) mw) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → WinN n m q) (hk : Kept d d') :
    MemEff m.dmem d' M (WinN n m) mw := by
  have hYN : ∀ q, Y q → ¬Near d M q := fun q hq => h.winNear (effOf he) (hY q hq)
  obtain ⟨hi', -, eD⟩ := inv_keep he.inv hf hYN h.hNw hk
  have h2 := ((effOf he).trans (eff_keep he.inv hf hYN hY h.hNw hk)).mem hi' (X' := WinN n m)
    fun q h => .inr (.inr (.inl h))
  rwa [eD, he.dec] at h2

/-- **A window byte outside a callee's writes `Y`** is kept by the callee. -/
theorem MemAt.keep {d1 d2 : DataMem} {X Y : BitVec 64 → Prop} {mw1 mw2 : MemW} (he1 : MemEff m.dmem d1 M X mw1)
    (he2 : MemEff d1 d2 M Y mw2) {q : BitVec 64} (hq : WinN n m q) (hY : ¬Y q) : d2.get? q = d1.get? q := by
  have hN := h.winNear (effOf he1) hq
  refine he2.same q fun h' => ?_
  rcases h' with h' | h' | h' | h' | h'
  · exact hN (.inl h')
  · exact hN (.inr (.inl h'))
  · exact hY h'
  · have := he1.kept q (h.notMemQ hq) (h.winSome hq)
    rw [h'] at this
    exact absurd this (by decide)
  · exact hN (.inr (.inr h'))

/-- A callee's window at RSP `k` bytes lower lies in the entry's. -/
theorem MemAt.winSub {n' k : Nat} {d1 : MachineData} (hr : rspOf d1 = rspOf m - BitVec.ofNat 64 k) (hk : k + n' ≤ n)
    {q : BitVec 64} (hq : WinN n' d1 q) : WinN n m q := by
  have hsp := h.stk.sp
  have hwn := h.stk.wNw
  unfold NoWrap at hwn
  have e0 : (W n m).toNat = (rspOf m).toNat - (stack + n) := toNat_below hsp
  have e1 : (rspOf d1).toNat = (rspOf m).toNat - k := by rw [hr]; exact toNat_below (by omega)
  have e2 : (W n' d1).toNat = (rspOf m).toNat - k - (stack + n') := by
    unfold W; rw [toNat_below (by rw [e1]; omega), e1]
  have nw : NoWrap (W n' d1) (stack + n' + 8) := by unfold NoWrap; rw [e0] at hwn; rw [e2]; omega
  unfold WinN at hq ⊢
  rw [X86.Sym.inRange_iff hwn]
  rw [X86.Sym.inRange_iff nw] at hq
  omega

/-- **A callee's entry facts** at RSP `k` bytes lower (a multiple of 16), its `n'`-byte window inside the entry's,
the `Mem` an effect from the entry. -/
theorem MemAt.sub {n' k : Nat} {d1 : MachineData} {X : BitVec 64 → Prop} {mw : MemW}
    (he : MemEff m.dmem d1.dmem M X mw) (hdf : d1.df = m.df) (hr : rspOf d1 = rspOf m - BitVec.ofNat 64 k)
    (hk : k + n' ≤ n) (h16 : k % 16 = 0) : MemAt n' d1 M := by
  have hsp := h.stk.sp
  have hwn := h.stk.wNw
  unfold NoWrap at hwn
  have e0 : (W n m).toNat = (rspOf m).toNat - (stack + n) := toNat_below hsp
  have e1 : (rspOf d1).toNat = (rspOf m).toNat - k := by rw [hr]; exact toNat_below (by omega)
  have e2 : (W n' d1).toNat = (rspOf m).toNat - k - (stack + n') := by
    unfold W; rw [toNat_below (by rw [e1]; omega), e1]
  have l1 : (W n m).toNat ≤ (W n' d1).toNat := by rw [e0, e2]; omega
  have l2 : (W n' d1).toNat + (stack + n' + 8) ≤ (W n m).toNat + (stack + n + 8) := by rw [e0, e2]; omega
  have nw : NoWrap (W n' d1) (stack + n' + 8) := by unfold NoWrap; omega
  have mp : Mapped m.dmem (W n' d1) (stack + n' + 8) := mapped_sub h.stk.wMap h.stk.wNw l1 l2
  have sin : ∀ q, InRange (W n' d1) (stack + n' + 8) q → WinN n m q := fun q hq => by
    unfold WinN
    rw [X86.Sym.inRange_iff hwn]
    rw [X86.Sym.inRange_iff nw] at hq
    omega
  refine ⟨⟨by rw [e1]; omega, mapped_sub (h.winMap he.kept) h.stk.wNw l1 l2, nw,
      apart_symm (LogBelow.apart_in (apart_symm h.stk.wG) l1 l2), by rw [hdf]; exact h.stk.df⟩, he.inv,
    h.hdrMap he.kept, h.hNw, LogBelow.apart_in h.hW l1 l2, h.hG, fun b hb h0 => ?_, fun b hb h0 => ?_, ?_⟩
  · exact frold_apart (he.new b hb) (he.inv.own b hb h0).2 (Nat.pos_of_ne_zero h0) (by omega) mp nw
      fun q hq hin => h.notMemQ (sin q hin) hq
  · refine frold_apart (he.new b hb) (he.inv.own b hb h0).2 (Nat.pos_of_ne_zero h0) (by decide) h.hMap h.hNw
      fun q hq hin => ?_
    obtain ⟨hk', he'⟩ := inRange_eq hin
    exact h.hdrNotMem hk' (by rw [he']; exact hq)
  · rw [e1]
    have := h.al
    omega

end

end

end X86.Pilot.PBits
