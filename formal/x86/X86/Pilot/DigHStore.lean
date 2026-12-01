module

public import X86.Pilot.DigHCap

/-!
# `hints::digit_hints`: the store

At `St`: the slot after the elements (`sl`), apart from the frame and `out`; the store's writes give `DigM m (g + 1)`
(`DigM.store`); `VecRel.move` carries the vector to `out` when the header is copied there.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.PushSiteKit (elem2)
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

variable [AllocModel]

/-- **The vector at another header** with the same words, apart from the current block. -/
theorem VecRel.move {d0 d : DataMem} {v v' p0 p1 : BitVec 64} {e : Nat} (h : VecRel d0 d v e p1 0)
    (hc : word d v' = word d v) (hp : ptrAt d v' = ptrAt d v) (hl : lenAt d v' = lenAt d v)
    (hA : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) v' 24) : VecRel d0 d v' e p0 0 := by
  have hc' : capAt d v' = capAt d v := by unfold capAt; rw [hc]
  refine ⟨⟨by rw [hl, hc']; exact h.vec.le, by rw [hc']; exact h.vec.capOk, fun h0 => ?_⟩, Nat.zero_le _,
    fun i hi _ => by rw [hp]; rw [hc'] at hi; exact h.nb i hi not_in0, fun h0 => absurd rfl h0,
    fun q _ hq => ?_, fun q _ hs => h.ko q not_in0 hs⟩
  · rw [hc'] at h0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := h.vec.own h0
    exact ⟨o1, o2, o3, o4, o5, hA h0⟩
  · rcases h.lv q (fun h0 => absurd rfl h0) (by rw [← hc', ← hp]; exact hq) with h' | ⟨h1, h2 | h2⟩
    · exact .inl h'
    · exact .inr ⟨h1, .inl h2⟩
    · exact absurd h2 not_in0

variable [XHostV]

/-- The slot after the first `g` elements. -/
def sl (d : DataMem) (m : MachineData) (g : Nat) : BitVec 64 := ptrAt d (hv m) + BitVec.ofNat 64 (16 * g)

/-- The store's environment: the frame, the slot, `out`. -/
abbrev ES (m d : MachineData) (g : Nat) : Env :=
  Env.ofMachine d [(B m, 104), (sl d.dmem m g, 16), (outOf m, 24)] (fun _ => 0) 0

/-- A range of data memory at the entry is apart from the current block. -/
theorem cur_apart {m : MachineData} {g : Nat} {d : DataMem} (h : DigM m g d)
    (hc : capAt d (hv m) ≠ 0) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hM : Mapped m.dmem a n) :
    Apart (ptrAt d (hv m)) (capAt d (hv m) * 16) a n := by
  obtain ⟨-, -, -, o4, -, -⟩ := h.vr.vec.own hc
  exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) hn fun i hi hin => cur_not h (hM i hi) hin

/-- The slot's facts. -/
theorem sl_ok {m : MachineData} (hpre : Pre m) {g : Nat} {d : DataMem} (h : DigM m g d)
    (hr : g < capAt d (hv m)) :
    Mapped d (sl d m g) 16 ∧ NoWrap (sl d m g) 16 ∧ Apart (B m) 104 (sl d m g) 16 ∧
      Apart (sl d m g) 16 (outOf m) 24 ∧ (sl d m g).toNat = (ptrAt d (hv m)).toNat + 16 * g ∧
      (ptrAt d (hv m)).toNat + capAt d (hv m) * 16 ≤ 2 ^ 64 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := h.vr.vec.own hc
  have o4' := o4
  unfold NoWrap at o4'
  have hs : (sl d m g).toNat = (ptrAt d (hv m)).toNat + 16 * g := by
    unfold sl; rw [toNat_add_ofNat _ _ (by omega)]
  have hcB := cur_apart h hc (a := B m) (n := 104) (by decide)
    (mapped_sub (wMap hpre) (wNw hpre) (by omega) (by omega))
  have hcO := cur_apart h hc (a := outOf m) (n := 24) (by decide) hpre.oM
  unfold Apart at hcB hcO
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart; omega, by unfold Apart; omega, hs, o4'⟩
  have := o3 (16 * g + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

end

end X86.Pilot.DigH
