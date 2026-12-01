module

public import X86.Pilot.LayoutOfTurnKit2
public import X86.Pilot.LayoutOfTurnDefs
public import X86.Pilot.LayoutOfKappaCk
public import X86.Pilot.ImageFacts
public import X86.Pilot.Memcpy
public import X86.Pilot.LayoutOfTurnWalks2
public import X86.Pilot.LayoutOfTurnFI
public import X86.Pilot.LayoutOfTurnDefs3

/-!
# `cpu::layout::layout_of`: the pull loop's second entry, what it needs

A byte new since a callee's entry is a turn's coordinate byte (`yn_of_fresh`); a prefix's depth (`depthL_take`); the
second entry's walk ranges (`call_lims`); the length check of a flush (`lenL_false`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks

@[expose] public section

theorem depthL_take : ∀ (cs : List C) (n : Nat), C.depthL (cs.take n) ≤ C.depthL cs
  | [], _ => by simp [C.depthL]
  | _ :: _, 0 => by simp [C.depthL]
  | c :: cs, n + 1 => by
    simp only [List.take_succ_cons, C.depthL]
    have := depthL_take cs n
    omega

/-- The second entry's walk ranges: the return slot, the iterator, the slot store. -/
theorem call_lims : ∀ a < 16, limOk [(0, 8, 16), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)] = true ∧
    [(0, 8, 16), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)].all (fun q => q.1 != 0 ||
      decide (q.2.2 ≤ 888 + 16) || decide (944 + 16 ≤ q.2.1)) = true ∧
    odOk [(0, 8, 16), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)] = true := by decide

/-- The body's words' offsets. -/
theorem fws_fst (m : MachineData) : (fws m).map Prod.fst = [224, 128, 72, 232, 456, 464, 472, 480, 488, 496] := by
  simp [fws, List.range_succ]

theorem wordsAvoid_wsh (T : List (Nat × BitVec 64)) (r sz : Nat) (lim : List (Nat × Nat × Nat)) :
    wordsAvoid (wsh T) r sz lim = (T.map Prod.fst).all (fun o => wordsAvoid [(o + 16, 0)] r sz lim) := by
  simp [wordsAvoid, wsh, List.all_map]
  rfl

theorem call_fws : ∀ a < 16, [224, 128, 72, 232, 456, 464, 472, 480, 488, 496].all
    (fun o => wordsAvoid [(o + 16, 0)] 0 960 [(0, 8, 16), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)]) = true := by
  decide

/-- A flush of at most 16 coordinates passes the length check. -/
theorem lenL_false [Labels] {E : Env} {n : Nat} (hn : n ≤ 16) (h : E.load 1 448 8 = BitVec.ofNat 64 n) :
    lenL.eval E = false := by
  show (!(CmpOp.apply .ult .W64 (E.load 1 448 8) (BitVec.ofNat 64 17))) = false
  rw [h, ultN, lt64 (by omega), lt64 (by omega)]
  simp only [Bool.not_eq_false', decide_eq_true_eq]
  omega

variable [AllocModel]

/-- A static `C`'s byte is off the function's window. -/
theorem zr_notW [XHostV] {m : MachineData} {x : BitVec 64} (hz : Zr m x) (hnw : NoWrap (W m) (wN + 8))
    (hx : InRange (W m) wN x) : False := by
  apply hz.1
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)] at hx
  rw [inRange_iff hnw]
  omega

/-- **A byte new since a callee's entry `d1`** and data memory after it is a turn's coordinate byte, the row's and
the buffers' headers unchanged. -/
theorem yn_of_fresh [XHostV] {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d1 d2 : DataMem}
    (hfr0 : SameOutside d0 d1 (Xk m d0)) (hk1 : Kept m.dmem d1) (hrow : RowAt m t d0 d1)
    (hvv : ∀ h ∈ hs0 m, capAt d1 h ≠ 0 → Mapped d1 (ptrAt d1 h) (capAt d1 h * 24) ∧
      NoWrap (ptrAt d1 h) (capAt d1 h * 24))
    (hr : rowP m d2 = rowP m d1) (hc : rowC m d2 = rowC m d1)
    (hh : ∀ h ∈ hs0 m, capAt d2 h = capAt d1 h ∧ ptrAt d2 h = ptrAt d1 h) :
    ∀ a, d1.get? a = none → ¬InRange base size a → (d2.get? a).isSome → Yn m d0 d2 (hs0 m) a := by
  intro a ha hg hs
  refine ⟨fresh0 hpre hfr0 hk1 hg ha, hs, hg, by rw [hr, hc]; exact Coord.not_in_of_none hrow.map hrow.nw ha,
    fun h hh' hc0 => ?_⟩
  rw [(hh h hh').1] at hc0
  rw [(hh h hh').1, (hh h hh').2]
  exact Coord.not_in_of_none (hvv h hh' hc0).1 (hvv h hh' hc0).2 ha

end

end X86.Pilot.LayoutOf
