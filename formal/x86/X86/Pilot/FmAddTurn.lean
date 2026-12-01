module

public import X86.Pilot.FmAddTurnPre

/-!
# `leaf::Formula::add`: `Sum`'s turn

`turnStep`: `TurnOk`. `wL` calls `add` on element `j` (the contract at a smaller depth, `pre_elem`); back at 175, `Mid`
against the entry through the callee's (`mid_trans`), and `wC` reaches the next head or returns after the last element.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

theorem sub32 {x : Nat} (h : 1 ≤ x) (hx : 32 * x < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BitVec.ofNat 64 (32 * x)) =
      BitVec.ofNat 64 (32 * (x - 1)) := by
  have e : (BitVec.ofNat 64 18446744073709551584).toNat = 18446744073709551584 := rfl
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show 18446744073709551584 + 32 * x = 32 * (x - 1) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem ofNat_eq0 {a : Nat} (h : a < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 0 ↔ a = 0 := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    simpa using this
  · intro e; rw [e]

variable [XHostV] [AllocModel]

/-- The caller's frame from 8 on, kept by the recursive call. -/
theorem frame_call {m m1 : MachineData} (hpre : Pre m) (hs : Sub m m1) {n : Nat} {ts ts' : List (Tm × V)}
    {kv kv' : V} {d2 : DataMem} (hM : Mid m m1.dmem n ts kv) (hM1 : Mid m1 d2 0 ts' kv') {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 8 ≤ 224) : word d2 (B m + BitVec.ofNat 64 o) = word m1.dmem (B m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  obtain ⟨s1, s2, s3⟩ := sub_geo hpre hs
  have hbm := frame_mapped hpre hM
  have hwG := hpre.stk.wG
  have hvW := hpre.vW
  have hkW := hpre.kW
  have hbN := base_nw (self := ‹AllocModel›)
  have hvN := hpre.vN
  have hkN := hpre.kN
  unfold Apart at hwG hvW hkW
  unfold NoWrap at hbN hvN hkN
  refine hM1.fr.word fun i hi h => ?_
  rw [← add_ofNat_add] at h
  rcases h with h | h
  · unfold Wr at h
    rw [hs.v, hs.k] at h
    rcases h with h | h | h | h | h
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · unfold ptrM blkM blkAt at h
      rw [hs.v] at h
      split at h
      · simp only [InRange, Nat.not_lt_zero] at h
      · next hc =>
        have hb := hM.bW hc
        have o4 := (hM.vec.own hc).2.2.2.1
        unfold Apart at hb
        unfold NoWrap at o4
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · have := hbm (o + i) (by omega)
    rw [h] at this
    exact absurd this (by decide)

end

end X86.Pilot.FmAdd
