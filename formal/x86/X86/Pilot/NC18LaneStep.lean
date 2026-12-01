module

public import X86.Pilot.NC18RowOut

/-!
# `build_leaves`' pool task: a lane's head

`laneStep`: lane `j` of row `r`; past `len` its slot `ONE` (to lane `j + 1`, or for lane 7 the row out), else the
second search started (or its last step for one formula).
-/

namespace X86.Pilot.NC18LaneStep

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Cfg

@[expose] public section

variable [XHostV]

/-- The lane head's environment. -/
abbrev EL (m : MachineData) (r : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 360), (atP m, 8), (hdrP m, 24), (lenP m, 8), (rowP m r, 128)] (fun _ => 0) 0

/-- What the lane head's walks read. -/
structure LVals (m : MachineData) (r j : Nat) (E : Env) : Prop where
  nfv : E.load 2 16 8 = BitVec.ofNat 64 (nF m)
  fs : E.load 2 8 8 = fsP m
  z : (laneZ j).eval E = BitVec.ofNat 64 (8 * r + j)
  past : (pastS j).eval E = decide (lenN m ≤ 8 * r + j)
  one : oneF.eval E = decide (nF m = 1)
  zero : zeroF.eval E = decide (nF m = 0)

theorem lvals {k : Nat} {m : MachineData} (hpre : Pre m) {r j : Nat} {st : MachineState} (hL : Lane k m r j st) :
    LVals m r j (EL m r st.data) := by
  have hfx := hL.fx
  have hk := hfx.cf.kept
  have hr : r ≤ hiN m := Nat.le_of_lt hfx.lt
  have hnL := nF_lt m
  have hz8 : 8 * r + j < 2 ^ 60 := by have := hpre.hiLt; have := hL.j8; omega
  have hn : (EL m r st.data).load 2 16 8 = BitVec.ofNat 64 (nF m) := by
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), hdrW hpre hr hfx.fr (by decide)]
    exact (toN _).symm
  have hlen : (EL m r st.data).load 3 0 8 = BitVec.ofNat 64 (lenN m) := by
    rw [load_eq (r := 3) rfl (hpre.lMap.of_kept hk) (by decide), BitVec.add_zero, lenW hpre hr hfx.fr]
    exact (toN _).symm
  have hz : (laneZ j).eval (EL m r st.data) = BitVec.ofNat 64 (8 * r + j) := by
    unfold laneZ
    split
    · subst j
      exact hL.rbp
    · simp only [Sym.eval]
      rw [show (EL m r st.data).regs .rbp = _ from hL.rbp, addN, Nat.add_comm]
  have hlL : lenN m < 2 ^ 64 := (word m.dmem _).isLt
  refine ⟨hn, ?_, hz, ?_, ?_, ?_⟩
  · rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), hdrW hpre hr hfx.fr (by decide)]
    rfl
  · simp only [pastS, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hz, Sym.eval, hlen, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlL, Nat.mod_eq_of_lt (by omega : 8 * r + j < 2 ^ 64)]
    by_cases h : lenN m ≤ 8 * r + j <;> simp [h] <;> omega
  · simp only [oneF, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hn]
    by_cases h : nF m = 1
    · simp [h]
    · have : BitVec.ofNat 64 (nF m) ≠ BitVec.ofNat 64 1 := fun he => h (by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnL] at this
        exact this)
      simp [h, this]
  · simp only [zeroF, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hn, BitVec.and_self]
    by_cases h : nF m = 0
    · simp [h]
    · have : BitVec.ofNat 64 (nF m) ≠ BitVec.ofNat 64 0 := fun he => h (by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnL] at this
        exact this)
      simp [h, this]

end

end X86.Pilot.NC18LaneStep
