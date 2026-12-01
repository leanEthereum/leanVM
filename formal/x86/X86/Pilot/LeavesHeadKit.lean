module

public import X86.Pilot.LeavesEntry
public import X86.Pilot.LeavesVec
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: the term head's kit

What the three walks from the term head share: the accumulators as the environment's variables (`match_withAcc`), the
term's, its column's header's and words' addresses (`termA_eval`, `colI_eval`, `datI_eval`), the branch conditions'
values (`cT0`, `cT1`, `cI`, `cJ`, `cN7`, `cN8`, `cZ`, `cL`), the spill (`spill_of`), the frame's constants as loads
(`HeadVals`).
-/

namespace X86.Pilot.LeavesHeadKit

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec

@[expose] public section

theorem match_withAcc [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (h : ∀ r < 8, d.zmms.get512 (ymms.getD r .mm0) = (vz r).eval env) : Match env (withAcc S) d := by
  have : ∀ n ≤ 8, Match env ((List.range n).foldl (fun S r => S.setVReg (ymms.getD r .mm0) (some (vz r))) S) d := by
    intro n hn
    induction n with
    | zero => exact hm
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (ih (by omega)).withVReg _ (h n (by omega))
  exact this 8 (Nat.le_refl _)

theorem mul40 (t : Nat) : BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 t)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (40 * t)
        := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

theorem shl4 (c : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  congr 1
  omega

/-- The 64-bit literal `2^64 - 9`. -/
theorem m9 : (BitVec.ofNat 64 18446744073709551607).toNat = 2 ^ 64 - 9 := rfl

section
variable [Labels] {E : Env}

theorem cT0 {v : BitVec 64} (h0 : (Sym.load 1 0 8).eval E = v) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval E = decide (v.toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval E) ((Sym.load 1 0 8).eval E))
    (BitVec.ofNat 64 0) = _
  rw [h0]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases hv : v.toNat = 0
  · have : v = 0#64 := BitVec.eq_of_toNat_eq (by simp [hv])
    subst this
    simp
  · have : v ≠ 0#64 := fun h => hv (by simp [h])
    simp [this, hv]

theorem cT1 {v : BitVec 64} (h0 : (Sym.load 1 0 8).eval E = v) (hk : v.toNat < 3) :
    (SBool.not (SBool.cmp .eq .W32 (.load 1 0 8) (.lit 1))).eval E = !decide (v.toNat = 1) := by
  show (!CmpOp.apply .eq .W32 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 1)) = _
  rw [h0]
  congr 1
  simp only [CmpOp.apply, low]
  rcases (by omega : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2) with h | h | h
  all_goals rw [show v = BitVec.ofNat 64 v.toNat by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], h]
  all_goals decide

theorem cUlt {x y : Sym} {a b : Nat} (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (SBool.not (SBool.cmp .ult .W64 x y)).eval E = !decide (a < b) := by
  show (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E)) = _
  rw [hx, hy]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem cN7 {n : Nat} (h : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 (.load 0 176 8) (.lit 7)) (.cmp .eq .W64 (.load 0 176 8) (.lit 7))).eval E =
      decide (n ≤ 7) := by
  show (CmpOp.apply .ult .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 7) ||
    CmpOp.apply .eq .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 7)) = _
  rw [h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [bv_beq_ofNat hn]
  rcases h : decide (n ≤ 7) with _ | _ <;> simp_all <;> omega

theorem cN8 {n : Nat} (h : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.load 0 176 8) (.lit 8)).eval E = decide (n < 8) := by
  show CmpOp.apply .ult .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 8) = _
  rw [h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rfl

theorem cZ {z : BitVec 64} (h : (Sym.load 0 144 8).eval E = z) :
    (SBool.and (.not (.cmp .ult .W64 (.load 0 144 8) (.lit 18446744073709551607)))
      (.not (.cmp .eq .W64 (.load 0 144 8) (.lit 18446744073709551607)))).eval E = decide (2 ^ 64 - 9 < z.toNat) := by
  show (!CmpOp.apply .ult .W64 ((Sym.load 0 144 8).eval E) (BitVec.ofNat 64 18446744073709551607) &&
    !CmpOp.apply .eq .W64 ((Sym.load 0 144 8).eval E) (BitVec.ofNat 64 18446744073709551607)) = _
  rw [h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, m9]
  rw [show (z == BitVec.ofNat 64 18446744073709551607) = (BitVec.ofNat 64 18446744073709551607 == z) from
    Bool.beq_comm, bv_beq_ofNat (by decide)]
  have := z.isLt
  rcases h : decide (2 ^ 64 - 9 < z.toNat) with _ | _ <;> simp_all <;> omega

theorem cL {a : Nat} {len : BitVec 64} (h160 : (Sym.load 0 160 8).eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (hl : (Sym.load 2 8 8).eval E = len) :
    (SBool.and (.not (.cmp .ult .W64 (.load 0 160 8) (.load 2 8 8)))
      (.not (.cmp .eq .W64 (.load 0 160 8) (.load 2 8 8)))).eval E = decide (len.toNat < a) := by
  show (!CmpOp.apply .ult .W64 ((Sym.load 0 160 8).eval E) ((Sym.load 2 8 8).eval E) &&
    !CmpOp.apply .eq .W64 ((Sym.load 0 160 8).eval E) ((Sym.load 2 8 8).eval E)) = _
  rw [h160, hl]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  rw [bv_beq_ofNat ha]
  rcases h : decide (len.toNat < a) with _ | _ <;> simp_all <;> omega

end

/-- The spill as the head writes it: word `w` the variable of accumulator `7 - w / 4`'s lane `w % 4`. -/
def spillS (S : SState) : Bool :=
  (List.range 32).all fun w => loadSym S.mem 0 (736 + 8 * w) 8 == .var (4 * (7 - w / 4) + w % 4)

/-- The broadcast weight as written at the mul's call, from `a` and `b`. -/
def splatS (S : SState) (a b : Sym) : Bool :=
  (List.range 16).all fun j => loadSym S.mem 0 (544 + 8 * j) 8 == spW a b (j % 4)

variable [XHostV]

theorem accV_spill (m : MachineData) (t : Nat) {w : Nat} (hw : w < 32) :
    accV m t (4 * (7 - w / 4) + w % 4) = accW m t w := by
  unfold accV
  rw [show (4 * (7 - w / 4) + w % 4) / 4 = 7 - w / 4 by omega, show (4 * (7 - w / 4) + w % 4) % 4 = w % 4 by omega,
    show 4 * (7 - (7 - w / 4)) + w % 4 = w by omega]

/-- The spill a head walk writes, over the term head's environment. -/
theorem spill_of {m : MachineData} {t : Nat} {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R (accV m t) ret) S st'.data)
    (hwf : (Env.ofMachine d R (accV m t) ret).WF) (hr : R[0]? = some (FB m, 1024)) (hrg : S.regions[0]? = some 1024)
    (hs : spillS S = true) : Spill m t st'.data.dmem := by
  intro w hw
  unfold fwd
  rw [hm.word hwf (r := 0) (o := 736 + 8 * w) (sz := 1024) hrg hr (by omega),
    beq_iff_eq.mp (List.all_eq_true.mp hs w (List.mem_range.mpr hw))]
  exact accV_spill m t hw

/-- The broadcast weight at the mul's call. -/
theorem bc_of {m : MachineData} {t : Nat} {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF)
    (hr : E.regions[0]? = some (FB m, 1024)) (hrg : S.regions[0]? = some 1024) {a b : Sym}
    (hs : splatS S a b = true) (ha : a.eval E = wT m t 0) (hb : b.eval E = wT m t 1) :
    ∀ j < 16, fwd m d.dmem (544 + 8 * j) = wT m t (j % 2) := by
  intro j hj
  unfold fwd
  rw [hm.word hwf (r := 0) (o := 544 + 8 * j) (sz := 1024) hrg hr (by omega),
    beq_iff_eq.mp (List.all_eq_true.mp hs j (List.mem_range.mpr hj)), spW_eval _ _ _ (Nat.mod_lt _ (by decide))]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h' : j % 4 % 2 = 0 := by omega
    simp only [h', h, ↓reduceIte, ha]
  · have h' : ¬ j % 4 % 2 = 0 := by omega
    simp only [h', h, ↓reduceIte, hb]

/-- The factors from YMM0 and YMM1 as lanes. -/
theorem fac_of {d : MachineData} {E : Env} {a0 a1 a2 a3 b0 b1 b2 b3 : Sym}
    (h0 : d.zmms.get512 .mm0 = (VSym.lanes4 a0 a1 a2 a3).eval E) (h1 : d.zmms.get512 .mm1 =
        (VSym.lanes4 b0 b1 b2 b3).eval E)
    {e : Nat} (he : e < 8) :
    MulBaseUnreduced.factor d e = ([a0, a1, a2, a3, b0, b1, b2, b3].getD e (.lit 0)).eval E := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 0) 64 = _
    rw [h0]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 1) 64 = _
    rw [h0]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 2) 64 = _
    rw [h0]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 3) 64 = _
    rw [h0]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 0) 64 = _
    rw [h1]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 1) 64 = _
    rw [h1]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 2) 64 = _
    rw [h1]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 3) 64 = _
    rw [h1]; exact X86.Pilot.VecLanes.lanes4_lane E _ _ _ _ (by decide)

/-- The frame's constants and the term's words as an environment's loads (region 0 the frame, 1 the term). -/
structure HV (m : MachineData) (t : Nat) (E : Env) : Prop where
  c144 : (Sym.load 0 144 8).eval E = zW m
  c152 : (Sym.load 0 152 8).eval E = BitVec.ofNat 64 (colsN m)
  c160 : (Sym.load 0 160 8).eval E = BinOp.apply .add .W64 (BitVec.ofNat 64 8) (zW m)
  c168 : (Sym.load 0 168 8).eval E = BitVec.ofNat 64 (termsN m)
  c176 : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 (nN m)
  c184 : (Sym.load 0 184 8).eval E = colsP m
  c232 : (Sym.load 0 232 8).eval E = termsP m
  t0 : (Sym.load 1 0 8).eval E = tw m t 0
  t8 : (Sym.load 1 8 8).eval E = BitVec.ofNat 64 (tI m t)
  t16 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 (tJ m t)
  t24 : (Sym.load 1 24 8).eval E = tw m t 24
  t32 : (Sym.load 1 32 8).eval E = tw m t 32

theorem hv_of {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hB : Base m st)
    (hz : zN m < rowsN m) (hT : TermOk m t) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (h0 : R[0]? = some (FB m, 1024)) (h1 : R[1]? = some (tA m t, 40)) :
    HV m t (Env.ofMachine st.data R vars ret) := by
  obtain ⟨hmF, hnF⟩ := mapFB hpre hB.cf.kept
  have hf : ∀ o v, (o, v) ∈ cws m → (Sym.load 0 o 8).eval (Env.ofMachine st.data R vars ret) = v := fun o v h => by
    have ho : o + 8 ≤ 1024 := by
      simp only [cws, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      omega
    exact (loadF h0 hmF ho).trans (cst_at hB h)
  have ht : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval (Env.ofMachine st.data R vars ret) = tw m t o := fun o ho =>
    loadIn hpre hB.fr hB.cf.kept h1 hT.tMap hT.tNw hT.tT ho
  refine ⟨hf _ _ (by simp [cws]), (hf _ _ (by simp [cws])).trans (toN _), hf _ _ (by simp [cws]),
    (hf _ _ (by simp [cws])).trans (toN _), (hf 176 (BinOp.apply .sub .W64 (sw m 40) (zW m)) (by simp [cws])).trans ?_,
    hf _ _ (by simp [cws]),
    hf _ _ (by simp [cws]), ht 0 (by decide), (ht 8 (by decide)).trans (toN _), (ht 16 (by decide)).trans (toN _),
    ht 24 (by decide), ht 32 (by decide)⟩
  rw [toN (zW m), subW _ (by unfold zN at hz; unfold rowsN at hz; omega)]
  rfl

end

end X86.Pilot.LeavesHeadKit
