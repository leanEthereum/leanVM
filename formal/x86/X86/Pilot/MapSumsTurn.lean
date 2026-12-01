module

public import X86.Pilot.MapSumsDefs

/-!
# `kernels::map_sums`: a turn of the inner loop

At the head of quarter `o`, turn `i` (`PI`): the walk's two bounds checks trap only past the runs the precondition
keeps inside the words (`trapA`, `trapB`); each accumulator becomes the sum over one more map (`accV_bit`, from
`acc_form` and `accForm_model`); the turn goes on at the head (`turn`), the last one to `h3`.
-/

namespace X86.Pilot.MapSums

open X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

/-! ## The leaves of a turn -/

def cA : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 256) (.bin .shl .W64 (.var 18) (.lit 7)))
  (.bin .add .W64 (.var 22) (.lit 128))
def cB : SBool := .cmp .ult .W64 (.bin .sub .W64 (.var 20) (.var 8)) (.lit 8)
def cC : SBool := .not (.cmp .eq .W64 (.bin .shl .W64 (.var 4) (.lit 7)) (.bin .add .W64 (.var 22) (.lit 128)))

/-- A turn's leaves: two traps, the next turn, the last turn's exit. -/
def lvI (S0 S1 S2 S3 : SState) (s3 : Stop) : List Leaf :=
  [⟨[(cA, true)], S0, .stuck 115⟩, ⟨[(cB, true), (cA, false)], S1, .stuck 115⟩,
    ⟨[(cC, true), (cB, false), (cA, false)], S2, .at 46⟩, ⟨[(cC, false), (cB, false), (cA, false)], S3, s3⟩]

theorem wI0' : run code jumps [22, 46] 46 (cI 0).S = some (lvI wI0.S0 wI0.S1 wI0.S2 wI0.S3 (.at 46)) := wI0
theorem wI1' : run code jumps [22, 46] 46 (cI 1).S = some (lvI wI1.S0 wI1.S1 wI1.S2 wI1.S3 (.at 46)) := wI1
theorem wI2' : run code jumps [22, 46] 46 (cI 2).S = some (lvI wI2.S0 wI2.S1 wI2.S2 wI2.S3 (.at 46)) := wI2
theorem wI3' : run code jumps [22, 46] 46 (cI 3).S = some (lvI wI3.S0 wI3.S1 wI3.S2 wI3.S3
    (.call "_RNvNtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x8615transpose_bytes" 96)) := wI3

theorem acc_form_at {f h p : Nat} (hf : f < 4) (hh : h < 2) (hp : p < 256) :
    vecBitG 12 (accV f h) p = some (accForm 3 (8 * f) 2 (32 * h) (accReg f h) p) := by
  have := acc_form
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this f hf h hh p hp

theorem vregsOk_at {S : SState} (hv : vregsOk S = true) {f h : Nat} (hf : f < 4) (hh : h < 2) :
    S.vreg (accReg f h) = some (accV f h) := by
  simp only [vregsOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hv
  exact hv f hf h hh

/-! ## Numbers -/

/-- The precondition's sizes as numbers. -/
structure Nums (m : MachineData) : Prop where
  F : (Fb m).toNat + 6480 ≤ 2 ^ 64
  M : (mapsA m).toNat + 128 * nOf m ≤ 2 ^ 64
  W : (wordsA m).toNat + 8 * lenOf m ≤ 2 ^ 64
  O : (outA m).toNat + 1024 ≤ 2 ^ 64
  MF : (mapsA m).toNat + 128 * nOf m ≤ (Fb m).toNat ∨ (Fb m).toNat + 6480 ≤ (mapsA m).toNat
  WF : (wordsA m).toNat + 8 * lenOf m ≤ (Fb m).toNat ∨ (Fb m).toNat + 6480 ≤ (wordsA m).toNat
  OF : (outA m).toNat + 1024 ≤ (Fb m).toNat ∨ (Fb m).toNat + 6480 ≤ (outA m).toNat
  MW : (mapsA m).toNat + 128 * nOf m ≤ (wordsA m).toNat ∨ (wordsA m).toNat + 8 * lenOf m ≤ (mapsA m).toNat
  MO : (mapsA m).toNat + 128 * nOf m ≤ (outA m).toNat ∨ (outA m).toNat + 1024 ≤ (mapsA m).toNat
  WO : (wordsA m).toNat + 8 * lenOf m ≤ (outA m).toNat ∨ (outA m).toNat + 1024 ≤ (wordsA m).toNat
  s0 : 0 < sOf m
  s32 : sOf m < 2 ^ 32
  l32 : lenOf m < 2 ^ 32

theorem Pre.nums [XHostV] {m : MachineData} (h : Pre m) : Nums m :=
  ⟨h.fNw, h.mNw, h.wNw, h.oNw, h.mF, h.wF, h.oF, h.mW, h.mO, h.wO, h.sPos, h.s32, h.l32⟩

/-- A run inside the words. -/
theorem run_in [XHostV] {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < nOf m) : sOf m * i + 8 ≤ lenOf m := by
  have h := hpre.inb (by omega)
  have : sOf m * i ≤ sOf m * (nOf m - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- An address of the maps or the words is not in the frame or the output. -/
theorem notXM {m : MachineData} (hn : Nums m) {a : BitVec 64}
    (ha : (mapsA m).toNat ≤ a.toNat ∧ a.toNat < (mapsA m).toNat + 128 * nOf m ∨
      (wordsA m).toNat ≤ a.toNat ∧ a.toNat < (wordsA m).toNat + 8 * lenOf m) (g : Nat → BitVec 64) : ¬XM m g a := by
  have := hn.F
  have := hn.O
  rintro (h | h)
  · rw [inRange_iff (by omega)] at h
    rcases ha with ha | ha
    · rcases hn.MF with h' | h' <;> omega
    · rcases hn.WF with h' | h' <;> omega
  · rw [inRange_iff (by omega)] at h
    rcases ha with ha | ha
    · rcases hn.MO with h' | h' <;> omega
    · rcases hn.WO with h' | h' <;> omega

theorem toN {x : BitVec 64} {a : Nat} (h : x.toNat + a < 2 ^ 64) : (x + BitVec.ofNat 64 a).toNat = x.toNat + a :=
  toNat_add_ofNat _ _ h

section
variable [XHostV] {k : Nat} {m : MachineData}

/-! ## The accumulators -/

/-- **An accumulator after a turn** is the sum over one more map. -/
theorem accV_bit (hpre : Pre m) {o : Nat} (ho : o < 4) {g : Nat → BitVec 64} {d : MachineData} (hP : PI m o g d)
    (hfr : SameOutside m.dmem d.dmem (XM m g)) {ret : BitVec 64} {f h p : Nat} (hf : f < 4) (hh : h < 2)
    (hp : p < 256) :
    ((accV f h).eval ((cI o).env g d ret)).getLsbD p =
      sumBit m (iOf g + 1) (4 * o + f) (32 * h + p / 8) (p % 8) := by
  have hn := hpre.nums
  have hrun := run_in hpre hP.lt
  have h1 := hn.M
  have h2 := hn.W
  have hlt := hP.lt
  have hM : 128 * iOf g + 128 ≤ 128 * nOf m := by omega
  have h8 : 8 * (sOf m * iOf g) + 64 ≤ 8 * lenOf m := by omega
  rw [vecBitG_ok _ (acc_form_at hf hh hp)]
  have hb3 : ((cI o).env g d ret).base 3 = g 25 := rfl
  have hb2 : ((cI o).env g d ret).base 2 = g 24 := rfl
  rw [accForm_model hp (i := iOf g) (r := 4 * o + f) (fun j hj => ?_) ?_ (hpre.mMap.shift (by omega))]
  · show (affBit _ _ _ ^^ (d.zmms.get512 (accReg f h)).getLsbD p) = _
    rw [hP.acc f hf h hh p hp, sumBit_succ, Bool.xor_comm]
  · show memByte d.dmem (((cI o).env g d ret).base 2 + _) = _
    rw [hb2, hP.b2, addr_add, srcB]
    have e : 8 * sOf m * iOf g = 8 * (sOf m * iOf g) := by rw [Nat.mul_assoc]
    rw [e]
    refine memByte_same hfr (notXM hn (.inr ?_) g)
    rw [toN (by omega)]
    omega
  · show memByte d.dmem (((cI o).env g d ret).base 3 + _) = _
    rw [hb3, hP.b3, addr_add, addr_add]
    have e : 128 * iOf g + 32 * o + (8 * f + j) = 128 * iOf g + 8 * (4 * o + f) + j := by omega
    rw [e]
    refine memByte_same hfr (notXM hn (.inl ?_) g)
    rw [toN (by omega)]
    omega
end


/-! ## The conditions -/

section
variable [XHostV] {m : MachineData} {o : Nat} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}

omit [XHostV] in
theorem g8 (hfx : @Fixed m 6472 g) : (g 8).toNat = sOf m := by
  rw [show g 8 = m.regs.get64 .r8 from hfx.regs .r8]
  rfl

omit [XHostV] in
theorem g4 (hfx : @Fixed m 6472 g) : (g 4).toNat = nOf m := by
  rw [show g 4 = m.regs.get64 .rsi from hfx.regs .rsi]
  rfl

omit [XHostV] in
theorem iOf_lt (hP : PI m o g d) : 128 * iOf g + 128 ≤ 128 * nOf m := by
  have := hP.lt
  omega

/-- The first bounds check passes. -/
theorem cA_false (hpre : Pre m) (hP : PI m o g d) : cA.eval ((cI o).env g d ret) = false := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 256) (BinOp.apply .shl .W64 (g 18)
    (BitVec.ofNat 64 7))) (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 128)) = false
  simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  rw [add_toNat, add_toNat, shl7_toNat, hP.q, hP.r8] at this
  have hn := hpre.nums
  have hrun := run_in hpre hP.lt
  have h1 := hn.M
  have hlt := hP.lt
  have hdm := Nat.div_add_mod (lenOf m) (sOf m)
  have hmd := Nat.mod_lt (lenOf m) hn.s0
  have hql : lenOf m / sOf m ≤ lenOf m := Nat.div_le_self _ _
  have l32 := hn.l32
  generalize lenOf m / sOf m = q at *
  generalize iOf g = i at *
  simp only [BitVec.toNat_ofNat] at this
  have hi : i = q + 1 := by omega
  subst hi
  rw [Nat.mul_succ] at hrun
  omega

/-- The second bounds check passes. -/
theorem cB_false (hpre : Pre m) (hfx : @Fixed m 6472 g) (hP : PI m o g d) :
    cB.eval ((cI o).env g d ret) = false := by
  show CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 20) (g 8)) (BitVec.ofNat 64 8) = false
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
  rw [sub_toNat, g8 hfx, hP.rdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits, Nat.reducePow, Nat.reduceMod]
  have hn := hpre.nums
  have hrun := run_in hpre hP.lt
  have := hn.s32
  have := hn.l32
  generalize sOf m * iOf g = si at *
  omega

/-- The exit test: the last map. -/
theorem cC_eq (hfx : @Fixed m 6472 g) (hP : PI m o g d) (hn : Nums m) {b : Bool}
    (h : cC.eval ((cI o).env g d ret) = b) : (b = false ↔ iOf g + 1 = nOf m) := by
  have e : cC.eval ((cI o).env g d ret) = !(CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (g 4) (BitVec.ofNat 64 7))
    (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 128))) := rfl
  rw [e] at h
  subst h
  simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq]
  rw [← BitVec.toNat_inj, shl7_toNat, add_toNat, g4 hfx, hP.r8, BitVec.toNat_ofNat]
  have := iOf_lt hP
  have := hn.M
  omega

end

section
variable [XHostV] {k : Nat} {m : MachineData}

/-! ## The turn's regions -/

/-- **The regions of a head**: the run's words and the quarter's matrices of turn `j`. -/
theorem fresh_head (hpre : Pre m) {o j : Nat} (ho : o < 4) (hj : j < nOf m) {g' : Nat → BitVec 64}
    (h17 : g' 17 = Fb m) (h9 : g' 9 = outA m) (h24 : g' 24 = wordsA m + BitVec.ofNat 64 (8 * (sOf m * j)))
    (h25 : g' 25 = mapsA m + BitVec.ofNat 64 (128 * j + 32 * o)) (o' : Nat) : Fresh m (cI o') g' 2 := by
  have hn := hpre.nums
  have hrun := run_in hpre hj
  have h1 := hn.M
  have h2 := hn.W
  have h3 := hn.F
  have h4 := hn.O
  have hM : 128 * j + 32 * o + 32 ≤ 128 * nOf m := by omega
  have hW : 8 * (sOf m * j) + 64 ≤ 8 * lenOf m := by omega
  have t24 : (g' 24).toNat = (wordsA m).toNat + 8 * (sOf m * j) := by rw [h24, toN (by omega)]
  have t25 : (g' 25).toNat = (mapsA m).toNat + (128 * j + 32 * o) := by rw [h25, toN (by omega)]
  intro r hr b n hb
  obtain _ | _ | _ | _ | r := r
  · omega
  · omega
  · simp only [Cut.regions_get, cI, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨h24 ▸ hpre.wMap.shift (by omega), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 => ?_⟩
    obtain _ | _ | _ | _ | r2 := r2 <;>
      simp only [Cut.regions_get, cI, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, Option.map_none, reduceCtorEq] at hb2
    · obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [h17]
      rcases hn.WF with h | h <;> omega
    · obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [h9]
      rcases hn.WO with h | h <;> omega
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rcases hn.MW with h | h <;> omega
  · simp only [Cut.regions_get, cI, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨h25 ▸ hpre.mMap.shift (by omega), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 => ?_⟩
    obtain _ | _ | _ | _ | r2 := r2 <;>
      simp only [Cut.regions_get, cI, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, Option.map_none, reduceCtorEq] at hb2
    · obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [h17]
      rcases hn.MF with h | h <;> omega
    · obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [h9]
      rcases hn.MO with h | h <;> omega
    · obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rcases hn.MW with h | h <;> omega
    · exact absurd rfl hne
  · simp [Cut.regions_get, cI] at hb

/-- The head's aliases: R9 32 past the run, RBP + R8 24 past the matrices. -/
theorem aliases_head {o : Nat} {g' : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (h23 : g' 23 = g' 24 + BitVec.ofNat 64 32) (h21 : g' 21 + g' 22 = g' 25 + BitVec.ofNat 64 24) :
    ∀ q ∈ (cI o).aliases, q.1.eval ((cI o).env g' d ret) =
      ((cI o).env g' d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [cI, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact h23
  · show BinOp.apply .add .W64 (g' 21) (g' 22) = g' 25 + BitVec.ofInt 64 24
    simp only [BinOp.apply, low_W64, ext_W64]
    exact h21

end

end

end X86.Pilot.MapSums
