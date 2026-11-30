module

public import X86.Pilot.NewCall0SKit6
public import X86.Pilot.NewCall0SKit4
public import X86.Pilot.NewCall0SW682

/-!
# `__aggregate_with`'s witness task (`New_call`): the frame through walks and `malloc`, the children's selectors

`WZ`: a walk's writes or bytes outside the frame from offset 8 (what `malloc` may change there). Bytes, words, the
leaves, the roots and `FTm` through a change inside `WZ` (`bytes_wz`, ..., `ftm_wz`). `c682_eval`, `c1092_eval`: the
children's selectors at 693 and 1102 are a bit of the leaf index clear.
-/

namespace X86.Pilot.NewCall0SKit7

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SW682

@[expose] public section

/-- **The children's selector at 693**: bit `z - 1` of the leaf index (at 40 in the frame) clear. -/
theorem c682_eval [Labels] {E : Env} {x z : Nat} (hx : E.load 0 40 8 = BitVec.ofNat 64 x)
    (hz : E.regs .r14 = BitVec.ofNat 64 z) (h1 : 1 ≤ z) (h2 : z ≤ 10) :
    c682.eval E = decide (x / 2 ^ (z - 1) % 2 = 0) := by
  have hy : (low .W64 (UnOp.apply (.zext .W8) .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 z)
      (BitVec.ofNat 64 18446744073709551615))))).toNat % Width.W64.bits = z - 1 := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨
      z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 := by omega
    all_goals rfl
  simp only [c682, SBool.eval, CmpOp.apply, Sym.eval]
  rw [show E.load 0 40 8 = _ from hx, show E.regs .r14 = _ from hz, hy, low_W64, BitVec.getLsbD_ofNat,
    Nat.testBit_eq_decide_div_mod_eq]
  have : z - 1 < 64 := by omega
  by_cases h : x / 2 ^ (z - 1) % 2 = 0
  · simp [h, this]
  · have h' : x / 2 ^ (z - 1) % 2 = 1 := by omega
    simp [h', this]

/-- **The children's selector at 1102**: bit `z - 1` of the leaf index (R13) clear. -/
theorem c1092_eval [Labels] {E : Env} {x z : Nat} (hx : E.regs .r13 = BitVec.ofNat 64 x)
    (hz : E.regs .r12 = BitVec.ofNat 64 z) (h14 : E.regs .r14 = 1) (h1 : 1 ≤ z) (h2 : z ≤ 10) (hx' : x < 2 ^ 32) :
    c1092.eval E = decide (x / 2 ^ (z - 1) % 2 = 0) := by
  have hy : BinOp.apply .shl .W64 (1 : BitVec 64) (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 z)
      (BitVec.ofNat 64 18446744073709551615))) = BitVec.ofNat 64 (2 ^ (z - 1)) := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨
      z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 := by omega
    all_goals rfl
  simp only [c1092, SBool.eval, CmpOp.apply, Sym.eval]
  rw [show E.regs .r13 = _ from hx, show E.regs .r12 = _ from hz, show E.regs .r14 = _ from h14, hy]
  have hp : 2 ^ (z - 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hand : 2 ^ (z - 1) &&& x < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hp
  have e : (low .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 (2 ^ (z - 1))) (BitVec.ofNat 64 x))).toNat =
      2 ^ (z - 1) &&& x := by
    simp only [low, BinOp.apply, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits,
      Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt (show 2 ^ (z - 1) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hand,
      Nat.mod_eq_of_lt (show 2 ^ (z - 1) &&& x < 2 ^ 64 by omega)]
  have e2 : 2 ^ (z - 1) &&& x = if x / 2 ^ (z - 1) % 2 = 0 then 0 else 2 ^ (z - 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : x / 2 ^ (z - 1) % 2 = 0
    · simp only [h, ite_true, Nat.zero_testBit]
      by_cases hj : z - 1 = j
      · subst hj
        rw [Nat.testBit_eq_decide_div_mod_eq, h]
        simp
      · simp only [hj, decide_false, Bool.false_and]
    · simp only [h, ite_false, Nat.testBit_two_pow]
      by_cases hj : z - 1 = j
      · subst hj
        rw [Nat.testBit_eq_decide_div_mod_eq, show x / 2 ^ (z - 1) % 2 = 1 by omega]
        simp
      · simp only [hj, decide_false, Bool.false_and]
  have hb : ∀ v : BitVec 32, (v == low .W32 (BitVec.ofNat 64 0)) = decide (v.toNat = 0) := fun v => by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      exact BitVec.eq_of_toNat_eq h
  rw [hb, e, e2]
  by_cases h : x / 2 ^ (z - 1) % 2 = 0
  · simp only [h, ite_true]
  · have h0 : 2 ^ (z - 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    simp only [h, ite_false, h0, decide_false]

variable [AllocModel] {m : MachineData} {i : Nat}

/-- A walk's writes in the frame, or a byte outside the frame from offset 8. -/
def WZ (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  WY m lim q ∨ q.toNat < (R m).toNat + 8 ∨ (R m).toNat + 3392 ≤ q.toNat

theorem off_wz (hpre : Pre m) {o n : Nat} {lim : List (Nat × Nat × Nat)} (hl : offLim o n lim = true) :
    ∀ j < n, ¬WZ m lim (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj h
  have hl' := hl
  simp only [offLim, Bool.and_eq_true, decide_eq_true_eq] at hl'
  rcases h with h | h | h
  · exact off_walk hpre hl j hj h
  all_goals rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at h; omega

theorem bytes_wz (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WZ m lim))
    {o n : Nat} (hl : offLim o n lim = true) :
    bytesOf d' (SP m + BitVec.ofNat 64 o) n = bytesOf d (SP m + BitVec.ofNat 64 o) n :=
  List.map_congr_left fun j hj => by rw [hf _ (off_wz hpre hl j (List.mem_range.mp hj))]

theorem word_wz (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WZ m lim))
    {o : Nat} (hl : offLim o 8 lim = true) :
    word d' (SP m + BitVec.ofNat 64 o) = word d (SP m + BitVec.ofNat 64 o) :=
  hf.word fun j hj h => off_wz hpre hl j hj h

theorem ws_wz (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WZ m lim))
    {tbl : List (Nat × BitVec 64)} (h : WordsAt d (SP m) tbl) (hl : tbl.all (fun p => offLim p.1 8 lim) = true) :
    WordsAt d' (SP m) tbl := fun p hp => by
  rw [word_wz hpre hf (List.all_eq_true.mp hl p hp)]
  exact h p hp

theorem lv_wz (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WZ m lim))
    {o : Nat} (hl : offLim o 192 lim = true) (h : LvAt m i d (SP m + BitVec.ofNat 64 o)) :
    LvAt m i d' (SP m + BitVec.ofNat 64 o) := fun c hc => by
  have e : SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * c) = SP m + BitVec.ofNat 64 (o + 8 * c) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, word_wz hpre hf (offLim_sub hl (Nat.le_add_right _ _) (by omega)), ← e]
  exact h c hc

theorem rt_wz (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WZ m lim))
    {o c : Nat} (hc : c ≤ 24) (hl : offLim o 384 lim = true) (h : RtAt m i d (SP m + BitVec.ofNat 64 o) c) :
    RtAt m i d' (SP m + BitVec.ofNat 64 o) c := rt_eq (fun c' hc' => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact bytes_wz hpre hf (offLim_sub hl (Nat.le_add_right _ _) (by omega))) h

/-- **`FTm` through a change** inside `WZ` missing its words, leaves and roots. -/
theorem ftm_wz (hpre : Pre m) {c : Nat} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WZ m lim)) (h : FTm m i c d)
    (hl : [56, 80, 248, 576].all (fun o => offLim o 8 lim) = true) (hl2 : offLim 584 192 lim = true)
    (hl3 : offLim 32 16 lim = true) (hl4 : offLim 1216 384 lim = true) : FTm m i c d' :=
  ⟨ws_wz hpre hf h.ws (by simpa [tF] using hl), lv_wz hpre hf hl2 h.lv, h.lt,
    by rw [bytes_wz hpre hf (offLim_sub hl3 (by decide) (by decide))]; exact h.tr,
    by rw [bytes_wz hpre hf (offLim_sub hl3 (by decide) (by decide))]; exact h.lf,
    rt_wz hpre hf (Nat.le_of_lt h.lt) hl4 h.rt⟩

omit [AllocModel] in
/-- A walk's writes are `WZ`. -/
theorem wz_of_wy {lim lim' : List (Nat × Nat × Nat)} (hs : ∀ p ∈ lim, p ∈ lim') {q : BitVec 64} (h : WY m lim q) :
    WZ m lim' q := by
  obtain ⟨p, hp, h1, h2⟩ := h
  exact .inl ⟨p, hs p hp, h1, h2⟩

end

end X86.Pilot.NewCall0SKit7
