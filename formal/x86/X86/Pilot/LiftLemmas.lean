module

public import X86.Pilot.LiftModel
public import X86.Spec.Kit

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the model's values

The splat's lanes (`spW_eval`), `g`'s test (`v_zero_iff`), the folds one step at a time (`gAcc_succ`, `patAcc_succ`,
`foldP_succ`, `ringAcc_succ`, `ringTo_step`), a ring's part (`ringTo_lo`, `ringTo_hi`, `ringAcc_empty`, `ringC_in`),
a run inside one block of `eq_lo` (`prodJ_eq`) and `eq_hi`'s index in range (`q_lt`), the `out` update's read
(`rdF_eval`, `oW_eval`), and the walks' computed words as numbers (`patEnd_eval` to `r13S_eval`).
-/

namespace X86.Pilot.LiftLemmas

open X86.Sym X86.Model X86.Pilot.LiftWalks X86.Pilot.LiftModel
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-! ## Vectors -/

theorem ext_ext {n : Nat} (x : BitVec n) {s : Nat} (hs : s + 64 ≤ 128) :
    (x.extractLsb' 0 128).extractLsb' s 64 = x.extractLsb' s 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
  simp [show s + i < 128 by omega]

/-- The splat of `g`: word `j` is its low word (R10) or high word (R8). -/
theorem spW_eval [Labels] (E : Env) {j : Nat} (hj : j < 4) :
    (spW j).eval E = if j % 2 = 0 then E.regs .r10 else E.regs .r8 := by
  unfold spW
  simp only [Sym.eval]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp only [gX, VSym.eval, VBin.apply, VUn.apply]
  all_goals lane_simp
  all_goals first
    | rfl
    | (rw [ext_ext _ (by decide)]; lane_simp; try rfl)

/-- A 128-bit value is zero when the OR of its words is. -/
theorem v_zero_iff (x : BitVec 128) : x = 0 ↔ (x.extractLsb' 0 64 ||| x.extractLsb' 64 64) = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have z : ∀ n j, (0 : BitVec n).getLsbD j = false := fun n j => BitVec.getLsbD_zero
    have hb := congrArg (fun y : BitVec 64 => y.getLsbD (i % 64)) h
    have e1 : i % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', z, e1, decide_true, Bool.true_and,
      Bool.or_eq_false_iff] at hb
    simp only [z]
    rcases Nat.lt_or_ge i 64 with h1 | h1
    · rw [show 0 + i % 64 = i by omega] at hb
      exact hb.1
    · rw [show 64 + i % 64 = i by omega] at hb
      exact hb.2

theorem xz (x : BitVec 64) : x ^^^ 0 = x := BitVec.xor_zero

theorem xor_lo (a b : BitVec 128) (s : Nat) : (a ^^^ b).extractLsb' s 64 = a.extractLsb' s 64 ^^^ b.extractLsb' s 64 :=
  BitVec.extractLsb'_xor

/-- `mulE` is `reduce` of the Karatsuba product's two words. -/
theorem mulE_kar (a0 a1 b0 b1 : BitVec 64) (c : Nat) :
    red64 ((kar c a0 a1 b0 b1).extractLsb' 0 64) ((kar c a0 a1 b0 b1).extractLsb' 64 64) = mulE a0 a1 b0 b1 c := rfl

/-! ## The folds -/

section
variable [XHostV]

theorem gAcc_zero (m : MachineData) (p h : Nat) : gAcc m p h 0 = 0 := rfl

theorem gAcc_succ (m : MachineData) (p h r : Nat) : gAcc m p h (r + 1) = gStep m h (gAcc m p h r) (cIdx m p r) := by
  unfold gAcc
  rw [List.range_succ, List.foldl_append]
  rfl

theorem gStep_in {m : MachineData} {h c : Nat} (acc : V) (hc : rLo m c ≤ h ∧ h < rHi m c) :
    gStep m h acc c = acc ^^^ mulF128 (tbl m) (aV m c) (gamV m c h) := by
  unfold gStep
  simp only [hc, and_self, ↓reduceIte]

theorem gStep_out {m : MachineData} {h c : Nat} (acc : V) (hc : ¬(rLo m c ≤ h ∧ h < rHi m c)) :
    gStep m h acc c = acc := by
  unfold gStep
  simp only [hc, ↓reduceIte]

theorem patAcc_zero (m : MachineData) (h x w : Nat) : patAcc m h 0 x w = 0 := rfl

theorem patAcc_succ (m : MachineData) (h n x w : Nat) :
    patAcc m h (n + 1) x w = patAcc m h n x w ^^^ patT m n h x w := by
  unfold patAcc
  rw [List.range_succ, List.foldl_append]
  rfl

/-- A pattern whose `g` is zero adds nothing. -/
theorem patAcc_g0 {m : MachineData} {h n : Nat} (hg : gP m n h = 0) (x w : Nat) :
    patAcc m h (n + 1) x w = patAcc m h n x w := by
  rw [patAcc_succ]
  unfold patT
  simp only [hg, ↓reduceIte, xz]

/-- A pattern whose `g` is nonzero adds `pi[x] * g`. -/
theorem patAcc_gnz {m : MachineData} {h n : Nat} (hg : gP m n h ≠ 0) (x w : Nat) :
    patAcc m h (n + 1) x w = patAcc m h n x w ^^^ mulE (piW m n x 0) (piW m n x 1) (gLo m n h) (gHi m n h) w := by
  rw [patAcc_succ]
  unfold patT
  simp only [hg, ↓reduceIte]

omit [XHostV] in
theorem foldP_zero (m : MachineData) (i : Nat) (e : V) (w : Nat) : foldP m i e 0 w = 0 := rfl

omit [XHostV] in
theorem foldP_succ (m : MachineData) (i : Nat) (e : V) (b w : Nat) : foldP m i e (b + 1) w = foldP m i e b w ^^^
    word m.dmem (tabP m i + BitVec.ofNat 64 (4096 * b + 16 * (e.extractLsb' (8 * b) 8).toNat + 8 * w)) := by
  unfold foldP
  rw [List.range_succ, List.foldl_append]
  rfl

theorem ringAcc_zero (m : MachineData) (h x w : Nat) : ringAcc m h 0 x w = patAcc m h (patsN m) x w := rfl

theorem ringAcc_succ (m : MachineData) (h n x w : Nat) :
    ringAcc m h (n + 1) x w = ringAcc m h n x w ^^^ ringC m n (64 * h + x) w := by
  unfold ringAcc
  rw [List.range_succ, List.foldl_append]
  rfl

/-! ## A ring's part -/

/-- At the part's start nothing of ring `i` is added. -/
theorem ringTo_lo (m : MachineData) (h i x w : Nat) : ringTo m h i (loN m h i) x w = ringAcc m h i x w := by
  unfold ringTo
  have hc : (if 64 * h + x < loN m h i then ringC m i (64 * h + x) w else 0) = 0 := by
    split
    · rename_i hlt
      unfold ringC
      unfold loN at hlt
      have hn : ¬(rOff m i ≤ 64 * h + x ∧ 64 * h + x < rOff m i + rLen m i) := by omega
      simp only [hn, ↓reduceIte]
    · rfl
  rw [hc, xz]

/-- At the part's end ring `i` is added. -/
theorem ringTo_hi (m : MachineData) (h i : Nat) {x : Nat} (hx : x < 64) (w : Nat) :
    ringTo m h i (hiN m h i) x w = ringAcc m h (i + 1) x w := by
  rw [ringAcc_succ]
  unfold ringTo
  congr 1
  unfold ringC hiN
  by_cases h1 : rOff m i ≤ 64 * h + x ∧ 64 * h + x < rOff m i + rLen m i
  · have h2 : 64 * h + x < min (64 * h + 64) (rOff m i + rLen m i) := by omega
    simp only [h2, h1, and_self, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    split <;> rfl

/-- An empty part adds nothing. -/
theorem ringAcc_empty {m : MachineData} {h i : Nat} (hne : hiN m h i ≤ loN m h i) {x : Nat} (hx : x < 64) (w : Nat) :
    ringAcc m h (i + 1) x w = ringAcc m h i x w := by
  rw [ringAcc_succ]
  unfold ringC
  unfold hiN loN at hne
  have hn : ¬(rOff m i ≤ 64 * h + x ∧ 64 * h + x < rOff m i + rLen m i) := by omega
  simp only [hn, ↓reduceIte, xz]

/-- One more absolute index of the part. -/
theorem ringTo_step (m : MachineData) (h i t x w : Nat) :
    ringTo m h i (t + 1) x w = ringTo m h i t x w ^^^ (if 64 * h + x = t then ringC m i t w else 0) := by
  unfold ringTo
  by_cases h1 : 64 * h + x < t
  · have h2 : 64 * h + x < t + 1 := by omega
    have h3 : ¬64 * h + x = t := by omega
    simp only [h1, h2, h3, ↓reduceIte, xz]
  · by_cases h2 : 64 * h + x = t
    · subst h2
      simp
    · have h3 : ¬64 * h + x < t + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, xz]

/-- Inside the part, the term is the weight at the part's index. -/
theorem ringC_in {m : MachineData} {h i t : Nat} (h1 : loN m h i ≤ t) (h2 : t < hiN m h i) (w : Nat) :
    ringC m i t w = ringT m i (t - rOff m i) w := by
  unfold ringC
  unfold loN at h1
  unfold hiN at h2
  have h3 : rOff m i ≤ t ∧ t < rOff m i + rLen m i := by omega
  simp only [h3, and_self, ↓reduceIte]

omit [XHostV] in
/-- The part's start and length within the ring's. -/
theorem start_len {m : MachineData} {h i : Nat} (hne : loN m h i < hiN m h i) :
    startN m h i + lenN m h i ≤ rLen m i := by
  unfold startN lenN
  unfold loN hiN at *
  omega

omit [XHostV] in
/-- The part's absolute index `lo + d` is the ring's index `start + d`. -/
theorem lo_start {m : MachineData} {h i : Nat} (d : Nat) : loN m h i + d - rOff m i = startN m h i + d := by
  unfold startN loN
  omega

/-- A run stays in one block of `eq_lo`: its element `j`'s product reads `eq_lo[(start + done) % bl + j]` and
`eq_hi[(start + done) / bl]`. -/
theorem prodJ_eq {m : MachineData} {h i done j : Nat} (hj : j < runN m h i done) :
    prodJ m h i done j = mulF128 (tbl m) (eqLoV m i ((startN m h i + done) % eqLoN m i + j))
      (eqHiV m i ((startN m h i + done) / eqLoN m i)) := by
  unfold prodJ prodR
  have hj' := (Nat.lt_min.mp hj).1
  generalize startN m h i + done = s at *
  generalize eqLoN m i = bl at *
  have hbl : 0 < bl := by
    rcases Nat.eq_zero_or_pos bl with h0 | h0
    · subst h0
      simp at hj'
    · exact h0
  have hr : s % bl + j < bl := by omega
  have e : s + j = (s % bl + j) + bl * (s / bl) := by
    have := Nat.div_add_mod s bl
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hbl, Nat.div_eq_of_lt hr,
    Nat.zero_add]

omit [XHostV] in
/-- `eq_hi`'s index in range: the part's indices below `|eq_lo| |eq_hi|`. -/
theorem q_lt {m : MachineData} {h i done : Nat} (hb : rLen m i ≤ eqLoN m i * eqHiN m i)
    (hne : loN m h i < hiN m h i) (hd : done < lenN m h i) : (startN m h i + done) / eqLoN m i < eqHiN m i := by
  have hs := start_len hne
  have hbl : 0 < eqLoN m i := by
    rcases Nat.eq_zero_or_pos (eqLoN m i) with h0 | h0
    · rw [h0, Nat.zero_mul] at hb
      omega
    · exact h0
  rw [Nat.div_lt_iff_lt_mul hbl]
  rw [Nat.mul_comm] at hb
  omega

end

/-! ## The `out` update's read -/

theorem beqN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  rw [bv_beq_ofNat ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- The read of element `c0 + j` (`j` var 0): element `j`'s word. -/
theorem rdF_eval [Labels] {E : Env} {j : Nat} (hv : E.vars 0 = BitVec.ofNat 64 j) (hj : j < 2 ^ 64) (c0 o : Nat) :
    ∀ n i, i ≤ j → j ≤ i + n → i + n < 2 ^ 64 → (rdF c0 o n i).eval E = (oL c0 j o).eval E := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2 _
    rw [show i = j by omega]
    rfl
  | succ n ih =>
    intro i h1 h2 h3
    simp only [rdF, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hv, beqN hj (show i < 2 ^ 64 by omega)]
    by_cases hij : j = i
    · subst hij
      simp
    · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega) (by omega) (by omega)

/-- Word `o` of element `c0 + i` after the update at `c0 + j`: the update's sum at `i = j`, else as it was. -/
theorem oW_eval [Labels] {E : Env} {j : Nat} (hv : E.vars 0 = BitVec.ofNat 64 j) {c0 : Nat} (hj : j < 64 - c0)
    {i o : Nat} (hi : i < 64) :
    (oW c0 i o).eval E = if i = j then (oL c0 j o).eval E ^^^ E.regs (if o = 0 then .rax else .rcx)
      else (oL c0 i o).eval E := by
  simp only [oW, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hv, beqN (show j < 2 ^ 64 by omega)
    (show i < 2 ^ 64 by omega)]
  by_cases hij : i = j
  · subst hij
    simp only [decide_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
    rw [rdF_eval hv (by omega) c0 o (63 - c0) 0 (by omega) (by omega) (by omega)]
  · simp only [show ¬j = i by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hij]

/-! ## The walks' computed words -/

theorem mulN (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem ultN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eqN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  exact beqN ha hb

theorem subN {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

theorem addN (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add a b).symm

section
variable [Labels] {E : Env}

/-- The patterns' end. -/
theorem patEnd_eval {P : BitVec 64} {n : Nat} (h1 : E.load 1 32 8 = P) (h2 : E.load 1 40 8 = BitVec.ofNat 64 n) :
    patEnd.eval E = P + BitVec.ofNat 64 (1048 * n) := by
  simp only [patEnd, Sym.eval, h1, h2, mulN]
  simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_comm n]

/-- The rings' end. -/
theorem ringEnd_eval {P : BitVec 64} {n : Nat} (h1 : E.load 1 8 8 = P) (h2 : E.load 1 16 8 = BitVec.ofNat 64 n) :
    ringEnd.eval E = P + BitVec.ofNat 64 (88 * n) := by
  simp only [ringEnd, Sym.eval, h1, h2, mulN]
  simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_comm n]

/-- `64 h`. -/
theorem h64_eval {h : Nat} (h1 : E.load 0 40 8 = BitVec.ofNat 64 h) :
    h64.eval E = BitVec.ofNat 64 (64 * h) := by
  simp only [h64, Sym.eval, h1, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- The part's start `lo = max(64 h, offset)`. -/
theorem loS_eval {a b : Nat} (ha : E.load 0 80 8 = BitVec.ofNat 64 a) (hb : E.load 1 72 8 = BitVec.ofNat 64 b)
    (ha' : a < 2 ^ 64) (hb' : b < 2 ^ 64) : loS.eval E = BitVec.ofNat 64 (max a b) := by
  simp only [loS, Sym.eval, SBool.eval, ha, hb, ultN ha' hb', eqN ha' hb']
  by_cases h1 : a < b
  · simp [h1, Nat.max_eq_right (Nat.le_of_lt h1)]
  · by_cases h2 : a = b
    · subst h2
      simp
    · simp [h1, h2, Nat.max_eq_left (show b ≤ a by omega)]

/-- The part's end `hi = min(64 h + 64, offset + len)`. -/
theorem hiS_eval {b l c : Nat} (hc : E.load 0 120 8 = BitVec.ofNat 64 c) (hb : E.load 1 72 8 = BitVec.ofNat 64 b)
    (hl : E.load 1 80 8 = BitVec.ofNat 64 l) (hc' : c < 2 ^ 64) (hbl : b + l < 2 ^ 64) :
    hiS.eval E = BitVec.ofNat 64 (min c (b + l)) := by
  simp only [hiS, Sym.eval, SBool.eval, hc, hb, hl, addN, ultN hc' hbl]
  by_cases h1 : c < b + l
  · simp [h1, Nat.min_eq_left (Nat.le_of_lt h1)]
  · simp [h1, Nat.min_eq_right (show b + l ≤ c by omega)]

/-- `add_chunk`'s length `hi - lo`, for a nonempty part. -/
theorem lenS_eval {a b l c : Nat} (ha : E.load 0 80 8 = BitVec.ofNat 64 a) (hb : E.load 1 72 8 = BitVec.ofNat 64 b)
    (hl : E.load 1 80 8 = BitVec.ofNat 64 l) (hc : E.load 0 120 8 = BitVec.ofNat 64 c) (ha' : a < 2 ^ 64)
    (hb' : b < 2 ^ 64) (hc' : c < 2 ^ 64) (hbl : b + l < 2 ^ 64) (hne : max a b < min c (b + l)) :
    lenS.eval E = BitVec.ofNat 64 (min c (b + l) - max a b) := by
  have e1 := loS_eval ha hb ha' hb'
  have e2 := hiS_eval hc hb hl hc' hbl
  simp only [lenS, Sym.eval] at e1 e2 ⊢
  rw [e1, e2, ha, subN (by omega) (by omega), subN (by omega) (by omega), subN (by omega) (by omega)]
  congr 1
  omega

/-- `add_chunk`'s start `lo - offset`. -/
theorem startS_eval {a b : Nat} (ha : E.load 0 80 8 = BitVec.ofNat 64 a) (hb : E.load 1 72 8 = BitVec.ofNat 64 b)
    (ha' : a < 2 ^ 64) (hb' : b < 2 ^ 64) : startS.eval E = BitVec.ofNat 64 (max a b - b) := by
  have e1 := loS_eval ha hb ha' hb'
  simp only [startS, Sym.eval] at e1 ⊢
  rw [e1, hb, subN (by omega) (by omega)]

/-- The part's slice of `out`: frame offset `736 + 16 (lo - 64 h)`. -/
theorem outS_eval {a b : Nat} {B : BitVec 64} (ha : E.load 0 80 8 = BitVec.ofNat 64 a)
    (hb : E.load 1 72 8 = BitVec.ofNat 64 b) (ha' : a < 2 ^ 64) (hb' : b < 2 ^ 64)
    (hp : (Sym.ptr 0 32).eval E = B + BitVec.ofNat 64 32) (hs : max a b - a < 64) :
    outS.eval E = B + BitVec.ofNat 64 (736 + 16 * (max a b - a)) := by
  have e1 := loS_eval ha hb ha' hb'
  simp only [outS, Sym.eval] at e1 hp ⊢
  rw [e1, ha, hp, subN (by omega) (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  have e3 : BitVec.ofNat 64 (max a b - a) <<< 4 = BitVec.ofNat 64 (16 * (max a b - a)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show max a b - a < 2 ^ 64 by omega)]
    omega
  rw [e3]
  have := B.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

/-- `min(rows, 16)`. -/
theorem rowsS_eval {t : Nat} (ht : E.load 1 64 8 = BitVec.ofNat 64 t) (ht' : t < 2 ^ 64) :
    rowsS.eval E = BitVec.ofNat 64 (min t 16) := by
  simp only [rowsS, Sym.eval, SBool.eval, ht, ultN ht' (show 16 < 2 ^ 64 by decide)]
  by_cases h1 : t < 16
  · simp [h1, Nat.min_eq_left (Nat.le_of_lt h1)]
  · simp [h1, Nat.min_eq_right (show 16 ≤ t by omega)]

/-- The run's length `min(bl - lo, len - done)`. -/
theorem r13S_eval {bl r len d : Nat} (h9 : E.regs .r9 = BitVec.ofNat 64 bl) (hdx : E.regs .rdx = BitVec.ofNat 64 r)
    (h8 : E.regs .r8 = BitVec.ofNat 64 len) (h14 : E.regs .r14 = BitVec.ofNat 64 d) (hr : r ≤ bl) (hd : d ≤ len)
    (hbl : bl < 2 ^ 64) (hlen : len < 2 ^ 64) : r13S.eval E = BitVec.ofNat 64 (min (bl - r) (len - d)) := by
  simp only [r13S, Sym.eval, SBool.eval, h9, hdx, h8, h14, subN hr hbl, subN hd hlen,
    ultN (show bl - r < 2 ^ 64 by omega) (show len - d < 2 ^ 64 by omega)]
  by_cases h1 : bl - r < len - d
  · simp [h1, Nat.min_eq_left (Nat.le_of_lt h1)]
  · simp [h1, Nat.min_eq_right (show len - d ≤ bl - r by omega)]

end

end

end X86.Pilot.LiftLemmas
