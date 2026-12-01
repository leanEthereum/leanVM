module

public import X86.Pilot.DispatchView
public import X86.Pilot.WrittenTask

/-!
# `written`'s dispatch family in `encode`

`written(len, fill)` dispatches `New_call_30` (`WrittenTask`) over `0..n` items with the closure `[&captures, out]`
at `g + 16`, every capture in the caller's frame (`g`, 1152 bytes): `fill`'s at `g + 336` (`&n_lanes`, the lane
closure's captures at `g + 840`, the message, its length, `&msg_rows`, `&row_stride`), the lane closure's
(`&lane_major` at `g + 7`, `&n_lanes`, `&msg_rows`). The family (`fam`): the task's 65672 bytes of stack, the frame
and the message read, items `s..e` written (32768 bytes each from `op`), word `o` of item `i` the message's word at
`idxN (4096 i + o)`. `At`: the dispatch entry's frame words. `tasks`: `Tasks` from `WrittenTask`'s contract;
`preF`: `dispatch`'s precondition but the stack's facts; `items`: every item below `n` on the join.
-/

namespace X86.Pilot.WFam

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

/-- The message index of codeword word `x`: lane `x % rw` at row `x / rw`, the row taken modulo `mr`. -/
def idxN (rw mr : Nat) (lm : Bool) (x : Nat) : Nat :=
  (if lm then (rw - 1 - x % rw) * mr else x % rw) + x / rw % mr * (if lm then 1 else rw)

/-- The family's parameters: the frame, the message, the items' block, `n_lanes`, `msg_rows`, `lane_major`. -/
structure Prm where
  g : BitVec 64
  mp : BitVec 64
  op : BitVec 64
  rw : Nat
  mr : Nat
  lm : Bool

/-- The message's bytes. -/
def Prm.ml8 (P : Prm) : Nat := 8 * (P.rw * P.mr)

/-- **The family.** -/
def fam (P : Prm) : Family where
  S := 65672
  ro := fun _ p => InRange P.g 1152 p ∨ InRange P.mp P.ml8 p
  out := fun m s e p => e ≤ nOf m ∧ InRange (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) p
  post := fun m s e _ m1' => ∀ i, s ≤ i → i < e → ∀ o < 4096,
    word m1'.dmem (P.op + BitVec.ofNat 64 (32768 * i + 8 * o)) =
      word m.dmem (P.mp + BitVec.ofNat 64 (8 * idxN P.rw P.mr P.lm (4096 * i + o)))

/-- A frame address. -/
abbrev Prm.at (P : Prm) (o : Nat) : BitVec 64 := P.g + BitVec.ofNat 64 o

/-- **The dispatch entry**: the closure at `g + 16`, the frame, the message and the items' block mapped and apart, the
captures' words. -/
structure At (P : Prm) (m : MachineData) : Prop where
  dt : dataOf m = P.at 16
  gMap : Mapped m.dmem P.g 1152
  gNw : NoWrap P.g 1152
  mMap : Mapped m.dmem P.mp P.ml8
  mNw : NoWrap P.mp P.ml8
  mg : Apart P.mp P.ml8 P.g 1152
  oMap : Mapped m.dmem P.op (32768 * nOf m)
  oNw : NoWrap P.op (32768 * nOf m)
  og : Apart P.op (32768 * nOf m) P.g 1152
  om : Apart P.op (32768 * nOf m) P.mp P.ml8
  w16 : word m.dmem (P.at 16) = P.at 336
  w24 : word m.dmem (P.at 24) = P.op
  w200 : word m.dmem (P.at 200) = BitVec.ofNat 64 P.rw
  w296 : word m.dmem (P.at 296) = BitVec.ofNat 64 P.mr
  w328 : word m.dmem (P.at 328) = BitVec.ofNat 64 (if P.lm then 1 else P.rw)
  w336 : word m.dmem (P.at 336) = P.at 200
  w344 : word m.dmem (P.at 344) = P.at 840
  w352 : word m.dmem (P.at 352) = P.mp
  w360 : word m.dmem (P.at 360) = BitVec.ofNat 64 (P.rw * P.mr)
  w368 : word m.dmem (P.at 368) = P.at 296
  w376 : word m.dmem (P.at 376) = P.at 328
  w840 : word m.dmem (P.at 840) = P.at 7
  w848 : word m.dmem (P.at 848) = P.at 200
  w856 : word m.dmem (P.at 856) = P.at 296
  lb : wordN m.dmem (P.at 7) 1 = 0 ↔ P.lm = false
  rw0 : 0 < P.rw
  mrp : ∃ k, P.mr = 2 ^ k
  nb : 4096 * nOf m + P.rw < 2 ^ 64

/-! ## The message index -/

theorem lt_mul_of {a b x y : Nat} (ha : a < x) (hb : b < y) : a * y + b < x * y := by
  have : (a + 1) * y ≤ x * y := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this
  omega

theorem idxN_lt {rw mr : Nat} (lm : Bool) (x : Nat) (h0 : 0 < rw) (hm : 0 < mr) : idxN rw mr lm x < rw * mr := by
  have ht : x % rw < rw := Nat.mod_lt _ h0
  have hr : x / rw % mr < mr := Nat.mod_lt _ hm
  unfold idxN
  cases lm
  · simp only [Bool.false_eq_true, ite_false]
    have := lt_mul_of hr ht
    rw [Nat.mul_comm rw mr]
    omega
  · simp only [ite_true, Nat.mul_one]
    have := lt_mul_of (show rw - 1 - x % rw < rw - x % rw by omega) hr
    have h2 : (rw - x % rw) * mr ≤ rw * mr := Nat.mul_le_mul_right _ (by omega)
    omega

theorem tnl {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- **The binary's index** (`WrittenTask.idxOf` with the captures' values) as `idxN`. -/
theorem idx_val {rw mr k : Nat} (lm : Bool) (lb : BitVec 64) (hlb : lb = 0 ↔ lm = false) (hk : mr = 2 ^ k)
    (h0 : 0 < rw) (hb : 8 * (rw * mr) ≤ 2 ^ 64) {x : Nat} (hx : x < 2 ^ 64) :
    (((BitVec.ofNat 64 mr - 1) &&& BitVec.ofNat 64 (x / rw)) * BitVec.ofNat 64 (if lm then 1 else rw) +
      (if lb = 0 then BitVec.ofNat 64 (x % rw) else
        (BitVec.ofNat 64 rw - 1 - BitVec.ofNat 64 (x % rw)) * BitVec.ofNat 64 mr)).toNat = idxN rw mr lm x := by
  have hm : 0 < mr := by rw [hk]; exact Nat.two_pow_pos _
  have hmr : mr ≤ rw * mr := Nat.le_mul_of_pos_left _ h0
  have hrw : rw ≤ rw * mr := Nat.le_mul_of_pos_right _ hm
  have ht : x % rw < rw := Nat.mod_lt _ h0
  have hxr : x / rw < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have hr : x / rw % mr < mr := Nat.mod_lt _ hm
  have e1 : BitVec.ofNat 64 mr - 1 = BitVec.ofNat 64 (mr - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, tnl (a := mr) (by omega), tnl (a := mr - 1) (by omega)]
    have : (1 : BitVec 64).toNat = 1 := rfl
    omega
  have e2 : (BitVec.ofNat 64 (mr - 1) &&& BitVec.ofNat 64 (x / rw)).toNat = x / rw % mr := by
    rw [BitVec.toNat_and, tnl (a := mr - 1) (by omega), tnl hxr, Nat.and_comm, hk, Nat.and_two_pow_sub_one_eq_mod]
  have hI := idxN_lt lm x h0 hm
  unfold idxN at hI ⊢
  rw [e1]
  cases lm
  · have hl : lb = 0 := hlb.mpr rfl
    simp only [hl, ↓reduceIte, Bool.false_eq_true] at hI ⊢
    have hp : x / rw % mr * rw < 2 ^ 64 := by omega
    have t1 : (BitVec.ofNat 64 rw).toNat = rw := tnl (by omega)
    have t2 : (BitVec.ofNat 64 (x % rw)).toNat = x % rw := tnl (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_mul, e2, t1, t2, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hl : lb ≠ 0 := fun h => absurd (hlb.mp h) (by decide)
    simp only [hl, ↓reduceIte, Nat.mul_one] at hI ⊢
    have t1 : (BitVec.ofNat 64 rw).toNat = rw := tnl (by omega)
    have t2 : (BitVec.ofNat 64 (x % rw)).toNat = x % rw := tnl (by omega)
    have t3 : (BitVec.ofNat 64 mr).toNat = mr := tnl (by omega)
    have t4 : (BitVec.ofNat 64 1).toNat = 1 := rfl
    have hs : (BitVec.ofNat 64 rw - 1 - BitVec.ofNat 64 (x % rw)).toNat = rw - 1 - x % rw := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub, t1, t2]
      have : (1 : BitVec 64).toNat = 1 := rfl
      omega
    have hp : (rw - 1 - x % rw) * mr < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, e2, hs, t3, t4,
      Nat.mod_eq_of_lt (by omega : x / rw % mr * 1 < 2 ^ 64), Nat.mod_eq_of_lt hp, Nat.mul_one]
    omega

/-! ## A range's entry -/

section
variable {P : Prm} {m m1 : MachineData} {s e : Nat}

theorem mr_pos (hA : At P m) : 0 < P.mr := by
  obtain ⟨k, hk⟩ := hA.mrp; rw [hk]; exact Nat.two_pow_pos _

theorem gb (hA : At P m) {o : Nat} (h : o < 1152) : (P.at o).toNat = P.g.toNat + o := by
  have := hA.gNw; unfold NoWrap at this
  exact toNat_add_ofNat _ _ (by omega)

theorem fnw (hA : At P m) {o n : Nat} (h : o + n ≤ 1152) (hn : 0 < n) : NoWrap (P.at o) n := by
  have := hA.gNw; unfold NoWrap at this ⊢; rw [gb hA (by omega)]; omega

/-- The frame at the task's entry: its bytes as at the dispatch entry. -/
theorem shG (hi : TaskIn (fam P) m s e m1) : ∀ p, InRange P.g 1152 p → m1.dmem.get? p = m.dmem.get? p :=
  fun p hp => hi.shared p (.inl (.inl hp))

theorem wG (hA : At P m) (hi : TaskIn (fam P) m s e m1) {o : Nat} (ho : o + 8 ≤ 1152) :
    word m1.dmem (P.at o) = word m.dmem (P.at o) :=
  word_of_agree hA.gNw ho (shG hi)

theorem atAdd (P : Prm) (o j : Nat) : P.at o + BitVec.ofNat 64 j = P.at (o + j) := by
  rw [Prm.at, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A frame part's facts at the task's entry. -/
theorem fpart (hA : At P m) (hi : TaskIn (fam P) m s e m1) {o n : Nat} (h : o + n ≤ 1152) (hn : 0 < n) :
    Mapped m1.dmem (P.at o) n ∧ NoWrap (P.at o) n :=
  frame_part (mapped_of_agree hA.gMap hA.gNw (shG hi)) hA.gNw (Kept.refl _) h hn

theorem fap (hA : At P m) {o1 n1 o2 n2 : Nat} (h1 : o1 + n1 ≤ 1152) (h2 : o2 + n2 ≤ 1152) (hn1 : 0 < n1)
    (hn2 : 0 < n2) (h : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) : Apart (P.at o1) n1 (P.at o2) n2 := by
  unfold Apart; rw [gb hA (by omega), gb hA (by omega)]; omega

theorem fmap (hA : At P m) {o n : Nat} (h : o + n ≤ 1152) (hn : 0 < n) : Apart (P.at o) n P.mp P.ml8 := by
  have := hA.mg; have g0 := gb hA (o := o) (by omega); unfold Apart at this ⊢; rw [g0]; omega

/-- The task's frame apart from every range of the footprint. -/
theorem kap (hi : TaskIn (fam P) m s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ p, InRange a n p → (fam P).ro m p ∨ (fam P).out m s e p) : Apart (WrittenTask.F m1) 65680 a n :=
  apart_of_notIn (by decide) hn fun p hk ha => hi.apart p hk (hin p ha)

theorem inG (hA : At P m) {o n : Nat} (h : o + n ≤ 1152) (hn : 0 < n) {p : BitVec 64} (hp : InRange (P.at o) n p) :
    InRange P.g 1152 p := by
  have := hA.gNw; unfold NoWrap at this
  rw [inRange_iff (by rw [gb hA (by omega)]; omega), gb hA (by omega)] at hp
  rw [inRange_iff this]; omega

theorem outR_in (hA : At P m) (hs : s < e) (he : e ≤ nOf m) {p : BitVec 64}
    (hp : InRange (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) p) :
    P.op.toNat + 32768 * s ≤ p.toNat ∧ p.toNat < P.op.toNat + 32768 * e := by
  have hn := hA.oNw; unfold NoWrap at hn
  have hle : 32768 * s + 32768 * (e - s) ≤ 32768 * nOf m := by omega
  have e1 : (P.op + BitVec.ofNat 64 (32768 * s)).toNat = P.op.toNat + 32768 * s := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e1] at hp
  omega

/-- The captures' pointers and values at the task's entry. -/
structure Caps (P : Prm) (m1 : MachineData) : Prop where
  cl : WrittenTask.clOf m1 = P.at 16
  cap : WrittenTask.capOf m1 = P.at 336
  ob : WrittenTask.outB m1 = P.op
  p0 : WrittenTask.p0Of m1 = P.at 200
  lc : WrittenTask.lcA m1 = P.at 840
  lmA : WrittenTask.lmA m1 = P.at 7
  nl : WrittenTask.nlA m1 = P.at 200
  rwA : WrittenTask.rwA m1 = P.at 296
  mp : WrittenTask.msgP m1 = P.mp
  ml : WrittenTask.msgL m1 = BitVec.ofNat 64 (P.rw * P.mr)
  ro : WrittenTask.roA m1 = P.at 296
  st : WrittenTask.stA m1 = P.at 328
  nN : WrittenTask.nN m1 = P.rw
  rows : WrittenTask.rowsW m1 = BitVec.ofNat 64 P.mr
  str : WrittenTask.strW m1 = BitVec.ofNat 64 (if P.lm then 1 else P.rw)
  nl2 : WrittenTask.nl2 m1 = BitVec.ofNat 64 P.rw
  rw2 : WrittenTask.rw2 m1 = BitVec.ofNat 64 P.mr
  lmB : WrittenTask.lmB m1 = 0 ↔ P.lm = false

theorem caps (hA : At P m) (hi : TaskIn (fam P) m s e m1) : Caps P m1 := by
  have hml : P.rw * P.mr < 2 ^ 64 := by have := hA.mNw; unfold NoWrap Prm.ml8 at this; omega
  have hrw : P.rw ≤ P.rw * P.mr := Nat.le_mul_of_pos_right _ (mr_pos hA)
  have cl : WrittenTask.clOf m1 = P.at 16 := hi.data.trans hA.dt
  have cap : WrittenTask.capOf m1 = P.at 336 := by
    unfold WrittenTask.capOf; rw [cl, wG hA hi (by omega), hA.w16]
  have lc : WrittenTask.lcA m1 = P.at 840 := by
    unfold WrittenTask.lcA; rw [cap, atAdd, wG hA hi (by omega), hA.w344]
  have ro : WrittenTask.roA m1 = P.at 296 := by
    unfold WrittenTask.roA; rw [cap, atAdd, wG hA hi (by omega), hA.w368]
  have st : WrittenTask.stA m1 = P.at 328 := by
    unfold WrittenTask.stA; rw [cap, atAdd, wG hA hi (by omega), hA.w376]
  have p0 : WrittenTask.p0Of m1 = P.at 200 := by
    unfold WrittenTask.p0Of; rw [cap, wG hA hi (by omega), hA.w336]
  have lmA : WrittenTask.lmA m1 = P.at 7 := by
    unfold WrittenTask.lmA; rw [lc, wG hA hi (by omega), hA.w840]
  have nl : WrittenTask.nlA m1 = P.at 200 := by
    unfold WrittenTask.nlA; rw [lc, atAdd, wG hA hi (by omega), hA.w848]
  have rwA : WrittenTask.rwA m1 = P.at 296 := by
    unfold WrittenTask.rwA; rw [lc, atAdd, wG hA hi (by omega), hA.w856]
  refine ⟨cl, cap, ?_, p0, lc, lmA, nl, rwA, ?_, ?_, ro, st, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold WrittenTask.outB; rw [cl, atAdd, wG hA hi (by omega), hA.w24]
  · unfold WrittenTask.msgP; rw [cap, atAdd, wG hA hi (by omega), hA.w352]
  · unfold WrittenTask.msgL; rw [cap, atAdd, wG hA hi (by omega), hA.w360]
  · unfold WrittenTask.nN WrittenTask.nW; rw [p0, wG hA hi (by omega), hA.w200]
    exact tnl (by have := hA.rw0; omega)
  · unfold WrittenTask.rowsW; rw [ro, wG hA hi (by omega), hA.w296]
  · unfold WrittenTask.strW; rw [st, wG hA hi (by omega), hA.w328]
  · unfold WrittenTask.nl2; rw [nl, wG hA hi (by omega), hA.w200]
  · unfold WrittenTask.rw2; rw [rwA, wG hA hi (by omega), hA.w296]
  · unfold WrittenTask.lmB; rw [lmA, ← hA.lb]
    rw [wordN_congr fun i hi' => shG hi _ (inG hA (o := 7) (n := 1) (by omega) (by omega)
      (inRange_self (fnw hA (by omega) (by omega)) hi'))]

/-- The binary's index for word `o` of item `i`. -/
theorem idx_eq (hA : At P m) (hc : Caps P m1) {i o : Nat} (hi : 4096 * i + o < 2 ^ 64) :
    (WrittenTask.idxOf m1 ((4096 * i + o) % WrittenTask.nN m1) ((4096 * i + o) / WrittenTask.nN m1)).toNat =
      idxN P.rw P.mr P.lm (4096 * i + o) := by
  have hb : 8 * (P.rw * P.mr) ≤ 2 ^ 64 := by have := hA.mNw; unfold NoWrap Prm.ml8 at this; omega
  obtain ⟨k, hk⟩ := hA.mrp
  unfold WrittenTask.idxOf WrittenTask.laneOf
  rw [hc.nN, hc.rows, hc.str, hc.nl2, hc.rw2]
  exact idx_val P.lm _ hc.lmB hk hA.rw0 hb hi

/-- A message word at the task's entry. -/
theorem msgW (hA : At P m) (hi : TaskIn (fam P) m s e m1) {j : Nat} (hj : j < P.rw * P.mr) :
    word m1.dmem (P.mp + BitVec.ofNat 64 (8 * j)) = word m.dmem (P.mp + BitVec.ofNat 64 (8 * j)) :=
  word_of_agree hA.mNw (by unfold Prm.ml8; omega) fun p hp => hi.shared p (.inl (.inr hp))

/-- **The task's precondition** at a range's entry. -/
theorem pre_of (hA : At P m) (hi : TaskIn (fam P) m s e m1) (hs : s < e) (he : e ≤ nOf m) : WrittenTask.Pre m1 := by
  have hc := caps hA hi
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨hk1, -, kmap⟩ := hk
  have hml : P.rw * P.mr ≤ 2 ^ 61 := by have := hA.mNw; unfold NoWrap Prm.ml8 at this; omega
  have hmlN : (WrittenTask.msgL m1).toNat = P.rw * P.mr := by rw [hc.ml]; exact tnl (by omega)
  have hsN : WrittenTask.sOf m1 = s := by
    unfold WrittenTask.sOf; rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start]
    exact tnl (by have := hA.nb; omega)
  have heN : WrittenTask.eOf m1 = e := by
    unfold WrittenTask.eOf; rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop]
    exact tnl (by have := hA.nb; omega)
  have hout : WrittenTask.outR m1 = P.op + BitVec.ofNat 64 (32768 * s) := by
    unfold WrittenTask.outR; rw [hc.ob, hsN]
  have hlen : WrittenTask.oLen m1 = 32768 * (e - s) := by unfold WrittenTask.oLen; rw [hsN, heN]
  have onw := hA.oNw
  unfold NoWrap at onw
  have oNw : NoWrap (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have oIn : ∀ p, InRange (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) p → (fam P).out m s e p :=
    fun p hp => ⟨he, hp⟩
  have hF : WrittenTask.F m1 = stackWin 65672 m1 := rfl
  have gR : ∀ o n, o + n ≤ 1152 → 0 < n → ∀ p, InRange (P.at o) n p → (fam P).ro m p ∨ (fam P).out m s e p :=
    fun o n h hn p hp => .inl (.inl (inG hA h hn hp))
  have kF : ∀ o n, o + n ≤ 1152 → 0 < n → Apart (WrittenTask.F m1) 65680 (P.at o) n :=
    fun o n h hn => kap hi hn (gR o n h hn)
  have oS : ∀ o n, o + n ≤ 1152 → 0 < n → Apart (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) (P.at o) n :=
    fun o n h hn => by
      have := hA.og; unfold Apart at this ⊢
      rw [toNat_add_ofNat _ _ (by omega), gb hA (o := o) (by omega)]; omega
  have hm8 : 0 < P.ml8 := by
    unfold Prm.ml8; exact Nat.mul_pos (by omega) (Nat.mul_pos hA.rw0 (mr_pos hA))
  have mlE : 8 * (WrittenTask.msgL m1).toNat = P.ml8 := by rw [hmlN]; rfl
  have oMap : Mapped m1.dmem (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) := by
    refine mapped_of_agree (fun j hj => ?_) oNw fun p hp => hi.shared p (.inr (oIn p hp))
    have := hA.oMap (32768 * s + j) (by omega)
    rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at this
  have ib : WrittenTask.nN m1 ≠ 0 → ∀ i, WrittenTask.sOf m1 ≤ i → i < WrittenTask.eOf m1 → ∀ o < 4096,
      (WrittenTask.idxOf m1 ((4096 * i + o) % WrittenTask.nN m1) ((4096 * i + o) / WrittenTask.nN m1)).toNat <
        (WrittenTask.msgL m1).toNat := by
    intro _ i h1 h2 o ho
    rw [hsN] at h1; rw [heN] at h2
    rw [idx_eq hA hc (by have := hA.nb; omega), hmlN]
    exact idxN_lt _ _ hA.rw0 (mr_pos hA)
  have om : Apart (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) P.mp P.ml8 := by
    have := hA.om; unfold Apart at this ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have mMap : Mapped m1.dmem P.mp P.ml8 := mapped_of_agree hA.mMap hA.mNw fun p hp => hi.shared p (.inl (.inr hp))
  have kM : Apart (WrittenTask.F m1) 65680 P.mp P.ml8 := kap hi hm8 fun p hp => .inl (.inr hp)
  have kO : Apart (WrittenTask.F m1) 65680 (P.op + BitVec.ofNat 64 (32768 * s)) (32768 * (e - s)) :=
    kap hi (by omega) fun p hp => .inr (oIn p hp)
  have kmap' : Mapped m1.dmem (WrittenTask.F m1) 65680 := kmap
  have knw' : NoWrap (WrittenTask.F m1) 65680 := knw
  have hk1' : 65672 ≤ (rspOf m1).toNat := hk1
  have eB : 4096 * WrittenTask.eOf m1 + WrittenTask.nN m1 < 2 ^ 64 := by rw [heN, hc.nN]; have := hA.nb; omega
  constructor
  all_goals try simp only [hc.cl, hc.cap, hc.p0, hc.lc, hc.lmA, hc.nl, hc.rwA, hc.ro, hc.st, hc.mp, mlE, hout, hlen]
  all_goals first
    | with_reducible exact hk1'
    | with_reducible exact hi.align
    | with_reducible exact hi.df
    | with_reducible exact kmap'
    | with_reducible exact knw'
    | with_reducible exact eB
    | with_reducible exact ib
    | with_reducible exact oMap
    | with_reducible exact oNw
    | with_reducible exact om
    | with_reducible exact mMap
    | with_reducible exact hA.mNw
    | with_reducible exact kM
    | with_reducible exact kO
    | (with_reducible refine (fpart hA hi ?_ ?_).1) <;> omega
    | (with_reducible refine (fpart hA hi ?_ ?_).2) <;> omega
    | (with_reducible refine kF _ _ ?_ ?_) <;> omega
    | (with_reducible refine oS _ _ ?_ ?_) <;> omega
    | (with_reducible refine fap hA ?_ ?_ ?_ ?_ ?_) <;> omega
    | (with_reducible refine fmap hA ?_ ?_) <;> omega

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At P m) (hi : TaskIn (fam P) m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : WrittenTask.Post m1 m1') : TaskOut (fam P) m s e m1 m1' := by
  have hc := caps hA hi
  have hsN : WrittenTask.sOf m1 = s := by
    unfold WrittenTask.sOf; rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start]
    exact tnl (by have := hA.nb; omega)
  have heN : WrittenTask.eOf m1 = e := by
    unfold WrittenTask.eOf; rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop]
    exact tnl (by have := hA.nb; omega)
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun i h1 h2 o ho => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have := hw i (by rw [hsN]; exact h1) (by rw [heN]; exact h2) o ho
    rw [hc.ob] at this
    rw [this]
    unfold WrittenTask.expOf WrittenTask.valOf
    have hn0 : ¬WrittenTask.nN m1 = 0 := by rw [hc.nN]; have := hA.rw0; omega
    simp only [hn0, ↓reduceIte]
    rw [hc.mp, idx_eq hA hc (by have := hA.nb; omega)]
    exact msgW hA hi (idxN_lt _ _ hA.rw0 (mr_pos hA))
  · unfold WrittenTask.outR WrittenTask.oLen at hp
    rw [hc.ob, hsN, heN] at hp
    rcases hp with hp | hp
    · exact .inl ⟨he, hp⟩
    · exact .inr hp

end

section
variable [XHostV]

/-- **`Tasks` from `WrittenTask`'s contract** at the closure's code pointer. -/
theorem tasks {P : Prm} {m : MachineData} {a : Int64} (h30 : Spec a WrittenTask.Pre WrittenTask.Post)
    (hc : callOf m = a) (hA : At P m) : Tasks (fam P) m := by
  subst hc
  exact tasks_of h30 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq => out_of hA hi hs he hq

/-- **`dispatch`'s precondition** from the entry's stack facts. -/
theorem preF {P : Prm} {D : Nat} {m : MachineData} (hA : At P m) (hst : StackOk m (D + 65672))
    (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hap : ∀ p, InRange (stackWin (D + 65672) m) (D + 65672 + 8) p →
      ¬((fam P).ro m p ∨ (fam P).out m 0 (nOf m) p))
    (ht : Tasks (fam P) m) : Pre D (fam P) m := by
  have onw := hA.oNw
  unfold NoWrap at onw
  refine ⟨hst, hal, hdf, hap, fun s e p hs he ho => ⟨⟨Nat.le_refl _, ?_⟩, ?_⟩,
    fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, ht⟩
  · have := outR_in hA hs he ho.2
    rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, inRange_iff onw]
    omega
  · have := outR_in hA hs he ho.2
    have og := hA.og
    have om := hA.om
    have gnw := hA.gNw
    have mnw := hA.mNw
    unfold Apart at og om
    unfold NoWrap at gnw mnw
    rintro (h | h)
    · rw [inRange_iff gnw] at h; omega
    · rw [inRange_iff mnw] at h; omega
  · have a1 := outR_in hA h1 (by omega) ho1.2
    have a2 := outR_in hA h2 he ho2.2
    omega

end

/-- **Every item below `n`** on the join. -/
theorem items {P : Prm} {m m' : MachineData} (hA : At P m) (hj : Joined (fam P) m m') :
    ∀ i, i < nOf m → ∀ o < 4096, word m'.dmem (P.op + BitVec.ofNat 64 (32768 * i + 8 * o)) =
      word m.dmem (P.mp + BitVec.ofNat 64 (8 * idxN P.rw P.mr P.lm (4096 * i + o))) := by
  refine Joined.each hj (Res := fun i d => ∀ o < 4096, word d (P.op + BitVec.ofNat 64 (32768 * i + 8 * o)) =
    word m.dmem (P.mp + BitVec.ofNat 64 (8 * idxN P.rw P.mr P.lm (4096 * i + o))))
    (fun s e m1 m1' _ _ _ hout i h1 h2 => hout.1 i h1 h2) fun s e i d d' h1 h2 he hag hr o ho => ?_
  rw [← hr o ho]
  have hn := hA.oNw
  unfold NoWrap at hn
  have hle : 32768 * i + 32768 ≤ 32768 * nOf m := by omega
  refine word_congr fun j hj => hag _ ⟨he, ?_⟩
  have e1 : (P.op + BitVec.ofNat 64 (32768 * s)).toNat = P.op.toNat + 32768 * s := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e1]; omega), e1, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

end

end X86.Pilot.WFam
