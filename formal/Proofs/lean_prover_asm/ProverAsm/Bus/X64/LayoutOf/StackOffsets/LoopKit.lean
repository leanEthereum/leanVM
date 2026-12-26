module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fill

/-!
# `stack_offsets`: what the fill's loops share

A leaf of a fill loop writes the frame and its region 10, the words after the filled ones in the
order's buffer (`inLim_fs`): the runtime's state and the buffer's facts hold across it
(`BufAt.leaf`), and so do the filled words (`Filled.leaf`). `laneSym` is the lane the vector loop
stores at word `t` of its 16.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-- The ranges a fill leaf writes: the frame's (region 0, within 88 bytes) and region 10's (within
`sz` bytes). -/
def FsOnly (sz : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 88)) || (q.1 == 10 && decide (q.2.2 ≤ sz))

/-- The lane the vector loop stores at word `t` of its 16: YMM0's, then YMM0's plus `4`, `8`, `12`. -/
def laneSym (t : Nat) : Sym :=
  if t < 4 then .var (41 + t) else .bin .add .W64 (.var (41 + t % 4)) (.lit (t / 4 * 4))

/-- `x` with the bits `k` to `w - 1` kept. -/
theorem and_bits (x w k : Nat) (hk : k ≤ w) :
    x &&& (2 ^ w - 2 ^ k) = x % 2 ^ w / 2 ^ k * 2 ^ k := by
  rw [← and_mask (x % 2 ^ w) w k (Nat.mod_lt _ (by positivity)) hk]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [hi]
  · have : (2 ^ w - 2 ^ k).testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (Nat.sub_lt_self (by positivity) (Nat.pow_le_pow_right (by norm_num) hk))
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, this]

/-- `TEST $12` of the low byte of `n`: whether `n % 16 < 4`. -/
theorem test12 (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 12)) 0#64 = decide (x.toNat % 16 < 4) := by
  have h : ∀ y : Nat, y % 256 &&& 12 = y % 16 / 4 * 4 := fun y => by
    rw [show (12 : Nat) = 2 ^ 4 - 2 ^ 2 from rfl, and_bits _ _ _ (by norm_num)]
    norm_num
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h2 := h x.toNat
  have h3 : (12 : Nat) % 2 ^ 64 % 2 ^ 8 = 12 := by norm_num
  rw [h3]
  have h4 : x.toNat % 2 ^ 8 &&& 12 < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_eq_of_lt (lt_trans h4 (by norm_num))]
  norm_num at h2 ⊢
  omega

/-- An OR with a lane below `4` of a multiple of `4`: the sum. -/
theorem or_small {x : BitVec 64} {j : Nat} (hx : x.toNat % 4 = 0) (hj : j < 4) :
    (BinOp.apply .or .W64 x (BitVec.ofNat 64 j)).toNat = x.toNat + j := by
  have : x.toNat ||| j = x.toNat + j := by
    rw [show x.toNat = 2 ^ 2 * (x.toNat / 4) by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  exact this

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState}

/-- **A byte a fill leaf writes**: the frame's or region 10's. -/
theorem inLim_fs {rel : Option (BitVec 64 → Prop)}
    (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) (hrs0 : c.rs[0]? = some (17, 88))
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g st.data).regions[10]? = some (b, sz))
    {lim : List (Nat × Nat × Nat)} (hl : FsOnly sz lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    ((rspOf m0).toNat - 80 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
      ∃ i < sz, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  simp only [FsOnly, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  rcases hl q hq with ⟨hq0, hq88⟩ | ⟨hq10, hqs⟩
  · exact .inl (inLim_frame hpre hS hA hrs0 (lim := [(0, q.2.1, q.2.2)])
      (by simp [FrOnly, hq88]) ⟨(0, q.2.1, q.2.2), by simp, b', sz', hq0 ▸ hb', h1, h2⟩)
  · rw [hq10, hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hnw := hA.wf.noWrap 10 _ _ hb
    exact .inr (addr_of_range (by omega) (by omega))

/-- **The order's buffer across a fill leaf** whose region 10 is in the buffer. -/
theorem BufAt.leaf (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs0 : c.rs[0]? = some (17, 88))
    {b : BitVec 64} {sz o : Nat} (hb : (c.envAt k g st.data).regions[10]? = some (b, sz))
    (hbo : b = g 26 + BitVec.ofNat 64 o) (ho : o + sz ≤ 8 * sizes.length)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FsOnly sz lim = true) {σ : RtState}
    (hbuf : BufAt rt σ0 m0 sizes.length σ g st.data) : BufAt rt σ0 m0 sizes.length σ g st'.data := by
  refine ⟨hbuf.1.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => ?_)
    (fun l hl' i hi ha => ?_), hbuf.2.1, hbuf.2.2.1.kept (hm.kept_ro hA.wf), hbuf.2.2.2⟩
  · rcases inLim_fs hpre hS hA hrs0 hb hl ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
    · exact frame_not_own hpre hS hbuf.1 h1 h2
    · rw [hbo, addr_add]
      exact (hbuf.2.2.1.2.2 (o + i) (by omega)).2
  · rcases inLim_fs hpre hS hA hrs0 hb hl ha with ⟨h1, h2⟩ | ⟨j, hj, he⟩
    · exact (pre_rt hpre).2.2.2.2.2 l hl' i hi (frame_stack hpre hS h1 h2)
    · refine hbuf.1.got.2.1 _ (by rw [hbuf.2.1]; exact List.mem_cons_self ..) l hl' i hi ?_
      rw [he, hbo, addr_add]
      exact ProverAsm.Commit.X64.inRange_add _ (by omega)

/-- **The filled words across a fill leaf** whose region 10 is after them. -/
theorem Filled.leaf {rel : Option (BitVec 64 → Prop)}
    (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) (hrs0 : c.rs[0]? = some (17, 88))
    {b : BitVec 64} {sz j : Nat} (hb : (c.envAt k g st.data).regions[10]? = some (b, sz))
    (hbo : b = g 26 + BitVec.ofNat 64 (8 * j)) (hj : 8 * j + sz ≤ 8 * sizes.length)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FsOnly sz lim = true) {σ : RtState}
    (hbuf : BufAt rt σ0 m0 sizes.length σ g st.data) (hF : Filled st.data.dmem (g 26) j) :
    Filled st'.data.dmem (g 26) j := by
  have hso := hm.sameOutside_within hA.wf hw
  have hnw := hbuf.2.2.1.2.1
  unfold NoWrap at hnw
  refine hF.of_eq fun i hi t ht => hso _ fun ha => ?_
  rw [addr_add] at ha
  rcases inLim_fs hpre hS hA hrs0 hb hl ha with ⟨h1, h2⟩ | ⟨i', hi', he⟩
  · obtain ⟨hmap, hno, -⟩ := frame_ok hpre hS h1 h2
    rcases (hbuf.2.2.1.2.2 (8 * i + t) (by omega)).1 with h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
  · rw [hbo, addr_add] at he
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
