module

public import X86.Spec.Kit

/-!
# A function's frame across calls

What a function with calls keeps of its caller between its walks (`CallFrame`): words of its frame (the pushed
callee-saved registers, the return address, spilled constants) at given offsets from a base, DF and the caller's
memory. It is carried through a callee (`CallFrame.call`), any frame (`CallFrame.keep`) and a walk whose writes avoid
the words (`CallFrame.walk`, the avoidance decided by `wordsAvoid`). The exit's facts (`exit_ret`, `exit_rsp`,
`exit_saved`, the pops decided by `popsOk`) give `Spec`'s return and `Saved`. Also: a frame aligned down by `AND`
(`and_mask`, `and_m16` to `and_m128`), a part of a mapped range (`mapped_sub`), a byte of a possibly empty part
(`InRange.widen0`).
-/

namespace X86

open X86.Sym

@[expose] public section

/-! ## A frame aligned down -/

/-- `x &&& M` with `M` the high bits from bit `k`: `x` rounded down to a multiple of `2^k`. -/
theorem and_mask (x : BitVec 64) {k M : Nat} (hk : k ≤ 64) (hM : M = (2 ^ 64 - 1) ^^^ (2 ^ k - 1)) :
    (x &&& BitVec.ofNat 64 M).toNat = 2 ^ k * (x.toNat / 2 ^ k) := by
  have hpk : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hMl : M < 2 ^ 64 := by
    rw [hM]
    exact Nat.xor_lt_two_pow (by omega) (by omega)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hM, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 2 ^ k * (x.toNat / 2 ^ k) = (x.toNat >>> k) <<< k by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm],
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hik : i < k
  · simp [hik, show i < 64 by omega, show ¬(k ≤ i) by omega]
  · by_cases h64 : i < 64
    · simp only [hik, h64, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show k ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [hik, h64, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show k ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show k + (i - k) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem and_m16 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551600).toNat = 16 * (x.toNat / 16) :=
  and_mask x (k := 4) (by decide) (by decide)

theorem and_m32 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551584).toNat = 32 * (x.toNat / 32) :=
  and_mask x (k := 5) (by decide) (by decide)

theorem and_m64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551552).toNat = 64 * (x.toNat / 64) :=
  and_mask x (k := 6) (by decide) (by decide)

theorem and_m128 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551488).toNat = 128 * (x.toNat / 128) :=
  and_mask x (k := 7) (by decide) (by decide)

/-! ## Ranges -/

/-- A part of a mapped range is mapped. -/
theorem mapped_sub {d : DataMem} {a b : BitVec 64} {n n' : Nat} (h : Mapped d a n) (ha : NoWrap a n)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n' ≤ a.toNat + n) : Mapped d b n' := by
  unfold NoWrap at ha
  have e : b = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by have := b.isLt; omega)]
    omega
  rw [e]
  exact h.shift (by omega)

/-- A byte of part of a range, the part possibly empty. -/
theorem InRange.widen0 {a p : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) (hle : o + n ≤ N)
    (ha : NoWrap a N) : InRange a N p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd h (Nat.not_lt_zero _)
  · exact h.widen hle ha hn

/-! ## Words a function keeps -/

/-- Each `(o, v)` of `ws`: the word at `B + o` is `v`. -/
def WordsAt (d : DataMem) (B : BitVec 64) (ws : List (Nat × BitVec 64)) : Prop :=
  ∀ p ∈ ws, word d (B + BitVec.ofNat 64 p.1) = p.2

theorem WordsAt.keep {d d' : DataMem} {B : BitVec 64} {ws : List (Nat × BitVec 64)} (h : WordsAt d B ws)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p ∈ ws, ∀ i < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) : WordsAt d' B ws :=
  fun p hp => (hf.word (hX p hp)).trans (h p hp)

/-- **What every point of a function with calls keeps of its caller `m0`**: the frame's words `ws` at offsets from
`B` (the saves, the return address, constants), DF, and every byte the caller had. -/
structure CallFrame (m0 : MachineData) (B : BitVec 64) (ws : List (Nat × BitVec 64)) (d : MachineData) : Prop where
  words : WordsAt d.dmem B ws
  df : d.df = m0.df
  kept : Kept m0.dmem d.dmem

theorem CallFrame.keep {m0 d d' : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p ∈ ws, ∀ i < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : CallFrame m0 B ws d' :=
  ⟨h.words.keep hf hX, hdf.trans h.df, h.kept.trans hk⟩

/-- Through a callee: its `Saved` and its frame. -/
theorem CallFrame.call {m0 d d' : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) (hsv : Saved d d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p ∈ ws, ∀ i < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) : CallFrame m0 B ws d' :=
  h.keep hf hX hsv.2.2 hsv.2.1

/-- The words `ws` lie in the first `sz` bytes and miss every range `(r, lo, hi)` of `lim` in region `r`. -/
def wordsAvoid (ws : List (Nat × BitVec 64)) (r sz : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  ws.all fun p => decide (p.1 + 8 ≤ sz) && lim.all fun q => q.1 != r || decide (p.1 + 8 ≤ q.2.1) || decide (q.2.2 ≤ p.1)

/-- **Through a walk** whose environment has the frame as region `r` at `B` and whose writes miss the words; each range
of `lim` in another region apart from the frame. -/
theorem CallFrame.walk [Labels] {m0 d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r sz : Nat} (hr : R[r]? = some (B, sz)) (hav : wordsAvoid ws r sz lim = true)
    (hap : ∀ q ∈ lim, q.1 ≠ r → ∀ b sz', R[q.1]? = some (b, sz') → Apart b q.2.2 B sz) :
    CallFrame m0 B ws st.data := by
  have hnw : NoWrap B sz := hwf.noWrap r B sz hr
  unfold NoWrap at hnw
  refine h.keep (hm.sameOutside_within hwf hw) (fun p hp i hi ⟨q, hq, b, sz', hb, h1, h2⟩ => ?_) hm.df (hm.kept hwf)
  have hpa := List.all_eq_true.mp hav p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
  obtain ⟨hps, hpl⟩ := hpa
  have hq' := List.all_eq_true.mp hpl q hq
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq'
  have ha : (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = B.toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rw [ha] at h1 h2
  by_cases hqr : q.1 = r
  · rw [show (Env.ofMachine d R vars ret).regions = R from rfl, hqr, hr, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨hb1, -⟩ := hb
    have hb1' := congrArg BitVec.toNat hb1
    have h3 : p.1 + 8 ≤ q.2.1 ∨ q.2.2 ≤ p.1 := by simpa [hqr] using hq'
    omega
  · have hA := hap q hq hqr b sz' hb
    unfold Apart at hA
    omega

/-! ## The exit -/

/-- The return address, a word at `o` in region `r`, read by `ret`. -/
theorem exit_ret [Labels] {d m0 : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {st : MachineState} {r : Nat} {b : BitVec 64} {sz o : Nat} (hr : R[r]? = some (b, sz))
    (hmap : Mapped d.dmem b sz) (ho : o + 8 ≤ sz) (hw : word d.dmem (b + BitVec.ofNat 64 o) = word m0.dmem (rspOf m0))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load r o 8).eval (Env.ofMachine d R vars ret))) : st.pc = retOf m0 := by
  rw [hpc, show (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).load r o 8 from rfl,
    load_eq hr hmap ho, hw]
  rfl

/-- RSP past the return address. -/
theorem exit_rsp [Labels] {d m0 : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) {r : Nat}
    {b : BitVec 64} {sz k : Nat} (hr : R[r]? = some (b, sz)) (hsp : S.reg .rsp = some (.ptr r (k : Int)))
    (hb : b + BitVec.ofNat 64 k = rspOf m0 + 8#64) : rspOf st.data = rspOf m0 + 8#64 := by
  rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
  exact (eval_ptr (env := Env.ofMachine d R vars ret) (sz := sz) hr k).trans hb

/-- The frame offset `q` is popped from, if any. -/
def popOf (pops : List (Reg64 × Nat)) (q : Reg64) : Option (Reg64 × Nat) := pops.find? fun p => decide (p.1 = q)

/-- The callee-saved registers at the exit: each popped from its word at `o` in region `r` (`pops`), the others
untouched. -/
def popsOk (S : SState) (r : Nat) (pops : List (Reg64 × Nat)) : Bool :=
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => match popOf pops q with
    | some p => S.reg q == some (.load r p.2 8)
    | none => S.reg q == some (.reg q)

theorem calleeSaved_mem {q : Reg64} (h : calleeSaved q = true) : q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
  cases q <;> simp_all [calleeSaved]

/-- **The callee-saved registers restored**: the popped from the frame's words (the caller's), the others as the walk's
start had them. -/
theorem exit_saved [Labels] {d m0 : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : R[r]? = some (b, sz)) (hmap : Mapped d.dmem b sz) {pops : List (Reg64 × Nat)}
    (hok : popsOk S r pops = true)
    (hpop : ∀ p ∈ pops, p.2 + 8 ≤ sz ∧ word d.dmem (b + BitVec.ofNat 64 p.2) = m0.regs.get64 p.1)
    (hkeep : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → d.regs.get64 q = m0.regs.get64 q) :
    ∀ q, calleeSaved q = true → st.data.regs.get64 q = m0.regs.get64 q := by
  intro q hq
  have hc := List.all_eq_true.mp hok q (calleeSaved_mem hq)
  simp only [popOf] at hc
  split at hc
  · rename_i p hl
    have hp := List.mem_of_find?_eq_some hl
    have hpq := List.find?_some hl
    simp only [decide_eq_true_eq] at hpq
    obtain ⟨ho, hw⟩ := hpop p hp
    rw [hm.regs q _ (beq_iff_eq.mp hc), show (Sym.load r p.2 8).eval (Env.ofMachine d R vars ret) =
      (Env.ofMachine d R vars ret).load r p.2 8 from rfl, load_eq hr hmap ho, hw, hpq]
  · rename_i hl
    refine (hm.regs q _ (beq_iff_eq.mp hc)).trans (hkeep q hq fun hmem => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    have := List.find?_eq_none.mp hl p hp
    simp at this

end

end X86
