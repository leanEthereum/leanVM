module

public import NativeRustcVmX64.Program.Evaluate.Calls

/-!
# `evaluate`: a block of the loop (x86-64)

From `b5` before block `b` (`IM` and the facts of `I5`): `b5` calls `eq_eval_fn` for the block's
weight; `b6` calls `block_value` from the cursor into the frame; `b7` checks its `Some` (`fail13`
on `None`); `b8` calls `EW::mul` for the weighted value; `b9` adds it to the total and tests the
next block: back to `b5`, or to `b10` after the last block (`iterB`).
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf wordsOf ewOf ewsOf WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (OptEWAt off)

@[expose] public section

/-- The loop's memory with the cursor `acc.2`: `low` the weights, the cursor in the frame. -/
def IM (m0 : MachineData) (acc : EW × Nat) (m : MachineData) : Prop :=
  LowAt m0 m (lowW m0).toList ∧ WordAt m.dmem (fC m0) acc.2.toUInt64

/-- Block `b`'s weight. -/
abbrev wt (m0 : MachineData) (b : Nat) : EW := eqEval (selectorPoint b (hN m0)) (hpt m0)

/-- Block `b`'s value and the cursor after it. -/
abbrev bv (m0 : MachineData) (acc : EW × Nat) : Option (EW × Nat) :=
  (prg m0).blockValue acc.2 (lowW m0)

/-- At `b6`: the weight in `6`, `7`. -/
def s6 (m0 : MachineData) (b : Nat) (acc : EW × Nat) : Ev :=
  { s5 m0 b acc with r6 := (wt m0 b).c0.toBitVec, r7 := (wt m0 b).c1.toBitVec }

/-- At `b7`: the weight in `21`, `22`. -/
def s7 (m0 : MachineData) (b : Nat) (acc : EW × Nat) : Ev :=
  { s5 m0 b acc with w0 := (wt m0 b).c0.toBitVec, w1 := (wt m0 b).c1.toBitVec }

/-- At `b9`: the weighted value in `6`, `7`, the next block in `23`. -/
def s8 (m0 : MachineData) (b : Nat) (acc : EW × Nat) (v : EW) : Ev :=
  { s5 m0 b acc with
    r6 := (wt m0 b * v).c0.toBitVec
    r7 := (wt m0 b * v).c1.toBitVec
    nb := BitVec.ofNat 64 (b + 1) }

/-- After `block_value`: `low`, its result at `72`, the cursor after the block. -/
def I7 (m0 : MachineData) (acc : EW × Nat) (m : MachineData) : Prop :=
  LowAt m0 m (lowW m0).toList ∧ OptEWAt m.dmem (fR m0) ((bv m0 acc).map (·.1)) ∧
    ∀ v n, bv m0 acc = some (v, n) → WordAt m.dmem (fC m0) n.toUInt64

/-- The state before `block_value`. -/
def Rb (m0 : MachineData) (acc : EW × Nat) (mc : MachineData) : Prop :=
  reg mc .rdi = fR m0 ∧ reg mc .rcx = fC m0 ∧ programBlockValueRes mc = bv m0 acc

end

public section

variable {m0 : MachineData}

theorem hlw : 16 * (lowW m0).toList.length ≤ nL := by
  rw [lowW_length]; have := pow_lowN (m0 := m0); show _ ≤ 16 * 16384; omega

theorem changes0 {m m' : MachineData} {S : Nat} (h : Changes m m' S 0 0) :
    SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m S) S q ∨ False) :=
  fun q hq ↦ h q fun h' ↦ h'.elim (fun h0 ↦ by unfold InRange at h0; omega)
    fun h1 ↦ hq (.inl h1)

theorem eval_ptr0 [Labels] {m : MachineData} {vals : Nat → BitVec 64} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (envS m0 m 144 (rsE m0) vals ret) =
      stackBelow m0 144 + BitVec.ofNat 64 o := by
  show stackBelow m0 144 + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

theorem rsp_call [Labels] {m mc : MachineData} {vals : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (envS m0 m 144 (rsE m0) vals ret) S mc)
    (hsp : S.reg .rsp = some (.ptr 0 0)) : rspOf mc = stackBelow m0 144 := by
  show mc.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hsp]
  exact (eval_ptr0 0).trans (BitVec.add_zero _)

/-- The frame's bytes from `o` (`o + n ≤ 144`) are in the stack. -/
theorem frame_stack (h : P m0) {o n : Nat} (hon : o + n ≤ 144) {q : BitVec 64}
    (hq : InRange (stackBelow m0 144 + BitVec.ofNat 64 o) n q) : InRange (stackBelow m0 NE) NE q := by
  have g := (lay h).geo
  have ho := frame_toNat h (j := o) (by omega)
  have ht := g.top
  have hs := g.sp
  rw [Sym.inRange_iff (by rw [ho]; omega), ho] at hq
  rw [NativeRustcVmX64.Field.inRange_N g]
  have : 144 ≤ NE := by decide
  omega

/-- A template whose writes miss the cursor and the result slot (`missK`): a callee's outputs in
those slots miss them. -/
theorem wt_miss [Labels] (h : P m0) {T : SState} (hT : missK T = true)
    {vals : Nat → BitVec 64} :
    ∀ (mc : MachineData) ret r b sz j v t,
      (envS m0 mc 144 (rsE m0) vals ret).regions[r]? = some (b, sz) → j < sz →
      findWrite r j T.mem = some (v, t) →
        ¬(InRange (fR m0) 24 (b + BitVec.ofNat 64 j) ∨ InRange (fC m0) 8 (b + BitVec.ofNat 64 j)) := by
  intro mc ret r b sz j v t hb hj hf hq
  obtain ⟨w, hw, hr, h1, h2, -⟩ := findWrite_spec hf
  obtain ⟨hr0, hk1, hk2⟩ := missK_spec hT hw
  rw [← hr, hr0] at hb
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rcases hq with hq | hq
  · have := frame_inRange h (by decide) (by decide) hj hq; omega
  · have := frame_inRange h (by decide) (by decide) hj hq; omega

/-- `low` misses the frame's bytes from `o`. -/
theorem low_not_frame (h : P m0) {o c : Nat} (hoc : o + c ≤ 152) (ho : o < 152) :
    ∀ j < nL, ¬InRange (stackBelow m0 144 + BitVec.ofNat 64 o) c (lA m0 + BitVec.ofNat 64 j) :=
  fun j hj ↦ NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm (in_frame h h.l.2 hoc ho))
    h.l.1.2 (by have := frame_toNat h ho; have := (lay h).geo.top; unfold NativeRustcVm.NoWrap; omega) hj

theorem acc_lt (h : P m0) {a : Nat} (ha : a ≤ wN m0) : a < 2 ^ 64 := by
  have := wN_le h; omega

variable [Host] {k : Nat}

/-- **A block's weight and value**: from `b5` to `b7` with `block_value`'s result. -/
theorem iterA (hp : Placed code k) (h : P m0)
    (hef : Spec (Labels.label NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbv : Spec (Labels.label NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel)
      ProgramBlockValuePre ProgramBlockValuePost)
    (h64 : pN m0 < 64) {b : Nat} {acc : EW × Nat} (hb : b < 2 ^ hN m0) (hacc : acc.2 ≤ wN m0)
    {st : MachineState}
    (hat : At m0 144 NE k b5Offset (rsE m0) wr t5 (vv m0 (s5 m0 b acc)) (IM m0 acc) st) :
    Eventually (step1 Host.exe)
      (At m0 144 NE k b7Offset (rsE m0) wr t7 (vv m0 (s7 m0 b acc)) (I7 m0 acc)) st := by
  have hL := lay h
  have hhN : hN m0 < 64 := by have : hN m0 = pN m0 - lowN m0 := rfl; omega
  have hbl : b < 2 ^ 64 := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hhN.le)
  have hlp : lowN m0 + hN m0 ≤ pN m0 := by
    have : hN m0 = pN m0 - lowN m0 := rfl
    have : lowN m0 ≤ pN m0 := Nat.min_le_left _ _
    omega
  -- `b5`: `eq_eval_fn`
  obtain ⟨-, hwr5, hsp5, -, -⟩ := COk.spec f_b5
  obtain ⟨a_di, a_si, a_dx, a_cx, a_ax, a_dx6⟩ := a_b5
  have hS5 : 144 + eqEvalFnStack ≤ NE := by decide
  refine (cstep hp hef hS5 hL b5_in_code (by simp [b5]) b5_next f_b5
    (vals' := vv m0 (s6 m0 b acc)) (I' := IM m0 acc)
    (fun m hB _ mc hm hk hst ↦ ?_) (fun _ _ hq ↦ ⟨fun q hq' ↦ changes0 hq.2.1 q fun h' ↦
      hq' (h'.elim id False.elim), hq.2.2⟩) (fun _ _ _ _ ↦ by wl)
    (fun _ hB _ i hi mc m' hm hq ↦ ?_) (fun _ hB _ i hi mc m' hm hq ↦ ?_)
    rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun m mc m' hB hI ⟨_, hm⟩ hsp hq ↦
      ⟨low_callee h hsp hS5 (changes0 hq.2.1) (fun _ _ h ↦ h) hlw (low_keep hm rfl m_b5 hlw hI.1),
        word_callee h hsp hS5 (changes0 hq.2.1) (o := 40) (by decide) (fun _ _ h ↦ h)
          (cur_keep hm rfl m_b5 hI.2)⟩) hat).bind fun st1 h1 ↦ ?_
  · -- `eq_eval_fn`'s precondition
    have hsp := rsp_call hm hsp5
    have rdi : reg mc .rdi = BitVec.ofNat 64 (hN m0) := hm.regs .rdi _ a_di
    have rcx : reg mc .rcx = BitVec.ofNat 64 (hN m0) := hm.regs .rcx _ a_cx
    have rdx : reg mc .rdx = hA m0 := hm.regs .rdx _ a_dx
    have hn : (BitVec.ofNat 64 (hN m0)).toNat = hN m0 := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨hst, by rw [rdi, rcx, hn]; omega, ?_⟩
    rw [rdx, rcx]; unfold SliceOk; rw [hn]
    exact slice_callee h hk hsp hS5 (hi_area h).1 (hi_area h).2
  · rw [a_ax] at hi
    cases hi
    have rdi : reg mc .rdi = BitVec.ofNat 64 (hN m0) := hm.regs .rdi _ a_di
    have rsi : reg mc .rsi = BitVec.ofNat 64 b := hm.regs .rsi _ a_si
    have rdx : reg mc .rdx = hA m0 := hm.regs .rdx _ a_dx
    have rcx : reg mc .rcx = BitVec.ofNat 64 (hN m0) := hm.regs .rcx _ a_cx
    have hs := same_block h hB hm hwr5
    have hsl : slice mc (reg mc .rdx) (reg mc .rcx) = hpt m0 := by
      rw [rdx, rcx]
      unfold slice
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact congrArg List.toArray (point_same h hs hlp)
    have := hq.1
    rw [hsl, rsi, rdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl,
      Nat.mod_eq_of_lt (by omega)] at this
    show reg m' .rax = (eqEval (selectorPoint b (hN m0)) (hpt m0)).c0.toBitVec
    rw [← this]
    rfl
  · rw [a_dx6] at hi
    cases hi
    have rdi : reg mc .rdi = BitVec.ofNat 64 (hN m0) := hm.regs .rdi _ a_di
    have rsi : reg mc .rsi = BitVec.ofNat 64 b := hm.regs .rsi _ a_si
    have rdx : reg mc .rdx = hA m0 := hm.regs .rdx _ a_dx
    have rcx : reg mc .rcx = BitVec.ofNat 64 (hN m0) := hm.regs .rcx _ a_cx
    have hs := same_block h hB hm hwr5
    have hsl : slice mc (reg mc .rdx) (reg mc .rcx) = hpt m0 := by
      rw [rdx, rcx]
      unfold slice
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact congrArg List.toArray (point_same h hs hlp)
    have := hq.1
    rw [hsl, rsi, rdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl,
      Nat.mod_eq_of_lt (by omega)] at this
    show reg m' .rdx = (eqEval (selectorPoint b (hN m0)) (hpt m0)).c1.toBitVec
    rw [← this]
    rfl
  -- `b6`: `block_value`
  obtain ⟨-, hwr6, hsp6, -, -⟩ := COk.spec f_b6
  obtain ⟨b_di, b_si, b_dx, b_cx, b_r8, b_r9, b_ax, b_dx7⟩ := a_b6
  have hS6 : 144 + programBlockValueStack ≤ NE := by decide
  have hpw := pow_lowN (m0 := m0)
  have hacc' := acc_lt h hacc
  refine (cstepW hp (Spec.pre hbv (Rb m0 acc)) hS6 hL b6_in_code (by simp [b6]) b6_next f_b6
    (vals' := vv m0 (s7 m0 b acc)) (I' := I7 m0 acc)
    (W := fun q ↦ InRange (fR m0) 24 q ∨ InRange (fC m0) 8 q)
    (fun m hB hI mc hm hk hst ↦ ?_) (fun mc m' hq ↦ ?_)
    (fun q hq ↦ .inl (hq.elim (frame_stack h (by decide)) (frame_stack h (by decide))))
    (fun _ _ _ _ ↦ by wl)
    (fun _ _ _ i hi ↦ by rw [b_ax] at hi; cases hi) (fun _ _ _ i hi ↦ by rw [b_dx7] at hi; cases hi)
    (wt_miss h (T := t7) (by decide)) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun m mc m' hB hI ⟨_, hm⟩ hsp hq ↦ ?_) h1).mono fun _ g ↦ g
  · -- `block_value`'s precondition
    have hsp := rsp_call hm hsp6
    have rdi : reg mc .rdi = fR m0 := (hm.regs .rdi _ b_di).trans (eval_ptr0 72)
    have rsi : reg mc .rsi = wA m0 := hm.regs .rsi _ b_si
    have rdx : reg mc .rdx = reg m0 .rdx := hm.regs .rdx _ b_dx
    have rcx : reg mc .rcx = fC m0 := (hm.regs .rcx _ b_cx).trans (eval_ptr0 40)
    have r8 : reg mc .r8 = lA m0 := hm.regs .r8 _ b_r8
    have r9 : reg mc .r9 = BitVec.ofNat 64 (2 ^ lowN m0) := hm.regs .r9 _ b_r9
    have h9 : (reg mc .r9).toNat = 2 ^ lowN m0 := by
      rw [r9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hs := same_block h hB hm hwr6
    have hlowc := low_keep hm rfl m_b6 hlw hI.1
    have hcur := cur_keep hm rfl m_b6 hI.2
    have hl16 : 16 * 2 ^ lowN m0 ≤ nL := by show _ ≤ 16 * 16384; omega
    refine ⟨?_, rdi, rcx, ?_⟩
    · unfold ProgramBlockValuePre
      simp only
      rw [rdi, rsi, rdx, rcx, r8, h9]
      refine ⟨hst, slice_callee h hk hsp hS6 h.w.1 h.w.2, ?_,
        frame_area h hk hsp hS6 (o := 40) (n := 8) (by decide) (by decide) (by decide),
        frame_area h hk hsp hS6 (o := 72) (n := 24) (by decide) (by decide) (by decide), ?_,
        in_frame h h.w.2 (o := 40) (by decide) (by decide),
        in_frame h (offStack_shrink h.l.2 hl16) (o := 40) (by decide) (by decide),
        in_frame h h.w.2 (o := 72) (by decide) (by decide),
        in_frame h (offStack_shrink h.l.2 hl16) (o := 72) (by decide) (by decide)⟩
      · unfold SliceOk; rw [h9]
        exact slice_callee h hk hsp hS6 (readable_shrink h.l.1 hl16) (offStack_shrink h.l.2 hl16)
      · unfold Apart
        rw [frame_toNat h (j := 40) (by decide), frame_toNat h (j := 72) (by decide)]
        omega
    · unfold programBlockValueRes
      rw [rsi, rdx, rcx, r8, NativeRustcVm.wordOf_of_wordAt hcur, prog_same h hs]
      have hlo : slice mc (lA m0) (reg mc .r9) = lowW m0 := by
        unfold slice
        rw [h9, ← lowW_length, NativeRustcVm.ewsOf_of_ewsAt hlowc, Array.toArray_toList]
      rw [hlo, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hacc']
  · obtain ⟨⟨rdi, rcx, -⟩, -, -, hso, hsv⟩ := hq
    refine ⟨fun q hq' ↦ hso q fun h' ↦ hq' ?_, hsv⟩
    rcases h' with h' | h' | h'
    · rw [rdi] at h'; exact .inr (.inl h')
    · rw [rcx] at h'; exact .inr (.inr h')
    · exact .inl h'
  · obtain ⟨⟨rdi, rcx, hres⟩, hv, hc, hso, -⟩ := hq
    have hq' : SameOutside mc.dmem m'.dmem (fun q ↦ InRange (stackBelow mc programBlockValueStack)
        programBlockValueStack q ∨ (InRange (fR m0) 24 q ∨ InRange (fC m0) 8 q)) :=
      fun q hq' ↦ hso q fun h' ↦ hq' (by
        rcases h' with h' | h' | h'
        · rw [rdi] at h'; exact .inr (.inl h')
        · rw [rcx] at h'; exact .inr (.inr h')
        · exact .inl h')
    refine ⟨low_callee h hsp hS6 hq' (fun j hj h' ↦ h'.elim
        (low_not_frame h (o := 72) (by decide) (by decide) j hj)
        (low_not_frame h (o := 40) (by decide) (by decide) j hj)) hlw
        (low_keep hm rfl m_b6 hlw hI.1), ?_, fun v n hvn ↦ ?_⟩
    · rw [← rdi, ← hres]; exact hv
    · rw [← rcx]; exact hc v n (by rw [hres]; exact hvn)

omit [Host] in
theorem hpt_size : (hpt m0).size = hN m0 := by simp [ewsOf]

omit [Host] in
/-- The rest after a block whose value is `none`. -/
theorem rest_none {b : Nat} {acc : EW × Nat} (hb : b < 2 ^ hN m0) (hv : bv m0 acc = none) :
    rest (prg m0) (lowW m0) (hpt m0) b acc = none := by
  rw [rest_succ _ _ _ (by rw [hpt_size]; exact hb)]
  unfold estep
  rw [show (prg m0).blockValue acc.2 (lowW m0) = none from hv]
  rfl

omit [Host] in
/-- The rest after a block of value `v`. -/
theorem rest_some {b : Nat} {acc : EW × Nat} {v : EW} {n : Nat} (hb : b < 2 ^ hN m0)
    (hv : bv m0 acc = some (v, n)) :
    rest (prg m0) (lowW m0) (hpt m0) b acc =
      rest (prg m0) (lowW m0) (hpt m0) (b + 1) (acc.1 + wt m0 b * v, n) := by
  rw [rest_succ _ _ _ (by rw [hpt_size]; exact hb)]
  unfold estep
  rw [show (prg m0).blockValue acc.2 (lowW m0) = some (v, n) from hv, hpt_size]
  rfl

omit [Host] in
theorem load_frame [Labels] {m : MachineData} {vals : Nat → BitVec 64} {ret : BitVec 64} {o : Nat}
    {x : UInt64} (h : WordAt m.dmem (stackBelow m0 144 + BitVec.ofNat 64 o) x) :
    (envS m0 m 144 (rsE m0) vals ret).load 0 o 8 = x.toBitVec := by
  rw [load_eq_wordOf]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h)

/-- **A block's product and sum**: from `b7` to `fail13`'s goal, or to `b5` (another block) or
`b10` (the last), the total and the cursor after the block. -/
theorem iterB (hp : Placed code k) (h : P m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h64 : pN m0 < 64) {b : Nat} {acc : EW × Nat} (hb : b < 2 ^ hN m0)
    (hres : resE m0 = rest (prg m0) (lowW m0) (hpt m0) b acc) {st : MachineState}
    (hat : At m0 144 NE k b7Offset (rsE m0) wr t7 (vv m0 (s7 m0 b acc)) (I7 m0 acc) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨ ∃ acc' : EW × Nat,
      acc'.2 ≤ wN m0 ∧ resE m0 = rest (prg m0) (lowW m0) (hpt m0) (b + 1) acc' ∧
      At m0 144 NE k (if b + 1 < 2 ^ hN m0 then b5Offset else b10Offset) (rsE m0) wr t5
        (vv m0 (s5 m0 (b + 1) acc')) (IM m0 acc') st') st := by
  have hL := lay h
  have hhN : hN m0 < 64 := by have : hN m0 = pN m0 - lowN m0 := rfl; omega
  have hb1 : b + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by decide) hhN)
  cases hv : bv m0 acc with
  | none =>
    -- `b7`: `None`, to `b13`
    refine (jcond hp hL b7_in_code (by simp [b7]) b7_next
      (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_5_at) f_b7
      (vals' := vv m0 (s7 m0 b acc)) (I' := I7 m0 acc) (b := true)
      (fun m hB hI ↦ ?_) (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
      (fun _ _ _ hI hm ↦ ⟨low_keep hm rfl m_b7 hlw hI.1, res_keep hm rfl m_b7 hI.2.1,
        fun v n hvn ↦ cur_keep hm rfl m_b7 (hI.2.2 v n hvn)⟩) hat).bind fun st1 h1 ↦ ?_
    · have h0 : WordAt m.dmem (fR m0) 0 := by have := hI.2.1; rw [hv] at this; exact this
      simp only [SBool.eval, Sym.eval, CmpOp.apply]
      rw [NativeRustcVmX64.Transcript.load1_of_tag
        (env := envS m0 m 144 (rsE m0) (vv m0 (s7 m0 b acc)) 0) (r := 0) (o := 72) (.inl rfl) h0]
      rfl
    simp only [↓reduceIte] at h1
    have h1' := h1.relay sw_t7_t13 rfl (fun _ _ ↦ al_ok) (fun _ h ↦ h)
    exact (fail13 hp h ⟨h1'.1, h1'.2.1, by rw [hres, rest_none hb hv]⟩).mono fun _ g ↦ .inl g
  | some vn =>
    obtain ⟨v, n⟩ := vn
    have hn : n ≤ wN m0 := by
      have := blockValue_le (show (prg m0).blockValue acc.2 (lowW m0) = some (v, n) from hv)
      rwa [prg_size] at this
    -- `b7`: `Some`
    refine (jcond hp hL b7_in_code (by simp [b7]) b7_next
      (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_5_at) f_b7
      (vals' := vv m0 (s7 m0 b acc)) (I' := I7 m0 acc) (b := false)
      (fun m hB hI ↦ ?_) (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
      (fun _ _ _ hI hm ↦ ⟨low_keep hm rfl m_b7 hlw hI.1, res_keep hm rfl m_b7 hI.2.1,
        fun v n hvn ↦ cur_keep hm rfl m_b7 (hI.2.2 v n hvn)⟩) hat).bind fun st1 h1 ↦ ?_
    · have h0 : WordAt m.dmem (fR m0) 1 := by have := hI.2.1; rw [hv] at this; exact this.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply]
      rw [NativeRustcVmX64.Transcript.load1_of_tag
        (env := envS m0 m 144 (rsE m0) (vv m0 (s7 m0 b acc)) 0) (r := 0) (o := 72) (.inr rfl) h0]
      rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    -- `b8`: `EW::mul`
    obtain ⟨c_di, c_si, c_dx, c_cx, c_ax, c_dx8⟩ := a_b8
    have hS8 : 144 + ewMulStack ≤ NE := by decide
    refine (cstep hp hmul hS8 hL b8_in_code (by simp [b8]) b8_next f_b8
      (vals' := vv m0 (s8 m0 b acc v)) (I' := IM m0 (acc.1 + wt m0 b * v, n))
      (fun _ _ _ _ _ _ hst ↦ hst) (fun _ _ hq ↦ ⟨hq.2.2.1, hq.2.2.2⟩)
      (fun _ _ _ _ ↦ by
        wl
        simp only [Sym.eval, envS_vars, vv, s7, s8, s5, BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_add])
      (fun m hB hI i hi mc m' hm hq ↦ ?_) (fun m hB hI i hi mc m' hm hq ↦ ?_)
      rfl rfl rfl (fun _ _ ↦ al_ok) rfl
      (fun m mc m' hB hI ⟨_, hm⟩ hsp hq ↦
        ⟨low_callee h hsp hS8 (W := fun _ ↦ False) (fun q hq' ↦ hq.2.2.1 q fun h' ↦ hq' (.inl h'))
          (fun _ _ h ↦ h) hlw (low_keep hm rfl m_b8 hlw hI.1),
          word_callee h hsp hS8 (W := fun _ ↦ False)
            (fun q hq' ↦ hq.2.2.1 q fun h' ↦ hq' (.inl h')) (o := 40) (by decide)
            (fun _ _ h ↦ h) (cur_keep hm rfl m_b8 (hI.2.2 v n hv))⟩) h1).bind fun st2 h2 ↦ ?_
    · -- the product's limbs
      rw [c_ax] at hi
      cases hi
      have hv' : OptEWAt m.dmem (fR m0) (some v) := by
        have := hI.2.1; rw [hv] at this; exact this
      obtain ⟨w0, w1⟩ := NativeRustcVm.ewAt_iff.mp hv'.2
      have e80 : stackBelow m0 144 + BitVec.ofNat 64 80 = off (fR m0) 8 := by
        unfold off; rw [NativeRustcVm.addr_add_add]
      have e88 : stackBelow m0 144 + BitVec.ofNat 64 88 = off (fR m0) 8 + BitVec.ofNat 64 8 := by
        unfold off; rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      rw [← e80] at w0
      rw [← e88] at w1
      have rdi : reg mc .rdi = (wt m0 b).c0.toBitVec := hm.regs .rdi _ c_di
      have rsi : reg mc .rsi = (wt m0 b).c1.toBitVec := hm.regs .rsi _ c_si
      have rdx : reg mc .rdx = v.c0.toBitVec := (hm.regs .rdx _ c_dx).trans (load_frame w0)
      have rcx : reg mc .rcx = v.c1.toBitVec := (hm.regs .rcx _ c_cx).trans (load_frame w1)
      have := hq.1
      rw [rdi, rsi, rdx, rcx] at this
      rw [this]
      rfl
    · rw [c_dx8] at hi
      cases hi
      have hv' : OptEWAt m.dmem (fR m0) (some v) := by
        have := hI.2.1; rw [hv] at this; exact this
      obtain ⟨w0, w1⟩ := NativeRustcVm.ewAt_iff.mp hv'.2
      have e80 : stackBelow m0 144 + BitVec.ofNat 64 80 = off (fR m0) 8 := by
        unfold off; rw [NativeRustcVm.addr_add_add]
      have e88 : stackBelow m0 144 + BitVec.ofNat 64 88 = off (fR m0) 8 + BitVec.ofNat 64 8 := by
        unfold off; rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      rw [← e80] at w0
      rw [← e88] at w1
      have rdi : reg mc .rdi = (wt m0 b).c0.toBitVec := hm.regs .rdi _ c_di
      have rsi : reg mc .rsi = (wt m0 b).c1.toBitVec := hm.regs .rsi _ c_si
      have rdx : reg mc .rdx = v.c0.toBitVec := (hm.regs .rdx _ c_dx).trans (load_frame w0)
      have rcx : reg mc .rcx = v.c1.toBitVec := (hm.regs .rcx _ c_cx).trans (load_frame w1)
      have := hq.2.1
      rw [rdi, rsi, rdx, rcx] at this
      rw [this]
      rfl
    -- `b9`: the sum, the next block
    have hcond : ∀ m, (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.var 23)
        (.un .trunc .W32 (.var 17))) (.bin .shr .W64 (.var 23) (.un .trunc .W32 (.var 17))))
        (.lit 0)).eval (envS m0 m 144 (rsE m0) (vv m0 (s8 m0 b acc v)) 0) =
          decide (b + 1 < 2 ^ hN m0) := fun m ↦ by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envS_vars, vv, s8, s5]
      rw [shr_n _ _ hhN]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact shr_eq_zero hb1
    refine (jcond hp hL b9_in_code (by simp [b9]) b9_next
      (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_7_at) f_b9
      (vals' := vv m0 (s5 m0 (b + 1) (acc.1 + wt m0 b * v, n)))
      (I' := IM m0 (acc.1 + wt m0 b * v, n)) (b := decide (b + 1 < 2 ^ hN m0))
      (fun m _ _ ↦ hcond m) (fun _ _ _ _ ↦ ?_) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
      (fun _ _ _ hI hm ↦ ⟨low_keep hm rfl m_b9 hlw hI.1, cur_keep hm rfl m_b9 hI.2⟩) h2).mono
      fun st3 h3 ↦ .inr ⟨(acc.1 + wt m0 b * v, n), hn, by rw [hres, rest_some hb hv], ?_⟩
    · wl
    · by_cases hc : b + 1 < 2 ^ hN m0
      · simp only [hc, decide_true, ↓reduceIte] at h3 ⊢
        exact h3
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        exact h3

end

end NativeRustcVmX64.Program.Evaluate
