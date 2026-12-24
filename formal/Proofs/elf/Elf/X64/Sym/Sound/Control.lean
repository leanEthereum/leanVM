module

public import Elf.X64.Sym.Operand

open Kraken.X64 (Operation)

/-!
# Stack and control instructions are sound

`OpOk` for `PUSH`, `POP`, `Jcc` (a conditional exit on Kraken's condition), `JMP`, `CALL` (the
return address pushed: the environment's `ret`, which the exit's `retOf` reads back), `RET` (to
the address popped), `NOP` and alignment padding.
-/

namespace NativeRustcX64.Sym

public section

theorem relTarget_eq {t : RelRegOrMem} {l : Label} (h : relTarget t = some l) :
    t = .rel (.sub (.label l) .after_current_instruction) := by
  unfold relTarget at h
  split at h
  · cases h
    rfl
  · cases h

theorem SState.reg_setReg_of {S : SState} {r : Reg64} {u : Sym} (hu : S.reg r = some u)
    (v : Sym) : (S.setReg r (some v)).reg r = some v := by
  unfold SState.reg SState.setReg at *
  have : r.idx < S.regs.length := by
    rcases Nat.lt_or_ge r.idx S.regs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hu
      cases hu
  show ((S.regs.set r.idx (some v))[r.idx]?).getD none = some v
  rw [List.getElem?_set_self this]
  rfl

theorem SState.storeAt_reg {S S' : SState} {a u : Sym} {n : Nat} (h : S.storeAt a n u = some S')
    (r : Reg64) : S'.reg r = S.reg r := by
  unfold SState.storeAt at h
  cases hacc : S.access a n with
  | none =>
    rw [hacc] at h
    cases hs : S.slots a n with
    | none => rw [hs] at h; cases h
    | some q =>
      rw [hs] at h
      by_cases hro : q.1 ∈ S.roRegions
      · simp [hro] at h
      · simp only [hro, ↓reduceIte, Option.some.injEq] at h
        subst h; rfl
  | some ro =>
    rw [hacc] at h
    by_cases hro : ro.1 ∈ S.roRegions
    · simp [hro] at h
    · simp only [hro, ↓reduceIte, Option.some.injEq] at h
      subst h; rfl

/-- A stack address below a value is not an indexed access. -/
theorem slots_mkSub64 (S : SState) (a : Sym) (c n : Nat) :
    S.slots (mkSub64 a (.lit (c + 1))) n = none := by
  unfold mkSub64
  split
  · rfl
  · split
    · split <;> rfl
    · rw [ite_neg (by simp)]
      split <;> rfl

theorem rel_target [Kraken.Labels] (l : Label) (p : Std.Rco Int64) :
    Int64.ofBitVec
      (p.upper + (ConstExpr.sub (.label l) .after_current_instruction).interp! p).toBitVec =
      Kraken.Labels.label! l := by
  show Int64.ofBitVec (p.upper + (Kraken.Labels.label! l - p.upper)).toBitVec = _
  rw [Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]

variable [Kraken.Labels] {env : Env} {w : Width}

omit [Kraken.Labels] in
theorem asLabel_eq {v : Sym} {l : Label} (h : asLabel v = some l) : v = .label l := by
  cases v <;> cases h
  rfl

/-- An indirect target is accepted only with a proof that the operand is the label's address. -/
theorem Match.target {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {t : RelRegOrMem} {l : Label} (h : S.target t = some l) (p : Std.Rco Int64)
    {ret : BitVec 64 → MachineData → Effects} {post : MachineState → Prop}
    (hret : (ret (Kraken.Labels.label! l).toBitVec m).AllEnv env post) :
    (t.interp m p ret).AllEnv env post := by
  cases t with
  | rel c =>
    obtain he := relTarget_eq h
    cases he
    show (ret (p.upper + (Kraken.Labels.label! l - p.upper)).toBitVec m).AllEnv env post
    rw [Int64.add_comm, Int64.sub_add_cancel]
    exact hret
  | reg r =>
    simp only [SState.target, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hl⟩ := h
    obtain rfl := asLabel_eq hl
    show (ret (m.regs.get r) m).AllEnv env post
    rw [hm.getR hv, low_W64]
    exact hret
  | mem a =>
    simp only [SState.target, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hl⟩ := h
    obtain rfl := asLabel_eq hl
    exact hm.readRM hwf hv p hret

/-- An indirect target given as a symbolic value is Kraken's: the target operand's value is the
value's. -/
theorem Match.targetVal {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {t : RelRegOrMem} {v : Sym} (h : S.targetVal t = some v) (p : Std.Rco Int64)
    {ret : BitVec 64 → MachineData → Effects} {post : MachineState → Prop}
    (hret : (ret (v.eval env) m).AllEnv env post) : (t.interp m p ret).AllEnv env post := by
  cases t with
  | rel c => cases h
  | reg r =>
    simp only [SState.targetVal] at h
    show (ret (m.regs.get r) m).AllEnv env post
    rw [hm.getR h, low_W64]
    exact hret
  | mem a =>
    simp only [SState.targetVal] at h
    exact hm.readRM hwf h p (by rw [low_W64]; exact hret)

theorem ok_push (src : Operand w) : OpOk env (.push src) := by
  intro S S' x m p hwf hm h _
  change Step.push src S = some (S', x) at h
  simp only [Step.push, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, sp, hsp, S₁, hS, rfl, rfl⟩ := h
  have hsp' : (mkSub64 sp (.lit w.bytes)).eval env = m.regs.get64 .rsp - w.bytesv := by
    rw [eval_mkSub64, ← hm.regs .rsp sp hsp]
    rfl
  unfold Operation.interp
  refine hm.readOp hwf hv p ?_
  exact store_All (hm.set64 .rsp fun _ h => by cases h; exact hsp') hwf hsp' hS rfl
    fun _ hm' => done_fall hm'

theorem ok_pop (dst : Dst w) : OpOk env (.pop dst) := by
  intro S S' x m p hwf hm h _
  change Step.pop dst S = some (S', x) at h
  simp only [Step.pop, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨sp, hsp, v, hv, S₁, hS, rfl, rfl⟩ := h
  unfold Operation.interp
  refine load_All hm hwf (hm.regs .rsp sp hsp).symm hv fun hlt => ?_
  have hm₁ := hm.set64 .rsp (v := some (mkAdd64 sp (.lit w.bytes)))
    (x := m.regs.get64 .rsp + w.bytesv) fun _ h => by
      cases h
      rw [eval_mkAdd64, ← hm.regs .rsp sp hsp]
      rfl
  exact hm₁.writeDst hwf hS (ext_low_of_lt w hlt).symm p fun _ hm' => done_fall hm'

theorem ok_jcc (cc : CondCode) (l : Label) : OpOk env (.jcc cc l : Operation w) := by
  intro S S' x m p hwf hm h _
  change (do let c ← condSym cc S.flags; some (S, Exit.cond c l)) = some (S', x) at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨c, hc, rfl, rfl⟩ := h
  have := eval_condSym env hm.flags hc
  unfold Operation.interp
  show Kraken.Effects.AllEnv env _ (if cc.interp m.status then _ else _)
  split
  · exact ⟨hm, by simp only [PcOk, *, ite_true]⟩
  · exact ⟨hm, by simp only [PcOk, *, ite_false, Bool.false_eq_true]⟩

theorem ok_jmp (t : RelRegOrMem) : OpOk env (.jmp t : Operation w) := by
  intro S S' x m p hwf hm h _
  change (do let l ← S.target t; some (S, Exit.jump l)) = some (S', x) at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨l, hl, rfl, rfl⟩ := h
  unfold Operation.interp
  exact hm.target hwf hl p ⟨hm, Int64.ofBitVec_toBitVec _⟩

theorem ok_call (t : RelRegOrMem) : OpOk env (.call t : Operation w) := by
  intro S S' x m p hwf hm h hret
  change Step.call t S = some (S', x) at h
  simp only [Step.call, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨l, hl, sp, hsp, S₁, hS, rfl, rfl⟩ := h
  have hr := hret l rfl
  have hsp' : (mkSub64 sp (.lit 8)).eval env = m.regs.get64 .rsp - Width.W64.bytesv := by
    rw [eval_mkSub64, ← hm.regs .rsp sp hsp]
    rfl
  unfold Operation.interp
  refine hm.target hwf hl p ?_
  refine store_All (hm.set64 .rsp fun _ h => by cases h; exact hsp') hwf hsp' hS
    (x := p.upper.toBitVec) (by rw [low_W64]; exact hr) fun m₂ hm₂ => ?_
  refine ⟨hm₂, Int64.ofBitVec_toBitVec _, ?_⟩
  have hreg : S₁.reg .rsp = some (mkSub64 sp (.lit 8)) := by
    rw [SState.storeAt_reg hS, SState.reg_setReg_of hsp]
  have hb : bytesOf env.ret 0 8 = env.ret := by
    apply BitVec.eq_of_toNat_eq
    simp only [bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have := env.ret.isLt
    omega
  obtain ⟨hl8, -⟩ := hm₂.loadOne hwf
    (SState.storeAt_loadOne hS (slots_mkSub64 _ _ _ _) (by decide)) (by decide)
  rw [← hm₂.regs .rsp _ hreg, eval_mkBytes] at hl8
  change _ = some ((bytesOf env.ret 0 8).toNat : Int) at hl8
  rw [hb] at hl8
  rw [retOf_of_loadInt hl8, hr, Int64.ofBitVec_toBitVec]

/-- `call` through a symbolic target: the machine goes to the value's address, the return address
pushed. -/
theorem ok_callVal {t : RelRegOrMem} {S S' : SState} {v : Sym} {m : MachineData} {p : Std.Rco Int64}
    (hwf : env.WFRo) (hm : Match env S m) (h : Step.callVal t S = some (S', v))
    (hr : env.ret = p.upper.toBitVec) :
    ((Operation.call t : Operation w).interp p m (fun m' => .done ⟨m', p.upper⟩)
      (fun a m' => .done ⟨m', a⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ st.pc = Int64.ofBitVec (v.eval env) ∧
        retOf st.data = p.upper) := by
  simp only [Step.callVal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨tv, htv, sp, hsp, S₁, hS, rfl, rfl⟩ := h
  have hsp' : (mkSub64 sp (.lit 8)).eval env = m.regs.get64 .rsp - Width.W64.bytesv := by
    rw [eval_mkSub64, ← hm.regs .rsp sp hsp]
    rfl
  unfold Operation.interp
  refine hm.targetVal hwf htv p ?_
  refine store_All (hm.set64 .rsp fun _ h => by cases h; exact hsp') hwf hsp' hS
    (x := p.upper.toBitVec) (by rw [low_W64]; exact hr) fun m₂ hm₂ => ?_
  refine ⟨hm₂, rfl, ?_⟩
  have hreg : S₁.reg .rsp = some (mkSub64 sp (.lit 8)) := by
    rw [SState.storeAt_reg hS, SState.reg_setReg_of hsp]
  have hb : bytesOf env.ret 0 8 = env.ret := by
    apply BitVec.eq_of_toNat_eq
    simp only [bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have := env.ret.isLt
    omega
  obtain ⟨hl8, -⟩ := hm₂.loadOne hwf
    (SState.storeAt_loadOne hS (slots_mkSub64 _ _ _ _) (by decide)) (by decide)
  rw [← hm₂.regs .rsp _ hreg, eval_mkBytes] at hl8
  change _ = some ((bytesOf env.ret 0 8).toNat : Int) at hl8
  rw [hb] at hl8
  rw [retOf_of_loadInt hl8, hr, Int64.ofBitVec_toBitVec]

/-- `jmp` through a symbolic target: the machine goes to the value's address. -/
theorem ok_jmpVal {t : RelRegOrMem} {S : SState} {v : Sym} {m : MachineData} {p : Std.Rco Int64}
    (hwf : env.WFRo) (hm : Match env S m) (h : Step.jmpVal t S = some v) :
    ((Operation.jmp t : Operation w).interp p m (fun m' => .done ⟨m', p.upper⟩)
      (fun a m' => .done ⟨m', a⟩)).AllEnv env
      (fun st => Match env S st.data ∧ st.pc = Int64.ofBitVec (v.eval env)) := by
  unfold Operation.interp
  exact hm.targetVal hwf h p ⟨hm, rfl⟩

theorem ok_ret : OpOk env (.ret : Operation w) := by
  intro S S' x m p hwf hm h _
  change Step.ret S = some (S', x) at h
  simp only [Step.ret, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨sp, hsp, a, ha, rfl, rfl⟩ := h
  unfold Operation.interp
  refine load_All (w := .W64) hm hwf (hm.regs .rsp sp hsp).symm ha fun _ => ?_
  refine ⟨hm.set64 .rsp (x := m.regs.get64 .rsp + 8) fun _ h => ?_, ?_⟩
  · cases h
    rw [eval_mkAdd64, ← hm.regs .rsp sp hsp]
    rfl
  · show Int64.ofBitVec (low .W64 (a.eval env)) = _
    rw [low_W64]

theorem ok_nop : OpOk env (.nop : Operation w) := by
  intro S S' x m p _ hm h _
  cases h
  exact done_fall hm

/-- A fence orders nothing on a single thread. -/
theorem ok_fence (k : FenceKind) : OpOk env (.fence k : Operation w) := by
  intro S S' x m p _ hm h _
  cases h
  exact done_fall hm

end

end NativeRustcX64.Sym
