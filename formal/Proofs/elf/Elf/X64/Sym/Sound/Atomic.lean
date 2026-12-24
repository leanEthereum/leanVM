module

public import Elf.X64.Sym.Sound.Data
public import Elf.X64.Sym.Flags

open Kraken.X64 (Operation)

/-!
# Atomic read-modify-writes are sound

`OpOk` for `LOCK INC`, `LOCK DEC`, `LOCK XADD`, `LOCK CMPXCHG` (when it succeeds, RAX being the word), `XCHG` with
memory, and `PAUSE`. One thread: the lock changes nothing, and `rmw_All` reads Kraken's
`MachineData.rmw` as a load and a store, as the symbolic executor does.
-/

namespace NativeRustcX64.Sym

public section

variable [Kraken.Labels] {env : Env} {w : Width}

/-- **A read-modify-write Kraken performs where the symbolic executor loads `old` and stores `u`** at
`a`: the operation `op` takes the word loaded to the word stored, and `ret` gets the old word and the
machine after the store. -/
theorem rmw_All {S S' : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {A : BitVec 64} {a old u : Sym} (hA : a.eval env = A) (hl : S.loadAt a w.bytes = some old)
    (hs : S.storeAt a w.bytes u = some S') {op : w.type → Option w.type}
    (hop : op (low w (old.eval env)) = some (low w (u.eval env)))
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : Match env S' { m with dmem := Mem.storeInt m.dmem A w.bytes (low w (u.eval env)).toInt } →
      (ret (low w (old.eval env))
        { m with dmem := Mem.storeInt m.dmem A w.bytes (low w (u.eval env)).toInt }).AllEnv env post) :
    (m.rmw A w op ret).AllEnv env post := by
  obtain ⟨hld, hlt⟩ := hm.loadAt hwf hl (bytes_le w)
  obtain ⟨-, hm1⟩ := hm.storeAt hwf hs (bytes_pos w) (bytes_le w) (low w (u.eval env)).toInt
    (store_bytes w (u.eval env))
  have hrd := hm.loadAt_rd hwf hl
  have hwr := hm.storeAt_wr hwf hs
  rw [hA] at hld hm1 hrd hwr
  unfold MachineData.rmw Kraken.Effects.rmw
  refine Kraken.Effects.AllAcc.read hrd (Kraken.Effects.AllAcc.write hwr ?_)
  rw [hld]
  dsimp only
  rw [ofInt_toNat_low, hop]
  exact hret hm1

/-- **A read-modify-write whose operation refuses** (`op` of the word is none): memory is unchanged,
`ret` gets the old word and the machine. -/
theorem rmw_none_All {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {A : BitVec 64} {a old : Sym} (hA : a.eval env = A) (hl : S.loadAt a w.bytes = some old)
    {op : w.type → Option w.type} (hop : op (low w (old.eval env)) = none)
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hwr : ∀ j < w.bytes, env.Wr (A + BitVec.ofNat 64 j))
    (hret : (ret (low w (old.eval env)) m).AllEnv env post) : (m.rmw A w op ret).AllEnv env post := by
  obtain ⟨hld, hlt⟩ := hm.loadAt hwf hl (bytes_le w)
  have hrd := hm.loadAt_rd hwf hl
  rw [hA] at hld hrd
  unfold MachineData.rmw Kraken.Effects.rmw
  refine Kraken.Effects.AllAcc.read hrd (Kraken.Effects.AllAcc.write hwr ?_)
  rw [hld]
  dsimp only
  rw [ofInt_toNat_low, hop]
  exact hret

theorem ok_lockInc (a : AddrExpr) : OpOk env (.lock .inc a : Operation w) := by
  intro S S' x m p hwf hm h _
  change Step.lockIncDec w true a S = some (S', x) at h
  simp only [Step.lockIncDec, Option.bind_eq_bind, Option.bind_eq_some_iff, fall,
    Option.some.injEq, Prod.mk.injEq, ite_true] at h
  obtain ⟨xa, hx, old, hold, S₁, hS, rfl, rfl⟩ := h
  have hr : (mkBin .add w old (.lit 1)).eval env = ext w (low w (old.eval env) + 1) := by
    rw [eval_mkBin]
    simp only [BinOp.apply, Sym.eval, low_one]
    rfl
  have hA := hm.addr hx p
  unfold Operation.interp
  refine rmw_All hm hwf hA.symm hold hS (op := fun a => some (a + 1)) (by rw [hr, low_ext]) fun hm1 => ?_
  exact done_fall (hm1.setFlags _ (flagsOk_result env hr (rem := ⟨_, _, _⟩)
    (fun c hc => hm.flags.1 c hc) (fun _ h => by cases h; rw [eval_mkCmp]; rfl)))

theorem ok_lockDec (a : AddrExpr) : OpOk env (.lock .dec a : Operation w) := by
  intro S S' x m p hwf hm h _
  change Step.lockIncDec w false a S = some (S', x) at h
  simp only [Step.lockIncDec, Option.bind_eq_bind, Option.bind_eq_some_iff, fall,
    Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ite_false] at h
  obtain ⟨xa, hx, old, hold, S₁, hS, rfl, rfl⟩ := h
  have hr : (mkBin .sub w old (.lit 1)).eval env = ext w (low w (old.eval env) - 1) := by
    rw [eval_mkBin]
    simp only [BinOp.apply, Sym.eval, low_one]
    rfl
  have hA := hm.addr hx p
  unfold Operation.interp
  refine rmw_All hm hwf hA.symm hold hS (op := fun a => some (a - 1)) (by rw [hr, low_ext]) fun hm1 => ?_
  exact done_fall (hm1.setFlags _ (flagsOk_result env hr (rem := ⟨_, _, _⟩)
    (fun c hc => hm.flags.1 c hc) (fun _ h => by cases h; rw [eval_mkCmp]; rfl)))

theorem ok_lockCmpxchg (src : Reg w) (a : AddrExpr) : OpOk env (.lock (.cmpxchg src) a : Operation w) := by
  intro S S' x m p hwf hm h _
  change Step.lockCmpxchgEq src a S = some (S', x) at h
  simp only [Step.lockCmpxchgEq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xa, hx, acc, hacc, old, hold, v, hv, h⟩ := h
  split at h
  · rename_i heq
    subst heq
    simp only [Option.bind_eq_some_iff, fall, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨S₁, hS, rfl, rfl⟩ := h
    have hA := hm.addr hx p
    have hrax : m.regs.get (Reg.low .rax w) = low w (acc.eval env) := hm.getR (by simpa [SState.getR] using hacc)
    have hsrc : m.regs.get src = low w (v.eval env) := hm.getR hv
    unfold Operation.interp
    refine rmw_All hm hwf hA.symm hold hS
      (op := fun a => if a == m.regs.get (Reg.low .rax w) then some (m.regs.get src) else none)
      (by rw [hrax, hsrc]; simp) fun hm1 => ?_
    refine done_fall ?_
    simp only [hrax, beq_self_eq_true, ite_true]
    refine hm1.setFlags _ ⟨nofun, fun b hb => ?_, nofun, nofun⟩
    cases hb
    simp [StatusFlags.from_result, SBool.eval]
  · cases h

/-- **`lock cmpxchg`, either way**: the machine reaches the state where RAX is the word, with the store, or
the other one, according to `c`. -/
theorem ok_lockCmpxchgFork {src : Reg w} {a : AddrExpr} {S St Sf : SState} {c : SBool}
    {m : MachineData} (p : Std.Rco Int64) (hwf : env.WFRo) (hm : Match env S m)
    (h : Step.lockCmpxchgFork src a S = some (St, Sf, c)) :
    ((Operation.lock (.cmpxchg src) a : Operation w).interp p m
      (fun m' => .done ⟨m', p.upper⟩) (fun a m' => .done ⟨m', a⟩)).AllEnv env
      (fun st => ((Match env St st.data ∧ c.eval env = true) ∨ (Match env Sf st.data ∧ c.eval env = false)) ∧
        st.pc = p.upper) := by
  simp only [Step.lockCmpxchgFork, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨xa, hx, acc, hacc, old, hold, v, hv, S₁, hS, S₂, hS2, rfl, rfl, rfl⟩ := h
  have hA := hm.addr hx p
  have hrax : m.regs.get (Reg.low .rax w) = low w (acc.eval env) :=
    hm.getR (by simpa [SState.getR] using hacc)
  have hsrc : m.regs.get src = low w (v.eval env) := hm.getR hv
  obtain ⟨-, hlt⟩ := hm.loadAt hwf hold (bytes_le w)
  have hc : (mkCmp .eq w acc old).eval env = (low w (acc.eval env) == low w (old.eval env)) := by
    rw [eval_mkCmp]
    rfl
  unfold Operation.interp
  by_cases hq : (low w (acc.eval env) == low w (old.eval env)) = true
  · have heq : low w (old.eval env) = low w (acc.eval env) := (beq_iff_eq.mp hq).symm
    refine rmw_All hm hwf hA.symm hold hS
      (op := fun a => if a == m.regs.get (Reg.low .rax w) then some (m.regs.get src) else none)
      (by rw [hrax, hsrc, heq]; simp) fun hm1 => ?_
    refine ⟨.inl ⟨?_, by rw [hc]; exact hq⟩, rfl⟩
    simp only [hrax, heq, beq_self_eq_true, ite_true]
    refine hm1.setFlags _ ⟨nofun, fun b hb => ?_, nofun, nofun⟩
    cases hb
    simp [StatusFlags.from_result, SBool.eval]
  · have hq' : (low w (acc.eval env) == low w (old.eval env)) = false := by simpa using hq
    have hne : low w (old.eval env) ≠ low w (acc.eval env) := fun h' => by
      rw [h'] at hq'; simp at hq'
    refine rmw_none_All hm hwf hA.symm hold
      (op := fun a => if a == m.regs.get (Reg.low .rax w) then some (m.regs.get src) else none)
      (by rw [hrax]; simp [hne]) (by rw [hA]; exact hm.storeAt_wr hwf hS) ?_
    refine ⟨.inr ⟨?_, by rw [hc]; exact hq'⟩, rfl⟩
    simp only [hrax, beq_iff_eq, hne, ite_false]
    refine (hm.setR hS2 (ext_low_of_lt w hlt).symm).setFlags _ ⟨nofun, fun b hb => ?_, nofun, nofun⟩
    cases hb
    simp only [StatusFlags.from_result, SBool.eval]
    have : low w (acc.eval env) - low w (old.eval env) ≠ 0 := fun h0 =>
      hne ((bv_sub_eq_zero _ _).mp h0).symm
    simpa using this

theorem ok_xchgMem (a : AddrExpr) (src : Reg w) : OpOk env (.xchg (.mem a) src : Operation w) := by
  intro S S' x m p hwf hm h _
  change Step.xchgMem a src S = some (S', x) at h
  simp only [Step.xchgMem, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨xa, hx, old, hold, v, hv, S₁, hS, S₂, hS2, rfl, rfl⟩ := h
  have hA := hm.addr hx p
  have hsrc : m.regs.get src = low w (v.eval env) := hm.getR hv
  obtain ⟨-, hlt⟩ := hm.loadAt hwf hold (bytes_le w)
  unfold Operation.interp
  refine rmw_All hm hwf hA.symm hold hS (op := fun _ => some (m.regs.get src)) (by rw [hsrc]) fun hm1 => ?_
  exact done_fall (hm1.setR hS2 (ext_low_of_lt w hlt).symm)

theorem ok_lockXadd (src : Reg w) (a : AddrExpr) : OpOk env (.lock (.xadd src) a : Operation w) := by
  intro S S' x m p hwf hm h _
  change Step.lockXadd src a S = some (S', x) at h
  simp only [Step.lockXadd, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨xa, hx, old, hold, v, hv, S₁, hS, S₂, hS2, rfl, rfl⟩ := h
  have hA := hm.addr hx p
  have hsrc : m.regs.get src = low w (v.eval env) := hm.getR hv
  obtain ⟨-, hlt⟩ := hm.loadAt hwf hold (bytes_le w)
  unfold Operation.interp
  refine rmw_All hm hwf hA.symm hold hS (op := fun a => some (a + m.regs.get src))
    (by rw [hsrc, eval_mkBin]; simp only [BinOp.apply, low_ext]) fun hm1 => ?_
  exact done_fall ((hm1.setFlags _ (flagsOk_unknown _)).setR hS2 (ext_low_of_lt w hlt).symm)

theorem ok_pause : OpOk env (.pause : Operation w) := by
  intro S S' x m p _ hm h _
  cases h
  exact done_fall hm

end

end NativeRustcX64.Sym
