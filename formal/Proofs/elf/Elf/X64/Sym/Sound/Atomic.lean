module

public import Elf.X64.Sym.Sound.Data
public import Elf.X64.Sym.Flags

/-!
# Atomic read-modify-writes are sound

`OpOk` for `LOCK INC`, `LOCK DEC`, `LOCK CMPXCHG` (when it succeeds, RAX being the word), `XCHG` with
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
        { m with dmem := Mem.storeInt m.dmem A w.bytes (low w (u.eval env)).toInt }).All post) :
    (m.rmw A w op ret).All post := by
  obtain ⟨hld, hlt⟩ := hm.loadAt hwf hl (bytes_le w)
  obtain ⟨-, hm1⟩ := hm.storeAt hwf hs (bytes_pos w) (bytes_le w) (low w (u.eval env)).toInt
    (store_bytes w (u.eval env))
  rw [hA] at hld hm1
  unfold MachineData.rmw Kraken.Effects.rmw
  rw [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access, hld]
  dsimp only
  rw [ofInt_toNat_low, hop]
  exact hret hm1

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

theorem ok_pause : OpOk env (.pause : Operation w) := by
  intro S S' x m p _ hm h _
  cases h
  exact done_fall hm

end

end NativeRustcX64.Sym
