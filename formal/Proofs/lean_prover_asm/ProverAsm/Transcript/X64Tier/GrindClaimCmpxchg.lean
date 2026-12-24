module

public import Elf.X64.Sym.Walk
import all Kraken.X64.Semantics

open Kraken.X64 (Operation)

/-!
# `lock cmpxchg` that succeeds, by hand

The symbolic executor (`Elf.X64.Sym.Exec`) has no step for `lock cmpxchg`. The grind's closure
(`GrindClaim.lean`) runs one, on a word it has just loaded into RAX: the exchange succeeds. This
file states that case once, self-contained, so that it can move into the executor:

- `cmpxchgEq S src a`: the symbolic effect when RAX is, as a symbolic value, the word the
  destination holds: `src` stored there, ZF set, the other flags unknown;
- `ok_cmpxchgEq`: Kraken's semantics of `lock cmpxchg src, a` (`Operation.lock`, `MachineData.rmw`)
  ends, falling through, in a state that `cmpxchgEq` describes;
- `cmpxchgEq_step`: the same for the directive at its address in the program.
-/

namespace NativeRustcX64.Sym

public section

variable [Kraken.Labels] {env : Env}

/-- **`lock cmpxchg src, a` when RAX is the destination's word**: the word `src` stored at `a`,
ZF set, the other flags unknown; `none` unless RAX is, symbolically, the destination's load. -/
@[expose] def cmpxchgEq (S : SState) (src : Reg .W64) (a : AddrExpr) : Option SState := do
  let x ← S.addr a
  let acc ← S.reg .rax
  let old ← S.loadAt x 8
  let v ← S.getR src
  if acc = old then
    let S' ← S.storeAt x 8 v
    some (S'.setFlags { cf := none, zf := some (.lit true), sf := none, of := none })
  else none

/-- **The exchange succeeds**: from a state `S` describes, Kraken's `lock cmpxchg src, a` falls
through to a state `cmpxchgEq S src a` describes. -/
theorem ok_cmpxchgEq {src : Reg .W64} {a : AddrExpr} {S S' : SState} {m : MachineData}
    (p : Std.Rco Int64) (hwf : env.WFRo) (hm : Match env S m) (h : cmpxchgEq S src a = some S') :
    ((Operation.lock (.cmpxchg src) a : Operation .W64).interp p m
      (fun m' => .done ⟨m', p.upper⟩) (fun a m' => .done ⟨m', a⟩)).All
      (fun st => Match env S' st.data ∧ st.pc = p.upper) := by
  simp only [cmpxchgEq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, acc, hacc, old, hold, v, hv, h⟩ := h
  split at h
  · rename_i heq
    subst heq
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨S1, hs, rfl⟩ := h
    have hA := hm.addr hx p
    obtain ⟨hl, -⟩ := hm.loadAt hwf hold (by decide)
    obtain ⟨-, hm1⟩ := hm.storeAt hwf hs (by decide) (by decide) (low .W64 (v.eval env)).toInt
      (store_bytes .W64 _)
    have hrax : m.regs.get (Reg.low .rax .W64) = acc.eval env := by
      rw [hm.getR (r := Reg.low .rax .W64) (u := acc) (by simpa [SState.getR] using hacc)]
      exact low_W64 _
    have hsrc : m.regs.get src = v.eval env := by rw [hm.getR hv]; exact low_W64 _
    dsimp only [Operation.interp, MachineData.rmw, Kraken.Effects.rmw]
    rw [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access, hA, hl]
    have hold' : (BitVec.ofInt 64 ((acc.eval env).toNat : Int) : BitVec 64) = acc.eval env := by
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [hold', hrax, hsrc, beq_self_eq_true, ite_true]
    refine ⟨?_, rfl⟩
    refine hm1.setFlags _ ⟨nofun, fun b hb => ?_, nofun, nofun⟩
    cases hb
    simp [StatusFlags.from_result, SBool.eval]
  · cases h

end

public section
variable [Host] {env : Env}

/-- An instruction's step, from its operation's semantics. -/
theorem step_of_op {w : Width} {op : Operation w} {ds : List Directive} {k : Nat}
    (hk : (Kraken.Directive.instr (.regular .W64 w op) :: ds).IsInfixAt Host.prog k) {m : MachineData}
    {post : MachineState → Prop}
    (h : (op.interp ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
      (fun m' => .done ⟨m', Host.addrOf (k + 1)⟩) (fun a m' => .done ⟨m', a⟩)).All post) :
    Eventually (step1 Host.exe) post ⟨m, Host.addrOf k⟩ :=
  Host.eventually_of_interp hk h

/-- **The directive `lock cmpxchg src, a`** at directive `i` of code placed at `k`: from a state
`S` describes, the machine reaches the next directive in a state `cmpxchgEq S src a` describes. -/
theorem cmpxchgEq_step {code ds : List Directive} {k i : Nat} (hp : Placed code k)
    {src : Reg .W64} {a : AddrExpr}
    (hd : code.drop i = .instr (.regular .W64 .W64 (.lock (.cmpxchg src) a)) :: ds)
    {S S' : SState} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : cmpxchgEq S src a = some S') :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + i + 1))
      ⟨m, Host.addrOf (k + i)⟩ :=
  step_of_op (List.IsInfixAt.trans ⟨[], by rw [hd, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _))
    (ok_cmpxchgEq ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm h)

end

end NativeRustcX64.Sym
