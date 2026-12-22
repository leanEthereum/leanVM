module

public import NativeRustcVmX64.Field.LinSound
public import Elf.X64.Sym.Tactic
public meta import Elf.X64.Sym.Tactic

/-!
# Blocks in parts

rustc's `kmul` and the portable `clmul` reuse each bit reversal and product several times, so
the symbolic value of a whole block repeats them as a tree. They are run in parts
(`slice`, its place in the program `IsInfixAt.slice`), each part's result named (`sym_part`), and
between two parts a register replaced by a variable of the environment equal to its value
(`Match.abs`, `Match.absRev`, by `Lin.check`, `Lin.checkRev`): the next part sees the variable.

`sym_part` binds the outgoing state and exit of a successful run (`Elf.X64.Sym.Tactic`), with its
equation checked by the kernel.
-/

namespace NativeRustcVmX64.Field

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The `n` directives of `ds` from its `i`th. -/
def slice (ds : List Directive) (i n : Nat) : List Directive := (ds.drop i).take n

end

public section

/-- A slice of a block is at the block's place plus its start. -/
theorem _root_.List.IsInfixAt.slice {ds P : List Directive} {k : Nat} (h : ds.IsInfixAt P k)
    (i n : Nat) (hi : i ≤ ds.length) : (Field.slice ds i n).IsInfixAt P (k + i) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(ds.drop i).drop n ++ t, ?_⟩
  rw [Field.slice, ← List.append_assoc, List.take_append_drop, ← List.drop_drop, ← ht,
    List.drop_append_of_le_length hi]

/-- **A register abstracted**: a register whose value `check` finds equal to `t`'s may be
replaced by a variable holding `t`'s value. -/
theorem _root_.NativeRustcX64.Sym.Match.abs [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Reg64} {fuel i : Nat} {t : Sym}
    (hc : (S.reg r).map (fun v ↦ Lin.check fuel v t) = some true) (ht : t.eval env = env.vars i) :
    Match env (S.setReg r (some (.var i))) m := by
  obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp hc
  refine hm.withReg ?_
  rw [hm.regs r v hv, Lin.eval_eq_of_check hcv env, ht]
  rfl

/-- **A register abstracted**, its value the reversal of `t`'s. -/
theorem _root_.NativeRustcX64.Sym.Match.absRev [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Reg64} {fuel i : Nat} {t : Sym}
    (hc : (S.reg r).map (fun v ↦ Lin.checkRev fuel v t) = some true)
    (ht : (t.eval env).reverse = env.vars i) :
    Match env (S.setReg r (some (.var i))) m := by
  obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp hc
  refine hm.withReg ?_
  rw [hm.regs r v hv, Lin.eval_eq_of_checkRev hcv env, ht]
  rfl

/-- A register's value, by `check`. -/
theorem _root_.NativeRustcX64.Sym.Match.reg_check [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Reg64} {fuel : Nat} {t : Sym}
    (hc : (S.reg r).map (fun v ↦ Lin.check fuel v t) = some true) :
    m.regs.get64 r = t.eval env := by
  obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp hc
  rw [hm.regs r v hv, Lin.eval_eq_of_check hcv env]

end

end NativeRustcVmX64.Field
