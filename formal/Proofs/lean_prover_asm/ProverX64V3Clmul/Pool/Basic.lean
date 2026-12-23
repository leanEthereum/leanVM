module

public import Elf.X64.Sym
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# What the pool trampolines' proofs share (x86-64)

- `slice ds i n`: the `n` directives of a block from its `i`th, a block of its own for the executor
  (around an instruction it does not follow); `IsInfixAt.slice` places it.
- `load_eq_wordOf`: an environment's load of `n` bytes is the runtime's little-endian `wordOf` of
  them, so a `WordAt` of the runtime's contracts gives the value of a symbolic load.
-/

namespace ProverX64V3Clmul.Pool

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The `n` directives of `ds` from its `i`th. -/
def slice (ds : List Directive) (i n : Nat) : List Directive := (ds.drop i).take n

end

public section

/-- A slice of a block is at the block's place plus its start. -/
theorem _root_.List.IsInfixAt.slice' {ds P : List Directive} {k : Nat} (h : ds.IsInfixAt P k)
    (i n : Nat) (hi : i ≤ ds.length) : (slice ds i n).IsInfixAt P (k + i) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(ds.drop i).drop n ++ t, ?_⟩
  rw [slice, ← List.append_assoc, List.take_append_drop, ← List.drop_drop, ← ht,
    List.drop_append_of_le_length hi]

theorem natOfBytes_append (l : List UInt8) (x : UInt8) :
    Nat.ofBytes (l ++ [x]) = Nat.ofBytes l + x.toNat * 256 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofBytes]
  | cons b l ih =>
    simp only [Nat.ofBytes, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, List.length_cons, Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega

theorem natOfBytes_map_range (g : Nat → UInt8) (n : Nat) :
    Nat.ofBytes ((List.range n).map g) =
      ((List.range n).map fun i ↦ (g i).toNat * 256 ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      natOfBytes_append, ih, List.sum_append,
      List.length_map, List.length_range]
    simp

/-- **A load is the runtime's word.** -/
theorem load_eq_wordOf [Kraken.Labels] (env : Env) (r off : Nat) {n : Nat} :
    env.load r off n =
      BitVec.ofNat 64 (ProverAsm.Runtime.wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  have ha : ∀ i, env.base r + BitVec.ofNat 64 (off + i) =
      env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := fun i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Env.load, ofBytes_natCast, natOfBytes_map_range, BitVec.ofInt_natCast,
    ProverAsm.Runtime.wordOf]
  simp only [ha]

section
variable [Host] {env : Env}

/-- `exec_then_ro` from a machine state at the block's address. -/
theorem exec_at_ro {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WFRo) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact exec_then_ro hk hx hwf hret hm cont

theorem pc_cond_false {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond c l) next st) (hc : c.eval env = false) : st.pc = next := by
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at h
  exact h

theorem pc_cond_true {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond c l) next st) (hc : c.eval env = true) : st.pc = Kraken.label! l := by
  simp only [PcOk, hc, ↓reduceIte] at h
  exact h

end

end

end ProverX64V3Clmul.Pool
