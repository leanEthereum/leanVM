module

public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Div

/-!
# A block to a panic, under any step relation

`panic_walkR`: `panic_walk` under a step relation `tr` that takes every step reading only `Rd` and writing
only `Wr` (`Elf.X64.Sym.Cfg.Acc`, which has the other steps: `walk_thenR`, `At2.callR`; `step_divAcc` is in
`Elf.X64.Sym.Div`).
-/

namespace NativeRustcX64.Sym

public section

variable [Host] {env : Env} {S : SState}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}
  {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **A block whose only leaf calls `l`** (`panic_walk`), under any step relation `tr` that takes every step
reading only `Rd` and writing only `Wr`, which hold `env`'s regions. -/
theorem panic_walkR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k)
    (hwf : env.WFRo) (hS : stFree none S = true) {j r : Nat} {cs : List (SBool × Bool)} {S' : SState}
    {l : Label} (hw : run code jt cuts j S = some [⟨cs, S', .call l r⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually tr (fun s => s.pc = Kraken.Labels.label! l) st :=
  Cfg.walk_thenR (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hlift hp hw
    ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩ ⟨rfl, trivial⟩ hRd hWr hpc (Match.ret hm hS)
    ⟨fun _ ⟨_, _, hpc'⟩ => .done _ hpc'.1, trivial⟩

end

end NativeRustcX64.Sym
