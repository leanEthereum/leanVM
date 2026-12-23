module

public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Run

/-!
# Blocks and walks with their accesses in given bytes

A block or a walk the symbolic executor runs reads only bytes of its environment's regions and writes
only bytes of its writable regions (`exec_soundE`, `run_reachesE`). Here that is stated for any sets
`Rd` and `Wr` (`step1Acc`), `Rd` holding every byte of every region of `env`, the read-only ones
included, and `Wr` every byte of every writable region:

- `run_reachesAcc`: a walk reaches its leaves (`run_reaches`), each step within `Rd` and `Wr`;
- `walk_thenAcc`, `walk_casesAcc`: a walk, then a continuation (`walk_then`, `walk_cases`);
- `exec_soundAcc`, `exec_thenAcc`, `exec_atAcc`: a block (`exec_sound`, `exec_then`, `exec_at`), as a
  `sym_part` or `sym_block` run.

Proofs that compose walks of several environments widen each to common sets (`Eventually.accMono`).
`Elf.X64.Sym.WalkIn` states them with the runtime contracts' `step1In`.
-/

namespace NativeRustcX64.Sym

public section

variable {env : Env} {Rd Wr : BitVec 64 → Prop} [Host]
variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk's leaves, reached, within `Rd` and `Wr`**: from a state `S` describes at directive `i`,
the machine reaches one of the leaves (`run_reaches`), each step reading only bytes of `Rd` and writing
only bytes of `Wr`, for `Rd` holding every byte of every region of `env` and `Wr` every byte of every
writable region. -/
theorem run_reachesAcc (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ :=
  (run_reachesE hp hw hwf hret hm).accMono (Env.rd_sub hRd) (Env.wr_sub hWr)

/-- `walk_then` within `Rd` and `Wr` (`run_reachesAcc`). -/
theorem walk_thenAcc (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1Acc Rd Wr Host.exe) R st')
      lv) :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact eventually_trans _ _ _ _ (run_reachesAcc hp hw hwf (fun _ h => mem_of_allOf hret h) hm hRd hWr)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- `walk_cases` within `Rd` and `Wr` (`run_reachesAcc`). -/
theorem walk_casesAcc (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact eventually_trans _ _ _ _ (run_reachesAcc hp hw hwf hret hm hRd hWr)
    fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

/-- **The symbolic executor is sound within `Rd` and `Wr`** (`exec_sound`): each step of the block
reads only bytes of `Rd` and writes only bytes of `Wr`. -/
theorem exec_soundAcc {ds : List Directive} {k : Nat} (hk : ds.IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + ds.length)) st) ⟨m, Host.addrOf k⟩ :=
  (exec_soundE hk hx hwf hret hm).accMono (Env.rd_sub hRd) (Env.wr_sub hWr)

/-- `exec_then` within `Rd` and `Wr` (`exec_soundAcc`). -/
theorem exec_thenAcc {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {m : MachineData}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WFRo) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    (cont : ∀ st, Match env S' st.data → PcOk env x (Host.addrOf (k + ds.length)) st →
      Eventually (step1Acc Rd Wr Host.exe) R st) :
    Eventually (step1Acc Rd Wr Host.exe) R ⟨m, Host.addrOf k⟩ :=
  eventually_trans _ _ _ _ (exec_soundAcc hk hx hwf hret hm hRd hWr) fun st h => cont st h.1 h.2

/-- `exec_at` within `Rd` and `Wr` (`exec_soundAcc`). -/
theorem exec_atAcc {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WFRo) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_thenAcc hk hx hwf hret hm hRd hWr cont

end

end NativeRustcX64.Sym
