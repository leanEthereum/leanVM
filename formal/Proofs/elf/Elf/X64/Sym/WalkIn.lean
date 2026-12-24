module

public import Elf.X64.Sym.WalkAcc
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# Blocks and walks under the runtime contracts' access check

`step1Acc Rd Wr exe` (`Elf.X64.Sym.Access`) is the runtime contracts' `ProverAsm.Runtime.step1In exe
Rd Wr` (`step1Acc_iff`). So a walk the symbolic executor runs reaches its leaves under `step1In`
(`run_reachesIn`, the generic lemma a callee's confined contract reruns its proof through), as does
a block (`exec_soundIn`), for any `Rd` holding every byte of every region of the environment, the
read-only ones included, and any `Wr` holding every byte of every writable region. The other walk
and block lemmas are `Elf.X64.Sym.WalkAcc`'s, moved here by `Eventually.toIn`.
-/

namespace NativeRustcX64.Sym

open ProverAsm.Runtime (AllIn step1In)

public section

variable {env : Env} {Rd Wr : BitVec 64 → Prop}

/-- `AllAcc` is the runtime contracts' `AllIn`. -/
theorem _root_.Kraken.Effects.allAcc_iff {post : MachineState → Prop} {e : Effects} :
    e.AllAcc Rd Wr post ↔ AllIn Rd Wr post e := by
  induction e with
  | done a => exact .rfl
  | @undefined _ _ cont ih => exact forall_congr' fun v => ih v
  | require_read_access sp cont ih => exact and_congr .rfl (ih ())
  | require_write_access sp cont ih => exact and_congr .rfl (ih ())
  | require_exec_access p cont ih => exact ih ()
  | _ => exact .rfl

/-- `step1Acc` is the runtime contracts' `step1In`. -/
theorem step1Acc_iff {exe : Executable} {s : MachineState} {post : MachineState → Prop} :
    step1Acc Rd Wr exe s post ↔ step1In exe Rd Wr s post :=
  Kraken.Effects.allAcc_iff

/-- A run under `step1Acc` is a run under `step1In`. -/
theorem _root_.Eventually.toIn {exe : Executable} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr exe) P s) : Eventually (step1In exe Rd Wr) P s :=
  Eventually.of_imp (fun _ _ h => step1Acc_iff.mp h) h

/-- A run under `step1In` is a run under `step1Acc`. -/
theorem _root_.Eventually.ofIn {exe : Executable} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1In exe Rd Wr) P s) : Eventually (step1Acc Rd Wr exe) P s :=
  Eventually.of_imp (fun _ _ h => step1Acc_iff.mpr h) h

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk's leaves, reached, within `Rd` and `Wr`**: from a state `S` describes at directive `i`,
the machine reaches one of the leaves (`run_reaches`), each step reading only bytes of `Rd` and writing
only bytes of `Wr`, for `Rd` holding every byte of every region of `env` and `Wr` every byte of every
writable region. -/
theorem run_reachesIn (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually (step1In Host.exe Rd Wr) (fun st ↦ ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ :=
  (run_reachesAcc hp hw hwf hret hm hRd hWr).toIn

/-- **The symbolic executor is sound within `Rd` and `Wr`** (`exec_sound`): each step of the block
reads only bytes of `Rd` and writes only bytes of `Wr`. -/
theorem exec_soundIn {ds : List Directive} (hk : ds.IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually (step1In Host.exe Rd Wr) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + ds.length)) st) ⟨m, Host.addrOf k⟩ :=
  (exec_soundAcc hk hx hwf hret hm hRd hWr).toIn

end

end

end NativeRustcX64.Sym
