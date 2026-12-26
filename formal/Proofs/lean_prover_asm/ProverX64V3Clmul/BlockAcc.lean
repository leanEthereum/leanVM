module

public import ProverX64V3Clmul.Block
public import Elf.X64.Sym.Sound
public import Elf.X64.Sym.Cfg.Acc
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# A block that accesses no memory, run on the machine within any bytes (x86-64)

`eventuallyAcc_of_directives` is `eventually_of_directives` for a confined run (`step1Acc Rd Wr`): the field tactics prove a
block's run without a word on its accesses, and a block of instructions on registers alone (`NoMem`) has none.
-/

namespace ProverX64V3Clmul

open NativeRustc NativeRustcX64 NativeRustcX64.Sym

public section

/-- The directive `d` accesses no memory: it hands its successor a state, and asks for nothing. -/
@[expose] def NoMem [Kraken.Labels] (d : Directive) : Prop :=
  ∀ (Rd Wr : BitVec 64 → Prop) (m : MachineData) (p : Std.Rco Int64) (next₁ next₂ : MachineData → Effects)
    (jmp₁ jmp₂ : Int64 → MachineData → Effects) (P Q : MachineState → Prop),
    (∀ m₁, (next₁ m₁).All P → (next₂ m₁).AllAcc Rd Wr Q) →
      (d.interp m p next₁ jmp₁).All P → (d.interp m p next₂ jmp₂).AllAcc Rd Wr Q

variable [Host] {Rd Wr : BitVec 64 → Prop}

/-- **`eventually_of_directives` for a block that accesses no memory**: the run is within any `Rd` and `Wr`. -/
theorem eventuallyAcc_of_directives : ∀ {ds : List Directive} {k : Nat}, ds.IsInfixAt Host.prog k →
    (∀ d ∈ ds, NoMem d) → ∀ {s : MachineData} {Q : MachineState → Prop},
    (Directives.interp (List.zipWith Kraken.Sized.mk ds (sizesFrom k ds.length)) s (Host.addrOf k)
      (fun a s' ↦ .done ⟨s', a⟩)).All Q →
    Eventually (step1Acc Rd Wr Host.exe) Q ⟨s, Host.addrOf k⟩
  | [], _, _, _, _, _, h => .done _ h
  | d :: ds, k, hk, hn, s, Q, h => by
    obtain ⟨hd, hk'⟩ := hk.cons
    rw [List.length_cons, sizesFrom_succ, List.zipWith_cons_cons, Directives.interp, ← Host.addrOf_succ hd] at h
    -- No region: the step's accesses are in none.
    let env : Env := Env.ofMachine s [] (fun _ ↦ 0) 0
    have hr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? ≠ some (b, n) := fun r b n h ↦ by
      simp [env, Env.ofMachine] at h
    refine Eventually.bindR (Eventually.accMono (fun q ⟨r, b, n, h, _⟩ ↦ absurd h (hr r b n))
      (fun q ⟨r, b, n, h, _⟩ ↦ absurd h (hr r b n))
      (Host.eventually_of_interpE (env := env) hk (post := fun st ↦ Eventually (step1Acc Rd Wr Host.exe) Q st) ?_))
      fun _ h ↦ h
    exact hn d List.mem_cons_self _ _ _ _ _ _ _ _ _ _
      (fun m₁ h' ↦ eventuallyAcc_of_directives hk' (fun d hd ↦ hn d (List.mem_cons_of_mem _ hd)) h') h

end

end ProverX64V3Clmul
