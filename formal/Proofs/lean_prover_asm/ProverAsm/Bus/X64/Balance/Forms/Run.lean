module

public import ProverAsm.Bus.X64.Balance.Forms.StepE
public import ProverAsm.Heavy

/-!
# `prove_balance`'s forms: the whole part

From the start (`cS`, 3467, `PS`) the run reaches a panic's stop or the sides loop's head (`cD 0`, 4805) with `PD`:
the claims' `Vec` empty and the three sides' forms finished (`forms_run`), putting the steps together side by side
and table by table.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **The forms' part**: from `cS` with `PS`, with the allocators' and `memset`'s contracts on `Sr` bytes of stack
below the frame and `alignD`'s facts (`halign`), the run reaches a panic's stop or `cD 0` with `PD`. -/
theorem forms_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr) (hset : MemsetSpec Sr)
    (hSr : Sr + fsz ≤ S) (halign : ∀ {c : Cut2} {g : Nat → BitVec 64} {d : MachineData},
      (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) →
      ∀ q ∈ alignD, (q.1.eval (c.envAt k g d)).toNat < q.2)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cS (PS rt σ0 m0 a X) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cD 0) (PD rt S σ0 m0 a X) g st) st := by
  have hS : fsz ≤ S := by omega
  let R : MachineState → Prop := fun st =>
    AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cD 0) (PD rt S σ0 m0 a X) g st
  have ez25 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 5) (PZ rt S σ0 m0 a X 2 5) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ25 hp halign h hS hA).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩
  have ea25 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 5) (PA rt S σ0 m0 a X 2 5) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA25 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez25 h
  have ez24 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 4) (PZ rt S σ0 m0 a X 2 4) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ24 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea25 h
  have ea24 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 4) (PA rt S σ0 m0 a X 2 4) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA24 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez24 h
  have ez23 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 3) (PZ rt S σ0 m0 a X 2 3) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ23 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea24 h
  have ea23 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 3) (PA rt S σ0 m0 a X 2 3) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA23 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez23 h
  have ez22 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 2) (PZ rt S σ0 m0 a X 2 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ22 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea23 h
  have ea22 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 2) (PA rt S σ0 m0 a X 2 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA22 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez22 h
  have ez21 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 1) (PZ rt S σ0 m0 a X 2 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ21 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea22 h
  have ea21 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 1) (PA rt S σ0 m0 a X 2 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA21 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez21 h
  have ez20 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 0) (PZ rt S σ0 m0 a X 2 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ20 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea21 h
  have ea20 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 0) (PA rt S σ0 m0 a X 2 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA20 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez20 h
  have eb2 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 2) (PB rt S σ0 m0 a X 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cB2 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea20 h
  have em2 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 2) (PM rt S σ0 m0 a X 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cM2 hp h hS hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => eb2 h
  have ez15 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 5) (PZ rt S σ0 m0 a X 1 5) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ15 hp hmal hSr h hA).bind fun _ ⟨_, h⟩ => em2 h
  have ea15 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 5) (PA rt S σ0 m0 a X 1 5) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA15 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez15 h
  have ez14 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 4) (PZ rt S σ0 m0 a X 1 4) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ14 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea15 h
  have ea14 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 4) (PA rt S σ0 m0 a X 1 4) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA14 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez14 h
  have ez13 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 3) (PZ rt S σ0 m0 a X 1 3) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ13 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea14 h
  have ea13 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 3) (PA rt S σ0 m0 a X 1 3) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA13 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez13 h
  have ez12 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 2) (PZ rt S σ0 m0 a X 1 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ12 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea13 h
  have ea12 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 2) (PA rt S σ0 m0 a X 1 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA12 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez12 h
  have ez11 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 1) (PZ rt S σ0 m0 a X 1 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ11 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea12 h
  have ea11 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 1) (PA rt S σ0 m0 a X 1 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA11 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez11 h
  have ez10 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 0) (PZ rt S σ0 m0 a X 1 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ10 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea11 h
  have ea10 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 0) (PA rt S σ0 m0 a X 1 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA10 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez10 h
  have eb1 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 1) (PB rt S σ0 m0 a X 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cB1 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea10 h
  have em1 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 1) (PM rt S σ0 m0 a X 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cM1 hp h hS hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => eb1 h
  have ez05 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 5) (PZ rt S σ0 m0 a X 0 5) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ05 hp hmal hSr h hA).bind fun _ ⟨_, h⟩ => em1 h
  have ea05 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 5) (PA rt S σ0 m0 a X 0 5) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA05 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez05 h
  have ez04 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 4) (PZ rt S σ0 m0 a X 0 4) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ04 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea05 h
  have ea04 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 4) (PA rt S σ0 m0 a X 0 4) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA04 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez04 h
  have ez03 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 3) (PZ rt S σ0 m0 a X 0 3) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ03 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea04 h
  have ea03 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 3) (PA rt S σ0 m0 a X 0 3) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA03 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez03 h
  have ez02 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 2) (PZ rt S σ0 m0 a X 0 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ02 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea03 h
  have ea02 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 2) (PA rt S σ0 m0 a X 0 2) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA02 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez02 h
  have ez01 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 1) (PZ rt S σ0 m0 a X 0 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ01 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea02 h
  have ea01 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 1) (PA rt S σ0 m0 a X 0 1) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA01 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez01 h
  have ez00 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 0) (PZ rt S σ0 m0 a X 0 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cZ00 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea01 h
  have ea00 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 0) (PA rt S σ0 m0 a X 0 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cA00 hp hset hSr h hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => ez00 h
  have eb0 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 0) (PB rt S σ0 m0 a X 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cB0 hp hral hSr h hA).bind fun _ ⟨_, h⟩ => ea00 h
  have em0 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 0) (PM rt S σ0 m0 a X 0) g st →
        Eventually (step1 Host.exe) R st :=
    fun hA => (step_cM0 hp h hS hA).bind fun _ h =>
      h.elim (fun h => .done _ (.inl h)) fun ⟨_, h⟩ => eb0 h
  exact (step_cS hp hmal hSr h hA).bind fun _ ⟨_, h⟩ => em0 h

end

#guard_axioms forms_run

end

end ProverAsm.Bus.X64.Balance.Forms
