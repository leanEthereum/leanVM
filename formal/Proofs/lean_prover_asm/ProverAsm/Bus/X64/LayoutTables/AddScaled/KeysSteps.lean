module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Keys
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Keys
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the key scan's walks

The walks of `sk i` (`i ≤ 11`) and `sw i` (`i ≤ 10`), and their steps: `Keys`' `sk_gen` and `sw_gen`,
their edge checks decided on the walk here. `sk 12` and `sw 11` are never reached (`no_sk12`, `no_sw11`):
they ask for a twelfth key, and a node has at most eleven (`keys_le`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

sym_walk wSk0 := run code jt cuts (sk 544 0).i (sk 544 0).S
sym_walk wSk1 := run code jt cuts (sk 544 1).i (sk 544 1).S
sym_walk wSk2 := run code jt cuts (sk 544 2).i (sk 544 2).S
sym_walk wSk3 := run code jt cuts (sk 544 3).i (sk 544 3).S
sym_walk wSk4 := run code jt cuts (sk 544 4).i (sk 544 4).S
sym_walk wSk5 := run code jt cuts (sk 544 5).i (sk 544 5).S
sym_walk wSk6 := run code jt cuts (sk 544 6).i (sk 544 6).S
sym_walk wSk7 := run code jt cuts (sk 544 7).i (sk 544 7).S
sym_walk wSk8 := run code jt cuts (sk 544 8).i (sk 544 8).S
sym_walk wSk9 := run code jt cuts (sk 544 9).i (sk 544 9).S
sym_walk wSk10 := run code jt cuts (sk 544 10).i (sk 544 10).S
sym_walk wSk11 := run code jt cuts (sk 544 11).i (sk 544 11).S
sym_walk wSw0 := run code jt cuts (sw 544 0).i (sw 544 0).S
sym_walk wSw1 := run code jt cuts (sw 544 1).i (sw 544 1).S
sym_walk wSw2 := run code jt cuts (sw 544 2).i (sw 544 2).S
sym_walk wSw3 := run code jt cuts (sw 544 3).i (sw 544 3).S
sym_walk wSw4 := run code jt cuts (sw 544 4).i (sw 544 4).S
sym_walk wSw5 := run code jt cuts (sw 544 5).i (sw 544 5).S
sym_walk wSw6 := run code jt cuts (sw 544 6).i (sw 544 6).S
sym_walk wSw7 := run code jt cuts (sw 544 7).i (sw 544 7).S
sym_walk wSw8 := run code jt cuts (sw 544 8).i (sw 544 8).S
sym_walk wSw9 := run code jt cuts (sw 544 9).i (sw 544 9).S
sym_walk wSw10 := run code jt cuts (sw 544 10).i (sw 544 10).S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A node of the search has at most eleven keys.** -/
theorem keys_le {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : LeanVM.Parameters.E} {T : Node} {H : Nat}
    {ctx : Path} {nd : Node} {hl : Nat} {d : MachineData}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd hl g' d) : nd.keys.length ≤ 11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, -⟩ := hs
  obtain ⟨a, ks, es⟩ := nd
  rw [NodeAt.eq_def] at hn
  exact hn.1

/-- `sk 12` is never reached: its key twelve is past a node's eleven. -/
theorem no_sk12 {d : MachineData} : ¬PSk rt σ0 m0 f g tf tg 12 g' d := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hs, hsc⟩
  have := keys_le hs
  have := hsc.1
  omega

/-- `sw 11` is never reached: its key eleven is past a node's eleven. -/
theorem no_sw11 {d : MachineData} : ¬PSw rt σ0 m0 f g tf tg 11 g' d := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hs, -, hi, -⟩
  have := keys_le hs
  omega

theorem sk0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 0) (PSk rt σ0 m0 f g tf tg 0) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 0 (.sk 0) g') st :=
  sk_gen hp hpre hS (by decide) wSk0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 1) (PSk rt σ0 m0 f g tf tg 1) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 1 (.sk 1) g') st :=
  sk_gen hp hpre hS (by decide) wSk1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 2) (PSk rt σ0 m0 f g tf tg 2) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 2 (.sk 2) g') st :=
  sk_gen hp hpre hS (by decide) wSk2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk3_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 3) (PSk rt σ0 m0 f g tf tg 3) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 3 (.sk 3) g') st :=
  sk_gen hp hpre hS (by decide) wSk3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 4) (PSk rt σ0 m0 f g tf tg 4) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 4 (.sk 4) g') st :=
  sk_gen hp hpre hS (by decide) wSk4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 5) (PSk rt σ0 m0 f g tf tg 5) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 5 (.sk 5) g') st :=
  sk_gen hp hpre hS (by decide) wSk5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk6_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 6) (PSk rt σ0 m0 f g tf tg 6) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 6 (.sk 6) g') st :=
  sk_gen hp hpre hS (by decide) wSk6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk7_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 7) (PSk rt σ0 m0 f g tf tg 7) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 7 (.sk 7) g') st :=
  sk_gen hp hpre hS (by decide) wSk7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk8_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 8) (PSk rt σ0 m0 f g tf tg 8) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 8 (.sk 8) g') st :=
  sk_gen hp hpre hS (by decide) wSk8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk9_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 9) (PSk rt σ0 m0 f g tf tg 9) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 9 (.sk 9) g') st :=
  sk_gen hp hpre hS (by decide) wSk9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk10_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 10) (PSk rt σ0 m0 f g tf tg 10) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 10 (.sk 10) g') st :=
  sk_gen hp hpre hS (by decide) wSk10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sk11_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 11) (PSk rt σ0 m0 f g tf tg 11) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 11 (.sk 11) g') st :=
  sk_gen hp hpre hS (by decide) wSk11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

theorem sw0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 0) (PSw rt σ0 m0 f g tf tg 0) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 0 (.sw 0) g') st :=
  sw_gen hp hpre hS wSw0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 1) (PSw rt σ0 m0 f g tf tg 1) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 1 (.sw 1) g') st :=
  sw_gen hp hpre hS wSw1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 2) (PSw rt σ0 m0 f g tf tg 2) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 2 (.sw 2) g') st :=
  sw_gen hp hpre hS wSw2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw3_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 3) (PSw rt σ0 m0 f g tf tg 3) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 3 (.sw 3) g') st :=
  sw_gen hp hpre hS wSw3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 4) (PSw rt σ0 m0 f g tf tg 4) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 4 (.sw 4) g') st :=
  sw_gen hp hpre hS wSw4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 5) (PSw rt σ0 m0 f g tf tg 5) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 5 (.sw 5) g') st :=
  sw_gen hp hpre hS wSw5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw6_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 6) (PSw rt σ0 m0 f g tf tg 6) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 6 (.sw 6) g') st :=
  sw_gen hp hpre hS wSw6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw7_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 7) (PSw rt σ0 m0 f g tf tg 7) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 7 (.sw 7) g') st :=
  sw_gen hp hpre hS wSw7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw8_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 8) (PSw rt σ0 m0 f g tf tg 8) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 8 (.sw 8) g') st :=
  sw_gen hp hpre hS wSw8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw9_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 9) (PSw rt σ0 m0 f g tf tg 9) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 9 (.sw 9) g') st :=
  sw_gen hp hpre hS wSw9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem sw10_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 10) (PSw rt σ0 m0 f g tf tg 10) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 10 (.sw 10) g') st :=
  sw_gen hp hpre hS wSw10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
