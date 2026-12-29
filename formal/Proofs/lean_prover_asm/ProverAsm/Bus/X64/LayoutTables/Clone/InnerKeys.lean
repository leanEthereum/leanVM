module

public import ProverAsm.Bus.X64.LayoutTables.Clone.InnerLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: the internal loop's key walks

The walks of `il i`, `ik i`, `iq i` and `ic i` for each key index `i < 11`, and their steps: each
`InnerLoop`'s generic step (the key steps `KeyLoop`'s), its edge checks decided on the walk here.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

sym_walk wIl0 := run code jt cuts (il 0).i (il 0).S
sym_walk wIk0 := run code jt cuts (ik 0).i (ik 0).S
sym_walk wIq0 := run code jt cuts (iq 0).i (iq 0).S
sym_walk wIc0 := run code jt cuts (ic 0).i (ic 0).S
sym_walk wIl1 := run code jt cuts (il 1).i (il 1).S
sym_walk wIk1 := run code jt cuts (ik 1).i (ik 1).S
sym_walk wIq1 := run code jt cuts (iq 1).i (iq 1).S
sym_walk wIc1 := run code jt cuts (ic 1).i (ic 1).S
sym_walk wIl2 := run code jt cuts (il 2).i (il 2).S
sym_walk wIk2 := run code jt cuts (ik 2).i (ik 2).S
sym_walk wIq2 := run code jt cuts (iq 2).i (iq 2).S
sym_walk wIc2 := run code jt cuts (ic 2).i (ic 2).S
sym_walk wIl3 := run code jt cuts (il 3).i (il 3).S
sym_walk wIk3 := run code jt cuts (ik 3).i (ik 3).S
sym_walk wIq3 := run code jt cuts (iq 3).i (iq 3).S
sym_walk wIc3 := run code jt cuts (ic 3).i (ic 3).S
sym_walk wIl4 := run code jt cuts (il 4).i (il 4).S
sym_walk wIk4 := run code jt cuts (ik 4).i (ik 4).S
sym_walk wIq4 := run code jt cuts (iq 4).i (iq 4).S
sym_walk wIc4 := run code jt cuts (ic 4).i (ic 4).S
sym_walk wIl5 := run code jt cuts (il 5).i (il 5).S
sym_walk wIk5 := run code jt cuts (ik 5).i (ik 5).S
sym_walk wIq5 := run code jt cuts (iq 5).i (iq 5).S
sym_walk wIc5 := run code jt cuts (ic 5).i (ic 5).S
sym_walk wIl6 := run code jt cuts (il 6).i (il 6).S
sym_walk wIk6 := run code jt cuts (ik 6).i (ik 6).S
sym_walk wIq6 := run code jt cuts (iq 6).i (iq 6).S
sym_walk wIc6 := run code jt cuts (ic 6).i (ic 6).S
sym_walk wIl7 := run code jt cuts (il 7).i (il 7).S
sym_walk wIk7 := run code jt cuts (ik 7).i (ik 7).S
sym_walk wIq7 := run code jt cuts (iq 7).i (iq 7).S
sym_walk wIc7 := run code jt cuts (ic 7).i (ic 7).S
sym_walk wIl8 := run code jt cuts (il 8).i (il 8).S
sym_walk wIk8 := run code jt cuts (ik 8).i (ik 8).S
sym_walk wIq8 := run code jt cuts (iq 8).i (iq 8).S
sym_walk wIc8 := run code jt cuts (ic 8).i (ic 8).S
sym_walk wIl9 := run code jt cuts (il 9).i (il 9).S
sym_walk wIk9 := run code jt cuts (ik 9).i (ik 9).S
sym_walk wIq9 := run code jt cuts (iq 9).i (iq 9).S
sym_walk wIc9 := run code jt cuts (ic 9).i (ic 9).S
sym_walk wIl10 := run code jt cuts (il 10).i (il 10).S
sym_walk wIk10 := run code jt cuts (ik 10).i (ik 10).S
sym_walk wIq10 := run code jt cuts (iq 10).i (iq 10).S
sym_walk wIc10 := run code jt cuts (ic 10).i (ic 10).S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

theorem il0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 0) (Pil rt σ0 m0 h n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 0) (Piv rt σ0 m0 h n 0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 0) (Pk (innerK h n 0) rt σ0 m0 n 0) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl0 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik0_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 0) (Pk (innerK h n 0) rt σ0 m0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 0) (Pq (innerK h n 0) rt σ0 m0 n 0) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk0 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq0_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 0) (Pq (innerK h n 0) rt σ0 m0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 0) (Pc (innerK h n 0) rt σ0 m0 n 0) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq0 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic0_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 0) (Pc (innerK h n 0) rt σ0 m0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 0) (Piv rt σ0 m0 h n 0) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 1) (Pil rt σ0 m0 h n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 1) (Piv rt σ0 m0 h n 1) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 1) (Pk (innerK h n 1) rt σ0 m0 n 1) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl1 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik1_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 1) (Pk (innerK h n 1) rt σ0 m0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 1) (Pq (innerK h n 1) rt σ0 m0 n 1) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk1 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq1_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 1) (Pq (innerK h n 1) rt σ0 m0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 1) (Pc (innerK h n 1) rt σ0 m0 n 1) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq1 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic1_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 1) (Pc (innerK h n 1) rt σ0 m0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 1) (Piv rt σ0 m0 h n 1) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 2) (Pil rt σ0 m0 h n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 2) (Piv rt σ0 m0 h n 2) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 2) (Pk (innerK h n 2) rt σ0 m0 n 2) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl2 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik2_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 2) (Pk (innerK h n 2) rt σ0 m0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 2) (Pq (innerK h n 2) rt σ0 m0 n 2) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk2 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq2_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 2) (Pq (innerK h n 2) rt σ0 m0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 2) (Pc (innerK h n 2) rt σ0 m0 n 2) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq2 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic2_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 2) (Pc (innerK h n 2) rt σ0 m0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 2) (Piv rt σ0 m0 h n 2) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 3) (Pil rt σ0 m0 h n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 3) (Piv rt σ0 m0 h n 3) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 3) (Pk (innerK h n 3) rt σ0 m0 n 3) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl3 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik3_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 3) (Pk (innerK h n 3) rt σ0 m0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 3) (Pq (innerK h n 3) rt σ0 m0 n 3) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk3 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq3_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 3) (Pq (innerK h n 3) rt σ0 m0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 3) (Pc (innerK h n 3) rt σ0 m0 n 3) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq3 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic3_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 3) (Pc (innerK h n 3) rt σ0 m0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 3) (Piv rt σ0 m0 h n 3) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 4) (Pil rt σ0 m0 h n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 4) (Piv rt σ0 m0 h n 4) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 4) (Pk (innerK h n 4) rt σ0 m0 n 4) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl4 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik4_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 4) (Pk (innerK h n 4) rt σ0 m0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 4) (Pq (innerK h n 4) rt σ0 m0 n 4) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk4 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq4_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 4) (Pq (innerK h n 4) rt σ0 m0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 4) (Pc (innerK h n 4) rt σ0 m0 n 4) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq4 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic4_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 4) (Pc (innerK h n 4) rt σ0 m0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 4) (Piv rt σ0 m0 h n 4) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 5) (Pil rt σ0 m0 h n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 5) (Piv rt σ0 m0 h n 5) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 5) (Pk (innerK h n 5) rt σ0 m0 n 5) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl5 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik5_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 5) (Pk (innerK h n 5) rt σ0 m0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 5) (Pq (innerK h n 5) rt σ0 m0 n 5) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk5 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq5_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 5) (Pq (innerK h n 5) rt σ0 m0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 5) (Pc (innerK h n 5) rt σ0 m0 n 5) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq5 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic5_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 5) (Pc (innerK h n 5) rt σ0 m0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 5) (Piv rt σ0 m0 h n 5) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 6) (Pil rt σ0 m0 h n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 6) (Piv rt σ0 m0 h n 6) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 6) (Pk (innerK h n 6) rt σ0 m0 n 6) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl6 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik6_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 6) (Pk (innerK h n 6) rt σ0 m0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 6) (Pq (innerK h n 6) rt σ0 m0 n 6) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk6 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq6_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 6) (Pq (innerK h n 6) rt σ0 m0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 6) (Pc (innerK h n 6) rt σ0 m0 n 6) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq6 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic6_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 6) (Pc (innerK h n 6) rt σ0 m0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 6) (Piv rt σ0 m0 h n 6) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 7) (Pil rt σ0 m0 h n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 7) (Piv rt σ0 m0 h n 7) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 7) (Pk (innerK h n 7) rt σ0 m0 n 7) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl7 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik7_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 7) (Pk (innerK h n 7) rt σ0 m0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 7) (Pq (innerK h n 7) rt σ0 m0 n 7) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk7 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq7_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 7) (Pq (innerK h n 7) rt σ0 m0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 7) (Pc (innerK h n 7) rt σ0 m0 n 7) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq7 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic7_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 7) (Pc (innerK h n 7) rt σ0 m0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 7) (Piv rt σ0 m0 h n 7) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il8_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 8) (Pil rt σ0 m0 h n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 8) (Piv rt σ0 m0 h n 8) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 8) (Pk (innerK h n 8) rt σ0 m0 n 8) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl8 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik8_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 8) (Pk (innerK h n 8) rt σ0 m0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 8) (Pq (innerK h n 8) rt σ0 m0 n 8) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk8 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq8_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 8) (Pq (innerK h n 8) rt σ0 m0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 8) (Pc (innerK h n 8) rt σ0 m0 n 8) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq8 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic8_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 8) (Pc (innerK h n 8) rt σ0 m0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 8) (Piv rt σ0 m0 h n 8) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il9_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 9) (Pil rt σ0 m0 h n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 9) (Piv rt σ0 m0 h n 9) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 9) (Pk (innerK h n 9) rt σ0 m0 n 9) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl9 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik9_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 9) (Pk (innerK h n 9) rt σ0 m0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 9) (Pq (innerK h n 9) rt σ0 m0 n 9) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk9 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq9_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 9) (Pq (innerK h n 9) rt σ0 m0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 9) (Pc (innerK h n 9) rt σ0 m0 n 9) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq9 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic9_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 9) (Pc (innerK h n 9) rt σ0 m0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 9) (Piv rt σ0 m0 h n 9) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

theorem il10_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 10) (Pil rt σ0 m0 h n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 10) (Piv rt σ0 m0 h n 10) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 10) (Pk (innerK h n 10) rt σ0 m0 n 10) g' st'
          (rtRel σ0.own)) st :=
  il_gen hp hmal hSr hpre wIl10 (by decide +kernel) (by decide +kernel) (lim0 := [(0, 0, 192)]) (lim1 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem ik10_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 10) (Pk (innerK h n 10) rt σ0 m0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 10) (Pq (innerK h n 10) rt σ0 m0 n 10) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wIk10 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => h) hA

theorem iq10_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 10) (Pq (innerK h n 10) rt σ0 m0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 10) (Pc (innerK h n 10) rt σ0 m0 n 10) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wIq10 rfl (by decide +kernel)
      (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl) rfl rfl
    rfl rfl (fun _ _ hC => by
      rw [innerK_size hC (by have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega)]; rfl)
    (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem ic10_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 10) (Pc (innerK h n 10) rt σ0 m0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 10) (Piv rt σ0 m0 h n 10) g' st' (rtRel σ0.own)) st :=
  ic_gen hp hpre hS wIc10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
