module

public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: the leaf loop's walks

The walks of `ll i`, `lk i`, `lq i` and `lc i` for each key index `i < 11`, and their steps: each
`LeafLoop`'s generic step, its edge checks decided on the walk here.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

sym_walk wLl0 := run code jt cuts (ll 0).i (ll 0).S
sym_walk wLk0 := run code jt cuts (lk 0).i (lk 0).S
sym_walk wLq0 := run code jt cuts (lq 0).i (lq 0).S
sym_walk wLc0 := run code jt cuts (lc 0).i (lc 0).S
sym_walk wLl1 := run code jt cuts (ll 1).i (ll 1).S
sym_walk wLk1 := run code jt cuts (lk 1).i (lk 1).S
sym_walk wLq1 := run code jt cuts (lq 1).i (lq 1).S
sym_walk wLc1 := run code jt cuts (lc 1).i (lc 1).S
sym_walk wLl2 := run code jt cuts (ll 2).i (ll 2).S
sym_walk wLk2 := run code jt cuts (lk 2).i (lk 2).S
sym_walk wLq2 := run code jt cuts (lq 2).i (lq 2).S
sym_walk wLc2 := run code jt cuts (lc 2).i (lc 2).S
sym_walk wLl3 := run code jt cuts (ll 3).i (ll 3).S
sym_walk wLk3 := run code jt cuts (lk 3).i (lk 3).S
sym_walk wLq3 := run code jt cuts (lq 3).i (lq 3).S
sym_walk wLc3 := run code jt cuts (lc 3).i (lc 3).S
sym_walk wLl4 := run code jt cuts (ll 4).i (ll 4).S
sym_walk wLk4 := run code jt cuts (lk 4).i (lk 4).S
sym_walk wLq4 := run code jt cuts (lq 4).i (lq 4).S
sym_walk wLc4 := run code jt cuts (lc 4).i (lc 4).S
sym_walk wLl5 := run code jt cuts (ll 5).i (ll 5).S
sym_walk wLk5 := run code jt cuts (lk 5).i (lk 5).S
sym_walk wLq5 := run code jt cuts (lq 5).i (lq 5).S
sym_walk wLc5 := run code jt cuts (lc 5).i (lc 5).S
sym_walk wLl6 := run code jt cuts (ll 6).i (ll 6).S
sym_walk wLk6 := run code jt cuts (lk 6).i (lk 6).S
sym_walk wLq6 := run code jt cuts (lq 6).i (lq 6).S
sym_walk wLc6 := run code jt cuts (lc 6).i (lc 6).S
sym_walk wLl7 := run code jt cuts (ll 7).i (ll 7).S
sym_walk wLk7 := run code jt cuts (lk 7).i (lk 7).S
sym_walk wLq7 := run code jt cuts (lq 7).i (lq 7).S
sym_walk wLc7 := run code jt cuts (lc 7).i (lc 7).S
sym_walk wLl8 := run code jt cuts (ll 8).i (ll 8).S
sym_walk wLk8 := run code jt cuts (lk 8).i (lk 8).S
sym_walk wLq8 := run code jt cuts (lq 8).i (lq 8).S
sym_walk wLc8 := run code jt cuts (lc 8).i (lc 8).S
sym_walk wLl9 := run code jt cuts (ll 9).i (ll 9).S
sym_walk wLk9 := run code jt cuts (lk 9).i (lk 9).S
sym_walk wLq9 := run code jt cuts (lq 9).i (lq 9).S
sym_walk wLc9 := run code jt cuts (lc 9).i (lc 9).S
sym_walk wLl10 := run code jt cuts (ll 10).i (ll 10).S
sym_walk wLk10 := run code jt cuts (lk 10).i (lk 10).S
sym_walk wLq10 := run code jt cuts (lq 10).i (lq 10).S
sym_walk wLc10 := run code jt cuts (lc 10).i (lc 10).S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

theorem ll0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 0) (Pl rt σ0 m0 0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (0 + 1)) (Pl rt σ0 m0 0 n (0 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 0) (Pk (leafK 0 n 0) rt σ0 m0 n 0) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl0 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 8, 32), (5, 272, 296)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 8, 32), (5, 272, 296)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk0_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 0) (Pk (leafK 0 n 0) rt σ0 m0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 0) (Pq (leafK 0 n 0) rt σ0 m0 n 0) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk0 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq0_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 0) (Pq (leafK 0 n 0) rt σ0 m0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 0) (Pc (leafK 0 n 0) rt σ0 m0 n 0) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq0 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc0_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 0) (Pc (leafK 0 n 0) rt σ0 m0 n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (0 + 1)) (Pl rt σ0 m0 0 n (0 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc0 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 8, 32), (5, 272, 296)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 8, 32), (5, 272, 296)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 1) (Pl rt σ0 m0 0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (1 + 1)) (Pl rt σ0 m0 0 n (1 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 1) (Pk (leafK 0 n 1) rt σ0 m0 n 1) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl1 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 32, 56), (5, 296, 320)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 32, 56), (5, 296, 320)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk1_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 1) (Pk (leafK 0 n 1) rt σ0 m0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 1) (Pq (leafK 0 n 1) rt σ0 m0 n 1) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk1 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq1_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 1) (Pq (leafK 0 n 1) rt σ0 m0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 1) (Pc (leafK 0 n 1) rt σ0 m0 n 1) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq1 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc1_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 1) (Pc (leafK 0 n 1) rt σ0 m0 n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (1 + 1)) (Pl rt σ0 m0 0 n (1 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc1 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 32, 56), (5, 296, 320)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 32, 56), (5, 296, 320)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 2) (Pl rt σ0 m0 0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (2 + 1)) (Pl rt σ0 m0 0 n (2 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 2) (Pk (leafK 0 n 2) rt σ0 m0 n 2) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl2 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 56, 80), (5, 320, 344)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 56, 80), (5, 320, 344)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk2_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 2) (Pk (leafK 0 n 2) rt σ0 m0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 2) (Pq (leafK 0 n 2) rt σ0 m0 n 2) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk2 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq2_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 2) (Pq (leafK 0 n 2) rt σ0 m0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 2) (Pc (leafK 0 n 2) rt σ0 m0 n 2) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq2 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc2_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 2) (Pc (leafK 0 n 2) rt σ0 m0 n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (2 + 1)) (Pl rt σ0 m0 0 n (2 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc2 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 56, 80), (5, 320, 344)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 56, 80), (5, 320, 344)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 3) (Pl rt σ0 m0 0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (3 + 1)) (Pl rt σ0 m0 0 n (3 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 3) (Pk (leafK 0 n 3) rt σ0 m0 n 3) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl3 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 80, 104), (5, 344, 368)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 80, 104), (5, 344, 368)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk3_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 3) (Pk (leafK 0 n 3) rt σ0 m0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 3) (Pq (leafK 0 n 3) rt σ0 m0 n 3) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk3 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq3_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 3) (Pq (leafK 0 n 3) rt σ0 m0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 3) (Pc (leafK 0 n 3) rt σ0 m0 n 3) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq3 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc3_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 3) (Pc (leafK 0 n 3) rt σ0 m0 n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (3 + 1)) (Pl rt σ0 m0 0 n (3 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc3 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 80, 104), (5, 344, 368)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 80, 104), (5, 344, 368)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 4) (Pl rt σ0 m0 0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (4 + 1)) (Pl rt σ0 m0 0 n (4 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 4) (Pk (leafK 0 n 4) rt σ0 m0 n 4) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl4 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 104, 128), (5, 368, 392)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 104, 128), (5, 368, 392)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk4_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 4) (Pk (leafK 0 n 4) rt σ0 m0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 4) (Pq (leafK 0 n 4) rt σ0 m0 n 4) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk4 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq4_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 4) (Pq (leafK 0 n 4) rt σ0 m0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 4) (Pc (leafK 0 n 4) rt σ0 m0 n 4) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq4 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc4_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 4) (Pc (leafK 0 n 4) rt σ0 m0 n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (4 + 1)) (Pl rt σ0 m0 0 n (4 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc4 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 104, 128), (5, 368, 392)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 104, 128), (5, 368, 392)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 5) (Pl rt σ0 m0 0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (5 + 1)) (Pl rt σ0 m0 0 n (5 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 5) (Pk (leafK 0 n 5) rt σ0 m0 n 5) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl5 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 128, 152), (5, 392, 416)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 128, 152), (5, 392, 416)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk5_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 5) (Pk (leafK 0 n 5) rt σ0 m0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 5) (Pq (leafK 0 n 5) rt σ0 m0 n 5) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk5 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq5_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 5) (Pq (leafK 0 n 5) rt σ0 m0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 5) (Pc (leafK 0 n 5) rt σ0 m0 n 5) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq5 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc5_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 5) (Pc (leafK 0 n 5) rt σ0 m0 n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (5 + 1)) (Pl rt σ0 m0 0 n (5 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc5 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 128, 152), (5, 392, 416)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 128, 152), (5, 392, 416)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 6) (Pl rt σ0 m0 0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (6 + 1)) (Pl rt σ0 m0 0 n (6 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 6) (Pk (leafK 0 n 6) rt σ0 m0 n 6) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl6 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 152, 176), (5, 416, 440)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 152, 176), (5, 416, 440)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk6_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 6) (Pk (leafK 0 n 6) rt σ0 m0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 6) (Pq (leafK 0 n 6) rt σ0 m0 n 6) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk6 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq6_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 6) (Pq (leafK 0 n 6) rt σ0 m0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 6) (Pc (leafK 0 n 6) rt σ0 m0 n 6) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq6 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc6_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 6) (Pc (leafK 0 n 6) rt σ0 m0 n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (6 + 1)) (Pl rt σ0 m0 0 n (6 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc6 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 152, 176), (5, 416, 440)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 152, 176), (5, 416, 440)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 7) (Pl rt σ0 m0 0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (7 + 1)) (Pl rt σ0 m0 0 n (7 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 7) (Pk (leafK 0 n 7) rt σ0 m0 n 7) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl7 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 176, 200), (5, 440, 464)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 176, 200), (5, 440, 464)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk7_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 7) (Pk (leafK 0 n 7) rt σ0 m0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 7) (Pq (leafK 0 n 7) rt σ0 m0 n 7) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk7 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq7_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 7) (Pq (leafK 0 n 7) rt σ0 m0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 7) (Pc (leafK 0 n 7) rt σ0 m0 n 7) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq7 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc7_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 7) (Pc (leafK 0 n 7) rt σ0 m0 n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (7 + 1)) (Pl rt σ0 m0 0 n (7 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc7 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 176, 200), (5, 440, 464)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 176, 200), (5, 440, 464)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll8_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 8) (Pl rt σ0 m0 0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (8 + 1)) (Pl rt σ0 m0 0 n (8 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 8) (Pk (leafK 0 n 8) rt σ0 m0 n 8) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl8 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 200, 224), (5, 464, 488)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 200, 224), (5, 464, 488)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk8_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 8) (Pk (leafK 0 n 8) rt σ0 m0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 8) (Pq (leafK 0 n 8) rt σ0 m0 n 8) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk8 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq8_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 8) (Pq (leafK 0 n 8) rt σ0 m0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 8) (Pc (leafK 0 n 8) rt σ0 m0 n 8) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq8 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc8_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 8) (Pc (leafK 0 n 8) rt σ0 m0 n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (8 + 1)) (Pl rt σ0 m0 0 n (8 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc8 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 200, 224), (5, 464, 488)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 200, 224), (5, 464, 488)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll9_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 9) (Pl rt σ0 m0 0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (9 + 1)) (Pl rt σ0 m0 0 n (9 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 9) (Pk (leafK 0 n 9) rt σ0 m0 n 9) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl9 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 224, 248), (5, 488, 512)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 224, 248), (5, 488, 512)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk9_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 9) (Pk (leafK 0 n 9) rt σ0 m0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 9) (Pq (leafK 0 n 9) rt σ0 m0 n 9) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk9 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq9_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 9) (Pq (leafK 0 n 9) rt σ0 m0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 9) (Pc (leafK 0 n 9) rt σ0 m0 n 9) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq9 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc9_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 9) (Pc (leafK 0 n 9) rt σ0 m0 n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (9 + 1)) (Pl rt σ0 m0 0 n (9 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc9 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 224, 248), (5, 488, 512)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 224, 248), (5, 488, 512)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

theorem ll10_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 10) (Pl rt σ0 m0 0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (10 + 1)) (Pl rt σ0 m0 0 n (10 + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 10) (Pk (leafK 0 n 10) rt σ0 m0 n 10) g' st'
          (rtRel σ0.own)) st :=
  ll_gen hp hmal hSr hpre wLl10 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 248, 272), (5, 512, 536)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 248, 272), (5, 512, 536)]) (lim2 := [(0, 0, 192)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl hA

theorem lk10_step (hp : Placed code k)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 10) (Pk (leafK 0 n 10) rt σ0 m0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 10) (Pq (leafK 0 n 10) rt σ0 m0 n 10) g' st'
          (rtRel σ0.own)) st :=
  key_null hp wLk10 rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ h => .inr h) hA

theorem lq10_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 10) (Pq (leafK 0 n 10) rt σ0 m0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 10) (Pc (leafK 0 n 10) rt σ0 m0 n 10) g' st'
          (rtRel σ0.own)) st :=
  key_copy hp hcpy hSr hpre wLq10 rfl (by decide +kernel) (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl
    (fun _ t ⟨_, ks, ht, _⟩ => by rw [ht]; rfl) (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hA

theorem lc10_step (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 10) (Pc (leafK 0 n 10) rt σ0 m0 n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (10 + 1)) (Pl rt σ0 m0 0 n (10 + 1)) g' st'
          (rtRel σ0.own)) st :=
  lc_gen hp hpre hS wLc10 (by decide +kernel) (lim0 := [(0, 0, 192), (5, 538, 540), (5, 248, 272), (5, 512, 536)])
      (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 248, 272), (5, 512, 536)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
