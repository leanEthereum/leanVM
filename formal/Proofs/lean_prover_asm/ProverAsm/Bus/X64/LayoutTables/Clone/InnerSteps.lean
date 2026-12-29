module

public import ProverAsm.Bus.X64.LayoutTables.Clone.InnerLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: the internal loop's child walks

The walks of `iv i`, `ir2 i` and `iy i` for each key index `i < 11`, and their steps: each
`InnerLoop`'s generic step, its edge checks decided on the walk here.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

sym_walk wIv0 := run code jt cuts (iv 0).i (iv 0).S
sym_walk wIr0 := run code jt cuts (ir2 0).i (ir2 0).S
sym_walk wIy0 := run code jt cuts (iy 0).i (iy 0).S
sym_walk wIv1 := run code jt cuts (iv 1).i (iv 1).S
sym_walk wIr1 := run code jt cuts (ir2 1).i (ir2 1).S
sym_walk wIy1 := run code jt cuts (iy 1).i (iy 1).S
sym_walk wIv2 := run code jt cuts (iv 2).i (iv 2).S
sym_walk wIr2 := run code jt cuts (ir2 2).i (ir2 2).S
sym_walk wIy2 := run code jt cuts (iy 2).i (iy 2).S
sym_walk wIv3 := run code jt cuts (iv 3).i (iv 3).S
sym_walk wIr3 := run code jt cuts (ir2 3).i (ir2 3).S
sym_walk wIy3 := run code jt cuts (iy 3).i (iy 3).S
sym_walk wIv4 := run code jt cuts (iv 4).i (iv 4).S
sym_walk wIr4 := run code jt cuts (ir2 4).i (ir2 4).S
sym_walk wIy4 := run code jt cuts (iy 4).i (iy 4).S
sym_walk wIv5 := run code jt cuts (iv 5).i (iv 5).S
sym_walk wIr5 := run code jt cuts (ir2 5).i (ir2 5).S
sym_walk wIy5 := run code jt cuts (iy 5).i (iy 5).S
sym_walk wIv6 := run code jt cuts (iv 6).i (iv 6).S
sym_walk wIr6 := run code jt cuts (ir2 6).i (ir2 6).S
sym_walk wIy6 := run code jt cuts (iy 6).i (iy 6).S
sym_walk wIv7 := run code jt cuts (iv 7).i (iv 7).S
sym_walk wIr7 := run code jt cuts (ir2 7).i (ir2 7).S
sym_walk wIy7 := run code jt cuts (iy 7).i (iy 7).S
sym_walk wIv8 := run code jt cuts (iv 8).i (iv 8).S
sym_walk wIr8 := run code jt cuts (ir2 8).i (ir2 8).S
sym_walk wIy8 := run code jt cuts (iy 8).i (iy 8).S
sym_walk wIv9 := run code jt cuts (iv 9).i (iv 9).S
sym_walk wIr9 := run code jt cuts (ir2 9).i (ir2 9).S
sym_walk wIy9 := run code jt cuts (iy 9).i (iy 9).S
sym_walk wIv10 := run code jt cuts (iv 10).i (iv 10).S
sym_walk wIr10 := run code jt cuts (ir2 10).i (ir2 10).S
sym_walk wIy10 := run code jt cuts (iy 10).i (iy 10).S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

theorem iv0_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 0) (Piv rt σ0 m0 h n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 0) (Pch rt σ0 m0 h n 0) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv0 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir20_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 0) (Pch rt σ0 m0 h n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 0) (Pch rt σ0 m0 h n 0) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy0_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 0) (Pch rt σ0 m0 h n 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (0 + 1)) (Pil rt σ0 m0 h n (0 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy0 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 8, 32), (5, 272, 296), (5, 552, 560), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 8, 32), (5, 272, 296), (5, 552, 560), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv1_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 1) (Piv rt σ0 m0 h n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 1) (Pch rt σ0 m0 h n 1) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv1 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir21_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 1) (Pch rt σ0 m0 h n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 1) (Pch rt σ0 m0 h n 1) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy1_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 1) (Pch rt σ0 m0 h n 1) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (1 + 1)) (Pil rt σ0 m0 h n (1 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy1 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 32, 56), (5, 296, 320), (5, 560, 568), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 32, 56), (5, 296, 320), (5, 560, 568), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv2_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 2) (Piv rt σ0 m0 h n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 2) (Pch rt σ0 m0 h n 2) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv2 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir22_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 2) (Pch rt σ0 m0 h n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 2) (Pch rt σ0 m0 h n 2) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy2_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 2) (Pch rt σ0 m0 h n 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (2 + 1)) (Pil rt σ0 m0 h n (2 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy2 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 56, 80), (5, 320, 344), (5, 568, 576), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 56, 80), (5, 320, 344), (5, 568, 576), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv3_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 3) (Piv rt σ0 m0 h n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 3) (Pch rt σ0 m0 h n 3) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv3 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir23_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 3) (Pch rt σ0 m0 h n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 3) (Pch rt σ0 m0 h n 3) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy3_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 3) (Pch rt σ0 m0 h n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (3 + 1)) (Pil rt σ0 m0 h n (3 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy3 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 80, 104), (5, 344, 368), (5, 576, 584), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 80, 104), (5, 344, 368), (5, 576, 584), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv4_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 4) (Piv rt σ0 m0 h n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 4) (Pch rt σ0 m0 h n 4) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv4 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir24_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 4) (Pch rt σ0 m0 h n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 4) (Pch rt σ0 m0 h n 4) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy4_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 4) (Pch rt σ0 m0 h n 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (4 + 1)) (Pil rt σ0 m0 h n (4 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy4 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 104, 128), (5, 368, 392), (5, 584, 592), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 104, 128), (5, 368, 392), (5, 584, 592), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv5_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 5) (Piv rt σ0 m0 h n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 5) (Pch rt σ0 m0 h n 5) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv5 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir25_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 5) (Pch rt σ0 m0 h n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 5) (Pch rt σ0 m0 h n 5) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy5_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 5) (Pch rt σ0 m0 h n 5) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (5 + 1)) (Pil rt σ0 m0 h n (5 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy5 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 128, 152), (5, 392, 416), (5, 592, 600), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 128, 152), (5, 392, 416), (5, 592, 600), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv6_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 6) (Piv rt σ0 m0 h n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 6) (Pch rt σ0 m0 h n 6) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv6 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir26_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 6) (Pch rt σ0 m0 h n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 6) (Pch rt σ0 m0 h n 6) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy6_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 6) (Pch rt σ0 m0 h n 6) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (6 + 1)) (Pil rt σ0 m0 h n (6 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy6 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 152, 176), (5, 416, 440), (5, 600, 608), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 152, 176), (5, 416, 440), (5, 600, 608), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv7_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 7) (Piv rt σ0 m0 h n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 7) (Pch rt σ0 m0 h n 7) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv7 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir27_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 7) (Pch rt σ0 m0 h n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 7) (Pch rt σ0 m0 h n 7) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy7_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 7) (Pch rt σ0 m0 h n 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (7 + 1)) (Pil rt σ0 m0 h n (7 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy7 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 176, 200), (5, 440, 464), (5, 608, 616), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 176, 200), (5, 440, 464), (5, 608, 616), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv8_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 8) (Piv rt σ0 m0 h n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 8) (Pch rt σ0 m0 h n 8) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv8 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir28_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 8) (Pch rt σ0 m0 h n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 8) (Pch rt σ0 m0 h n 8) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy8_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 8) (Pch rt σ0 m0 h n 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (8 + 1)) (Pil rt σ0 m0 h n (8 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy8 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 200, 224), (5, 464, 488), (5, 616, 624), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 200, 224), (5, 464, 488), (5, 616, 624), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv9_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 9) (Piv rt σ0 m0 h n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 9) (Pch rt σ0 m0 h n 9) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv9 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir29_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 9) (Pch rt σ0 m0 h n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 9) (Pch rt σ0 m0 h n 9) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy9_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 9) (Pch rt σ0 m0 h n 9) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (9 + 1)) (Pil rt σ0 m0 h n (9 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy9 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 224, 248), (5, 488, 512), (5, 624, 632), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 224, 248), (5, 488, 512), (5, 624, 632), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

theorem iv10_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 10) (Piv rt σ0 m0 h n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 10) (Pch rt σ0 m0 h n 10) g' st' (rtRel σ0.own)) st :=
  iv_gen hp hIH hSr hpre wIv10 (by decide +kernel) (by decide +kernel) (lim := [(0, 0, 8), (0, 120, 144)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl hA

theorem ir210_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 10) (Pch rt σ0 m0 h n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 10) (Pch rt σ0 m0 h n 10) g' st' (rtRel σ0.own)) st :=
  ir2_gen hp hpre hS wIr10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hA

theorem iy10_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 10) (Pch rt σ0 m0 h n 10) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (10 + 1)) (Pil rt σ0 m0 h n (10 + 1)) g' st'
          (rtRel σ0.own)) st :=
  iy_gen hp hpre hS wIy10 (by decide +kernel)
      (lim0 := [(5, 538, 540), (5, 248, 272), (5, 512, 536), (5, 632, 640), (6, 0, 8), (6, 536, 538)])
    (lim1 := [(0, 0, 192), (1, 0, 24), (5, 538, 540), (5, 248, 272), (5, 512, 536), (5, 632, 640), (6, 0, 8),
        (6, 536, 538)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
