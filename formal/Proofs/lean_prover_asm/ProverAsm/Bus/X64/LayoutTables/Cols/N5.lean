module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure03
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure03

/-!
# `cols` for five names

`[&str; 5]::try_map` of the pinned assembly (`LayoutColsClosure03.code`, 233 directives): six pushes and 40 bytes
of locals (the result's address at the frame's offset 8, the lengths of names 4, 3 and 1 at 16, 24 and 32), the other
names' words in registers, then for each name the two loops, its index in a register, the five indices stored at the
result.

The cuts: the outer heads at 36, 67, 106, 143, 179, the inner heads at 50, 80, 118, 155, 191, the stores at 216. The
first copy's blocks are in another order: its tests after a compare branch to the miss (`found_neg`) and its outer
loop's test to the panic (`loop_pos`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N5

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Cols
open ProverX64V3Clmul.Verifier.LayoutColsClosure03

set_option Elab.async false

@[expose] public section

/-- The registers an inner head adds: the column's length and pointer, the byte, the shorter length. -/
abbrev inner (rl rp rk rm : Reg64) : List (Reg64 × Sym) := [(rl, .var 21), (rp, .var 22), (rk, .var 23), (rm, .var 24)]
abbrev r0 : List (Reg64 × Sym) := [(.rdx, .var 3), (.rcx, .var 2), (.rsi, .var 20), (.r11, .var 28), (.rdi, .var
    29), (.r15, .var 42), (.rbx, .var 44), (.r14, .var 45), (.r9, .var 46), (.rax, .var 48)]
abbrev r0i : List (Reg64 × Sym) := [(.rdx, .var 3), (.r12, .var 2), (.rsi, .var 20), (.r11, .var 28), (.rdi, .var
    29), (.r15, .var 42), (.rbx, .var 44), (.rcx, .var 45), (.r9, .var 46), (.rax, .var 48)]
abbrev r1 : List (Reg64 × Sym) := [(.rdx, .var 3), (.r12, .var 2), (.r11, .var 20), (.rsi, .var 30), (.r15, .var
    28), (.rbx, .var 44), (.r14, .var 45), (.r9, .var 46), (.rax, .var 48)]
abbrev r2 : List (Reg64 × Sym) := [(.rdx, .var 3), (.rcx, .var 2), (.r15, .var 20), (.rsi, .var 30), (.r11, .var
    31), (.rbx, .var 28), (.r14, .var 29), (.r9, .var 46), (.rax, .var 48)]
abbrev r3 : List (Reg64 × Sym) := [(.rdx, .var 3), (.rcx, .var 2), (.rbx, .var 20), (.rsi, .var 30), (.r11, .var
    31), (.r15, .var 32), (.r9, .var 28), (.r12, .var 29), (.rax, .var 48)]
abbrev r4 : List (Reg64 × Sym) := [(.rdx, .var 3), (.rcx, .var 2), (.r9, .var 20), (.rsi, .var 30), (.r11, .var 31),
    (.r15, .var 32), (.rbx, .var 33), (.rax, .var 28), (.r12, .var 29)]
abbrev w0 : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 16, 8, .var 49⟩, ⟨0, 24, 8, .var 47⟩, ⟨0, 32, 8, .var 43⟩]
abbrev w1 : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 16, 8, .var 49⟩, ⟨0, 24, 8, .var 47⟩, ⟨0, 32, 8, .var 29⟩]
abbrev w2 : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 16, 8, .var 49⟩, ⟨0, 24, 8, .var 47⟩]
abbrev w3 : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 16, 8, .var 49⟩]
abbrev w4 : List Write := [⟨0, 8, 8, .ptr 1 0⟩]
abbrev O0 : Cut2 := oCut 5 88 36 r0 w0
abbrev I0 : Cut2 := iCut 5 88 50 (r0i ++ inner .rbp .r10 .r8 .r13) w0
abbrev O1 : Cut2 := oCut 5 88 67 r1 w1
abbrev I1 : Cut2 := iCut 5 88 80 (r1 ++ [(.rcx, .var 29)] ++ inner .r13 .r10 .r8 .rdi) w1
abbrev O2 : Cut2 := oCut 5 88 106 r2 w2
abbrev I2 : Cut2 := iCut 5 88 118 (r2 ++ inner .r12 .r10 .r8 .rdi) w2
abbrev O3 : Cut2 := oCut 5 88 143 r3 w3
abbrev I3 : Cut2 := iCut 5 88 155 (r3 ++ inner .r14 .r10 .r8 .rdi) w3
abbrev O4 : Cut2 := oCut 5 88 179 r4 w4
abbrev I4 : Cut2 := iCut 5 88 191 (r4 ++ inner .r10 .r14 .r8 .rdi) w4
abbrev D : Cut2 := dCut 5 88 216 [(.rsi, .var 30), (.r11, .var 31), (.r15, .var 32), (.rbx, .var 33), (.r9, .var 34)] w4
/-- The cuts' directives. -/
def cuts : List Nat := [36, 50, 67, 80, 106, 118, 143, 155, 179, 191, 216]

sym_walk wE := run code (jumpTable code) cuts (entry 5 88).i (entry 5 88).S
sym_walk wO0 := run code (jumpTable code) cuts O0.i O0.S
sym_walk wI0 := run code (jumpTable code) cuts I0.i I0.S
sym_walk wO1 := run code (jumpTable code) cuts O1.i O1.S
sym_walk wI1 := run code (jumpTable code) cuts I1.i I1.S
sym_walk wO2 := run code (jumpTable code) cuts O2.i O2.S
sym_walk wI2 := run code (jumpTable code) cuts I2.i I2.S
sym_walk wO3 := run code (jumpTable code) cuts O3.i O3.S
sym_walk wI3 := run code (jumpTable code) cuts I3.i I3.S
sym_walk wO4 := run code (jumpTable code) cuts O4.i O4.S
sym_walk wI4 := run code (jumpTable code) cuts I4.i I4.S
sym_walk wD := run code (jumpTable code) cuts D.i D.S

section
variable [Host] {k S : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hfs : 88 ≤ S) (hn : ns.length = 5)
include hp hpre hfs hn

theorem o0 : ∀ i g st, At2 k m0 88 NoOut NoH O0 (PO S cs ns pn m0 0 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 88 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO0 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact (o_last hpre hfs hA (loop_pos hc.1) hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) (loop_pos hc.1) hc.2.1 hc.2.2.1 rfl)
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i0 : ∀ i kk g st, At2 k m0 88 NoOut NoH I0 (PI S cs ns pc pn m0 0 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 88 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI0
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · exact (i_lastK hpre hfs hA (loop_pos hc.1) (found_neg hc.2.1) hc.2.2.1).elim
  · exact .done _
      (i_missK hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) (loop_pos hc.1) (found_neg hc.2.1)
          hc.2.2.1)
  · exact (i_hitK hpre hfs hA (found_neg hc.1) hc.2.1).elim
  · exact .done _
      (i_more hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact (i_last hpre hfs hA (loop_pos hc.1) (found_neg hc.2.1) hc.2.2.1 hc.2.2.2.1).elim
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) (loop_pos hc.1) (found_neg hc.2.1)
          hc.2.2.1 hc.2.2.2.1)
  · exact .done _
      (i_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) (found_neg hc.1) hc.2.1 hc.2.2.1 (by
          decide) (by decide))

theorem o1 : ∀ i g st, At2 k m0 88 NoOut NoH O1 (PO S cs ns pn m0 1 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 88 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO1 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i1 : ∀ i kk g st, At2 k m0 88 NoOut NoH I1 (PI S cs ns pc pn m0 1 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 88 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI1
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · exact (i_hitK hpre hfs hA hc.1 hc.2.1).elim
  · exact .done _
      (i_missK hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1)
  · exact (i_lastK hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (i_more hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (i_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 (by decide) (by decide))
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem o2 : ∀ i g st, At2 k m0 88 NoOut NoH O2 (PO S cs ns pn m0 2 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 88 S m0 cs ns pc pn O2 I2 O3 (PO S cs ns pn m0 3 0) 2 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO2 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i2 : ∀ i kk g st, At2 k m0 88 NoOut NoH I2 (PI S cs ns pc pn m0 2 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 88 S m0 cs ns pc pn O2 I2 O3 (PO S cs ns pn m0 3 0) 2 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI2
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · exact (i_hitK hpre hfs hA hc.1 hc.2.1).elim
  · exact .done _
      (i_missK hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1)
  · exact (i_lastK hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (i_more hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (i_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 (by decide) (by decide))
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem o3 : ∀ i g st, At2 k m0 88 NoOut NoH O3 (PO S cs ns pn m0 3 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 88 S m0 cs ns pc pn O3 I3 O4 (PO S cs ns pn m0 4 0) 3 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO3 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i3 : ∀ i kk g st, At2 k m0 88 NoOut NoH I3 (PI S cs ns pc pn m0 3 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 88 S m0 cs ns pc pn O3 I3 O4 (PO S cs ns pn m0 4 0) 3 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI3
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · exact (i_hitK hpre hfs hA hc.1 hc.2.1).elim
  · exact .done _
      (i_missK hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1)
  · exact (i_lastK hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (i_more hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (i_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 (by decide) (by decide))
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem o4 : ∀ i g st, At2 k m0 88 NoOut NoH O4 (PO S cs ns pn m0 4 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 88 S m0 cs ns pc pn O4 I4 D (PD S cs ns m0) 4 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO4 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i4 : ∀ i kk g st, At2 k m0 88 NoOut NoH I4 (PI S cs ns pc pn m0 4 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 88 S m0 cs ns pc pn O4 I4 D (PD S cs ns m0) 4 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI4
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · exact (i_hitK hpre hfs hA hc.1 hc.2.1).elim
  · exact .done _
      (i_missK hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1)
  · exact (i_lastK hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (i_more hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (i_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem entry_step : Eventually (step1 Host.exe)
    (fun st => ∃ g, At2 k m0 88 NoOut NoH O0 (PO S cs ns pn m0 0 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (n := 5) hpre hfs hn
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _
    ⟨_, entry_O hpre hfs hn (by decide) (by decide +kernel) hA hm hpc (by decide +kernel) (by decide +kernel)⟩, trivial⟩

theorem d_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 88 NoOut NoH D (PD S cs ns m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (d_exit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel)),
    trivial⟩


end

/-- **`cols`' `[&str; 5]::try_map` meets its contract**, with 88 bytes of stack. -/
theorem cols5_spec [Host] {k S : Nat} (hp : Placed code k) (hfs : 88 ≤ S) : ColsSpec 5 S := by
  intro cs ns pc pn hn m0 hpre
  rw [show Kraken.label! (colsLabel 5) = Host.addrOf (k + 0) from hp.label (by decide +kernel),
    Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hfs hn) fun st0 ⟨g0, hA0⟩ => ?_
  refine Eventually.bind (loop (o0 hp hpre hfs hn) (i0 hp hpre hfs hn) 0 g0 st0 hA0)
    fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (loop (o1 hp hpre hfs hn) (i1 hp hpre hfs hn) 0 g1 st1 hA1)
    fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (loop (o2 hp hpre hfs hn) (i2 hp hpre hfs hn) 0 g2 st2 hA2)
    fun st3 ⟨g3, hA3⟩ => ?_
  refine Eventually.bind (loop (o3 hp hpre hfs hn) (i3 hp hpre hfs hn) 0 g3 st3 hA3)
    fun st4 ⟨g4, hA4⟩ => ?_
  refine Eventually.bind (loop (o4 hp hpre hfs hn) (i4 hp hpre hfs hn) 0 g4 st4 hA4)
    fun st5 ⟨g5, hA5⟩ => ?_
  exact d_step hp hpre hfs hn hA5


end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Cols.N5.cols5_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cols5_spec

end ProverAsm.Bus.X64.LayoutTables.Cols.N5
