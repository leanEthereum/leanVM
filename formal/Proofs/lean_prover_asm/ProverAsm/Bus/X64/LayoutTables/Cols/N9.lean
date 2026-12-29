module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure04
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure04

/-!
# `cols` for nine names

`[&str; 9]::try_map` of the pinned assembly (`LayoutColsClosure04.code`, 403 directives): six pushes and 104 bytes
of locals (the result's address at the frame's offset 24, most names' words spilled to the frame), then for each name
the two loops, its index in a register or (names 0 and 1) on the frame, the nine indices stored at the result.

The cuts: the outer heads at 40, 82, 121, 158, 195, 232, 269, 307, 344, the inner heads at 53, 95, 133, 170, 207,
244, 281, 319, 356, the stores at 381. The columns' count is in R13, in R9 inside the first inner loop (R13 holds
the column's length there).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N9

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Cols
open ProverX64V3Clmul.Verifier.LayoutColsClosure04

set_option Elab.async false

@[expose] public section

/-- The registers an inner head adds: the column's length and pointer, the byte, the shorter length. -/
abbrev inner (rl rp rk rm : Reg64) : List (Reg64 × Sym) := [(rl, .var 21), (rp, .var 22), (rk, .var 23), (rm, .var 24)]
/-- The frame's words every head keeps: the result's address, the names' words the entry spilled. -/
abbrev wB : List Write := [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 88, 8, .var 43⟩, ⟨0, 80, 8, .var 45⟩, ⟨0, 72, 8, .var 47⟩, ⟨0,
    64, 8, .var 49⟩, ⟨0, 56, 8, .var 51⟩, ⟨0, 48, 8, .var 53⟩, ⟨0, 32, 8, .var 54⟩, ⟨0, 40, 8, .var 55⟩, ⟨0, 96, 8,
    .var 56⟩]
/-- Each head's registers: the count, `columns`, the current name, the names after it, the indices found. -/
abbrev r0 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.r11, .var 28), (.rax, .var 29), (.r15, .var
    42), (.rbp, .var 44), (.r10, .var 46), (.r8, .var 48), (.r12, .var 50), (.rbx, .var 52)]
abbrev O0 : Cut2 := oCut 9 152 40 r0 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 20⟩])
abbrev I0 : Cut2 := iCut 9 152 53 ([(.r9, .var 2)] ++ r0.tail ++ inner .r13 .rcx .rsi .r14) (wB ++ [⟨0, 16, 8, .var
    57⟩] ++ [⟨0, 0, 8, .var 20⟩])
abbrev r1 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.r11, .var 29), (.r15, .var 28), (.rbp, .var
    44), (.r10, .var 46), (.r8, .var 48), (.r12, .var 50), (.rbx, .var 52)]
abbrev O1 : Cut2 := oCut 9 152 82 r1 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 20⟩])
abbrev I1 : Cut2 := iCut 9 152 95 (r1 ++ [(.r9, .var 20)] ++ inner .r14 .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩]
    ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 20⟩])
abbrev r2 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.r15, .var 20), (.r9, .var 29), (.rbp, .var 28),
    (.r10, .var 46), (.r8, .var 48), (.r12, .var 50), (.rbx, .var 52)]
abbrev O2 : Cut2 := oCut 9 152 121 r2 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I2 : Cut2 := iCut 9 152 133 (r2 ++ inner .rdi .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev r3 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.rbp, .var 20), (.r9, .var 29), (.r10, .var 28),
    (.r15, .var 32), (.r8, .var 48), (.r12, .var 50), (.rbx, .var 52)]
abbrev O3 : Cut2 := oCut 9 152 158 r3 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I3 : Cut2 := iCut 9 152 170 (r3 ++ inner .rdi .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev r4 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.r10, .var 20), (.r9, .var 29), (.r8, .var 28),
    (.r15, .var 32), (.rbp, .var 33), (.r12, .var 50), (.rbx, .var 52)]
abbrev O4 : Cut2 := oCut 9 152 195 r4 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I4 : Cut2 := iCut 9 152 207 (r4 ++ inner .rdi .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev r5 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.rdi, .var 20), (.r9, .var 29), (.r12, .var 28),
    (.r15, .var 32), (.rbp, .var 33), (.r10, .var 34), (.rbx, .var 52)]
abbrev O5 : Cut2 := oCut 9 152 232 r5 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I5 : Cut2 := iCut 9 152 244 (r5 ++ inner .r8 .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev r6 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.r8, .var 20), (.r9, .var 29), (.rbx, .var 28),
    (.r15, .var 32), (.rbp, .var 33), (.r10, .var 34), (.rdi, .var 35)]
abbrev O6 : Cut2 := oCut 9 152 269 r6 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I6 : Cut2 := iCut 9 152 281 (r6 ++ inner .r14 .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev r7 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.rbx, .var 20), (.r11, .var 29), (.r9, .var 28),
    (.r15, .var 32), (.rbp, .var 33), (.r10, .var 34), (.rdi, .var 35), (.r8, .var 36)]
abbrev O7 : Cut2 := oCut 9 152 307 r7 (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I7 : Cut2 := iCut 9 152 319 (r7 ++ inner .r14 .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 57⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev r8 : List (Reg64 × Sym) := [(.r13, .var 2), (.rdx, .var 3), (.r9, .var 20), (.r11, .var 28), (.r15, .var 32),
    (.rbp, .var 33), (.r10, .var 34), (.rdi, .var 35), (.r8, .var 36), (.rbx, .var 37)]
abbrev O8 : Cut2 := oCut 9 152 344 r8 (wB ++ [⟨0, 16, 8, .var 29⟩] ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev I8 : Cut2 := iCut 9 152 356 (r8 ++ inner .r14 .rcx .rsi .rax) (wB ++ [⟨0, 16, 8, .var 29⟩] ++ [⟨0, 0, 8, .var
    30⟩, ⟨0, 8, 8, .var 31⟩])
abbrev D : Cut2 := dCut 9 152 381 [(.r15, .var 32), (.rbp, .var 33), (.r10, .var 34), (.rdi, .var 35), (.r8, .var
    36), (.rbx, .var 37), (.r9, .var 38)] (wB ++ [⟨0, 0, 8, .var 30⟩, ⟨0, 8, 8, .var 31⟩])
/-- The cuts' directives. -/
def cuts : List Nat := [40, 53, 82, 95, 121, 133, 158, 170, 195, 207, 232, 244, 269, 281, 307, 319, 344, 356, 381]

sym_walk wE := run code (jumpTable code) cuts (entry 9 152).i (entry 9 152).S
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
sym_walk wO5 := run code (jumpTable code) cuts O5.i O5.S
sym_walk wI5 := run code (jumpTable code) cuts I5.i I5.S
sym_walk wO6 := run code (jumpTable code) cuts O6.i O6.S
sym_walk wI6 := run code (jumpTable code) cuts I6.i I6.S
sym_walk wO7 := run code (jumpTable code) cuts O7.i O7.S
sym_walk wI7 := run code (jumpTable code) cuts I7.i I7.S
sym_walk wO8 := run code (jumpTable code) cuts O8.i O8.S
sym_walk wI8 := run code (jumpTable code) cuts I8.i I8.S
sym_walk wD := run code (jumpTable code) cuts D.i D.S

section
variable [Host] {k S : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hfs : 152 ≤ S) (hn : ns.length = 9)
include hp hpre hfs hn

theorem o0 : ∀ i g st, At2 k m0 152 NoOut NoH O0 (PO S cs ns pn m0 0 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO0 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i0 : ∀ i kk g st, At2 k m0 152 NoOut NoH I0 (PI S cs ns pc pn m0 0 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI0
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

theorem o1 : ∀ i g st, At2 k m0 152 NoOut NoH O1 (PO S cs ns pn m0 1 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i) st := by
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

theorem i1 : ∀ i kk g st, At2 k m0 152 NoOut NoH I1 (PI S cs ns pc pn m0 1 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i kk) st := by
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

theorem o2 : ∀ i g st, At2 k m0 152 NoOut NoH O2 (PO S cs ns pn m0 2 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O2 I2 O3 (PO S cs ns pn m0 3 0) 2 i) st := by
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

theorem i2 : ∀ i kk g st, At2 k m0 152 NoOut NoH I2 (PI S cs ns pc pn m0 2 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O2 I2 O3 (PO S cs ns pn m0 3 0) 2 i kk) st := by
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

theorem o3 : ∀ i g st, At2 k m0 152 NoOut NoH O3 (PO S cs ns pn m0 3 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O3 I3 O4 (PO S cs ns pn m0 4 0) 3 i) st := by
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

theorem i3 : ∀ i kk g st, At2 k m0 152 NoOut NoH I3 (PI S cs ns pc pn m0 3 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O3 I3 O4 (PO S cs ns pn m0 4 0) 3 i kk) st := by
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

theorem o4 : ∀ i g st, At2 k m0 152 NoOut NoH O4 (PO S cs ns pn m0 4 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O4 I4 O5 (PO S cs ns pn m0 5 0) 4 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO4 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i4 : ∀ i kk g st, At2 k m0 152 NoOut NoH I4 (PI S cs ns pc pn m0 4 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O4 I4 O5 (PO S cs ns pn m0 5 0) 4 i kk) st := by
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
      (i_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 (by decide) (by decide))
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem o5 : ∀ i g st, At2 k m0 152 NoOut NoH O5 (PO S cs ns pn m0 5 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O5 I5 O6 (PO S cs ns pn m0 6 0) 5 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO5 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i5 : ∀ i kk g st, At2 k m0 152 NoOut NoH I5 (PI S cs ns pc pn m0 5 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O5 I5 O6 (PO S cs ns pn m0 6 0) 5 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI5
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

theorem o6 : ∀ i g st, At2 k m0 152 NoOut NoH O6 (PO S cs ns pn m0 6 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O6 I6 O7 (PO S cs ns pn m0 7 0) 6 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO6 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i6 : ∀ i kk g st, At2 k m0 152 NoOut NoH I6 (PI S cs ns pc pn m0 6 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O6 I6 O7 (PO S cs ns pn m0 7 0) 6 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI6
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

theorem o7 : ∀ i g st, At2 k m0 152 NoOut NoH O7 (PO S cs ns pn m0 7 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O7 I7 O8 (PO S cs ns pn m0 8 0) 7 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO7 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 (by decide) (by decide))
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i7 : ∀ i kk g st, At2 k m0 152 NoOut NoH I7 (PI S cs ns pc pn m0 7 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O7 I7 O8 (PO S cs ns pn m0 8 0) 7 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI7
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

theorem o8 : ∀ i g st, At2 k m0 152 NoOut NoH O8 (PO S cs ns pn m0 8 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 152 S m0 cs ns pc pn O8 I8 D (PD S cs ns m0) 8 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO8 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i8 : ∀ i kk g st, At2 k m0 152 NoOut NoH I8 (PI S cs ns pc pn m0 8 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 152 S m0 cs ns pc pn O8 I8 D (PD S cs ns m0) 8 i kk) st := by
  intro i kk g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI8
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
    (fun st => ∃ g, At2 k m0 152 NoOut NoH O0 (PO S cs ns pn m0 0 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (n := 9) hpre hfs hn
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _
    ⟨_, entry_O hpre hfs hn (by decide) (by decide +kernel) hA hm hpc (by decide +kernel) (by decide +kernel)⟩, trivial⟩

theorem d_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 152 NoOut NoH D (PD S cs ns m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (d_exit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel)),
    trivial⟩


end

/-- **`cols`' `[&str; 9]::try_map` meets its contract**, with 152 bytes of stack. -/
theorem cols9_spec [Host] {k S : Nat} (hp : Placed code k) (hfs : 152 ≤ S) : ColsSpec 9 S := by
  intro cs ns pc pn hn m0 hpre
  rw [show Kraken.label! (colsLabel 9) = Host.addrOf (k + 0) from hp.label (by decide +kernel),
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
  refine Eventually.bind (loop (o5 hp hpre hfs hn) (i5 hp hpre hfs hn) 0 g5 st5 hA5)
    fun st6 ⟨g6, hA6⟩ => ?_
  refine Eventually.bind (loop (o6 hp hpre hfs hn) (i6 hp hpre hfs hn) 0 g6 st6 hA6)
    fun st7 ⟨g7, hA7⟩ => ?_
  refine Eventually.bind (loop (o7 hp hpre hfs hn) (i7 hp hpre hfs hn) 0 g7 st7 hA7)
    fun st8 ⟨g8, hA8⟩ => ?_
  refine Eventually.bind (loop (o8 hp hpre hfs hn) (i8 hp hpre hfs hn) 0 g8 st8 hA8)
    fun st9 ⟨g9, hA9⟩ => ?_
  exact d_step hp hpre hfs hn hA9


end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Cols.N9.cols9_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cols9_spec

end ProverAsm.Bus.X64.LayoutTables.Cols.N9
