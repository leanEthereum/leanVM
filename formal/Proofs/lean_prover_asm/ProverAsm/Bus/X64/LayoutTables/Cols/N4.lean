module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure02

/-!
# `cols` for four names

`[&str; 4]::try_map` of the pinned assembly (`LayoutColsClosure02.code`, 181 directives): six pushes and 24 bytes
of locals (the columns' count at the frame's offset 8, the result's address at 16), the names' eight words in
registers, then for each name the two loops, its index in a register, the four indices stored at the result.

The cuts: the outer heads at 20, 58, 94, 130, the inner heads at 33, 70, 106, 142, the stores at 167. The first
copy keeps the last name's length in R10 inside the inner loop (RBP holds the shorter length there).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Cols
open ProverX64V3Clmul.Verifier.LayoutColsClosure02

set_option Elab.async false

@[expose] public section

/-- The frame's words: the columns' count, the result's address. -/
abbrev w4 : List Write := [⟨0, 8, 8, .var 2⟩, ⟨0, 16, 8, .ptr 1 0⟩]
/-- `columns`, in RDX at every head. -/
abbrev k4 : List (Reg64 × Sym) := [(.rdx, .var 3)]
/-- The registers an inner head adds: the column's length and pointer, the byte, the shorter length. -/
abbrev inner (rl rp rk rm : Reg64) : List (Reg64 × Sym) := [(rl, .var 21), (rp, .var 22), (rk, .var 23), (rm, .var 24)]
abbrev r0 : List (Reg64 × Sym) := k4 ++ [(.rsi, .var 20), (.r11, .var 28), (.r15, .var 29), (.rbx, .var 42),
    (.r14, .var 43), (.r9, .var 44), (.rcx, .var 45), (.rax, .var 46), (.rbp, .var 47)]
abbrev r0i : List (Reg64 × Sym) := k4 ++ [(.rsi, .var 20), (.r11, .var 28), (.r15, .var 29), (.rbx, .var 42),
    (.r14, .var 43), (.r9, .var 44), (.rcx, .var 45), (.rax, .var 46), (.r10, .var 47)]
abbrev r1 : List (Reg64 × Sym) := k4 ++ [(.r11, .var 20), (.rsi, .var 30), (.rbx, .var 28), (.r14, .var 29),
    (.r9, .var 44), (.rcx, .var 45), (.rax, .var 46), (.rbp, .var 47)]
abbrev r2 : List (Reg64 × Sym) := k4 ++ [(.rbx, .var 20), (.rsi, .var 30), (.r11, .var 31), (.r9, .var 28),
    (.rcx, .var 29), (.rax, .var 46), (.rbp, .var 47)]
abbrev r3 : List (Reg64 × Sym) := k4 ++ [(.r9, .var 20), (.rsi, .var 30), (.r11, .var 31), (.rbx, .var 32),
    (.rax, .var 28), (.rbp, .var 29)]
abbrev O0 : Cut2 := oCut 4 72 20 r0 w4
abbrev I0 : Cut2 := iCut 4 72 33 (r0i ++ inner .r12 .r8 .r13 .rbp) w4
abbrev O1 : Cut2 := oCut 4 72 58 r1 w4
abbrev I1 : Cut2 := iCut 4 72 70 (r1 ++ inner .r15 .r8 .r12 .r13) w4
abbrev O2 : Cut2 := oCut 4 72 94 r2 w4
abbrev I2 : Cut2 := iCut 4 72 106 (r2 ++ inner .r14 .r8 .r15 .r12) w4
abbrev O3 : Cut2 := oCut 4 72 130 r3 w4
abbrev I3 : Cut2 := iCut 4 72 142 (r3 ++ inner .r10 .r8 .r14 .r15) w4
abbrev D : Cut2 := dCut 4 72 167 [(.rsi, .var 30), (.r11, .var 31), (.rbx, .var 32), (.r9, .var 33)] w4
/-- The cuts' directives. -/
def cuts : List Nat := [20, 33, 58, 70, 94, 106, 130, 142, 167]

sym_walk wE := run code (jumpTable code) cuts (entry 4 72).i (entry 4 72).S
sym_walk wO0 := run code (jumpTable code) cuts O0.i O0.S
sym_walk wI0 := run code (jumpTable code) cuts I0.i I0.S
sym_walk wO1 := run code (jumpTable code) cuts O1.i O1.S
sym_walk wI1 := run code (jumpTable code) cuts I1.i I1.S
sym_walk wO2 := run code (jumpTable code) cuts O2.i O2.S
sym_walk wI2 := run code (jumpTable code) cuts I2.i I2.S
sym_walk wO3 := run code (jumpTable code) cuts O3.i O3.S
sym_walk wI3 := run code (jumpTable code) cuts I3.i I3.S
sym_walk wD := run code (jumpTable code) cuts D.i D.S

section
variable [Host] {k S : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hfs : 72 ≤ S) (hn : ns.length = 4)
include hp hpre hfs hn

theorem o0 : ∀ i g st, At2 k m0 72 NoOut NoH O0 (PO S cs ns pn m0 0 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 72 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i) st := by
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

theorem i0 : ∀ i kk g st, At2 k m0 72 NoOut NoH I0 (PI S cs ns pc pn m0 0 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 72 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i kk) st := by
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

theorem o1 : ∀ i g st, At2 k m0 72 NoOut NoH O1 (PO S cs ns pn m0 1 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 72 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i) st := by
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

theorem i1 : ∀ i kk g st, At2 k m0 72 NoOut NoH I1 (PI S cs ns pc pn m0 1 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 72 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i kk) st := by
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

theorem o2 : ∀ i g st, At2 k m0 72 NoOut NoH O2 (PO S cs ns pn m0 2 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 72 S m0 cs ns pc pn O2 I2 O3 (PO S cs ns pn m0 3 0) 2 i) st := by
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

theorem i2 : ∀ i kk g st, At2 k m0 72 NoOut NoH I2 (PI S cs ns pc pn m0 2 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 72 S m0 cs ns pc pn O2 I2 O3 (PO S cs ns pn m0 3 0) 2 i kk) st := by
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

theorem o3 : ∀ i g st, At2 k m0 72 NoOut NoH O3 (PO S cs ns pn m0 3 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 72 S m0 cs ns pc pn O3 I3 D (PD S cs ns m0) 3 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO3 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i3 : ∀ i kk g st, At2 k m0 72 NoOut NoH I3 (PI S cs ns pc pn m0 3 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 72 S m0 cs ns pc pn O3 I3 D (PD S cs ns m0) 3 i kk) st := by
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
      (i_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem entry_step : Eventually (step1 Host.exe)
    (fun st => ∃ g, At2 k m0 72 NoOut NoH O0 (PO S cs ns pn m0 0 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (n := 4) hpre hfs hn
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _
    ⟨_, entry_O hpre hfs hn (by decide) (by decide +kernel) hA hm hpc (by decide +kernel) (by decide +kernel)⟩, trivial⟩

theorem d_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 72 NoOut NoH D (PD S cs ns m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (d_exit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel)),
    trivial⟩


end

/-- **`cols`' `[&str; 4]::try_map` meets its contract**, with 72 bytes of stack. -/
theorem cols4_spec [Host] {k S : Nat} (hp : Placed code k) (hfs : 72 ≤ S) : ColsSpec 4 S := by
  intro cs ns pc pn hn m0 hpre
  rw [show Kraken.label! (colsLabel 4) = Host.addrOf (k + 0) from hp.label (by decide +kernel),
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
  exact d_step hp hpre hfs hn hA4


end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Cols.N4.cols4_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cols4_spec

end ProverAsm.Bus.X64.LayoutTables.Cols.N4
