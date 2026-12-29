module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure0

/-!
# `cols` for three names

`[&str; 3]::try_map` of the pinned assembly (`LayoutColsClosure0.code`, 137 directives): seven pushes (the last,
RAX, aligns the stack), the names' six words in registers, then for each name the two loops, its index in a register,
the three indices stored at RDI. The frame is the seven pushes: 56 bytes below the return address.

The cuts: the outer heads at 16, 52, 88, the inner heads at 28, 64, 100, the stores at 125. Name `j`'s copy keeps the
column `i` in RSI, R11, R9, the names after it where the entry put them, the indices found in RSI and R11.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Cols
open ProverX64V3Clmul.Verifier.LayoutColsClosure0

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [16, 28, 52, 64, 88, 100, 125]

/-- The registers every head keeps: `columns`, their count, the result. -/
abbrev keep : List (Reg64 × Sym) := [(.rdx, .var 3), (.rcx, .var 2), (.rdi, .ptr 1 0)]

/-- The registers an inner head adds: the column's length and pointer, the byte, the shorter length. -/
abbrev inner (rl rp rk rm : Reg64) : List (Reg64 × Sym) :=
  [(rl, .var 21), (rp, .var 22), (rk, .var 23), (rm, .var 24)]

abbrev r0 : List (Reg64 × Sym) :=
  keep ++ [(.rsi, .var 20), (.r11, .var 28), (.rbx, .var 29), (.r9, .var 42), (.r10, .var 43), (.rax, .var 44),
    (.r8, .var 45)]
abbrev r1 : List (Reg64 × Sym) :=
  keep ++ [(.r11, .var 20), (.rsi, .var 30), (.r9, .var 28), (.r10, .var 29), (.rax, .var 44), (.r8, .var 45)]
abbrev r2 : List (Reg64 × Sym) :=
  keep ++ [(.r9, .var 20), (.rsi, .var 30), (.r11, .var 31), (.rax, .var 28), (.r8, .var 29)]

abbrev O0 : Cut2 := oCut 3 56 16 r0 []
abbrev I0 : Cut2 := iCut 3 56 28 (r0 ++ inner .r14 .r13 .r15 .r12) []
abbrev O1 : Cut2 := oCut 3 56 52 r1 []
abbrev I1 : Cut2 := iCut 3 56 64 (r1 ++ inner .rbx .r12 .r14 .r15) []
abbrev O2 : Cut2 := oCut 3 56 88 r2 []
abbrev I2 : Cut2 := iCut 3 56 100 (r2 ++ inner .r10 .r15 .rbx .r14) []
abbrev D : Cut2 := dCut 3 56 125 [(.rdi, .ptr 1 0), (.rsi, .var 30), (.r11, .var 31), (.r9, .var 32)] []

sym_walk wE := run code (jumpTable code) cuts (entry 3 56).i (entry 3 56).S
sym_walk wO0 := run code (jumpTable code) cuts O0.i O0.S
sym_walk wI0 := run code (jumpTable code) cuts I0.i I0.S
sym_walk wO1 := run code (jumpTable code) cuts O1.i O1.S
sym_walk wI1 := run code (jumpTable code) cuts I1.i I1.S
sym_walk wO2 := run code (jumpTable code) cuts O2.i O2.S
sym_walk wI2 := run code (jumpTable code) cuts I2.i I2.S
sym_walk wD := run code (jumpTable code) cuts D.i D.S

section
variable [Host] {k S : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hfs : 56 ≤ S) (hn : ns.length = 3)
include hp hpre hfs hn

theorem o0 : ∀ i g st, At2 k m0 56 NoOut NoH O0 (PO S cs ns pn m0 0 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 56 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i) st := by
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

theorem i0 : ∀ i kk g st, At2 k m0 56 NoOut NoH I0 (PI S cs ns pc pn m0 0 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 56 S m0 cs ns pc pn O0 I0 O1 (PO S cs ns pn m0 1 0) 0 i kk) st := by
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

theorem o1 : ∀ i g st, At2 k m0 56 NoOut NoH O1 (PO S cs ns pn m0 1 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 56 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i) st := by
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

theorem i1 : ∀ i kk g st, At2 k m0 56 NoOut NoH I1 (PI S cs ns pc pn m0 1 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 56 S m0 cs ns pc pn O1 I1 O2 (PO S cs ns pn m0 2 0) 1 i kk) st := by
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

theorem o2 : ∀ i g st, At2 k m0 56 NoOut NoH O2 (PO S cs ns pn m0 2 i) g st →
    Eventually (step1 Host.exe)
      (OOut k 56 S m0 cs ns pc pn O2 I2 D (PD S cs ns m0) 2 i) st := by
  intro i g st hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO2 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _
      (o_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 rfl)
  · exact .done _
      (o_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact (o_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1).elim
  · exact .done _
      (o_in hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1)

theorem i2 : ∀ i kk g st, At2 k m0 56 NoOut NoH I2 (PI S cs ns pc pn m0 2 i kk) g st →
    Eventually (step1 Host.exe)
      (IOut k 56 S m0 cs ns pc pn O2 I2 D (PD S cs ns m0) 2 i kk) st := by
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
      (i_hitD hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 rfl)
  · exact .done _
      (i_miss hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)
  · exact (i_last hpre hfs hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1).elim

theorem entry_step : Eventually (step1 Host.exe)
    (fun st => ∃ g, At2 k m0 56 NoOut NoH O0 (PO S cs ns pn m0 0 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (n := 3) hpre hfs hn
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _
    ⟨_, entry_O hpre hfs hn (by decide) (by decide +kernel) hA hm hpc (by decide +kernel) (by decide +kernel)⟩, trivial⟩

theorem d_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 56 NoOut NoH D (PD S cs ns m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (d_exit hpre hfs hn hA hm hpc (by decide +kernel) (by decide +kernel)),
    trivial⟩


end

/-- **`cols`' `[&str; 3]::try_map` meets its contract**, with 56 bytes of stack. -/
theorem cols3_spec [Host] {k S : Nat} (hp : Placed code k) (hfs : 56 ≤ S) : ColsSpec 3 S := by
  intro cs ns pc pn hn m0 hpre
  rw [show Kraken.label! (colsLabel 3) = Host.addrOf (k + 0) from hp.label (by decide +kernel),
    Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hfs hn) fun st0 ⟨g0, hA0⟩ => ?_
  refine Eventually.bind (loop (o0 hp hpre hfs hn) (i0 hp hpre hfs hn) 0 g0 st0 hA0)
    fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (loop (o1 hp hpre hfs hn) (i1 hp hpre hfs hn) 0 g1 st1 hA1)
    fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (loop (o2 hp hpre hfs hn) (i2 hp hpre hfs hn) 0 g2 st2 hA2)
    fun st3 ⟨g3, hA3⟩ => ?_
  exact d_step hp hpre hfs hn hA3


end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Cols.N3.cols3_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cols3_spec

end ProverAsm.Bus.X64.LayoutTables.Cols.N3
