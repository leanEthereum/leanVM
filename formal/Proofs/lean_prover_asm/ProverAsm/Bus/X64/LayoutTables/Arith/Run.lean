module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main8
public import ProverAsm.Bus.X64.LayoutTables.Arith.Main9
public import ProverAsm.Heavy

/-!
# `flushes_arith` meets its contract

The steps of `Arith.Main1` to `Main9` in order, a segment each: the main line from the entry to the branch on
`multiply` (`main_run`), the branch without it (`add_run`), the multiply loop's three lanes (`lane0_run` to
`lane2_run`), the tail from `t0` (`tail_run`). Each segment ends in its successor's start (`hk`). `flT_false` and
`flT_true` say that the `Flushes` the tail returns is `flushesArithRs opcode multiply`. `flushesArith_spec`: the
segments from the entry.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-! ## The `Flushes` returned -/

/-- `memory`'s `values` without `multiply`: `col(va[i], 0) + col(vb[i], 0)`. -/
abbrev vsAdd : Vector FormRs 3 := #v[sumL 0, sumL 1, sumL 2]

/-- `memory`'s `values` with `multiply`: each lane's sum of products. -/
abbrev vsMul : Vector FormRs 3 := #v[pS 0 3, pS 1 5, pS 2 4]

theorem flT_false (op : Nat) : flT op vsAdd = flushesArithRs op false := rfl

theorem flT_true (op : Nat) : flT op vsMul = flushesArithRs op true := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-! ## The segments -/

/-- **From the entry to the branch on `multiply`** (`c8`), the opcode `op` the entry's RSI. -/
theorem main_run (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {Sc Sl Sd : Nat}
    (hcols9 : ColsSpec 9 Sc) (hcols3 : ColsSpec 3 Sc) (hSc : Sc + 688 ≤ S) (hcol : ColSpec rt Sl)
    (hSl : Sl + 688 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (hsd : StateDerivedSpec rt Sd)
    (hSd : Sd + 688 ≤ S) (hbc : BytecodeSpec rt Sr) (hSb : bytecodeStack Sr 0 + 688 ≤ S)
    (hmc : MemoryColsSpec rt Sr) (hSm : memoryColsStack Sr 0 + 688 ≤ S)
    (hk : ∀ st g, AtA k S σ0 m0 c8 (Held rt σ0 m0 688 (GA 15) (rC8 (reg m0 .rsi).toNat) []) g st →
      Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) ⟨m0, Host.addrOf k⟩ := by
  refine Eventually.bind (entry_step (by assumption) (by assumption) (by assumption) (by assumption)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (c1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (c2_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (c3_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (c4_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p1_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p2_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n2_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (d5_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (c5_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p3_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n3_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p4_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n4_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p5_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n5_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (o1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p6_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n6_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p7_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n7_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (o2_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p8_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n8_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p9_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n9_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (o3_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p10_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n10_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (o4_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p11_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n11_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (d11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (c6_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p12_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n12_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p13_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n13_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (d13_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (c7_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p14_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n14_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p15_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n15_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (d15_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  exact hk st g hA

/-- **The branch without `multiply`**, from `b0` to `t0`. -/
theorem add_run (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (hadd : FormAddSpec rt Sr) (hSa : formAddStack Sr + 688 ≤ S)
    {op : Nat}
    (hk : ∀ st g, AtA k S σ0 m0 t0 (Held rt σ0 m0 688 (GA 15) (rL op [(40, sumL 0), (64, sumL 1), (88, sumL 2)]) [])
      g st → Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 b0 (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st := by
  refine Eventually.bind (b0_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q1_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (k1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q2_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (l2_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (f1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q3_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (k3_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q4_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (l4_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (f2_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s1_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (a1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q5_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (k5_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q6_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (l6_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (f3_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q7_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (k7_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q8_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (l8_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (f4_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s2_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (a2_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q9_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (k9_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q10_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (l10_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (f5_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q11_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (k11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (q12_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (l12_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (f6_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s3_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  exact hk st g hA

/-- **The multiply loop's lane 0**, from `lh 0` to `lh 1`. -/
theorem lane0_run (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (hads : AddScaledSpec rt Sr)
    (hSs : addScaledStack Sr + 688 ≤ S) (hfree : FreeSpec rt Sr) {op : Nat}
    (hk : ∀ st g, AtA k S σ0 m0 (lh 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) []) g st →
      Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (lh 0) (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st := by
  refine Eventually.bind (lh0_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA00_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA00_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB00_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB00_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS00_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK00_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx00_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA01_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA01_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB01_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB01_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS01_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK01_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx01_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA02_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA02_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB02_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB02_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS02_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK02_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx02_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  exact hk st g hA

/-- **The multiply loop's lane 1**, from `lh 1` to `lh 2`. -/
theorem lane1_run (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (hads : AddScaledSpec rt Sr)
    (hSs : addScaledStack Sr + 688 ≤ S) (hfree : FreeSpec rt Sr) {op : Nat}
    (hk : ∀ st g, AtA k S σ0 m0 (lh 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) []) g st →
      Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (lh 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st := by
  refine Eventually.bind (lh1_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA10_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA10_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB10_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB10_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS10_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK10_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx10_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA11_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB11_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx11_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA12_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA12_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB12_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB12_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS12_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK12_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx12_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA13_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA13_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB13_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB13_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS13_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK13_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx13_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA14_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA14_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB14_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB14_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS14_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK14_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx14_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  exact hk st g hA

/-- **The multiply loop's lane 2**, from `lh 2` to `t0`. -/
theorem lane2_run (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (hads : AddScaledSpec rt Sr)
    (hSs : addScaledStack Sr + 688 ≤ S) (hfree : FreeSpec rt Sr) {op : Nat}
    (hk : ∀ st g, AtA k S σ0 m0 t0 (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 3), (64, pS 1 5), (88, pS 2 4)]) [])
      g st → Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (lh 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st := by
  refine Eventually.bind (lh2_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA20_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA20_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB20_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB20_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS20_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK20_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx20_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA21_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA21_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB21_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB21_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS21_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK21_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx21_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA22_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA22_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB22_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB22_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS22_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK22_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx22_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mA23_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kA23_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (mB23_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kB23_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (aS23_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (fK23_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (nx23_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  exact hk st g hA

/-- **The tail**, from `t0` to the return: the `Flushes` returned `flushesArithRs opcode multiply` (`hres`). -/
theorem tail_run (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (hmem : MemorySpec rt Sr) (hSy : memoryStack Sr 0 + 688 ≤ S)
    {Sx : Nat} (hdrop : DropFormsSpec rt Sx) (hSx : Sx + 688 ≤ S) {op : Nat} {vs : Vector FormRs 3}
    (hres : flT op vs = flushesArithRs (reg m0 .rsi).toNat mul) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 t0 (Held rt σ0 m0 688 (GA 15) (rT op vs) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st := by
  refine Eventually.bind (t0_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p16_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n16_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p17_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n17_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (d17_step (by assumption) (by assumption) (by assumption) (hA.reP hA.p)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (m17_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (c9_step (by assumption) (by assumption) (by assumption) (by assumption)
      (hA.reP hA.p)) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr hx)
  exact c10_step hp h hS hres hA

end

/-! ## The contract -/

/-- The callees' stacks within `flushes_arith`'s. -/
theorem fa_stack {Sr S : Nat} (hst : flushesArithStack Sr ≤ S) :
    688 ≤ S ∧ Sr + 688 ≤ S ∧ bytecodeStack Sr 0 + 688 ≤ S ∧ memoryColsStack Sr 0 + 688 ≤ S ∧
      memoryStack Sr 0 + 688 ≤ S ∧ formAddStack Sr + 688 ≤ S ∧ addScaledStack Sr + 688 ≤ S := by
  simp only [flushesArithStack, memoryColsStack, memoryStack, bytecodeStack, countedClosureStack,
    specExtendStack, formAddStack, addScaledStack] at hst ⊢
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`flushes_arith` meets its contract**, with its callees' for `Sr` bytes of stack (`cols`, `col` and
`state_derived` for `Sc`, `Sl` and `Sd`, `drop_glue::<[Form]>` for `Sx`, each within `flushes_arith`'s stack). -/
theorem flushesArith_spec (hp : Placed code k) {Sc Sl Sd Sx : Nat} (hcols9 : ColsSpec 9 Sc)
    (hcols3 : ColsSpec 3 Sc) (hSc : Sc + 688 ≤ flushesArithStack Sr) (hcol : ColSpec rt Sl)
    (hSl : Sl + 688 ≤ flushesArithStack Sr) (hmal : MallocSpec rt Sr) (hsd : StateDerivedSpec rt Sd)
    (hSd : Sd + 688 ≤ flushesArithStack Sr) (hbc : BytecodeSpec rt Sr) (hmc : MemoryColsSpec rt Sr)
    (hadd : FormAddSpec rt Sr) (hads : AddScaledSpec rt Sr) (hfree : FreeSpec rt Sr) (hmem : MemorySpec rt Sr)
    (hdrop : DropFormsSpec rt Sx) (hSx : Sx + 688 ≤ flushesArithStack Sr) : FlushesArithSpec rt Sr := by
  intro S σ0 mul hst m0 h
  have hl : Kraken.label! flushesArithLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  obtain ⟨hS, hSr, hSb, hSm, hSy, hSa, hSs⟩ := fa_stack hst
  refine main_run hp h hS hcols9 hcols3 (le_trans hSc hst) hcol (le_trans hSl hst) hmal hSr hsd
    (le_trans hSd hst) hbc hSb hmc hSm
    fun st g hA => ?_
  refine Eventually.bind (c8_step hp h hS (hA.reP hA.p)) fun st hx => ?_
  have hSx' : Sx + 688 ≤ S := le_trans hSx hst
  rcases hx with ⟨hmul, g, hA⟩ | ⟨hmul, g, hA⟩
  · subst hmul
    refine add_run hp h hS hmal hSr hadd hSa (fun st g hA => ?_) hA
    exact tail_run hp h hS hmal hSr hmem hSy hdrop hSx' (vs := vsAdd) (flT_false _)
      (hA.reP (hA.p.setHz fun o ho => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp)))
  · subst hmul
    refine lane0_run hp h hS hmal hSr hads hSs hfree (fun st g hA => ?_) hA
    refine lane1_run hp h hS hmal hSr hads hSs hfree (fun st g hA => ?_) hA
    refine lane2_run hp h hS hmal hSr hads hSs hfree (fun st g hA => ?_) hA
    exact tail_run hp h hS hmal hSr hmem hSy hdrop hSx' (vs := vsMul) (flT_true _)
      (hA.reP (hA.p.setHz fun o ho => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp)))

end

#guard_axioms flushesArith_spec

end

end ProverAsm.Bus.X64.LayoutTables.Arith
