module

public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Walk0
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges

namespace ProverAsm.Bus.X64.Balance.Forms
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance

#eval let A := cB 0; let B := cA 0 0; let S := wB0.S0; let σ : List (Nat × Sym) := []; let res : List (Reg64 × Nat) := [(.rax, 200)]; let ex := exOf res []; let p := 9
  (B.regs.map fun r => (r, cregOk2 σ res ex A.toCut B.toCut S r),
   B.words.filter (fun w => !cwordOk2 σ res [] A.toCut B.toCut S [] [] p w),
   inherits σ ex A.toCut B.toCut p, roOk σ ex A.toCut B.toCut p, writesWithin S limB,
   bornOk σ ex A B p, labelsOk σ ex A B, newDirty B p, newRw B p,
   covOk σ ex A B (A.dirty ++ limB), LimOk A entryRs limB, S.reg .rsp, S.reg .rdi, S.reg .rsi)
#eval wS_ok
end ProverAsm.Bus.X64.Balance.Forms
