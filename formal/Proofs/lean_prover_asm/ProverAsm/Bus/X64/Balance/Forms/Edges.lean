module

public import ProverAsm.Bus.X64.Balance.Forms.Reg
public import Elf.X64.Sym.Cfg.Rt

/-!
# `prove_balance`'s forms: what each edge's check says

A walk's leaf from cut `A` to cut `B` is an edge (`edgeChk`) or a call (`callChk`): `edgeOk2` or `callOk2`, the
source's dirty ranges and the leaf's writes covered by `B`'s or in a block (a region from 8 on, `covOk`), the writes
`LimOk`, and for a call RSP at the return slot and the arguments `args`. A panic leaf has RSP 8 into the frame
(`stopChk`). Each walk module (`Walk0` to `Walk2`) checks its leaves with these.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance

@[expose] public section

/-- The source's ranges `l` are covered by `B`'s dirty ranges, or lie in a block (a region from 8 on). -/
def covOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q => covered σ ex A B q || decide (8 ≤ q.1) && decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- **An edge** from `A` to `B` under `σ`, new regions from `p` on, the leaf `S` writing `lim`. -/
def edgeChk (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σ A B p S lim && covOk σ [] A B (A.dirty ++ lim) && LimOk A entryRs lim

/-- **A call** from `A` returning at `B`, the results `res`, the arguments `args`. -/
def callChk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) (args : List (Reg64 × Sym)) : Bool :=
  callOk2 σ res [] A B p S lim [] [] && covOk σ (exOf res []) A B (A.dirty ++ lim) && LimOk A entryRs lim &&
    S.reg .rsp == some (.ptr 0 0) && args.all fun a => S.reg a.1 == some a.2

/-- **A panic leaf**: RSP 8 into the frame. -/
def stopChk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 8)

/-- The writes of a leaf from a cut with the forms' block: the frame below the pushes, the block. -/
def limB : List (Nat × Nat × Nat) := [(0, 0, 2416), (8, 0, 432)]

/-- With table `t`'s coefficients' block too. -/
def limZ (t : Nat) : List (Nat × Nat × Nat) := limB ++ [(9, 0, 24 * wd t)]

end

end ProverAsm.Bus.X64.Balance.Forms
