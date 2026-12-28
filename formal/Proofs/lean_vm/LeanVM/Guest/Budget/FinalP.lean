/-
  LeanVM.Guest.Budget.FinalP

  The entries of `main`'s callees against the honest pushes.
-/

module

public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Memory.HonestMain
public import LeanVM.Guest.B1.Main.MainHonestBR
public import LeanVM.Guest.Data.NameStrings

/-!
# `main` within the budget, with its pops

`MainSegs`: `main`'s callees' entries against their segments of the honest pushes (`main_pops_honest`'s hypotheses).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest.Completeness
open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (Budget work hdrOf bytecode)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Main (hm MainPops childSeg daSeg LConsistent Layout MemL)

@[expose] public section

/-- **`main`'s callees' entries against their segments of the honest pushes** on the memory `rd`, a loop not
entered popping `[]`. -/
structure MainSegs (fs : FnId → ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (q : MainPops)
    (rd : Reader) : Prop where
  cx : SameStreams (q.px rd) (Hints.listPushes "claims" (s.claims.xmss.map B1.Main.xCells))
  cs : SameStreams (q.ps rd) (Hints.listPushes "claims" (s.claims.sphincs.map B1.Main.sCells))
  cp : SameStreams (q.pp rd) (Hints.listPushes "claims" (s.claims.leanPcs.map B1.Main.pCells))
  d0 : SameStreams (if (hm fs 0 iv s w).nxd = 0 then [] else q.p0 rd)
    ((B1.Main.xPlan s w).duplicates.map fun c ↦ ("dup_claims", B1.Main.xCells c))
  d1 : SameStreams (if (hm fs 0 iv s w).nsd = 0 then [] else q.p1 rd)
    ((B1.Main.sPlan s w).duplicates.map fun c ↦ ("dup_claims", B1.Main.sCells c))
  dc : SameStreams (if (hm fs 0 iv s w).npd = 0 then [] else q.pc rd)
    ((B1.Main.pPlan s w).duplicates.map fun c ↦ ("dup_claims", B1.Main.pCells c))
  r2 : SameStreams (if (hm fs 0 iv s w).nrx = 0 then [] else q.p2 rd)
    ((w.xmssSignatures.zip (B1.Main.xPlan s w).directSlots).flatMap
      (fun (c, slot) ↦
        ("raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.xmssHints c.1.1 c.1.2 c.2))
  r3 : SameStreams (if (hm fs 0 iv s w).nrs = 0 then [] else q.p3 rd)
    ((w.sphincsSignatures.zip (B1.Main.sPlan s w).directSlots).flatMap
      (fun (c, slot) ↦
        ("sp_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.sphincsHints c.1.1 c.1.2 c.2))
  rp : SameStreams (if (hm fs 0 iv s w).nrp = 0 then [] else q.pr rd)
    ((w.rawLeanPcs.zip (B1.Main.pPlan s w).directSlots).flatMap
      (fun (raw, slot) ↦ ("lean_pcs_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.leanPcsStatementHints raw.2))
  da : w.daMatrix.isSome → SameStreams (q.pd rd) (daSeg w)
  kids : SameStreams ((if (hm fs 0 iv s w).nc = 0 then [] else q.p5 rd) ++
    (if (hm fs 0 iv s w).nc = 0 then [] else q.p6 rd)) (childSeg bytecode iv s w)
  mg : SameStreams (if (hm fs 0 iv s w).nm = 0 then [] else q.pm rd) (B1.Main.mergeSeg s w)
  agg : w.children ≠ [] → SameStreams (q.pa rd) (Hints.batchPushes w.batchingHints)

end
end LeanVM.Guest.Budget
