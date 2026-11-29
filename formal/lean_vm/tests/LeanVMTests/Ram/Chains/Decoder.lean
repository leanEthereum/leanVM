import LeanVMTests.Ram.Chains.FastLib
import LeanVM.Cost.Decoder.Witness

/-!
# Tests: `ram_compile` on the guest decoder's chain

Slices of `Cost/Decoder/`: the logarithm, the readers of the memory's cells, the claims and the
statement (`Readers.lean`), a leanSPHINCS signature off its frames and the WHIR tables, a literal
table (`Signatures.lean`), `main`'s valuation off the packed table (`Witness.lean`), under fresh
names, their callees compiled on demand.
-/

namespace LeanVMTests.Ram.Chains

open LeanVM.Cost LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main
open LeanVM.Guest.Fast LeanVM.Extraction.Fast LeanVM.Cost.Decoder

ram_rewrite gLog_discreteLog
ram_rewrite cellVal_eq
ram_rewrite cellPairVal_eq
ram_rewrite oqRes_eq_oqResN
ram_rewrite oqShapeAt_eq_tab

/-! ## `Readers.lean` -/

ram_compile gLogAtC := gLogAt
ram_compile discreteLogWithC := discreteLogWith
ram_compile cellNatC := Sig.cellNat
ram_compile xmssClaimOfC := Sig.xmssClaimOf
ram_compile readCellsC := readCells
ram_compile daDigestAtC := daDigestAt
ram_compile decSeedC := decSeed
ram_compile xmssRunC measure fun _ _ _ n ↦ n := xmssRun
ram_compile sphincsRunC measure fun _ _ _ n ↦ n := sphincsRun
ram_compile decStmtC := decStmtD

/-! ## `Signatures.lean`, `Witness.lean` -/

ram_compile idxBelowC measure fun _ l _ _ ↦ l.length := idxBelow
ram_compile whirTabsC := whirTabs
ram_compile sphincsSigOfNC := sphincsSigOfA
ram_compile oqRKC measure fun _ _ j ↦ j := oqRK
ram_compile guestLocsTableC := guestLocsTable
ram_rewrite guestLanes_eq_table
ram_compile mainValC := mainVal

/--
info: xmssRunC.price_succ : ∀ (rd : Reader) (prd : K → FnId) (step x : K) (k : FnId),
  xmssRunC.price rd prd step x (k + 1) =
    LeanVM.Ram.Price.op PrimitiveOperation.equal (k + 1) 0 +
                        LeanVM.Ram.Price.op PrimitiveOperation.truncatedSubtract (k + 1) 1 +
                        LeanVM.Ram.Auto.LeanVM.Cost.Decoder.xmssAtK.c24.price rd prd x +
                        LeanVM.Ram.Price.call 2 +
                      LeanVM.Ram.Price.kMul +
                    LeanVM.Ram.Price.body +
                  LeanVM.Ram.Price.call 2 +
                xmssRunC.price rd prd step (x * step) k +
              LeanVM.Ram.Price.call 4 +
            LeanVM.Ram.Price.ctor 2 +
          LeanVM.Ram.Price.letIn +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @xmssRunC.price_succ
/--
info: decStmtC.costSpec : ∀ (P : MachineProgram),
  Includes P decStmtC.costDeps →
    ∀ (D : DiscreteLogTables) (σ : Val) (σv : MachineValue) (pσ : V → FnId),
      (∀ (a : V), LeanVM.Ram.RunsApp P σv [encodeValue a] (encodeValue (σ a)) (pσ a)) →
        ∀ (rd : Reader) (rdv : MachineValue) (prd : K → FnId),
          (∀ (a : K), LeanVM.Ram.RunsApp P rdv [encodeValue a] (encodeValue (rd a)) (prd a)) →
            LeanVM.Ram.RunsBody P decStmtC.costIdx [encodeValue D, σv, rdv] (encodeValue (decStmtD D
              σ rd))
              (decStmtC.price D σ pσ rd prd)
-/
#guard_msgs (whitespace := lax) in
#check @decStmtC.costSpec
/--
info: whirTabsC.price_eq : whirTabsC.price =
  LeanVM.Ram.Auto.LeanVM.Guest.Fast.gLanes.c37.price + LeanVM.Ram.Price.call 0 +
                  LeanVM.Ram.Auto.LeanVM.Guest.Fast.osWordsTab.c38.price +
                LeanVM.Ram.Price.call 0 +
              LeanVM.Ram.Price.arrOfList osWordsTab.length +
            LeanVM.Ram.Auto.LeanVM.Guest.Fast.osCallsTab.c39.price +
          LeanVM.Ram.Price.call 0 +
        LeanVM.Ram.Price.arrOfList osCallsTab.length +
      LeanVM.Ram.Price.ctor 3 +
    LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @whirTabsC.price_eq
/--
info: sphincsSigOfNC.costSpec : ∀ (P : MachineProgram),
  Includes P sphincsSigOfNC.costDeps →
    ∀ (T : SpTabs) (σ : Val) (σv : MachineValue) (pσ : V → FnId),
      (∀ (a : V), LeanVM.Ram.RunsApp P σv [encodeValue a] (encodeValue (σ a)) (pσ a)) →
        ∀ (w0 : Val) (w0v : MachineValue) (pw0 : V → FnId),
          (∀ (a : V), LeanVM.Ram.RunsApp P w0v [encodeValue a] (encodeValue (w0 a)) (pw0 a)) →
            ∀ (w1 : Val) (w1v : MachineValue) (pw1 : V → FnId),
              (∀ (a : V), LeanVM.Ram.RunsApp P w1v [encodeValue a] (encodeValue (w1 a)) (pw1 a)) →
                ∀ (w2 : Val) (w2v : MachineValue) (pw2 : V → FnId),
                  (∀ (a : V), LeanVM.Ram.RunsApp P w2v [encodeValue a] (encodeValue (w2 a)) (pw2 a))
                    →
                    LeanVM.Ram.RunsBody P sphincsSigOfNC.costIdx [encodeValue T, σv, w0v, w1v, w2v]
                      (encodeValue (sphincsSigOfA T σ w0 w1 w2)) (sphincsSigOfNC.price T σ pσ w0 pw0
                        w1 pw1 w2 pw2)
-/
#guard_msgs (whitespace := lax) in
#check @sphincsSigOfNC.costSpec
/--
info: mainValC.costSpec : ∀ (P : MachineProgram),
  Includes P mainValC.costDeps →
    ∀ (rd : Reader) (rdv : MachineValue) (prd : K → FnId),
      (∀ (a : K), LeanVM.Ram.RunsApp P rdv [encodeValue a] (encodeValue (rd a)) (prd a)) →
        ∀ (v : V),
          LeanVM.Ram.RunsBody P mainValC.costIdx [rdv, encodeValue v] (encodeValue (mainVal rd v))
            (mainValC.price rd prd v)
-/
#guard_msgs (whitespace := lax) in
#check @mainValC.costSpec

end LeanVMTests.Ram.Chains
