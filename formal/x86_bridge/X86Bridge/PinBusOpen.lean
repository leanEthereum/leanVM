module

public import X86Bridge.PinBusHead
public import X86Bridge.PinBusBdry

/-!
# P8: what is left open

`BusInput L cols I`: the model's input is the witness's (P3/P4 facts on the blocks and columns `prove_balance`
receives: sizes `KappasOk`, boundary blocks `BdryShape`, framework columns `ColsAt`, slot columns `PubsBc`, at least
sixteen columns). `BusOpen L cols I`: the rest, P8a (`LeavesPin`), P8b (`GkrPin`), and `formal/`'s facts
(`DepthsOk`, `BalanceOk`, `BusFollowsD`). `busPins_of` gives `BusPins`, hence `bus_match`'s premise; `bus_match_open`
is `ProveOpen.bus` from them.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open X86.Pilot.LeafBalanceModel (In Out Blk)

/-- **The model's input is the witness's** (P3/P4). -/
structure BusInput (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop where
  kappas : KappasOk L I
  bdry : BdryShape L I
  cols : ColsAt L cols I
  pubs : PubsBc L I
  len : 16 ≤ I.cols.length

/-- **What P8 leaves open** beyond the input: `build_leaves` (P8a), `prove_products` (P8b), and `formal/`'s facts. -/
structure BusOpen (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop where
  leaves : LeavesPin L cols I
  gkr : GkrPin L cols I
  depths : DepthsOk L
  balance : BalanceOk L cols
  follows : BusFollowsD L cols

theorem busPins_of {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {I : In} (hI : BusInput L cols I)
    (hO : BusOpen L cols I) : BusPins L cols I :=
  ⟨head_ok hI.kappas hO.depths hI.len, hO.leaves, hO.balance, hO.gkr, bdry_pin hI.bdry hI.cols,
    share_of_pubs hI.pubs, hO.follows⟩

/-- **`ProveOpen.bus`** (P8) from the input facts and the open statements, on every node's run. -/
theorem bus_match_open {D : X86.Model.LeanVmCore.Prover.Deps} {G : X86.Pilot.NodeAggModel.Guest}
    {blk : D.C.Wt → List (List Blk)} {cls : D.C.In → D.C.Wt → List (List (BitVec 64))} {toB : Out → D.C.Bu}
    (hB : BalanceIs D blk cls toB) (hI : ∀ E : Env D G, BusInput E.W.layout E.W.cols ⟨blk E.wt, cls E.x E.wt⟩)
    (hO : ∀ E : Env D G, BusOpen E.W.layout E.W.cols ⟨blk E.wt, cls E.x E.wt⟩) :
    ∀ E : Env D G, Match (fun bu bus' bus nt => buRel toB E bu bus' bus ∧ nt = E.trees0) E.trees0 false
      (D.C.balance E.x E.wt) (verifyBusBalance computedBytecodeValue E.W.layout)
      (Script.alongside (verifyBusBalance computedBytecodeValue E.W.layout) (busFast E.W.layout E.W.cols)) :=
  bus_match hB fun E => busPins_of (hI E) (hO E)

end X86Bridge.Pin

end
