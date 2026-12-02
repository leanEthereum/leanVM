module

public import X86Bridge.PinBusSim
public import X86Bridge.PinProve
public import X86.Model.LeanVmCore.Bus

/-!
# The bus phase (P8): the script with its data, the verifier's result, the relation `buR`

`formal/`'s bus phase is `busFast` beside `verifyBusBalance`. `busFastD` is `busFast` returning what it computed
(`BusData`: the slot weights, `β`, the GKR's result, the bytecode share's sumcheck), so that the verifier's result
is a function of it, `busOfData` (the verifier's `return`, its reads being the script's sends).

`busRel E o bus' bus` (the field `ProveOpen.buR` at `prove_balance`'s model, `Bus.balance`): the verifier's and the
script's results agree, are `busOfData` of the script's data, whose weights, `β` and point are the Rust's `alpha`,
`beta` and `zeta` (`Out`), and the Rust's claims are the four framework columns at their log-sizes. The table
sumcheck (P9) reads the point and the forms, the opening (P13) the claims.

The sub-phases' statements, each a `Sim` of a piece of `prove_balance` beside a piece of `busFastD`:
* `HeadOk`: the layouts' checks pass and the Rust's `mu` is the verifier's push depth;
* `LeavesPin` (P8a, `build_leaves`): the Rust's leaves are `formal/`'s stacked sides (`stackA` of `pushTabA`, ...);
* `GkrPin` (P8b, `prove_products`): the roots' check and sends and the layers are `gkrA`'s moves;
* `BdryPin` (P8c, `claim_boundary`): the boundary blocks' sums are the framework values sent;
* `SharePin` (P8d, `prove_bytecode_share`): the share and its sumcheck are `bytecodeShareA`'s moves;
* `BusFollowsD` (`formal/`'s completeness of the bus phase, `follows_verifyBusBalance` and `corr_busFast` in
  `formal/lean_vm`, not importable here): `busFastD` follows the verifier, which returns `busOfData`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete
open X86Bridge.BatchAD (vE)
open X86.Model (V)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.LeafBalanceModel (In Out Blk)

/-! ## `formal/`'s side -/

/-- The push side's depth (`busLayout`'s, the GKR's). -/
def busD (L : LeanVM.Protocol.Verifier.Layout) : Nat := (busLayout [0, L.logMemory, L.logBytecode] L.push).depth

/-- The powers of `g` the framework blocks read. -/
def busPows (L : LeanVM.Protocol.Verifier.Layout) : Array E := powsA gen (2 ^ max L.logMemory L.logBytecode)

/-- The three sides' leaves (`busFast`'s `L₀`, `L₁`, `L₂`) at the weights `w` and `β`. -/
def sideLeaves (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (w : List E) (beta : E) : Nat → Array E
  | 0 => stackA (sideLogs [0, L.logMemory, L.logBytecode] L.push) (pushTabA cols L (busPows L) beta w) (busD L)
  | 1 => stackA (sideLogs [0, L.logMemory, L.logBytecode] L.pull) (pullTabA cols L (busPows L) beta w) (busD L)
  | _ => stackA (sideLogs [] L.count) (countTabA cols L) (busD L)

/-- The GKR over the three sides (`busFast`'s). -/
def gkrS (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (w : List E) (beta : E) :
    Script (E × List E × List E) :=
  gkrA (busD L) (treeLayers (busD L) (sideLeaves L cols w beta 0)) (treeLayers (busD L) (sideLeaves L cols w beta 1))
    (treeLayers (busD L) (sideLeaves L cols w beta 2))

/-- The framework values at the GKR point (`busFast`'s three sends after the GKR). -/
def bdryS (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (point : List E) : Script Unit :=
  (Script.sendList [mleK (cols.getD memory0 #[]) (point.take L.logMemory),
      mleK (cols.getD memory1 #[]) (point.take L.logMemory)]).bind fun _ =>
    (Script.sendE (mleK (cols.getD memoryFinalCounters #[]) (point.take L.logMemory))).bind fun _ =>
    Script.sendE (mleK (cols.getD bytecodeFinalCounters #[]) (point.take L.logBytecode))

/-- The stacked bytecode's slots at the GKR point's low coordinates. -/
def busSlots (L : LeanVM.Protocol.Verifier.Layout) (point : List E) : Array E :=
  bytecodeSlotsA L.bytecode.toArray L.logBytecode (point.take L.logBytecode)

/-- `bytecodeShareA`, returning its sumcheck's challenges and last state. -/
def shareS (w : List E) (slots : Array E) : Script (List E × (Array E × Array E)) :=
  (Script.sendE (dot w slots.toList)).bind fun _ ↦
  (sumcheckBy shareRound shareFold (List.replicate busBits none) (w.toArray, slots)).bind fun r ↦
    (Script.sendE (r.2.2.getD 0 0)).bind fun _ ↦ .ret r

/-- What the bus phase's script computed: the weights, `β`, the GKR's result, the share's sumcheck. -/
structure BusData where
  w : List E
  beta : E
  g : E × List E × List E
  r : List E × (Array E × Array E)

/-- The bus phase after the grind. -/
def busRestS (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) : Script BusData :=
  (Script.sampleN 16).bind fun w ↦ Script.sampleE.bind fun beta ↦
  (gkrS L cols w beta).bind fun g ↦ (bdryS L cols g.2.1).bind fun _ ↦
  (shareS w (busSlots L g.2.1)).bind fun r ↦ .ret ⟨w, beta, g, r⟩

/-- **`busFast` with its data**: the same moves, returning `BusData`. -/
def busFastD (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) : Script BusData :=
  (Script.grindBits (busGrindingBits (busD L))).bind fun _ ↦ busRestS L cols

/-- **The verifier's result** from the script's data (`verifyBusBalance`'s `return`, its reads the script's sends). -/
def busOfData (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (d : BusData) : BusResult :=
  let frameworkLogRows := [0, L.logMemory, L.logBytecode]
  let pushLayout := busLayout frameworkLogRows L.push
  let pullLayout := busLayout frameworkLogRows L.pull
  let countLayout := busLayout [] L.count
  let point := d.g.2.1
  let memoryLow := point.take L.logMemory
  let bytecodeLow := point.take L.logBytecode
  let memory := [mleK (cols.getD memory0 #[]) memoryLow, mleK (cols.getD memory1 #[]) memoryLow]
  let memoryFinal := mleK (cols.getD memoryFinalCounters #[]) memoryLow
  let bytecodeFinal := mleK (cols.getD bytecodeFinalCounters #[]) bytecodeLow
  let claims : List ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [memory0, memory1] memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩, ⟨bytecodeFinalCounters, bytecodeLow, bytecodeFinal⟩]
  let share := dot d.w (busSlots L point).toList
  let bytecodePoint := bytecodeLow ++ d.r.1
  let fp := fingerprints d.w memory memoryLow bytecodeLow share
  let pcFinal := gpow (2 ^ L.logBytecode - 1)
  let forms0 : List (List Form) := tables.map fun _ ↦ [{}, {}, {}]
  let (forms1, total0) := accumulateSide forms0 0 L.push pushLayout (fp (gpow 0) 1 1) d.w d.beta point
    (d.g.2.2.getD 0 0)
  let (forms2, total1) := accumulateSide forms1 1 L.pull pullLayout (fp pcFinal memoryFinal bytecodeFinal) d.w
    d.beta point (d.g.2.2.getD 1 0)
  let (forms3, total2) := accumulateSide forms2 2 L.count countLayout [] [1] 0 point (d.g.2.2.getD 2 0)
  ⟨claims, bytecodePoint, point, forms3, [total0, total1, total2]⟩

/-! ## The relation and the statements -/

/-- The Rust's claims: the framework columns at their log-sizes, in `claim_boundary`'s order. -/
def claimsOf (L : LeanVM.Protocol.Verifier.Layout) : List (Nat × Nat) :=
  [(memory0, L.logMemory), (memory1, L.logMemory), (memoryFinalCounters, L.logMemory),
    (bytecodeFinalCounters, L.logBytecode)]

/-- **The Rust's result and the script's data.** -/
def OutRel (L : LeanVM.Protocol.Verifier.Layout) (o : Out) (d : BusData) : Prop :=
  d.w = o.alpha.map vE ∧ d.beta = vE o.beta ∧ d.g.2.1 = o.point.map vE ∧ o.point.length = busD L ∧
    o.claims = claimsOf L

/-- **`buR` at `prove_balance`'s model**: both results the verifier's from the script's data, related to the Rust's
result. -/
def busRel {D : X86.Model.LeanVmCore.Prover.Deps} {G : X86.Pilot.NodeAggModel.Guest} (E : Env D G) (o : Out)
    (bus' bus : BusResult) : Prop :=
  bus' = bus ∧ ∃ d, OutRel E.W.layout o d ∧ bus = busOfData E.W.layout E.W.cols d

/-- `formal/`'s completeness of the bus phase on a node's run: the script meets every move of the verifier, which
returns `busOfData`. -/
def BusFollowsD (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) : Prop :=
  Follows (fun _ d b => b = busOfData L cols d) (busFastD L cols) (verifyBusBalance computedBytecodeValue L) []

/-- The model's input `I`'s checks pass, at the verifier's depth. -/
def HeadOk (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  16 ≤ I.cols.length ∧ (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 1)).mu = busD L ∧
    (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 2)).mu ≤ busD L ∧
    (X86.Pilot.LeafBalanceModel.layoutOf (I.tr 0)).mu = busD L ∧ busD L < 64

/-- A side's leaves and identity runs beside `formal/`'s: `2^D` leaves, every one the Rust's (ones past its end),
the runs ones. -/
def LeafRel (D : Nat) (lv : List V × X86.Pilot.LeafBalanceModel.Ones) (A : Array E) : Prop :=
  A.size = 2 ^ D ∧ (∀ i, vE (lv.1.getD i X86.Pilot.StackOpenModel.oneE) = A.getD i 1) ∧
    ∀ r ∈ lv.2, ∀ i, r.1 ≤ i → i < r.2 →
      lv.1.getD i X86.Pilot.StackOpenModel.oneE = X86.Pilot.StackOpenModel.oneE

/-- **P8a, `build_leaves`**: every side's leaves at every fingerprint are `formal/`'s, at the GKR's depth. -/
def LeavesPin (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop :=
  ∀ alpha beta, alpha.length = 16 →
    X86.Pilot.LeafBalanceModel.muP I alpha beta = busD L ∧
    ∀ t < 3, LeafRel (busD L) (X86.Pilot.LeafBalanceModel.leavesT I alpha beta t)
      (sideLeaves L cols (alpha.map vE) (vE beta) t)

/-- `formal/`'s balance (the witness's push and pull multisets agree): both sides' products agree. -/
def BalanceOk (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) : Prop :=
  ∀ w beta, w.length = 16 → (sideLeaves L cols w beta 0).toList.prod = (sideLeaves L cols w beta 1).toList.prod

/-- `afterLeaves` up to the layers' end: the roots' check and sends, then the GKR layers. -/
def gkrPartM (I : In) (alpha : List V) (beta : V) : Mv (List V) :=
  let mu := X86.Pilot.LeafBalanceModel.muP I alpha beta
  (X86.Pilot.LeafBalanceModel.assertM ((List.range 3).all (fun t =>
      decide ((X86.Pilot.LeafBalanceModel.leavesT I alpha beta t).1 ≠ [] ∧
      (X86.Pilot.LeafBalanceModel.leavesT I alpha beta t).1.length ≤ 2 ^ mu)) &&
    decide (X86.Pilot.LeafBalanceModel.rootT I alpha beta 0 =
      X86.Pilot.LeafBalanceModel.rootT I alpha beta 1))).bind fun _ =>
  (Mv.sendE (X86.Pilot.LeafBalanceModel.rootT I alpha beta 0)).bind fun _ =>
  (Mv.sendE (X86.Pilot.LeafBalanceModel.rootT I alpha beta 2)).bind fun _ =>
  X86.Pilot.LeafBalanceModel.gkrM mu (mu + 1) [] (X86.Pilot.LeafBalanceModel.stacksT I alpha beta)

/-- **P8b, `prove_products`**: given P8a's leaves and the balance, the roots and the layers are `gkrA`'s moves, the
point the GKR's. -/
def GkrPin (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop :=
  LeavesPin L cols I → BalanceOk L cols → ∀ alpha beta, alpha.length = 16 →
    Sim (fun zeta g => g.2.1 = zeta.map vE ∧ zeta.length = busD L) (gkrPartM I alpha beta)
      (gkrS L cols (alpha.map vE) (vE beta))

/-- **P8c, `claim_boundary`**: at a point of the depth, the three trees' boundary blocks send the framework values,
claiming the framework columns. -/
def BdryPin (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (I : In) : Prop :=
  ∀ zeta : List V, zeta.length = busD L →
    Sim (fun cl _ => cl = claimsOf L)
      (X86.Pilot.LeafBalanceModel.treesM I zeta 3 0 []) (bdryS L cols (zeta.map vE))

/-- **P8d, `prove_bytecode_share`**: the share and its sumcheck are `bytecodeShareA`'s moves. -/
def SharePin (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  ∀ alpha zeta : List V, alpha.length = 16 → zeta.length = busD L →
    Sim (fun _ _ => True) (X86.Pilot.LeafBalanceModel.shareM X86.Model.LeanVmCore.Bus.callees I.pubs zeta alpha)
      (shareS (alpha.map vE) (busSlots L (zeta.map vE)))

end X86Bridge.Pin

end
