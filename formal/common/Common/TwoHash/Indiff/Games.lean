module

public import Common.TwoHash.Sponge
public import Common.RomComm
public import Common.RandomPermutation

section

@[expose] public section

/-! # Indifferentiability: the two worlds and the simulator

The setting is the abstract sponge of `Common.Sponge` over states `(Dg × E) × C` (rate `Dg × E`,
digest `Dg`, capacity `C`), a padding `P` of messages `Msg` into rate blocks, and an initial state
`iv`.

A *distinguisher* is an oracle computation `D : OracleComp (dSpec Msg Dg St) α` with three kinds
of query (`dSpec`): uniform coins, the hash `H m`, and the permutation `π x`, `π⁻¹ y`.

The hash `H m` answers the list of digests of the messages of `P.outs m`, each read off the state
after its padding (several for an extendable output).

* **The real world** (`realGame`): `π` is the lazily sampled random permutation
  `lazyRandomPermutation`, and `H` is the sponge over it (`spongeWith P iv π`), sharing its state.
* **The ideal world** (`idealGame`): `H m` is the list of the values at `P.outs m` of a lazily
  sampled random oracle `Msg → Dg` (`romImpl`, `roOuts`), and `π`, `π⁻¹` are answered by the
  simulator `simulator P`, which queries the random oracle.

## The simulator

The simulator (Bertoni, Daemen, Peeters, Van Assche, EUROCRYPT 2008, Section 4) keeps the
edges `(x, y)` it has answered (`SimState.edges`) and the *rooted* states with their paths
(`SimState.chains`): the initial state `iv` with the empty path, and every answer `y` to a
forward query at a rooted node, with the node's path. A state `x` is a rooted node when its
capacity equals the capacity of some rooted state `s` with path `β`; its path is then
`β ++ [B]` with `B = blockTo s x` the block taking `s` to `x` (`chainOf`). A fresh forward query
at a rooted node whose path is the padding of a message `m` is answered with the random oracle's
value at `m` as digest, completed by uniform bits (`rootedAnswer`); any other fresh query, forward or
inverse, is answered uniformly. Answers are recorded and repeated queries answered from the
records, in both directions.
-/

open OracleComp OracleSpec

namespace Common.TwoHash


/-- The cost of a query: a hash query costs its padded length in blocks, `π` or `π⁻¹` one. -/
def queryCost {Msg Dg Blk St : Type} (P : Padding Msg Blk) :
    (dSpec Msg Dg St).Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => (P.pad m).length
  | .inr (.inr _) => 1

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-! ## The simulator and the ideal world -/

/-- The simulator's answer at a fresh rooted node: `H m` and uniform bits if the path pads `m`. -/
noncomputable def rootedAnswer (P : Padding Msg (Dg × E)) [P.Lawful] (β : List (Dg × E)) :
    OracleComp (unifSpec + roSpec Msg Dg) (SpState Dg E C) :=
  match P.unpad β with
  | some m => do
    let d ← ((roSpec Msg Dg).query m : OracleComp (unifSpec + roSpec Msg Dg) Dg)
    let ec ← (liftM ($ᵗ (E × C)) : OracleComp (unifSpec + roSpec Msg Dg) (E × C))
    pure ((d, ec.1), ec.2)
  | none => liftM ($ᵗ (SpState Dg E C))

/-- The simulator, with access to the random oracle `H`: a fresh forward query at a rooted node
gets `rootedAnswer`, any other fresh query a uniform state; recorded answers are repeated. -/
noncomputable def simulator (P : Padding Msg (Dg × E)) [P.Lawful] :
    QueryImpl (permutationOracleSpec (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg)))
  | .forward x => StateT.mk fun σ ↦
      match forwardLookup σ.edges x with
      | some y => pure (y, σ)
      | none =>
        match chainOf σ.chains x with
        | some (s, β) => do
          let y ← rootedAnswer P (β ++ [blockTo s x])
          pure (y, ⟨(x, y) :: σ.edges, (y, β ++ [blockTo s x]) :: σ.chains⟩)
        | none => do
          let y ← (liftM ($ᵗ (SpState Dg E C)) : OracleComp (unifSpec + roSpec Msg Dg) _)
          pure (y, ⟨(x, y) :: σ.edges, σ.chains⟩)
  | .inverse y => StateT.mk fun σ ↦
      match inverseLookup σ.edges y with
      | some x => pure (x, σ)
      | none => do
        let x ← (liftM ($ᵗ (SpState Dg E C)) : OracleComp (unifSpec + roSpec Msg Dg) _)
        pure (x, ⟨(x, y) :: σ.edges, σ.chains⟩)

noncomputable def roAll (ms : List Msg) : OracleComp (unifSpec + roSpec Msg Dg) (List Dg) :=
  ms.mapM fun m' ↦ hq (hs := roSpec Msg Dg) m'

/-- The ideal answer of a hash query: the random oracle's digests of the messages of `P.outs m`. -/
noncomputable def roOuts (P : Padding Msg (Dg × E)) (m : Msg) :
    OracleComp (unifSpec + roSpec Msg Dg) (List Dg) :=
  roAll (P.outs m)

/-- The ideal world: coins forwarded, `H` answered by `roOuts`, `π` and `π⁻¹` by the simulator. -/
noncomputable def idealImpl (P : Padding Msg (Dg × E)) [P.Lawful] :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg)))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + roSpec Msg Dg) _)
  | .inr (.inl m) => liftM (roOuts (Dg := Dg) (E := E) P m)
  | .inr (.inr q) => simulator P q

/-- The ideal-world run of a distinguisher, from the simulator's initial state. -/
noncomputable def idealGame (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) : ProbComp α :=
  (simulateQ (roSpec Msg Dg).romImpl ((simulateQ (idealImpl P) D).run' (SimState.init iv))).run' ∅

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the intermediate games

The proof that the real and ideal worlds above are close goes through
intermediate games. All rooted values are drawn from a random oracle on *paths*: the value of the
rooted node with block path `β` is `val P β`, built from the random oracle `H` (for the digest
part, when `β` pads a message) and a second random oracle `T` on paths (`tSpec`). Because the
values are indexed by paths, it does not matter whether the sponge or the distinguisher reaches a
node first: both see the same value. The games:

* `funImpl`: the real world with `π` replaced by a lazily sampled random *function* in both
  directions (fresh answers uniform over all states, not only the unused ones).
* `combStep`: the *combined* game. Its state (`CState`) holds two views of the permutation: the
  *full* view `all`, every edge the real world would have (the distinguisher's queries and the
  sponge's), and the *visible* view `sim`, the simulator's state. Every step computes the real
  answer `aR` from the full view and the ideal answer `aI` from the visible view, drawing their
  randomness jointly, and raises the flag `diff` when they differ. Returning `aR` is the real
  world over random functions (`combReal`); returning `aI` is the ideal world (`combIdeal`). A hash query reads its digests back from
  the full view after the walk (`realOuts`). The game also records the hashed messages and raises the flag `bad` when a simulator draw collides in
  its capacity with a capacity already visible.
* `visImpl`: the combined game's ideal side without the full view: the sponge's path queries are
  made and discarded (`skel`).
* `idealTImpl`: the simulator with its rooted values drawn from `val` (`visFwd`, `visInv`).
-/

open OracleComp OracleSpec

namespace Common.TwoHash


/-- The random oracle on block paths that supplies the simulator's rooted values. -/
abbrev tSpec (Dg E C : Type) : OracleSpec (List (Dg × E)) := List (Dg × E) →ₒ SpState Dg E C

/-- The random oracles of the intermediate games: `H` and the path oracle `T`. -/
abbrev aSpec (Msg Dg E C : Type) := roSpec Msg Dg + tSpec Dg E C

/-- The nonempty prefixes of a list, shortest first. -/
def prefixesOf {β : Type} (bs : List β) : List (List β) :=
  (List.range bs.length).map fun i ↦ bs.take (i + 1)

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

noncomputable def hAll (ms : List Msg) : OracleComp (unifSpec + aSpec Msg Dg E C) (List Dg) :=
  ms.mapM fun m' ↦ hq (hs := aSpec Msg Dg E C) (.inl m')

noncomputable def hOuts (P : Padding Msg (Dg × E)) (m : Msg) :
    OracleComp (unifSpec + aSpec Msg Dg E C) (List Dg) :=
  hAll (P.outs m)

def pathStates (A : PermutationEdges (SpState Dg E C)) :
    SpState Dg E C → List (Dg × E) → List (SpState Dg E C)
  | _, [] => []
  | s, B :: bs =>
    match forwardLookup A (absorb s B) with
    | some y => y :: pathStates A y bs
    | none => []

/-- A uniform state, in the computations of the intermediate games. -/
noncomputable abbrev drawSt : OracleComp (unifSpec + aSpec Msg Dg E C) (SpState Dg E C) :=
  liftM ($ᵗ (SpState Dg E C))

/-- The value of a path: `T β`, with `H m` as its digest part when `β` pads a message `m`. -/
noncomputable def val (P : Padding Msg (Dg × E)) [P.Lawful] (β : List (Dg × E)) :
    OracleComp (unifSpec + aSpec Msg Dg E C) (SpState Dg E C) :=
  match P.unpad β with
  | some m => do
    let d ← hq (hs := aSpec Msg Dg E C) (.inl m)
    let t ← hq (hs := aSpec Msg Dg E C) (.inr β)
    pure ((d, t.1.2), t.2)
  | none => hq (hs := aSpec Msg Dg E C) (.inr β)

/-! ## Random functions -/

/-- The real world over a random function instead of a random permutation. -/
noncomputable def funImpl (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C)) (StateT (PermutationEdges (SpState Dg E C)) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => (spongeWith P iv (fun x ↦ lazyFun (.forward x)) m :
      StateT (PermutationEdges (SpState Dg E C)) ProbComp (List Dg))
  | .inr (.inr q) => lazyFun q

/-! ## The simulator over path values -/

/-- The simulator's forward step with rooted values from `val`; also returns a fresh rooted node. -/
noncomputable def visFwd (P : Padding Msg (Dg × E)) [P.Lawful] (x u : SpState Dg E C)
    (σ : SimState Dg E C) :
    OracleComp (unifSpec + aSpec Msg Dg E C)
      (SpState Dg E C × SimState Dg E C × Option (List (Dg × E) × SpState Dg E C)) :=
  match forwardLookup σ.edges x with
  | some y => pure (y, σ, none)
  | none =>
    match chainOf σ.chains x with
    | some (s, β) => do
      let v ← val P (β ++ [blockTo s x])
      pure (v, ⟨(x, v) :: σ.edges, (v, β ++ [blockTo s x]) :: σ.chains⟩,
        some (β ++ [blockTo s x], v))
    | none => pure (u, ⟨(x, u) :: σ.edges, σ.chains⟩, none)

/-- The simulator's inverse step with the uniform draw `u` for a fresh query. -/
def visInv (y u : SpState Dg E C) (σ : SimState Dg E C) : SpState Dg E C × SimState Dg E C :=
  match inverseLookup σ.edges y with
  | some x => (x, σ)
  | none => (u, ⟨(u, y) :: σ.edges, σ.chains⟩)

/-- The simulator with rooted values from `val`, drawing a uniform state at every query. -/
noncomputable def idealTImpl (P : Padding Msg (Dg × E)) [P.Lawful] :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + aSpec Msg Dg E C)))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + aSpec Msg Dg E C) _)
  | .inr (.inl m) => liftM (hOuts (Dg := Dg) (E := E) (C := C) P m)
  | .inr (.inr (.forward x)) => StateT.mk fun σ ↦ do
      let u ← drawSt
      let r ← visFwd P x u σ
      pure (r.1, r.2.1)
  | .inr (.inr (.inverse y)) => StateT.mk fun σ ↦ do
      let u ← drawSt
      pure (visInv y u σ)

/-! ## The combined game -/

/-- The visible capacities: the initial one and those of both ends of every simulator edge. -/
def knownC (iv : SpState Dg E C) (σ : SimState Dg E C) : List C :=
  iv.2 :: σ.edges.flatMap fun e ↦ [e.1.2, e.2.2]

/-- The paths whose value has been queried: rooted paths and prefixes of padded hashed messages. -/
def usedPath (P : Padding Msg (Dg × E)) [P.Lawful] (VC : List (SpState Dg E C × List (Dg × E)))
    (hashed : List Msg) (β : List (Dg × E)) : Bool :=
  decide (β ∈ VC.map Prod.snd) || hashed.any fun m ↦ decide (β ∈ prefixesOf (P.pad m))

/-- The state of the combined game. -/
structure CState (Dg E C Msg : Type) where
  /-- The full view: every edge of the real world, newest first. -/
  all : PermutationEdges (SpState Dg E C)
  sim : SimState Dg E C
  hashed : List Msg
  /-- Some answer of the full view differed from the visible view's. -/
  diff : Bool
  /-- Some simulator draw collided in its capacity with a visible capacity. -/
  bad : Bool

/-- The initial combined state. -/
def CState.init (iv : SpState Dg E C) : CState Dg E C Msg :=
  ⟨[], SimState.init iv, [], false, false⟩

/-- The full view's walk along the sponge path of a message: a fresh node takes the value of its
path, or a uniform state when the path was already used. -/
noncomputable def allWalk (P : Padding Msg (Dg × E)) [P.Lawful] (used : List (Dg × E) → Bool) :
    List (Dg × E) → SpState Dg E C → PermutationEdges (SpState Dg E C) → List (Dg × E) →
      OracleComp (unifSpec + aSpec Msg Dg E C) (SpState Dg E C × PermutationEdges (SpState Dg E C))
  | _, s, A, [] => pure (s, A)
  | pre, s, A, B :: bs => do
    let v ← val P (pre ++ [B])
    let u ← drawSt
    match forwardLookup A (absorb s B) with
    | some y => allWalk P used (pre ++ [B]) y A bs
    | none =>
      let y := if used (pre ++ [B]) then u else v
      allWalk P used (pre ++ [B]) y ((absorb s B, y) :: A) bs

/-- The queries of `allWalk`, answers discarded. -/
noncomputable def skel (P : Padding Msg (Dg × E)) [P.Lawful] :
    List (Dg × E) → List (Dg × E) → OracleComp (unifSpec + aSpec Msg Dg E C) Unit
  | _, [] => pure ()
  | pre, B :: bs => do
    let _ ← val (C := C) P (pre ++ [B])
    let _ ← drawSt (Msg := Msg) (C := C)
    skel P (pre ++ [B]) bs

/-- The outcome of the combined forward step at `x`, given the shared uniform draw `u` and the
simulator's step `r`: the real answer from the full view (the recorded answer, or the value of
the fresh rooted path when unused, or `u`), the ideal answer `r.1`, and the new state. -/
def fwdOut (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) (cs : CState Dg E C Msg)
    (x u : SpState Dg E C)
    (r : SpState Dg E C × SimState Dg E C × Option (List (Dg × E) × SpState Dg E C)) :
    (SpState Dg E C × SpState Dg E C) × CState Dg E C Msg :=
  let aR := match forwardLookup cs.all x with
    | some y => y
    | none => match r.2.2 with
      | some (β, v) => if usedPath P cs.sim.chains cs.hashed β then u else v
      | none => u
  let all' := match forwardLookup cs.all x with
    | some _ => cs.all
    | none => (x, aR) :: cs.all
  ((aR, r.1), ⟨all', r.2.1, cs.hashed, cs.diff || decide (aR ≠ r.1),
    cs.bad || ((forwardLookup cs.sim.edges x).isNone && decide (r.1.2 ∈ knownC iv cs.sim))⟩)

/-- The combined forward step: the real and the ideal answer, with one shared uniform draw. -/
noncomputable def combFwd (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)
    (x : SpState Dg E C) :
    StateT (CState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C))
      (SpState Dg E C × SpState Dg E C) := StateT.mk fun cs ↦ do
  let u ← drawSt
  let r ← visFwd P x u cs.sim
  pure (fwdOut P iv cs x u r)

/-- The outcome of the combined inverse step at `y` with the uniform draw `u`. -/
def invOut (iv : SpState Dg E C) (cs : CState Dg E C Msg) (y u : SpState Dg E C) :
    (SpState Dg E C × SpState Dg E C) × CState Dg E C Msg :=
  let r := visInv y u cs.sim
  let aR := match inverseLookup cs.all y with
    | some x => x
    | none => u
  let all' := match inverseLookup cs.all y with
    | some _ => cs.all
    | none => (u, y) :: cs.all
  ((aR, r.1), ⟨all', r.2, cs.hashed, cs.diff || decide (aR ≠ r.1),
    cs.bad || ((inverseLookup cs.sim.edges y).isNone && decide (u.2 ∈ knownC iv cs.sim))⟩)

/-- The combined inverse step. -/
noncomputable def combInv (iv : SpState Dg E C) (y : SpState Dg E C) :
    StateT (CState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C))
      (SpState Dg E C × SpState Dg E C) := StateT.mk fun cs ↦ do
  let u ← drawSt
  pure (invOut iv cs y u)

/-- The real answer of a hash query at `m`, read back from the full view `A` after the walk. -/
def realOuts (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)
    (A : PermutationEdges (SpState Dg E C)) (m : Msg) : List Dg :=
  readOuts P iv (pathStates A iv (P.pad m)) m

/-- The outcome of the combined hash step at `m`, given the end `w` of the full view's walk and the
random oracle's digests `ds` of `P.outs m`. -/
def hashOut (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) (cs : CState Dg E C Msg) (m : Msg)
    (w : SpState Dg E C × PermutationEdges (SpState Dg E C)) (ds : List Dg) :
    (List Dg × List Dg) × CState Dg E C Msg :=
  ((realOuts P iv w.2 m, ds),
    ⟨w.2, cs.sim, m :: cs.hashed, cs.diff || decide (realOuts P iv w.2 m ≠ ds), cs.bad⟩)

/-- The combined hash step: the real answer is read back from the full view after its walk. -/
noncomputable def combHash (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) (m : Msg) :
    StateT (CState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C)) (List Dg × List Dg) :=
  StateT.mk fun cs ↦ do
    let w ← allWalk P (usedPath P cs.sim.chains cs.hashed) [] iv cs.all (P.pad m)
    let ds ← hOuts (C := C) P m
    pure (hashOut P iv cs m w ds)

/-- The combined step, returning the real and the ideal answer. -/
noncomputable def combStep (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) :
    (t : (dSpec Msg Dg (SpState Dg E C)).Domain) →
      StateT (CState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C))
        ((dSpec Msg Dg (SpState Dg E C)).Range t × (dSpec Msg Dg (SpState Dg E C)).Range t)
  | .inl n => do
    let u ← liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + aSpec Msg Dg E C) _)
    pure (u, u)
  | .inr (.inl m) => combHash P iv m
  | .inr (.inr (.forward x)) => combFwd P iv x
  | .inr (.inr (.inverse y)) => combInv iv y

/-- The combined game answering with the full view: the real world over random functions. -/
noncomputable def combReal (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (CState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C))) :=
  fun t ↦ Prod.fst <$> combStep P iv t

/-- The combined game answering with the visible view: the ideal world. -/
noncomputable def combIdeal (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (CState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C))) :=
  fun t ↦ Prod.snd <$> combStep P iv t

/-! ## The visible games -/

/-- The visible state: the simulator's state, the hashed messages and the collision flag. -/
abbrev VState (Dg E C Msg : Type) := SimState Dg E C × List Msg × Bool

/-- The visible part of a combined state. -/
def CState.vis (cs : CState Dg E C Msg) : VState Dg E C Msg := (cs.sim, cs.hashed, cs.bad)

/-- The visible game: the combined game's ideal side without the full view. With `pre` the
sponge's path queries are made and their answers discarded. -/
noncomputable def visImpl (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C) (pre : Bool) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (VState Dg E C Msg) (OracleComp (unifSpec + aSpec Msg Dg E C)))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + aSpec Msg Dg E C) _)
  | .inr (.inl m) => StateT.mk fun vs ↦ do
      if pre then skel P [] (P.pad m) else pure ()
      let ds ← hOuts (C := C) P m
      pure (ds, (vs.1, m :: vs.2.1, vs.2.2))
  | .inr (.inr (.forward x)) => StateT.mk fun vs ↦ do
      let u ← drawSt
      let r ← visFwd P x u vs.1
      pure (r.1, (r.2.1, vs.2.1, vs.2.2 ||
        ((forwardLookup vs.1.edges x).isNone && decide (r.1.2 ∈ knownC iv vs.1))))
  | .inr (.inr (.inverse y)) => StateT.mk fun vs ↦ do
      let u ← drawSt
      let r := visInv y u vs.1
      pure (r.1, (r.2, vs.2.1, vs.2.2 ||
        ((inverseLookup vs.1.edges y).isNone && decide (u.2 ∈ knownC iv vs.1))))

end Setting

end Common.TwoHash
end

end
