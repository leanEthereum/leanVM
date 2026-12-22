module

public import ProverAsm.Bus.X64.Balance.Decompose.Head
public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Model.Bus.Balance.ScriptLaws

/-!
# `prove_balance`'s decomposition: what it needs at the sides loop's head

The facts the part from the sides loop's head (`cD 0`, directive 4805) to the return reads of the parts before it,
on the ghosts `g` of `cD 0`, a runtime state `σ` and memory `d`:

- **the model** (`DecModel`): the transcript ran `proveBalance`'s prefix (`prefixScript`: the weights `w`, `β`, the
  GKR) to `(w, β, ζ)` from the entry's sponge, leaving `sp` and appending `bytes`; `proveBalance` is that prefix
  then `busDecompose` (`proveBalance_split`);
- **the memory** (`DecMem`): `ζ`'s `Vec` at `1392(%rsp)` (ghosts 54 to 56), `μ` its length; `w` at ghost 37 and its
  copy in side 0's and 1's entries; side `l`'s entry at `1680 + 64 l` (its blocks, the layout's offsets at
  `1296 + 32 l`, its weights, `β`); `public`'s slices at ghost 38; the `ProverState` at the eighth stack argument
  holding `sp` and the proof so far with `bytes`;
- **the blocks the drops free** (`DecLive`): the leaves' column pointers (ghost 33), `w` (37), `public` (38), the
  three layouts' offsets (43, 47, 51), each live in `σ` and handed out since the entry.

The side `l`'s weights are `w` for push and pull and `countWeights` for count, its `β` `β` and `0`
(`sideW`, `sideBeta`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Statement
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64

@[expose] public section

/-! ## The model -/

/-- The sides' blocks of the instance. -/
def push (a : BalanceArgs) : List Block := (sidesOf a.L).1
def pull (a : BalanceArgs) : List Block := (sidesOf a.L).2.1
def count (a : BalanceArgs) : List Block := (sidesOf a.L).2.2

/-- The sides' layouts, the count side at the push side's depth. -/
def lays (a : BalanceArgs) : List LeafLayout :=
  [layout (push a), layout (pull a), { layout (count a) with mu := (layout (push a)).mu }]

/-- **`proveBalance`'s prefix**: the weights, `β`, the GKR on the specification's leaves; its value `(w, β, ζ)`. -/
def prefixScript (a : BalanceArgs) : Script (List E × E × List E) :=
  let D := (layout (push a)).mu
  (Script.sampleN (2 ^ busBits)).bind fun w ↦ Script.sampleE.bind fun beta ↦
  let leaves := specLeaves a.L a.colsA w beta
  (gkrA D (treeLayers D leaves.1) (treeLayers D leaves.2.1) (treeLayers D leaves.2.2)).bind fun g ↦
  .ret (w, beta, g.2.1)

/-- The rest of `proveBalance` from the prefix's value. -/
def restScript (a : BalanceArgs) (r : List E × E × List E) : Script BusProof :=
  busDecompose (push a) (pull a) (count a) (layout (push a)) (layout (pull a))
    { layout (count a) with mu := (layout (push a)).mu } a.colsA a.L.bytecode.toArray (ownersOfLayout a.L)
    tableSpans r.2.2 r.1 r.2.1

/-- **`proveBalance` is the prefix, then the rest.** -/
theorem proveBalance_split (a : BalanceArgs) :
    proveBalance (push a) (pull a) (count a) a.colsA a.L.bytecode.toArray (ownersOfLayout a.L) tableSpans
      (specLeaves a.L a.colsA) = (prefixScript a).bind (restScript a) := by
  unfold proveBalance prefixScript restScript
  simp only [script_bind_assoc, script_ret_bind]

/-- The model's state at the sides loop's head: the prefix ran from the entry's sponge to `(w, β, ζ)`, `sp`,
`bytes`. -/
def DecModel (a : BalanceArgs) (w : List E) (beta : E) (zeta : List E) (sp : Sponge) (bytes : List UInt8) : Prop :=
  transcriptRun (prefixScript a) a.ps.sponge = some ((w, beta, zeta), sp, bytes)

/-! ## The memory -/

/-- Side `l`'s weights and `β`. -/
def sideW (w : List E) (l : Nat) : List E := if l = 2 then countWeights else w
def sideBeta (beta : E) (l : Nat) : E := if l = 2 then 0 else beta

/-- The side `l`'s blocks' address and count, from the entry's arguments. -/
def sideBlocks (m0 : MachineData) : Nat → BitVec 64 × Nat
  | 0 => (reg m0 .rsi, (reg m0 .rdx).toNat)
  | 1 => (reg m0 .rcx, (reg m0 .r8).toNat)
  | _ => (reg m0 .r9, stackArg m0 1)

/-- The frame slot `o(%rsp)` at the cut, its base the ghost 17: offset `o + 8` of region 0. -/
def slot (g : Nat → BitVec 64) (o : Nat) : BitVec 64 := g 17 + BitVec.ofNat 64 (o + 8)

/-- The `usize`s `xs` from `p`, 8 bytes each. -/
def WordsAt (d : DataMem) (p : BitVec 64) (xs : List Nat) : Prop :=
  NoWrap p (8 * xs.length) ∧ ∀ i (h : i < xs.length), UsizeAt d (off p (8 * i)) xs[i]

/-- **The memory at the sides loop's head**, `w`, `β`, `ζ` the model's, `sp` and `bytes` the transcript's. -/
def DecMem (a : BalanceArgs) (m0 : MachineData) (w : List E) (beta : E) (zeta : List E) (sp : Sponge)
    (bytes : List UInt8) (σ : RtState) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  -- `ζ`'s `Vec`, `μ` its length
  VecEAt d (slot g 1392) (g 55) zeta ∧ (g 56).toNat = zeta.length ∧ zeta.length = (layout (push a)).mu ∧
  -- `w`, 16 scalars
  EsAt d (g 37) w ∧ w.length = 2 ^ busBits ∧
  -- the sides' entries
  (∀ l < 3, g (57 + 7 * l) = (sideBlocks m0 l).1 ∧ (g (58 + 7 * l)).toNat = (sideBlocks m0 l).2 ∧
    EsAt d (g (59 + 7 * l)) (sideW w l) ∧ (g (60 + 7 * l)).toNat = (sideW w l).length ∧
    BytesAt d (slot g (1720 + 64 * l)) (sideBeta beta l).toBytes ∧
    WordsAt d (g (43 + 4 * l)) ((lays a).getD l ⟨0, []⟩).offsets ∧
    (g (44 + 4 * l)).toNat = ((lays a).getD l ⟨0, []⟩).offsets.length ∧
    (g (45 + 4 * l)).toNat = ((lays a).getD l ⟨0, []⟩).mu) ∧
  -- `public`: the stacked bytecode's sixteen columns as slices
  (g 40).toNat = 2 ^ busBits ∧ NoWrap (g 38) (16 * 2 ^ busBits) ∧
  (∀ s < 2 ^ busBits, ∃ p, UsizeAt d (off (g 38) (16 * s)) p.toNat ∧
    UsizeAt d (off (g 38) (16 * s + 8)) (publicCols a.L.bytecode.toArray s).size ∧
    KsAt d p (publicCols a.L.bytecode.toArray s).toList) ∧
  -- the transcript
  ∃ pv, TranscriptTier.ProverStateAt σ d (g 30) sp (a.ps.proof ++ bytes) a.ps.openings { a.ps.heap with proof := pv } ∧
    sp.ground = none ∧ (pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, b ∈ σ.live)

/-- **The blocks the drops free**: the leaves' column pointers, `w`, `public`, the layouts' offsets, each live and
handed out since the entry. -/
def DecLive (σ0 : RtState) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j ∈ [33, 37, 38, 43, 47, 51], ∃ n, 0 < n ∧ (g j, n) ∈ σ.live ∧ NewBlk σ0 m0 σ d (g j) n

/-- **What the decomposition needs at the sides loop's head**, of the parts before it. -/
def DecNeed [Kraken.Labels] (a : BalanceArgs) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ w beta zeta sp bytes, DecModel a w beta zeta sp bytes ∧ DecMem a m0 w beta zeta sp bytes σ g d.dmem ∧
    DecLive σ0 m0 σ g d

end

end ProverAsm.Bus.X64.Balance.Decompose
