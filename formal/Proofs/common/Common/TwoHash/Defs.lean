module

public import Common.Sponge

@[expose] public section

/-!
# The sponge of Keccak-256 and SHAKE256 over byte states

The sponge over a permutation whose padding outputs several digests for one message
(`Padding`, `spongeWith`: SHAKE256's squeezing), the Keccak state as 200 bytes with the whole
136-byte rate as a block's output (`KState`), the joint padding of Keccak-256 and SHAKE256
(`xofPadding`: one sponge over one permutation, the functions told apart by their first padding byte),
the real world of the indifferentiability game (`realGame`), and the hash queries in a transcript of
permutation queries (`pathsOf`). The generic sponge (`SpState`, `absorb`, `absorbAll`) and the
simulator's bookkeeping (`SimState`, `replay`) are `Common.Defs`'.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Common.TwoHash

/-- The rate of a Keccak state, its first 136 bytes: a block of the sponge's output. -/
abbrev RateBytes := Vector UInt8 136

/-- The 104 bytes of a block after the Keccak-256 digest. -/
abbrev ExtBytes := Vector UInt8 104


/-! ## Paddings with several outputs; the Keccak state, its blocks and the two paddings -/

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]


/-- Absorb the blocks `bs` from the state `s`, and collect the state after every block. -/
def absorbStates {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C)) :
    SpState Dg E C → List (Dg × E) → m (List (SpState Dg E C))
  | _, [] => pure []
  | s, B :: bs => do
    let y ← π (absorb s B)
    let ys ← absorbStates π y bs
    pure (y :: ys)

/-- A sponge padding: messages to lists of blocks, with a decoder. -/
structure Padding (Msg Blk : Type) where
  pad : Msg → List Blk
  unpad : List Blk → Option Msg
  /-- The messages whose digests the sponge of a message outputs (several for an extendable one). -/
  outs : Msg → List Msg

/-- The digests of the messages of `outs msg`, read off the states after each block of `pad msg`. -/
def readOuts {Msg : Type} (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)
    (states : List (SpState Dg E C)) (msg : Msg) : List Dg :=
  (P.outs msg).map fun m' ↦ SpState.out (states.getD ((P.pad m').length - 1) iv)

/-- The sponge: absorb `pad msg` from `iv` with `π` and output the digests of `outs msg`. -/
def spongeWith {Msg : Type} {m : Type → Type} [Monad m] (P : Padding Msg (Dg × E))
    (iv : SpState Dg E C) (π : SpState Dg E C → m (SpState Dg E C)) (msg : Msg) : m (List Dg) :=
  (fun states ↦ readOuts P iv states msg) <$> absorbStates π iv (P.pad msg)

/-- The rate bytes after the output part: none. -/
abbrev KRest := Vector UInt8 0


/-- The Keccak-f[1600] state as 200 bytes: byte `i` is byte `i % 8` of lane `i / 8`. -/
abbrev KState := SpState RateBytes KRest KCap

abbrev KBlock := RateBytes × KRest

def KState.toBytes (s : KState) : List UInt8 := s.1.1.toList ++ s.1.2.toList ++ s.2.toList

def KState.ofBytes (bs : List UInt8) : KState :=
  ((Vector.ofFn fun i : Fin 136 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 0 ↦ bs.getD (136 + i) 0),
    Vector.ofFn fun i : Fin 64 ↦ bs.getD (136 + i) 0)

def KState.zero : KState := ((Vector.replicate 136 0, Vector.replicate 0 0), Vector.replicate 64 0)

def KBlock.ofBytes (bs : List UInt8) : KBlock :=
  (Vector.ofFn fun i : Fin 136 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 0 ↦ bs.getD (136 + i) 0)

def KBlock.toBytes (B : KBlock) : List UInt8 := B.1.toList ++ B.2.toList

/-- The padded message `msg ‖ first ‖ 0^* ‖ 0x80`, up to the next multiple of 136 bytes; `first`
(`0x01` for Keccak-256, `0x1F` for SHAKE256) and `0x80` merge into one byte when one is left. -/
def padBytes (first : UInt8) (msg : List UInt8) : List UInt8 :=
  if msg.length % 136 = 135 then msg ++ [first ^^^ 0x80]
  else msg ++ [first] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80]

def toBlocks : List UInt8 → List KBlock
  | [] => []
  | b :: bs => KBlock.ofBytes ((b :: bs).take 136) :: toBlocks ((b :: bs).drop 136)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

def blocksToBytes (β : List KBlock) : List UInt8 := β.flatMap KBlock.toBytes

/-- Undo the padding of a padded byte list (arbitrary on other inputs). -/
def stripPad (bs : List UInt8) : List UInt8 :=
  match bs.reverse with
  | b :: rest => if b = 0x80 then ((rest.dropWhile (· = 0)).drop 1).reverse else rest.reverse
  | [] => []

/-- The first padding byte of a padded byte list (arbitrary on other inputs). -/
def padFirstOf (bs : List UInt8) : UInt8 :=
  match bs.reverse with
  | b :: rest => if b = 0x80 then (rest.dropWhile (· = 0)).headD 0 else b ^^^ 0x80
  | [] => 0

/-- A hash input: `.inl msg` is the Keccak-256 input `msg`, `.inr msg` the SHAKE256 input `msg`. -/
abbrev SpongeInput := List UInt8 ⊕ List UInt8

def SpongeInput.bytes : SpongeInput → List UInt8
  | .inl msg => msg
  | .inr msg => msg

def SpongeInput.first : SpongeInput → UInt8
  | .inl _ => 0x01
  | .inr _ => 0x1F

def dualPad (m : SpongeInput) : List KBlock := toBlocks (padBytes m.first m.bytes)

/-- The decoder: strip the padding, read the function off its first byte, check by padding back. -/
def dualUnpad (β : List KBlock) : Option SpongeInput :=
  let bytes := blocksToBytes β
  let msg := stripPad bytes
  if padFirstOf bytes = 0x01 then
    if dualPad (.inl msg) = β then some (.inl msg) else none
  else if padFirstOf bytes = 0x1F then
    if dualPad (.inr msg) = β then some (.inr msg) else none
  else none

def dualPadding : Padding SpongeInput KBlock := ⟨dualPad, dualUnpad, fun m ↦ [m]⟩

/-! ## The squeezing phase: SHAKE256's output, block by block -/

/-- The zero block: squeezing one more block of output is absorbing it. -/
def zeroBlock : KBlock := (Vector.replicate 136 0, Vector.replicate 0 0)

/-- A sponge input: `.inl msg` for Keccak-256, `.inr (msg, i)` for block `i` of SHAKE256. -/
abbrev XofInput := List UInt8 ⊕ (List UInt8 × ℕ)

/-- The blocks of an input: the padded message, then `i` zero blocks for `.inr (msg, i)`. -/
def xofPad : XofInput → List KBlock
  | .inl msg => dualPad (.inl msg)
  | .inr (msg, i) => dualPad (.inr msg) ++ List.replicate i zeroBlock

/-- The decoder: decode the blocks before the trailing zero blocks as a padded message. -/
def xofUnpad (β : List KBlock) : Option XofInput :=
  let core := (β.reverse.dropWhile (· == zeroBlock)).reverse
  match dualUnpad core with
  | some (.inl msg) => if β.length = core.length then some (.inl msg) else none
  | some (.inr msg) => some (.inr (msg, β.length - core.length))
  | none => none

/-- The states whose rate a hash query reads: one for Keccak-256, blocks `0` to `i` for SHAKE256. -/
def xofOuts : XofInput → List XofInput
  | .inl msg => [.inl msg]
  | .inr (msg, i) => (List.range (i + 1)).map fun j ↦ .inr (msg, j)

/-- The padding of the two functions with SHAKE256's squeezing phase. -/
def xofPadding : Padding XofInput KBlock := ⟨xofPad, xofUnpad, xofOuts⟩

/-- The permutation calls of a hash query: one per block absorbed or read after the first. -/
def XofInput.calls : XofInput → ℕ
  | .inl msg => msg.length / 136 + 1
  | .inr (msg, i) => msg.length / 136 + 1 + i

/-! ## A block: a Keccak-256 digest and 104 more bytes -/

def RateBytes.digest (w : RateBytes) : DigestBytes := Vector.ofFn fun i : Fin 32 ↦ w[i.val]

def RateBytes.ext (w : RateBytes) : ExtBytes := Vector.ofFn fun i : Fin 104 ↦ w[32 + i.val]

def RateBytes.join (d : DigestBytes) (x : ExtBytes) : RateBytes :=
  Vector.ofFn fun i : Fin 136 ↦ if h : i.val < 32 then d[i.val] else x[i.val - 32]


/-! ## The hash over the random permutation -/


/-- The distinguisher's oracles: coins, the hash `H` (the digests of the `outs`), `π` and `π⁻¹`. -/
abbrev dSpec (Msg Dg St : Type) := unifSpec + (roSpec Msg (List Dg) + permutationOracleSpec St)

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)

/-- The real world: `H` is the sponge over the lazy random permutation behind `π` and `π⁻¹`. -/
noncomputable def realImpl (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C)) (StateT (PermutationEdges (SpState Dg E C)) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => (spongeWith P iv (fun x ↦ lazyRandomPermutation (.forward x)) m :
      StateT (PermutationEdges (SpState Dg E C)) ProbComp (List Dg))
  | .inr (.inr q) => lazyRandomPermutation q

noncomputable def realGame (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) : ProbComp α :=
  (simulateQ (realImpl P iv) D).run' []

/-- The oracles of the random-permutation model on byte states: coins, the hash `H`, `π`, `π⁻¹`. -/
abbrev KSpecB := dSpec XofInput RateBytes KState

def permCallsB : KSpecB.Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.calls
  | .inr (.inr _) => 1

/-- A game on byte states, run against the lazily sampled random permutation. -/
noncomputable def runKB {α : Type} (G : OracleComp KSpecB α) : ProbComp α :=
  realGame xofPadding KState.zero G


/-- The hash queries whose whole sponge paths a simulator state has rooted, with their digests. -/
def simPaths (σ : SimState Dg E C) : List (Msg × Dg) :=
  σ.chains.filterMap fun p ↦ (P.unpad p.2).map fun m ↦ (m, p.1.1.1)

/-- The hash queries of a permutation transcript: the messages whose whole padded sponge path it
contains as a chain of forward queries from the initial state, each with its digest. -/
def pathsOf (log : List (PermutationQuery (SpState Dg E C) × SpState Dg E C)) : List (Msg × Dg) :=
  simPaths P (replay iv log)

end Common.TwoHash
