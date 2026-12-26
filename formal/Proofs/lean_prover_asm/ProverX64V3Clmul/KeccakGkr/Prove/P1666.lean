module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailAt267
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoop
public import ProverX64V3Clmul.KeccakGkr.Prove.TailEnd

/-!
# `Witness::prove` before the segment's `eq_table` (directive `1658`): the interface (x86-64)

The cut between the proof from `slot_weights`' return (`c267`) and the one to the layer loop
(`c1992`): directive `1658`, after `add_scalar` stored the transcript's new length, before
`eq_table(&segment)`'s arguments (its call is directive `1663`). Code offset `o` of RSP is region
`0`'s `o + 16`.

`P1666 c pl g d`: the step sums, `AtInstance::new` and `AtInstance::value` done, the committed value
`cv` sent (`add_scalar`), so:

- the run once the transcript's proof grew (`RunT`), its blocks `open`'s moved ones (`eq`, the
  `AtInstance`'s three) and those the drops free (`bl2058`: the point's, the weights' clone, the
  segment's), of positive size and apart;
- `eq` at code offset `496` and the `AtInstance` at `344` (`MovedAt c a 512 360`), the model's
  `eqM c` and `atM c`;
- the segment, the point, the weights' clone and the first claim's `mu`, as at `267`;
- `cv`'s limbs: `c0`, `c1` at code `416`, `424` (ghosts `64`, `65`), `c2` in RBX (`66`);
- `segments - 1` in R15 and at code `456` (ghost `67`);
- the model's script left to run from the first claim valued (`claim0M`), at step `0` (`Whole`).

The ghosts `81` to `89` are the `AtInstance`'s words at code `344` to `408` (the loop's).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At at')

@[expose] public section

/-! ## The cut -/

/-- The words at `1658`: `out` (code `536`), `ps` (`232`), `n_log` (`216`, `560`), `depth` (`160`,
`568`), `committed`'s pointer (`464`) and length (`312`), `self` (`544`); the point's buffer (`8`)
and capacity (`64`), the weights' clone (`152`), `L` (`224`); the segment's `Vec` (`472`); `eq`'s
(`496`); the `AtInstance` (`344`); `cv`'s low limbs (`416`); `segments - 1` (`456`); the first
claim (`1488`: the point's and the weights' `Vec`s, value `0`, `mu[0]`). -/
def words1658 : List Write :=
  [⟨0, 552, 8, .ptr 1 0⟩, ⟨0, 248, 8, .ptr 3 0⟩, ⟨0, 232, 8, .var 31⟩, ⟨0, 176, 8, .var 30⟩,
    ⟨0, 576, 8, .var 31⟩, ⟨0, 584, 8, .var 30⟩,
    ⟨0, 480, 8, .var 2⟩, ⟨0, 328, 8, .var 8⟩, ⟨0, 560, 8, .ptr 2 0⟩, ⟨0, 24, 8, .var 38⟩,
    ⟨0, 80, 8, .var 39⟩, ⟨0, 168, 8, .var 43⟩, ⟨0, 240, 8, ptLenS⟩,
    ⟨0, 488, 8, .var 35⟩, ⟨0, 496, 8, .var 36⟩, ⟨0, 504, 8, .var 37⟩,
    ⟨0, 512, 8, .var 51⟩, ⟨0, 520, 8, .var 52⟩, ⟨0, 528, 8, .var 53⟩,
    ⟨0, 360, 8, .var 81⟩, ⟨0, 368, 8, .var 82⟩, ⟨0, 376, 8, .var 83⟩,
    ⟨0, 384, 8, .var 84⟩, ⟨0, 392, 8, .var 85⟩, ⟨0, 400, 8, .var 86⟩,
    ⟨0, 408, 8, .var 87⟩, ⟨0, 416, 8, .var 88⟩, ⟨0, 424, 8, .var 89⟩,
    ⟨0, 432, 8, .var 64⟩, ⟨0, 440, 8, .var 65⟩, ⟨0, 472, 8, .var 67⟩,
    ⟨0, 1504, 8, .var 39⟩, ⟨0, 1512, 8, .var 38⟩, ⟨0, 1520, 8, ptLenS⟩,
    ⟨0, 1528, 8, .lit 1600⟩, ⟨0, 1536, 8, .var 43⟩, ⟨0, 1544, 8, .lit 1600⟩,
    ⟨0, 1552, 8, .lit 0⟩, ⟨0, 1560, 8, .lit 0⟩, ⟨0, 1568, 8, .lit 0⟩,
    ⟨0, 1576, 8, .var 49⟩, ⟨0, 1584, 8, .var 50⟩, ⟨0, 1592, 8, .var 48⟩]

/-- **Before the segment's `eq_table`** (directive `1658`): R15 `segments - 1` (ghost `67`), RBP
the output claim, RBX `cv`'s high limb (`66`), R12 the point's buffer, R13 `n_log`; the proof's
old block among the outer memory (`OutT`, `At1658`). The walk from here calls `eq_table` at `1663`, which
returns to `1664`. -/
def c1658 : Cut2 :=
  base 1658 [(.r15, .var 67), (.rbp, .ptr 4 0), (.rbx, .var 66), (.r12, .var 38),
    (.r13, .var 31)] words1658 1664

end

/-! ## The model's values -/

@[expose] public section

variable [Kraken.Labels]

/-- The model's `AtInstance::new(shape, committed, &first, &output.block_weights)`. -/
def atM (c : Call) : ProverAsm.Model.KeccakGkr.AtInstance :=
  ProverAsm.Model.KeccakGkr.AtInstance.new (shM c) c.committed (firstM c) c.output.blockWeights

/-- The committed value, `at_instance.value(&eq)`, which `add_scalar` sends. -/
def cvM (c : Call) : LeanVM.Parameters.E := (atM c).value (eqM c)

/-- **The first claim valued**: `cv + eq_table(&segment)[segments - 1] · output.value`, the claim
the layer loop starts from. -/
def claim0M (c : Call) : LeanVM.Protocol.Verifier.KeccakClaim :=
  { firstM c with
    value := cvM c + (LeanVM.Prover.eqTable (segment c)).getD ((shM c).segments - 1) 0 *
      c.output.value }

/-- **The state before the segment's `eq_table`** (`c1658`), ghosts `g`, the layer prover `pl`. -/
structure P1666 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  /-- `segments - 1` (R15, code `456`). -/
  g67 : (g 67).toNat = (shM c).segments - 1
  /-- `cv`'s limbs: `c0`, `c1` at code `416`, `424`, `c2` in RBX. -/
  cv : (g 64).toNat = (cvM c).c0.lane.toNat ∧ (g 65).toNat = (cvM c).c1.lane.toNat ∧
    (g 66).toNat = (cvM c).c2.lane.toNat
  /-- The run, `open`'s moved arguments `a` (the model's `eq` and `AtInstance`) at code `496` and
  `344`, the model's script left to run. -/
  res : ∃ (a : OpenMoved) (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState)
    (sp : Sponge) (pf : List UInt8),
    a.eq = eqM c ∧ a.ai = atM c ∧
    RunT c lines (a.taken ++ bl2058 g) sp pf pv σc d ∧
    (∀ b ∈ a.taken ++ bl2058 g, 0 < b.2) ∧
    (a.taken ++ bl2058 g).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2) ∧
    MovedAt c a 512 360 d.dmem ∧
    Whole c pl a 0 (claim0M c) sp pf
  /-- The segment's `Vec` (`35` capacity, `36` buffer, `37` length). -/
  seg : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 36).toNat (segment c)
  segLen : g 37 = BitVec.ofNat 64 (segment c).length
  segCap : (segment c).length ≤ (g 35).toNat ∧ (g 35).toNat < 2 ^ 63
  segCap0 : segN c = 0 → g 35 = 0
  /-- The point (`38` buffer, `39` its capacity `L`). -/
  point : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 38).toNat (pointM c)
  pointLen : (pointM c).length = ptLen c ∧ g 39 = BitVec.ofNat 64 (ptLen c)
  /-- The weights' clone (`43`), `1600` of them. -/
  clone : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 43).toNat c.output.weights
  weightsLen : c.output.weights.length = 1600
  /-- The first claim's `mu` at code offset `1560`. -/
  mu : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (fr c 1560) (firstM c).mu
  /-- `mu[0]`'s limbs (ghosts `49`, `50`, `48`). -/
  mu0 : (g 49).toNat = ((firstM c).mu.getD 0 0).c0.lane.toNat ∧
    (g 50).toNat = ((firstM c).mu.getD 0 0).c1.lane.toNat ∧
    (g 48).toNat = ((firstM c).mu.getD 0 0).c2.lane.toNat
  /-- The output claim's value (RBP `+ 72`), read bytes. -/
  value : F192At c.Rd c.m0.dmem (at' (reg c.m0 .r9) 72) c.output.value

end

/-- **At directive `1658`**: the machine at cut `c1658` of `prove`'s code at `k`, with `P1666`. -/
public abbrev At1658 [Host] (k : Nat) (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 2008 (OutT c) NoH c1658 (P1666 c pl) g st (rtRel (RelC c))

end ProverX64V3Clmul.KeccakGkr.Prove
