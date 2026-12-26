module

public import ProverX64V3Clmul.KeccakGkr.Prove.Point

/-!
# `Witness::prove` after `slot_weights` (directive `267`): the state the tail starts from (x86-64)

`At267 k c g st`: the machine at cut `c267` with `P267`. `P267` is what the run from the entry to
`slot_weights`' return establishes and what the tail (`add_scalar`'s `step_sums` and value, the
layers, `open`, the drops) needs:

- the run (`RunAt`), with the workers' lines now `lines`;
- the run's blocks (`tailBl`): the segment's, the point's buffer (ghost `38`, `24 L` bytes), the
  weights' clone (`43`, `38400` bytes), `eq`'s buffer (`52`, `24` times its capacity `51`) and
  `slot_weights`' (`61`, capacity `60`), apart;
- the values: the segment (`35` to `37`); the point `instance[4..] ++ segment` at `38`; the clone
  `output.weights` at `43`; the first claim at code offset `1488` (its point's and weights' `Vec`s
  in the cut's words, value `0`, `mu` at `1560` the `eq` table of `instance[..4]`, ghosts `48` to
  `50` its first entry); `eq` of the instance at `52`; the committed weights (`slotWeights … 1
  (segments - 1)`) at `61`; the output's `block_weights` at `54`, length `55`, read bytes;
  `output.instance` at `41`.

Code offset `o` of RSP is `c.base + (o + 16)` (`Cuts`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

variable [Kraken.Labels]

/-! ## The model's values -/

/-- The model's shape. -/
def shM (c : Call) : ProverAsm.Model.KeccakGkr.Shape := ⟨c.w.shape.nLog, c.w.shape.depth⟩

/-- The point: the instance's variables past the fourth, then the segment. -/
def pointM (c : Call) : List LeanVM.Parameters.E := c.output.instance.drop 4 ++ segment c

/-- **The first claim**, valued at zero (`protocol::first_claim`). -/
def firstM (c : Call) : LeanVM.Protocol.Verifier.KeccakClaim :=
  ProverAsm.Model.KeccakGkr.firstClaim (c.output.instance.take 4) (pointM c) c.output.weights

/-- The committed outputs' weights, `slot_weights(shape, first, 1, segments - 1)`. -/
def cwM (c : Call) : Array LeanVM.Parameters.E :=
  ProverAsm.Model.KeccakGkr.slotWeights (shM c) (firstM c) 1 ((shM c).segments - 1)

/-- The instance's `eq` table. -/
def eqM (c : Call) : Array LeanVM.Parameters.E := LeanVM.Prover.eqTable c.output.instance

/-! ## The state at `267` -/

/-- The run's blocks at `267`: the point's buffer, the weights' clone, `eq`'s and `slot_weights`'
buffers, the segment's. -/
def tailBl (c : Call) (g : Nat → BitVec 64) : List Region :=
  (g 38, 24 * ptLen c) :: (g 43, 38400) :: (g 52, 24 * (g 51).toNat) ::
    (g 61, 24 * (g 60).toNat) :: segBl c g

/-- A frame byte by its code offset `o` (RSP after the prologue). -/
def fr (c : Call) (o : Nat) : Nat := (c.base + BitVec.ofNat 64 (o + 16)).toNat

/-- **The state after `slot_weights`** (`c267`), ghosts `g`. -/
structure P267 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  run : ∃ lines σc, RunAt c lines (tailBl c g) (sp1 c) σc d
  disj : (tailBl c g).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  /-- The segment's `Vec` (`35` capacity, `36` buffer, `37` length). -/
  seg : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 36).toNat (segment c)
  segLen : g 37 = BitVec.ofNat 64 (segment c).length
  segCap : (segment c).length ≤ (g 35).toNat ∧ (g 35).toNat < 2 ^ 63
  /-- No challenge, no capacity: then the segment owns no block (`segBl`). -/
  segCap0 : segN c = 0 → g 35 = 0
  /-- The point (`38` buffer, `39` its capacity `L`). -/
  point : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 38).toNat (pointM c)
  pointLen : (pointM c).length = ptLen c ∧ g 39 = BitVec.ofNat 64 (ptLen c)
  /-- The weights' clone (`43`), `1600` of them. -/
  clone : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 43).toNat c.output.weights
  weightsLen : c.output.weights.length = 1600
  /-- The first claim's `mu` at code offset `1560` (the cut's words: ghosts `49`, `50`, `48` its
  first entry's limbs). -/
  mu : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (fr c 1560) (firstM c).mu
  /-- `eq` of the instance (`51` capacity, `52` buffer, `53` length). -/
  eq : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 52).toNat (eqM c).toList
  eqLen : g 53 = BitVec.ofNat 64 (eqM c).size ∧ (eqM c).size ≤ (g 51).toNat ∧
    (g 51).toNat < 2 ^ 63
  /-- The committed weights (`60` capacity, `61` buffer, `62` length). -/
  cw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 61).toNat (cwM c).toList
  cwLen : g 62 = BitVec.ofNat 64 (cwM c).size ∧ (cwM c).size ≤ (g 60).toNat ∧
    (g 60).toNat < 2 ^ 63
  /-- The output's `block_weights` (`54` buffer, `55` length) and `instance` (`41`), read bytes. -/
  bw : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 54).toNat c.output.blockWeights.toList
  bwLen : g 55 = BitVec.ofNat 64 c.output.blockWeights.size
  inst : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 41).toNat c.output.instance
  /-- `segments`, `24 / depth` (ghost `56`; code `456` holds it less one). -/
  g56 : g 56 = BitVec.ofNat 64 (24 / c.w.shape.depth)
  /-- `block_weights`' length, `64 · 2^slot_log` (`ProvePre.bws`): `step_sums` and `to_vec` see a
  nonempty table. -/
  bws : c.output.blockWeights.size = 64 * 2 ^ (shM c).slotLog
  /-- Every block has a positive size (`tailBl_pos`, `SwCall`): each is a real allocation. -/
  blPos : ∀ b ∈ tailBl c g, 0 < b.2

end

/-- **At directive `267`**: the machine at cut `c267` of `prove`'s code at `k`, with `P267`. -/
public abbrev At267 [Host] (k : Nat) (c : Call) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k c.m0 2008 (Out c) NoH c267 (P267 c) g st (rtRel (RelC c))

end ProverX64V3Clmul.KeccakGkr.Prove
