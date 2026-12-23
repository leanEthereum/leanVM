module

public import ProverAsm.Layout.X64.Build.S3

/-!
# `split_stack` (S2) and its pad tail (D2): what they leave

`build` allocates the stack `q` (`committed_len` slots), the `36` output and `27` input words' buffers
(`2^{taus[KECCAK]}` slots each), then `split_stack` gives each column its window (`Columns.splitStack`); the pad
tail's dispatch (D2) zeroes the stack past the placed columns. The model's buffers before `split_stack` are `bufs0`.

`S2Bufs` is the memory S2 leaves at `c1038`, with the model's buffers `bufs0` and windows, and D2 at S3's start
`c3`, with the zeroed tail: the buffers' addresses (`BufAddrs`) the stack's buffer (ghost 67) and the pointers of the
output and input words' `Vec`s (ghosts 98, 99), each buffer a block handed out along the fragment and none of
`TABLES`' buffers, those blocks, the output and input words' `Vec`s' buffers and the windows (ghost 173) pairwise
apart, the windows (`WinsAt`) and the buffers' written slots (`BufsAt`). `WinsS3` is S3's: `split_stack`'s result on `bufs0`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Buf Win Bufs splitStack committedLen)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords opKeccak)

@[expose] public section

/-- `build`'s slots of each output and input word: `2^{taus[KECCAK]}`. -/
def stepsOf (a : BuildArgs) : Nat := 2 ^ a.stackLayout.taus.getD opKeccak 0

/-- **`build`'s buffers before `split_stack`**: `qLen` unwritten slots of the stack, `steps` of each output and input
word. -/
def bufs0 (qLen steps : Nat) : Bufs :=
  ⟨Array.replicate qLen none, Array.replicate keccakOutputWords (Array.replicate steps none),
    Array.replicate keccakInputWords (Array.replicate steps none)⟩

/-- Two blocks share no byte. -/
def BlockApart (x y : BitVec 64 × Nat) : Prop := ∀ q, InRange x.1 x.2 q → ¬ InRange y.1 y.2 q

section
variable [Kraken.Labels]

/-- **The model's buffers `b` and windows `wins` in memory** at `σ` in `d`, the `build` of `a`: the stack's buffer
at ghost 67; output word `w`'s buffer the pointer of the `Vec` at `24 w` into the output words' buffer (ghost 98),
input word `v`'s at `24 v` into the input words' (ghost 99), each of `2^{taus[KECCAK]}` slots; each nonempty buffer
a block handed out along the fragment and none of `TABLES`' buffers; those blocks, the two `Vec` buffers and the
windows (ghost 173) pairwise apart; the windows (`WinsAt`) and the written slots (`BufsAt`). -/
def S2Bufs (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (b : Bufs) (wins : Array Win) (σ : RtState) (d : MachineData) : Prop :=
  ∃ ba : BufAddrs, ba.q = g 67 ∧
    (∀ w < keccakOutputWords, VecAt d.dmem (off (g 98) (24 * w)) (ba.words w) (stepsOf a)) ∧
    (∀ v < keccakInputWords, VecAt d.dmem (off (g 99) (24 * v)) (ba.inputs v) (stepsOf a)) ∧
    (∀ x ∈ ba.blocks b, 0 < x.2 →
      FreshB σs T sc [] σ m0 x d ∧ x ∉ ProverAsm.Statement.Build.X64.gPowBlocks d.dmem) ∧
    ((g 98, 864) :: (g 99, 648) :: (g 173, 16 * nCols) :: ba.blocks b).Pairwise BlockApart ∧
    WinsAt d.dmem (g 173) ba wins ∧ BufsAt d.dmem ba b

/-- **What S2 and D2 leave at S3's start**: the stack's length (ghost 68) `committed_len`, and the memory holds
`split_stack`'s buffers and windows on `bufs0` (`S2Bufs`). -/
def WinsS3 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  ∃ qLen b wins, committedLen a.stackLayout.mu a.stackLayout.nLanes = some qLen ∧ (g 68).toNat = qLen ∧
    splitStack (bufs0 qLen (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧
    S2Bufs σs T sc m0 a g b wins σ d

end

end

end ProverAsm.Layout.X64.Build
