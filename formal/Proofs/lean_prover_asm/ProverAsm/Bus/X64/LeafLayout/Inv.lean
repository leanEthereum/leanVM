module

public import ProverAsm.Bus.X64.LeafLayout.Facts

/-!
# `leaf::layout`: the facts its cuts carry

Over the `n` blocks `bs` at `p = reg m0 .rsi`; ghost 21 the buffer of `8 n` bytes (ghost 20) the kappas are copied
to. The runtime goes from the entry's `σ0` to a state whose live blocks are the entry's and the buffer (`BufAt`),
then `stack_offsets`' offsets too.

- the copy (`PV16`, `PV4`, `PV1`): the buffer holds the first `j` kappas (`Copied`); a loop's next blocks are at
  ghost 22, the words it stores at ghost 23;
- the call (`PSo`): the buffer holds every kappa (no blocks: the dangling pointer `8`);
- after it (`PRt`): `stack_offsets`' result's words in the frame (ghosts 28 to 31), the offsets in a block `q`
  handed out during the call.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-- The buffer at `b` holds the first `j` kappas of `bs`. -/
def Copied (d : DataMem) (b : BitVec 64) (bs : List Block) (j : Nat) : Prop :=
  ∀ i (h : i < bs.length), i < j → UsizeAt d (b + BitVec.ofNat 64 (8 * i)) bs[i].kappa

/-- A copy loop's remainder: the blocks below a multiple of `m` it leaves to the next loop, from `1` to `m`. -/
def remOf (m n : Nat) : Nat := if n % m = 0 then m else n % m

/-- **The buffer**, ghost 21, `8 n` bytes: a block the runtime handed out during the call, live with the entry's. -/
def BufAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtAt rt σ0 m0 σ d ∧ σ.live = (g 21, 8 * n) :: σ0.live ∧ NewBlk σ0 m0 σ d (g 21) (8 * n) ∧ g 21 ≠ 0

/-- After `malloc`: RAX (ghost 21) null with the live blocks as they were, or the buffer. -/
def PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = 8 * bs.length ∧ 0 < bs.length ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧
    ((g 21 = 0 ∧ σ.live = σ0.live) ∨ (g 21 ≠ 0 ∧ BufAt rt σ0 m0 bs.length σ g d))

/-- A copy loop's state: the buffer, `j` kappas copied (RSI, RCX or RAX, ghost 24), the blocks it reads (region 4,
ghost 22) from `o` bytes into block `j`. The words it stores (region 5) are at the buffer's `8 j` and RDX or RCX
(ghost 26) a fixed offset into region 4, as the cut's aliases say. -/
def Loop [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block) (j o : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = 8 * bs.length ∧ (∃ σ, BufAt rt σ0 m0 bs.length σ g d) ∧ (g 24).toNat = j ∧
    g 22 = reg m0 .rsi + BitVec.ofNat 64 (40 * j + o) ∧ Copied d.dmem (g 21) bs j

/-- The vector loop: `j` a multiple of `16`, sixteen blocks at least before its end `n - remOf 16 n` (RAX, ghost 25),
RCX (ghost 27) its remainder. -/
def PV16 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := bs.length
  ∃ j, Loop rt σ0 m0 bs j 0 g d ∧ j % 16 = 0 ∧ j + 16 ≤ n - remOf 16 n ∧ (g 25).toNat = n - remOf 16 n ∧
    (g 27).toNat = remOf 16 n

/-- The four-block loop: `j` a multiple of `4`, four blocks at least before its end `n - remOf 4 n` (RAX, ghost 25). -/
def PV4 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := bs.length
  ∃ j, Loop rt σ0 m0 bs j 0 g d ∧ j % 4 = 0 ∧ j + 4 ≤ n - remOf 4 n ∧ (g 25).toNat = n - remOf 4 n

/-- The scalar loop: `j < n`. -/
def PV1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ j, Loop rt σ0 m0 bs j 24 g d ∧ j < bs.length

/-- At the call of `stack_offsets`: the buffer holds every kappa; or no blocks, the dangling pointer `8`. -/
def PSo [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ((bs = [] ∧ g 21 = 8#64 ∧ RtAt rt σ0 m0 σ0 d) ∨
    (0 < bs.length ∧ (∃ σ, BufAt rt σ0 m0 bs.length σ g d) ∧ UsizesAt d.dmem (g 21) (bs.map (·.kappa))))

/-- After `stack_offsets`: its result's words (ghosts 28 to 31) the offsets' `Vec` and the log-size, the offsets in a
block (ghost 29) handed out during the call, live with the buffer (none for no blocks). -/
def PRt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := bs.length
  d.df = false ∧ (g 28).toNat = n ∧ (g 30).toNat = n ∧ (g 31).toNat = (layout bs).mu ∧ g 29 ≠ 0 ∧
    (g 29).toNat % 8 = 0 ∧ UsizesAt d.dmem (g 29) (layout bs).offsets ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧
      ((bs = [] ∧ σ.live = σ0.live) ∨
        (0 < n ∧ σ.live = (g 29, 8 * n) :: (g 21, 8 * n) :: σ0.live ∧ NewBlk σ0 m0 σ d (g 29) (8 * n) ∧
          NewBlk σ0 m0 σ d (g 21) (8 * n) ∧ g 21 ≠ 0))

end

end ProverAsm.Bus.X64.LeafLayout
