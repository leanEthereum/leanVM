module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Compose
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.TailEnd
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `Witness::prove` from the accumulators' XOR to the segment's `eq_table`: the states and steps

`add_1658`: `Add1658Stmt` (`1590 → 1658`, `Mid.Compose`) from three steps between the cuts of
`Mid.AddCuts`, each a `SegStmt`:

- `AddFreeStmt`, `c1590` → `c1610`: the accumulators' `free`; `duplex` if four scalars wait;
- `AddSlotStmt`, `c1610` → `c1651`: the scalar reduced (`reduce_accM`) into the sponge's slot
  (from `c1610k`); `do_reserve_and_handle` without room;
- `AddPushStmt`, `c1651` → `c1658`: the scalar's bytes after the proof's, the length; the model's
  script left (`whole_1658`), `open`'s moved arguments (`MovedAt`).

The sponge before the slot's store is `preAbs (sp1 c)`: `absorb`'s `duplex` when four scalars wait
(`observed_eq`). From `.LBB220_291` on, the transcript is the observed one with the proof's block
`pv` (`RunT`).

What the steps need of each other, beyond the cuts' words: `bws` (`P883.bws`) makes
`block_weights`' clone a block of positive size, one of `open`'s moved blocks at `1658`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (observed)

@[expose] public section

/-! ## The sponge -/

/-- The sponge `absorb` stores the scalar into: duplexed when four scalars wait. -/
def preAbs (sp : Sponge) : Sponge := if sp.pending.length = 4 then duplexed sp else sp

/-- **`observe`** is the scalar appended to `preAbs`'s waiting ones. -/
theorem observed_eq (sp : Sponge) (x : LeanVM.Parameters.E) :
    observed sp x = { preAbs sp with pending := (preAbs sp).pending ++ [(x, dsObserve)] } := by
  unfold observed preAbs duplexed
  simp only [LeanVM.Protocol.Compile.absorb, LeanVM.Protocol.Compile.rateScalars]
  by_cases h : sp.pending.length = 4 <;> simp only [h, ↓reduceIte] <;> rfl

end

/-! ## The states -/

@[expose] public section

variable [Kraken.Labels]

/-- The run with the blocks `bl`, of positive size and apart, the transcript's sponge `sp`. -/
def MidRunS (c : Call) (bl : List Region) (sp : Sponge) (d : MachineData) : Prop :=
  (∃ lines σc, RunAt c lines bl sp σc d) ∧ (∀ b ∈ bl, 0 < b.2) ∧
    bl.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2

theorem midRunS_sp1 {c : Call} {bl : List Region} {d : MachineData} :
    MidRunS c bl (sp1 c) d ↔ MidRun c bl d := Iff.rfl

/-- **The accumulators freed**, the transcript's sponge `sp`: the `AtInstance`, the XOR, the run
with `blk1239`'s blocks. -/
structure PAcc (c : Call) (sp : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  acc : accOf g = accM c
  run : MidRunS c (blk1239 c g) sp d

/-- **`.LBB220_291`** (`c1610`): the sponge `preAbs (sp1 c)`, fewer than four scalars waiting, its
count in ghost `124`, no grind's challenge waiting. -/
structure P1610 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pa : PAcc c (preAbs (sp1 c)) g d
  count : (g 124).toNat = (preAbs (sp1 c)).pending.length
  lt : (preAbs (sp1 c)).pending.length < 4
  ground : (sp1 c).ground = none
  /-- Region `8` the reduction table (ghost `93`). -/
  tab : g 93 = addrOf redLabel

/-- The scalar's limbs (ghosts `64`, `65`, `66`), the model's committed value. -/
def CvAt (c : Call) (g : Nat → BitVec 64) : Prop :=
  (g 64).toNat = (cvM c).c0.lane.toNat ∧ (g 65).toNat = (cvM c).c1.lane.toNat ∧
    (g 66).toNat = (cvM c).c2.lane.toNat

/-- **`.LBB220_294`** (`c1651`): the scalar observed, the proof (`c.pf`, in the block `pv`) with
room for its `24` bytes from ghost `122` (the buffer plus the length `123`). -/
structure P1651 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  cv : CvAt c g
  len : (g 123).toNat = c.pf.length
  res : ∃ (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState),
    RunT c lines (blk1239 c g) (observed (sp1 c) (cvM c)) c.pf pv σc d ∧
    c.pf.length + 24 ≤ pv.cap.toNat ∧ g 122 = pv.ptr + g 123 ∧
    (∀ b ∈ blk1239 c g, 0 < b.2) ∧ (blk1239 c g).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2

end

/-! ## The steps -/

@[expose] public section

variable [Host]

/-- **The accumulators freed, `duplex` if four scalars wait** (`1590 → 1610`). -/
abbrev AddFreeStmt (H : Call → Prop) : Prop := SegStmt H Out Out c1590 c1610 P1590 P1610

/-- **The scalar reduced into the sponge's slot; `do_reserve_and_handle` without room**
(`1610 → 1651`). -/
abbrev AddSlotStmt (H : Call → Prop) : Prop := SegStmt H Out OutT c1610 c1651 P1610 P1651

/-- **The scalar's bytes pushed** (`1651 → 1658`), for every layer prover. -/
abbrev AddPushStmt (H : Call → Prop) : Prop :=
  ∀ pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat →
      LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim,
    SegStmt H OutT OutT c1651 c1658 P1651 fun c ↦ P1666 c pl

/-- **`1590 → 1658`** from its three steps. -/
theorem add_1658 {H : Call → Prop} (h1 : AddFreeStmt H) (h2 : AddSlotStmt H)
    (h3 : AddPushStmt H) : Add1658Stmt H := fun pl ↦
  SegStmt.trans (SegStmt.trans h1 h2) (h3 pl)

end

end ProverX64V3Clmul.KeccakGkr.Prove
