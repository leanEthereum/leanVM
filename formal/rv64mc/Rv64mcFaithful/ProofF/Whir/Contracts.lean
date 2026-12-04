/-
  Rv64mcFaithful.ProofF.Whir.Contracts

  **Wave W1's contracts** (`waves.md` 3.3), each the Model's value, two-sided (`WFcommon.md` section 3), with a
  summary heap post (`FreshH`: the live set on return is the entry's plus the returned blocks, each new). Every
  allocation is charged `alignSize` (`abuf`); the drift `D` bounds where a returned block may end above `τ`, so it is
  the sum of every allocation of the call (a later block may sit above a freed one), and equals the peak `P`.

  * `LanesOfC`: `verify_whir::<closure#1>::{closure#0}`, the `lanes_of` closure: `(sret, level, row, len)`, a fresh
    `Vec<E>` of `Model.lanesOfRust level row`. Never fails.
  * `SubspaceAtC`: `Subspace::at(&self, x)`: `(sret, self, x)`, a fresh `Vec<K>` of `Model.SubspaceRust.at`.
  * `SubspaceRootsC`: `subspace_roots(log_n)`: `(sret, log_n)`, a fresh `Vec<K>` of `Model.subspaceRootsRust`, which
    never fails (its `none` is an empty layer, which `log_n` iterations never reach); the post is `False` there.
  * `DeriveConfigC`: `derive_config(log_n, log_inv_rate)`: `(sret, log_n, log_inv_rate)`, `Ok` with a fresh
    `WhirConfig` (`WhirConfigAtH`) where `Model.deriveConfigRust` is `some`, else `Err`'s tag and the live set as at
    entry.
  * `SampleQueriesC`: `sample_queries(transcript, block_length, count)`: `(sret, transcript, block_length, count)`,
    the Model's `sampleQueriesRust` on the transcript state `t`, of which it reads and writes only the sponge (at the
    transcript's `sponge` field, `Spec.Transcript.SpongeAt`): `Ok` with fresh positions and the sponge of the Model's
    next state, or `Err`'s tag and the live set as at entry. `block_length ≠ 0` is a precondition: the compiled
    power-of-two test (`x & (x - 1) == 0`) passes `0`, which the Model rejects (as the legacy `sampleQueriesSpecN`);
    both of `verify_whir`'s sites pass `1 << (mu + rate)`.
  * `FoldRowC`: `fold_row(values: Vec<E>, x, rounds)`: the `Vec` header at `a0` (the caller's copy, in its frame),
    `x` in `a1`, the rounds in `a2`, `a3`; it consumes the `Vec` (its blocks are `own`), returns
    `Model.foldRowRust`'s value in `a0`, `a1`, and stops (`assert_eq!`) exactly where the Model fails
    (`ContractXTH`, `Fail` the Model's `none`).

  ## Main definitions

  * `LanesOfC`, `SubspaceAtC`, `SubspaceRootsC`, `DeriveConfigC`, `SampleQueriesC`, `FoldRowC`, and their parts
-/

import Rv64mcFaithful.ProofF.Whir.Repr
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mc.CoreH.Contract
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Spec.Whir.FoldRow

namespace Rv64mc.ProofF.Whir

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- A slot of `n` bytes at `a0`, what a function returning through `sret` writes besides its stack. -/
def SretOut (n : Nat) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n

/-! ## `lanes_of` (`verify_whir`'s closure 0) -/

/-- Its arguments: the slot, the row's words at `a2` (`a3` of them), safe and apart from the slot where the row is
not empty (the code reads `a2` only then). -/
def LanesPre (env : EnvH) (row : List Word) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧ regs .x13 = BitVec.ofNat 64 row.length ∧
    (row = [] ∨ WordsH env live (regs .x2) m (regs .x12) row ∧
      Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.Vec.byteSize (regs .x12) (8 * row.length))

/-- Its result: a fresh `Vec<E>` of the lanes. -/
def LanesPost (row : List Word) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, EVecAtH m' (regs .x10) ((Model.lanesOfRust (regs .x11).toNat row).map Model.limbs) bufs ∧
    FreshH live live' bufs

/-- Its one allocation, the lanes' buffer. -/
def lanesP (row : List Word) (regs : Reg → Word) (_m : MachineState) : Nat :=
  abuf (GenF.Layouts.E.byteSize * (Model.lanesOfRust (regs .x11).toNat row).length)

/-- **`lanes_of(level, row)`**, for every row. -/
def LanesOfC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ row, ContractTH env p i need (LanesPre env row) (LanesPost row) (SretOut GenF.Layouts.Vec.byteSize)
    (lanesP row) (lanesP row)

/-! ## `Subspace::at` -/

/-- Its arguments: the slot, the `Subspace` `s` at `a1` owning blocks in use (not the callee's), its header safe and
apart from the slot. -/
def AtPre (env : EnvH) (s : Model.SubspaceRust) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧
    (regs .x11).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x11) GenF.Layouts.Subspace.byteSize ∧
    ProtH env live (regs .x2) (regs .x11) GenF.Layouts.Subspace.byteSize ∧
    Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.Vec.byteSize (regs .x11) GenF.Layouts.Subspace.byteSize ∧
    ∃ bs, SubspaceAtH m (regs .x11) s bs ∧ ∀ b ∈ bs, b ∈ live

/-- Its result: a fresh `Vec<K>` of `s.at x`, `x` in `a2`. -/
def AtPost (s : Model.SubspaceRust) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, KVecAtH m' (regs .x10) ((s.at (BF64.ofBitVec (regs .x12))).map BF64.toBitVec) bufs ∧
    FreshH live live' bufs

/-- Its one allocation, `Vec::with_capacity(roots.len())`. -/
def atP (s : Model.SubspaceRust) (_regs : Reg → Word) (_m : MachineState) : Nat :=
  abuf (GenF.Layouts.K.byteSize * s.roots.length)

/-- **`Subspace::at(&self, x)`**, for every subspace. -/
def SubspaceAtC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, ContractTH env p i need (AtPre env s) (AtPost s) (SretOut GenF.Layouts.Vec.byteSize) (atP s) (atP s)

/-! ## `subspace_roots` -/

/-- Its argument: the slot. -/
def RootsPre (_live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize

/-- Its result: a fresh `Vec<K>` of the roots of `log_n` (`a1`). -/
def RootsPost (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  match Model.subspaceRootsRust (regs .x11).toNat with
  | some roots => ∃ bufs, KVecAtH m' (regs .x10) (roots.map BF64.toBitVec) bufs ∧ FreshH live live' bufs
  | none => False

/-- Its allocations: the layer (`8 n` bytes), and `roots` from capacity 1 doubling (at least 4) to at most
`max 4 (2 n)`, every buffer charged: at most `40 n + 96` bytes. -/
def rootsP (regs : Reg → Word) (_m : MachineState) : Nat := 48 * (regs .x11).toNat + 128

/-- **`subspace_roots(log_n)`.** -/
def SubspaceRootsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need RootsPre RootsPost (SretOut GenF.Layouts.Vec.byteSize) rootsP rootsP

/-! ## `derive_config` -/

/-- Its argument: the slot of a `Result<WhirConfig, VerifierError>`. -/
def ConfigPre (_live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ SlotH (regs .x2) (regs .x10) GenF.Layouts.ResultWhirConfig.byteSize

/-- Its result: `Ok` with a fresh `WhirConfig`, or `Err`'s tag, a `VerifierError` word (`ErrWordOk`) and the live set
unchanged. -/
def ConfigPost (env : EnvH) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  match Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat with
  | some c => ∃ bufs,
      WhirConfigAtH env m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Ok.f0) c bufs ∧
      FreshH live live' bufs
  | none => m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Err.tag ∧
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Err.f0) ∧ live' = live

/-- Its allocations: `folds` and `log_inv_rates`, each `vec![_]` of capacity 1 grown at most twice (to 4, then 8;
a ladder has at most 7 levels), every buffer charged: `2 (16 + 32 + 64)`, rounded up. -/
def configP (_regs : Reg → Word) (_m : MachineState) : Nat := 256

/-- **`derive_config(log_n, log_inv_rate)`.** -/
def DeriveConfigC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need ConfigPre (ConfigPost env) (SretOut GenF.Layouts.ResultWhirConfig.byteSize) configP configP

/-! ## `sample_queries` -/

/-- The transcript's sponge, at `a1`'s `sponge` field. -/
def spongeAddr (regs : Reg → Word) : Word := regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge

/-- Its arguments: the slot; the transcript at `a1` whose sponge is `t`'s, readable and writable (it stores the
ground tag and `Sponge::duplex` writes the sponge: `DstOk`), safe and apart from the slot; a block length that is
not zero. -/
def QueriesPre (env : EnvH) (t : Model.TState) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH (regs .x2) (regs .x10) GenF.Layouts.ResultVecU64.byteSize ∧ regs .x12 ≠ 0 ∧
    Rv64mc.Spec.Transcript.SpongeAt m (spongeAddr regs) t.sponge ∧
    ReadOk env (regs .x2) (spongeAddr regs) GenF.Layouts.Sponge.byteSize ∧
    DstOk env (regs .x2) (spongeAddr regs) GenF.Layouts.Sponge.byteSize ∧
    ProtH env live (regs .x2) (spongeAddr regs) GenF.Layouts.Sponge.byteSize ∧
    Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.ResultVecU64.byteSize (spongeAddr regs)
      GenF.Layouts.Sponge.byteSize

/-- Its result: `Ok` with fresh positions and the next state's sponge, or `Err`'s tag, a `VerifierError` word
(`ErrWordOk`) and the live set unchanged. -/
def QueriesPost (t : Model.TState) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t with
  | some (qs, t') => (∃ bufs, U64VecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.Ok.f0) qs bufs ∧
      FreshH live live' bufs) ∧ Rv64mc.Spec.Transcript.SpongeAt m' (spongeAddr regs) t'.sponge
  | none => m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultVecU64.Err.tag ∧
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.Err.f0) ∧ live' = live

/-- What it writes besides its stack and the heap: the slot and the sponge. -/
def QueriesOut (regs : Reg → Word) (m : MachineState) (a : Word) : Prop :=
  SretOut GenF.Layouts.ResultVecU64.byteSize regs m a ∨
    ((spongeAddr regs).toNat ≤ a.toNat ∧ a.toNat < (spongeAddr regs).toNat + GenF.Layouts.Sponge.byteSize)

/-- Its one allocation, `Vec::with_capacity(count)`. -/
def queriesP (regs : Reg → Word) (_m : MachineState) : Nat := abuf (8 * (regs .x13).toNat)

/-- **`sample_queries(transcript, block_length, count)`**, for every transcript state. -/
def SampleQueriesC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, ContractTH env p i need (QueriesPre env t) (QueriesPost t) QueriesOut queriesP queriesP

/-! ## `fold_row` -/

/-- Its arguments: the `Vec<E>` header at `a0` in the caller's frame, owning exactly the blocks `own` (in use); the
rounds at `a2` (`a3` of them), readable, safe, and, where there are any (the code reads `a2` only then), aligned and
in none of the owned blocks. -/
def FoldPre (env : EnvH) (values : List E) (rs : List FoldRound) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧ EVecAtH m (regs .x10) (values.map Model.limbs) own ∧
    regs .x13 = BitVec.ofNat 64 rs.length ∧ Rv64mc.Spec.Whir.FoldRow.RoundsAt m (regs .x12) rs ∧
    ReadOk env (regs .x2) (regs .x12) (GenF.Layouts.FoldRound.byteSize * rs.length) ∧
    ProtH env live (regs .x2) (regs .x12) (GenF.Layouts.FoldRound.byteSize * rs.length) ∧
    (rs = [] ∨ (regs .x12).toNat % 8 = 0 ∧ OffBlocksH own (regs .x12) (GenF.Layouts.FoldRound.byteSize * rs.length))

/-- Its result: the Model's value in `a0`, `a1`; the owned blocks freed, every other block in use kept. -/
def FoldPost (values : List E) (rs : List FoldRound) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) (live' : List Hole) : Prop :=
  (∃ v, Model.foldRowRust values (BF64.ofBitVec (regs .x11)) rs = some v ∧
    r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) ∧
  live'.Perm (live.filter fun b => b ∉ own)

/-- Its failure: the Model's, one value not left after the rounds (`assert_eq!`). -/
def FoldFail (values : List E) (rs : List FoldRound) (_live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) : Prop :=
  Model.foldRowRust values (BF64.ofBitVec (regs .x11)) rs = none

/-- **`fold_row(values, x, rounds)`**, for every row and rounds: it allocates nothing and frees the row. -/
def FoldRowC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ values rs, ContractXTH env p i need (FoldPre env values rs) (FoldPost values rs) (fun _ _ _ => False)
    (fun _ _ => 0) (fun _ _ => 0) (FoldFail values rs)

end Rv64mc.ProofF.Whir
