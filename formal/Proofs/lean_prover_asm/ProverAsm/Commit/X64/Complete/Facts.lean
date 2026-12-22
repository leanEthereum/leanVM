module

public import ProverAsm.Commit.X64.Complete.Model
public import ProverAsm.Commit.X64.Complete.Cuts
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Bus.X64.Kit

/-!
# `MerkleBuilder::complete`: the call and what its memory holds

A call of `complete` (`Call`): its stack `S`, `hash_many_from_state_uninit`'s scratch stack `S0`, the entry
state `m0`, the builder's model `st` and buffers, the arguments. From its precondition (`Pre`, the
contract's `CompletePre` at the tier's batch width `4`):

- `X`: the builder's buffers (the nodes, the counters' boxes), which the callees and the `lock xadd` write,
  and the function's outer memory `Out`: the stack below the frame and `X`;
- `Fr stc d`: memory as at the entry but on the scratch stack, in the slots of the nodes the model's state
  `stc` holds (which grow along the run) and in the counters;
- `Mem stc d`: the nodes and the counters of the model's state `stc` in memory `d`, the rest of `stc` the
  entry's; `builderAt_of`: with `Fr`, the builder of the model's state `stc` (`BuilderAt`).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Keccak

@[expose] public section

/-- A call of `complete`. -/
structure Call where
  /-- `complete`'s stack. -/
  S : Nat
  /-- `hash_many_from_state_uninit`'s scratch stack. -/
  S0 : Nat
  m0 : MachineData
  st : Builder
  np : BitVec 64
  up : BitVec 64
  ups : List (BitVec 64)
  fp : Option (BitVec 64 × Nat)
  level : Nat
  first : Nat
  n : Nat

namespace Call

variable (c : Call)

/-- The builder. -/
abbrev p : BitVec 64 := reg c.m0 .rdi
/-- The leaf count. -/
abbrev N : Nat := c.st.numLeaves
/-- The cut. -/
abbrev cut : Nat := c.st.cut
/-- The nodes kept. -/
abbrev len : Nat := (2 * c.N) >>> c.cut - 1
/-- The builder's regions. -/
abbrev rs : List (BitVec 64 × Nat) := builderRegions c.p c.np c.up c.ups c.fp c.st
/-- The builder's buffers but its flags. -/
abbrev X (a : BitVec 64) : Prop := InRegions (builderRegions c.p c.np c.up c.ups none c.st).tail a
/-- The model's result. -/
abbrev target : Builder := complete keccakF1600 64 c.st c.level c.first c.n

/-- The outer memory: the stack below the frame and the builder's buffers. -/
def Out (a : BitVec 64) : Prop := InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - fsz) a ∨ c.X a

/-- The counters' bytes (each level's box, not the outer box). -/
def Ctr (a : BitVec 64) : Prop := ∃ j < c.ups.length, InRange (c.ups.getD j 0) (8 * unitCount c.st j) a

/-- **Memory as at the entry but on the scratch stack, in the slots of the nodes the model's state `stc`
holds and in the counters** (within `BuilderWrites` of `stc`). -/
def Fr (stc : Builder) (d : MachineData) : Prop :=
  SameOutside c.m0.dmem d.dmem fun a => scratch c.m0 c.S a ∨ NodeSlots c.np stc a ∨ c.Ctr a

/-- Node `i` of level `j` at its place in the nodes' buffer. -/
abbrev nodeAddr (j i : Nat) : BitVec 64 := off c.np (32 * (flatStart c.N j - flatStart c.N c.cut + i))

/-- The written nodes of `stc` from the cut up, in memory. -/
def NodesAt (stc : Builder) (d : MachineData) : Prop :=
  ∀ j i v, c.cut ≤ j → j ≤ Nat.log2 c.N → i < c.N >>> j → stc.nodes j i = some v →
    BytesAt d.dmem (c.nodeAddr j i) (digestBytes v)

/-- The counters of `stc`, in memory. -/
def UnitsAt (stc : Builder) (d : MachineData) : Prop :=
  ∀ j < c.ups.length, ∀ u < unitCount c.st j, UsizeAt d.dmem (off (c.ups.getD j 0) (8 * u)) (stc.units j u)

/-- **The model's state `stc` in memory**: its nodes and counters, the rest of it the entry's. -/
def Mem (stc : Builder) (d : MachineData) : Prop :=
  (∃ nodes units, stc = { c.st with nodes, units }) ∧ c.NodesAt stc d ∧ c.UnitsAt stc d

end Call

/-- **The precondition**, with the stack the frame and `hash_many_from_state_uninit` need. -/
structure Pre [Kraken.Labels] (c : Call) : Prop where
  pre : CompletePre c.S 4 c.st c.np c.up c.ups c.fp c.level c.first c.n c.m0
  stack : fsz + hashManyStack c.S0 ≤ c.S

namespace Pre

variable [Kraken.Labels] {c : Call} (h : Pre c)
include h

theorem stackOk : StackOk c.m0 c.S := h.pre.1
theorem df : c.m0.df = false := h.pre.2.1
theorem b : BuilderAt c.m0.dmem c.p 4 c.st c.np c.up c.ups c.fp := h.pre.2.2.1
theorem pmap : Mapped c.m0.dmem c.p builderBytes := h.pre.2.2.2.1
theorem nodesBound : NodesBound c.st := h.pre.2.2.2.2.1
theorem offRs : ∀ r ∈ c.rs, OffStack c.m0 c.S r.1 r.2 := h.pre.2.2.2.2.2.1
theorem pw : c.rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := h.pre.2.2.2.2.2.2.1
theorem rsi : (reg c.m0 .rsi).toNat = c.level := h.pre.2.2.2.2.2.2.2.1
theorem rdx : (reg c.m0 .rdx).toNat = c.first := h.pre.2.2.2.2.2.2.2.2.1
theorem rcx : (reg c.m0 .rcx).toNat = c.n := h.pre.2.2.2.2.2.2.2.2.2.1
theorem cutLe : c.cut ≤ c.level := h.pre.2.2.2.2.2.2.2.2.2.2.1
theorem pow : ∃ k, c.n = 2 ^ k := h.pre.2.2.2.2.2.2.2.2.2.2.2.1
theorem aligned : c.first % c.n = 0 := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem inside : c.first + c.n ≤ c.st.width c.level := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem fits : CompleteOk keccakF1600 64 c.st c.level c.first c.n := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem tables : ProverAsm.Statement.TablesAt c.m0 c.S absorbTables := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem apartTables : ∀ r ∈ c.rs, ProverAsm.Statement.ApartTables r.1 r.2 absorbTables :=
  h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem got : GotAt c.m0 c.S c.rs ["memcpy"] := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The tree: `2^h` leaves, `h ≤ 62`, the cut at most `h`, the batch width `4`. -/
theorem shape : ∃ h, c.N = 2 ^ h ∧ h ≤ 62 ∧ c.cut ≤ h ∧ c.st.lanes = 4 := by
  obtain ⟨hl, ⟨k, hN, hk⟩, hc, -⟩ := h.b
  refine ⟨k, hN, hk, ?_, hl⟩
  rwa [hN, Nat.log2_two_pow] at hc

end Pre

end

end ProverAsm.Commit.X64.Complete
