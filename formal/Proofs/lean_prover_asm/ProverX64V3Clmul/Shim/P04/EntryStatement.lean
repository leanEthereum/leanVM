module

public import ProverAsm.Contract.Prove.CallImage
public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Contract.Prove.ReadyStateDef
public import ProverAsm.Runtime.ClaimIn
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.Statement.Runtime

/-!
# P.04: the runtime's precondition at a C entry, the statement

`P04Entry` is for the call of either C entry, `leanvm_prover_prove` or `leanvm_prover_execute`: the process's first call (`LoadedImage`), or one after an earlier return
(`CallImage` with `ReadyState`).
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

inductive Entry where
  | prove | execute

def Entry.label : Entry → Kraken.Label
  | .prove => proveLabel
  | .execute => executeLabel

def Entry.image : Entry → Image
  | .prove => proveImage
  | .execute => executeImage

def Entry.unit : Entry → Nat
  | .prove => 1
  | .execute => 8

/-- Caller-supplied SysV arguments and stack, not the end theorem's `EntryPre` (which
would already assume the runtime contracts being supplied). `R` is the actual
`InputAt` footprint; the output header and units are those of the selected C entry. -/
def ShimCall (e : Entry) (n : Nat) (x : Input) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (ret : Int64) [Host] (st : MachineState) : Prop :=
  st.pc = Kraken.label! e.label ∧
  InputAt R st.data.dmem (reg st.data .rdi) x ∧
  OutputAt st.data.dmem (reg st.data .rsi) buf cap e.unit ∧
  StackOk st.data n ∧ (rspOf st.data).toNat % 16 = 8 ∧ st.data.df = false ∧
  BytesAt st.data.dmem (rspOf st.data)
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ret.toBitVec)) ∧
  (∀ p, R p → ¬ InRange (reg st.data .rsi) 32 p ∧ ¬ InRange buf (e.unit * cap) p ∧ ¬ scratchRet st.data n p) ∧
  (∀ p, InRange (reg st.data .rsi) 32 p → ¬ InRange buf (e.unit * cap) p ∧ ¬ scratchRet st.data n p) ∧
  (∀ p, InRange buf (e.unit * cap) p → ¬ scratchRet st.data n p)

/-- P.04 ABI/runtime entry. `ShimCall` comes from the native caller and P.03 gives the
same image tuple, including the relocated GOT facts in `RtAt`. Caller ownership
rules out an argument or stack alias with the allocator. The retained arm reuses the preceding actual return's ready state
and its held-memory discipline; a fresh image is not silently assumed on that arm.
Source: the shim `src/lib.rs`, `EntryPre`, `EntryImagePre`, `EntryImage.next_call`,
`Runtime.Basic.RtPre`. `n` must accommodate caller frames above `S`. -/
def P04Entry [Host] (e : Entry) (rt : Runtime) (S n : Nat) (σ : RtState)
    (tb cell : BitVec 64) (off : Nat) (x : Input) (R M : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (ret : Int64) (st : MachineState) : Prop :=
  ShimCall e n x R buf cap ret st → RtAt rt σ st.data.dmem →
  (∀ q, CallByte n e.unit R buf cap st.data q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) →
  (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet st.data n (gotAddr l + BitVec.ofNat 64 i)) →
  σ.tls 0 = tb → cell = tb + addrOf workerIdDtpoffLabel → RuntimeFits rt S → S ≤ n →
  (LoadedImage e.image σ tb off n e.unit R buf cap st.data ∨
    CallImage e.image σ tb off n e.unit R buf cap st.data ∧
    ReadyState σ tb cell off M st.data.dmem ∧ MemSafe e.image σ M ∧
    (∀ q, CallByte n e.unit R buf cap st.data q → ¬ M q)) →
  RtPre rt S σ st.data ∧
    ScratchDtpoff off ∧ GotSeen st.data S ∧
    WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    WordAt st.data.dmem cell 8 0 ∧ CallImage e.image σ tb off n e.unit R buf cap st.data

end

end Wave0.Runtime
