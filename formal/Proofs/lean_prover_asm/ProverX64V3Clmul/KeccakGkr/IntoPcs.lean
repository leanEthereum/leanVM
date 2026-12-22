module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Model.Orch.Stages

/-!
# `Opening::into_pcs_claims`: its contract

`keccak_gkr::open::Opening::into_pcs_claims(self, offset) -> RingSwitchOpen` (RDI the result's 32
bytes, RSI the `Opening`'s 48 bytes, moved in, RDX `offset`): it takes a block of 48 bytes from
`malloc` (`handle_alloc_error` if it fails), copies the `Opening` into it through its frame
(`vmovaps` on the frame: RSP is `8` off a multiple of `16` at the entry, the ABI's), and writes the
`RingSwitchOpen` `{ claims: vec![RingSwitchClaim { suffix_point: point, s_hat_v: Some(slices) }],
offset }`: capacity `1`, the block, length `1`, `offset`. `RingSwitchClaim`'s layout is
`Opening`'s (a `Vec<F192>` at `0`, the `Option<Vec<F192>>` at `24`, `Some` its `Vec`), so the
block's bytes are the `Opening`'s.

* `IntoPcsSpec`: the contract, on bytes.
* `ringSwitchOpen_of_copy`: the model's `Opening.intoPcsClaims` from those bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.IntoPcs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim ProverAsm.Model.Orch

@[expose] public section

/-- `Opening::into_pcs_claims`. -/
def intoPcsLabel : Label :=
  "_RNvMNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4openNtB2_7Opening15into_pcs_claims"

/-- The precondition (RDI, RSI, RDX): the runtime's, RSP `8` off a multiple of `16`, the result's
32 bytes and the `Opening`'s 48 apart from each other, from the runtime's memory, from the call's
stack and from the runtime's GOT slots. -/
def IntoPcsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    CallerObjs σ m S [(reg m .rdi, 32), (reg m .rsi, 48)] ∧ Apart (reg m .rdi) 32 (reg m .rsi) 48 ∧
    GotApart (reg m .rdi) 32 ∧ GotApart (reg m .rsi) 48

/-- The postcondition: a block `b` of 48 bytes handed out and live, holding the `Opening`'s bytes;
the result `(1, b, 1, offset)`; memory changed in the result, none of whose bytes the runtime owns
after the call, and as the allocator may. -/
def IntoPcsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  let res := reg m .rdi
  ∃ σ' b, RtPostW rt S σ σ' (InRange res 32) m m' ∧ (∀ i < 32, ¬ σ'.own (res + BitVec.ofNat 64 i)) ∧
    m'.df = false ∧
    Handed S σ σ' (fun _ ↦ False) m m' b 48 ∧ b ≠ 0 ∧ b.toNat % 16 = 0 ∧
    σ'.live = (b, 48) :: σ.live ∧ BytesAt m'.dmem b (bytesOf m.dmem (reg m .rsi) 48) ∧
    fieldOf m'.dmem res 0 = 1 ∧ fieldOf m'.dmem res 1 = b.toNat ∧ fieldOf m'.dmem res 2 = 1 ∧
    fieldOf m'.dmem res 3 = (reg m .rdx).toNat

/-- **`Opening::into_pcs_claims`'s contract.** -/
def IntoPcsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrAlloc (Kraken.label! intoPcsLabel) (IntoPcsPre rt S σ) (IntoPcsPost rt S σ)

end

end ProverX64V3Clmul.KeccakGkr.IntoPcs
