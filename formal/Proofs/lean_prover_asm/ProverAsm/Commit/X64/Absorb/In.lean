module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.LeafHash.Outer
public import ProverAsm.Commit.X64.Keep.Sink

/-!
# `MerkleBuilder::absorb`'s runs, their accesses confined

`absorb`'s runs under `SegStepIn` within sets `Rd` and `Wr` holding `absorbRd` and `absorbWr` (`lift_segIn`),
each callee within its confined contract: `OnceLock::initialize` (`OnceInitSpecIn`, `Once::call` one
`OnceCallIn` step), `LeafHasher::hash` (`LeafHashSpecIn`), `hash_many_from_state_uninit` (`HashManySpecIn`),
`memcpy` one `LeafCallIn` step (`memcpyR_segIn`):

- `to_xchgIn`: from the entry to the claim's `xchgb` (`cX`), which stays one plain step (`cX_xchg`);
- `cXs_stepIn`: from right after it to `cS`;
- `cS_intoIn`: from `cS` to the call of `complete`;
- `absorb_exit_wIn`: from `cC` to the return;
- `Keep.Sink.closure_tailIn`: the sink closure's tail jump to `absorb`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverAsm.Keccak.X64 (HashManySpecIn step0In_mono)
open ProverAsm.Statement.Keccak (hashManyStack leafHashStack)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- `OnceLock::initialize`'s confined contract under `SegStepIn` within sets holding `absorb`'s accesses. -/
theorem onceR_segIn (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) {Sc : Nat} (h : OnceInit.OnceInitSpecIn rt Sc) :
    OnceR rt σ0 S m0 st np first xs (SegStepIn Host.exe rt Rd Wr) (OnceInit.initStack Sc) :=
  fun n m hm hw hr => (h σ0 n none m hm).of_imp fun _ _ h' => segStepIn_mono
    (fun q hq => hRd q (hq.elim (fun hq => .inl (hw q hq)) (hr q))) (fun q hq => hWr q (hw q hq)) h'

/-- `LeafHasher::hash`'s confined contract under `SegStepIn` within sets holding `absorb`'s accesses. -/
theorem leafR_segIn (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) {Sl : Nat} (h : LeafHash.LeafHashSpecIn Sl) :
    LeafR σ0 S m0 st np first xs (SegStepIn Host.exe rt Rd Wr) Sl :=
  fun m ⟨hm, h1, h2⟩ => (h rt m hm).of_imp fun _ _ h' =>
    .inl (step0In_mono (fun q hq => hRd q (h1 q hq)) (fun q hq => hWr q (h2 q hq)) h')

/-- **To the claim's swap, confined**: `to_xchg`, each step within `Rd` and `Wr`, which hold `absorb`'s
accesses, `OnceLock::initialize` within its confined contract. -/
theorem to_xchgIn (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {Sc : Nat}
    (honce : OnceInit.OnceInitSpecIn rt Sc) (hSr : OnceInit.initStack Sc + fsz ≤ S)
    (hfit : ∃ kb, MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s => AtStop s ∨ ∃ g, AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
      (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s)
      ⟨m0, Host.addrOf k⟩ :=
  to_xchgR (lift_segIn hRd hWr) hp h hS (onceR_segIn hRd hWr honce) hSr hfit

/-- **After the swap, confined**: `cXs_step`, the block's flag clear at the entry, each step within `Rd` and `Wr`,
which hold `absorb`'s accesses. -/
theorem cXs_stepIn (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    (hnd : done (first >>> (g 25).toNat) = false) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
        (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 :=
  cXs_stepR (lift_segIn hRd hWr) hp h hS hA hnd

/-- **From the claimed block to `complete`, confined**: `cS_into`, each step within `Rd` and `Wr`, which hold
`absorb`'s accesses, `LeafHasher::hash` and `hash_many_from_state_uninit` within their confined contracts,
`memcpy` one `LeafCallIn` step. -/
theorem cS_intoIn (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hS : fsz ≤ S)
    {Sl Sh Sm Sc : Nat} (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + fsz ≤ S)
    (hhm : HashManySpecIn Sh) (hSh : hashManyStack Sh + fsz ≤ S) (hSm : Sm + fsz ≤ S) (hSc : Sc + fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 :=
  cS_intoR (lift_segIn hRd hWr) hp h hC hS (leafR_segIn hRd hWr hleaf) hSl (hhm.toAbsorbR hRd hWr) hSh
    (memcpyR_segIn hRd hWr) hSm hSc hA

/-- **The return, confined**: `absorb_exit_w`, each step within `Rd` and `Wr`, which hold `absorb`'s
accesses. -/
theorem absorb_exit_wIn (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (AbsorbRetW rt S σ0 st np up ups fp m0 s0) s0 :=
  absorb_exit_wR (lift_segIn hRd hWr) hp h hS hA

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep.Sink

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **The sink closure's run to `absorb`, confined**: `closure_tail`, each step within `Rd` and `Wr`, `Rd`
holding the return address and the environment's word. -/
theorem closure_tailIn [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {k : Nat}
    (hp : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code k)
    (hk : Kraken.Labels.label! closureLabel = Host.addrOf k) {m : MachineData} (hrm : Mapped m.dmem (rspOf m) 8)
    (hrnw : NoWrap (rspOf m) 8) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hRd : ∀ i < 8, Rd (rspOf m + BitVec.ofNat 64 i) ∧ Rd (reg m .rdi + BitVec.ofNat 64 i)) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun st ↦
      st.pc = Kraken.Labels.label! ProverAsm.Contract.Commit.Merkle.absorbLabel ∧ Tail m st.data)
      ⟨m, Kraken.Labels.label! closureLabel⟩ :=
  closure_tailR (fun _ _ h => .inl (.inl (step1Acc_iff.mp h))) hp hk hrm hrnw hdm hdnw hRd

end

end ProverAsm.Commit.X64.Keep.Sink
