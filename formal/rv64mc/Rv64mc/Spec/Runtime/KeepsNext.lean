/-
  Rv64mc.Spec.Runtime.KeepsNext

  Second contracts that also keep `NEXT` (`WithNext`), for the callees of the functions whose frame is
  `Hash.DigestPostS` or `InputDigestPostS`. Those posts keep every byte outside the digest and apart from the stack,
  `NEXT`'s own bytes and the bytes from `NEXT` up included, while `Holds`' frame lets a callee change `NEXT` and
  allocate. `memcpy` and `memset` keep `NEXT` under their existing contracts (`Proof/Runtime/KeepsNext.lean`);
  `xor_block`, `keccak_f` and `Input::word` get a second contract with `Post` and `NEXT` kept
  (`XorBlock.specRN`, `KeccakF.specN`, `InputWordSpecN`), each implying the first.

  ## Main definitions

  * `WithNext`, `XorBlock.specRN`, `KeccakF.specN`, `InputWordSpecN`

  ## Main results

  * `Holds.of_withNext`, `XorBlock.specR_of_specRN`, `KeccakF.spec_of_specN`, `inputWordSpec_of_specN`
-/

import Rv64mc.Spec.Runtime.Input
import Rv64mc.Spec.Hash.XorBlockR
import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `Post`, and `NEXT` at return as at entry. -/
def WithNext (env : Env) (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Post regs m r' m' ∧ env.next m' = env.next m

theorem Holds.of_withNext {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop} (h : Holds env p i need Pre (WithNext env Post) Out) :
    Holds env p i need Pre Post Out :=
  h.mono (fun _ _ h => h) (fun _ _ _ _ _ h => h.1) fun _ _ _ _ h => h

/-- **`Input::word`'s contract, keeping `NEXT`.** -/
def InputWordSpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (WordPre env) (WithNext env WordPost) WordOut

theorem inputWordSpec_of_specN {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : InputWordSpecN env p i need) : InputWordSpec env p i need :=
  Holds.of_withNext h

end Rv64mc.Spec.Runtime

namespace Rv64mc.Spec.Hash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- **`xor_block`'s corrected contract, keeping `NEXT`.** -/
def XorBlock.specRN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws bs, Holds env p i need (XorBlock.PreR env ws bs) (WithNext env (XorBlock.Post ws bs)) XorBlock.Out

theorem XorBlock.specR_of_specRN {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : XorBlock.specRN env p i need) : XorBlock.specR env p i need :=
  fun ws bs => Holds.of_withNext (h ws bs)

/-- **`keccak_f`'s contract, keeping `NEXT`.** -/
def KeccakF.specN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, Holds env p i need (KeccakF.Pre env ws) (WithNext env (KeccakF.Post ws)) KeccakF.Out

theorem KeccakF.spec_of_specN {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : KeccakF.specN env p i need) : KeccakF.spec env p i need :=
  fun ws => Holds.of_withNext (h ws)

end Rv64mc.Spec.Hash
