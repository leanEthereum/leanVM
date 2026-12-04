/-
  Rv64mcFaithful.ProofF.Main.Defs

  **`main`'s contract on the faithful image** (`guest/src/main.rs`, lifted as `Rv64mc.GenF.Main`). Statement only:
  wave E2 proves it.

  **Shape.** `MainDecodeSpecT`'s (`Main/DecodeStmt.lean`): `HoldsTH` over `HeapW env [] []`, for the image's
  allocator and every input of fewer than `2^24` words, with `MainPreH`. The post adds the verdict to `MainPostH`'s
  `a0 ∈ {0, 1}`: `a0 = 0` exactly where the input decodes and `Model.mainVerdictRust` accepts (`MainAcc`), so on a
  decodable input `a0 = 1` exactly where it rejects. A run that returns `0` read a decodable input; `main` may return
  `1` on an input that does not decode (`Bytecode::new` rejects before the rest is read, label 99).

  **The stop** (`MainStopC`) is `MainStopH` (`HeapStop` at `decodeP`, or `InputStop`) or `walk`'s, seen from `main`
  (`WalkStopAt`): `walk`'s contract (`WalkC`, exact stop) halts only where `walkFail` holds or without `Room` for
  `walkP`, and `main` enters `walk` with room for `verifyBound` (`mainPeak` charges it), so `walk`'s stop is either
  `HeapStop` at `decodeP` or one of `walkFail` and `verifyBound < walkP` at the decoded input. Keeping those two in
  the stop keeps `walkP_le` and `walkFail`'s unreachability off the soundness path; `MainC.toDecodeSpec`
  (`Walk/Obligations/Bool.lean`) removes them under those obligations and gives `MainDecodeSpecT`.

  ## Main definitions

  * `MainAcc`, `MainPostC`, `WalkStopAt`, `MainStopC`, `MainC`

  ## Main results

  * `MainC.accept`: an accepting return is `mainVerdictRust`'s acceptance of the decoded input
  * `MainC.post`: `main`'s contract with `MainPostH`'s post
-/

import Rv64mcFaithful.ProofF.Main.DecodeStmt
import Rv64mcFaithful.ProofF.Walk.Defs

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Walk (walkFail walkP)

/-- **What `main` accepts**: the input decodes, `Bytecode::new` prepares its bytecode and `verify_execution` accepts
its proof (`Model.mainVerdictRust`). -/
def MainAcc (words : List Word) : Prop :=
  ∃ bc pi pf, decodeInput words = some (bc, pi, pf) ∧
    Model.mainVerdictRust (bc.map BF64.toBitVec) (Model.digestBits pi) pf = true

/-- **`main`'s postcondition**: it returns `0` or `1` (`MainPostH`), and `0` exactly where it accepts. -/
def MainPostC (words : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MainPostH regs m r' m' ∧ (r' .x10 = 0 ↔ MainAcc words)

/-- **`walk`'s stop, seen from `main`**: `a0 = 2` on a decodable input whose bytecode `Bytecode::new` prepares, where
`walk` panics (`walkFail`) or needs more than `verifyBound` (`walkP`), at the arguments `main` passes. -/
def WalkStopAt (words : List Word) (r' : Reg → Word) : Prop :=
  r' .x10 = 2 ∧ ∃ bc pi pf b, decodeInput words = some (bc, pi, pf) ∧
    Model.newRust (bc.map BF64.toBitVec) = some b ∧
    (walkFail b (Model.digestBits pi) pf ∨ verifyBound < walkP b (Model.digestBits pi) pf)

/-- **`main`'s stop**: `MainDecodeSpecT`'s (`MainStopH`) or `walk`'s (`WalkStopAt`). -/
def MainStopC (env : EnvH) (words : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MainStopH env words regs m r' m' ∨ WalkStopAt words r'

/-- **The contract of `main`** on the faithful image, function `i` of `p` with `need` bytes of stack, for the image's
allocator and every input of fewer than `2^24` words: it returns its verdict (`MainPostC`), writing only its stack,
the allocator's static and the heap, or halts with `a0 = 2` under `MainStopC`. -/
def MainC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  env.alloc = AllocEnv.image → ∀ words : List Word, words.length < maxDecodeWords →
    HoldsTH env p i need (MainPreH words) (MainPostC words) (HeapW env [] [] fun _ _ _ => False)
      (Stop := MainStopC env words)

/-- **`main`'s contract with `MainPostH`'s post**, the verdict forgotten. -/
theorem MainC.post {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MainC env p i need)
    (he : env.alloc = AllocEnv.image) (words : List Word) (hlen : words.length < maxDecodeWords) :
    HoldsTH env p i need (MainPreH words) MainPostH (HeapW env [] [] fun _ _ _ => False)
      (Stop := MainStopC env words) :=
  (h he words hlen).mono_post (fun _ _ _ _ _ hp => hp.1) fun _ _ _ _ hw => hw

/-- **An accepting return is `mainVerdictRust`'s acceptance**: a return with `a0 = 0` read an input that decodes to a
bytecode, public input and proof that `main`'s Model accepts. -/
theorem MainC.accept {words : List Word} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (hp : MainPostC words regs m r' m') (h0 : r' .x10 = 0) : MainAcc words :=
  hp.2.1 h0

/-- info: 'Rv64mc.ProofF.Main.MainC.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MainC.post

end Rv64mc.ProofF.Main
