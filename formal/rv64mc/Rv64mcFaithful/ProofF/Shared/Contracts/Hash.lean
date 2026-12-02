/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Hash

  **Track T's frozen hash contracts** (`waves.md` 2.3): `keccak_hash(out, data, n)` (`KeccakH`, first stated in
  `BytecodeNew/Cut.lean`, which exports it under its first name) and `keccak_f(state)` (`KeccakFC`, wave T1), with
  the environment fact `KeccakFData` (`keccak_f`'s three constant tables in `env.data` at the image's link
  addresses), which the image theorems take as a hypothesis, never the contracts.

  * `KeccakH`: `out` 8-aligned on the caller's stack, `data` readable, apart; `DigestAt m' out (keccakHashRust
    data)`; writes its stack and the 32 bytes; never stops.
  * `KeccakFC`: for every state `ws` of `25` lanes at `a0`, 8-aligned, writable (`DstOk`), the lanes
    `Model.keccakFRust ws` there on return (the legacy `Spec/Hash/KeccakF.lean`'s `Post`, Env-free, reused); writes
    its stack and the state's 200 bytes; never stops.

  ## Main definitions

  * `KeccakH`, `stateW`, `KeccakFC`, `DataWords`, `KeccakFData`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Spec.Hash.Keccak
import Rv64mc.GenF.Link.Verifier.Hash

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model

namespace T
export _root_.Rv64mc.GenF.Verifier.Hash.KeccakF (link d_c192_f8e6964a_words d_c200_f4afdee4_words
  d_c100_179d68cc_words)
end T

/-- **`keccak_hash(out, data, n)`**: `keccak_hash` of the `n` bytes from `data` at `[out, out + 32)`; it writes its
stack and those 32 bytes (not the allocator), and never stops. Its arguments: `data` readable, `out` 8-aligned on
the caller's stack, apart from the data. -/
def KeccakH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
      (regs .x10).toNat + 32 ≤ 0xc0000000 ∧ ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
      ((regs .x10).toNat + 32 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat))
    (fun regs m _ m' => DigestAt m' (regs .x10)
      (keccakHashRust ((List.range (regs .x12).toNat).map fun k => m.getByte (regs .x11 + BitVec.ofNat 64 k))))
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 32) a)

/-- The state's `200` bytes from `a0`, as a write set. -/
def stateW (regs : Reg → Word) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 200

/-- **`keccak_f(state)`**: for every state `ws` of `25` lanes at `a0`, 8-aligned, in the heap or the caller's stack,
on return the lanes `Model.keccakFRust ws` are there; it writes its stack and the state's `200` bytes, and never
stops. -/
def KeccakFC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws : List Word, HoldsTH env p i need
    (fun regs m => ws.length = 25 ∧ (regs .x10).toNat % 8 = 0 ∧ DstOk env (regs .x2) (regs .x10) 200 ∧
      WordsAt m (regs .x10) ws)
    (Spec.Hash.KeccakF.Post ws)
    (fun regs _ a => StackW env (regs .x2) (stateW regs) a)

/-- The words `ws` from `a` in the static data: word `k` at `a + 8k` in `env.data`. -/
def DataWords (env : EnvH) (a : Word) (ws : List Word) : Prop :=
  ∀ k (h : k < ws.length), (a + BitVec.ofNat 64 (8 * k), ws[k]) ∈ env.data

/-- **`keccak_f`'s tables in the image's static data**: the round constants, the `π` lane order and the `ρ`
rotations at the addresses the image's link gives them, with the words the image holds there. An environment fact. -/
def KeccakFData (env : EnvH) : Prop :=
  DataWords env T.link.d_c192_f8e6964a.addr T.d_c192_f8e6964a_words ∧
    DataWords env T.link.d_c200_f4afdee4.addr T.d_c200_f4afdee4_words ∧
    DataWords env T.link.d_c100_179d68cc.addr T.d_c100_179d68cc_words

end Rv64mc.ProofF.Shared
