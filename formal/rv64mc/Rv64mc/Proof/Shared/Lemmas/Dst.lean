/-
  Rv64mc.Proof.Shared.Lemmas.Dst

  A callee writing `n` bytes from `dst`, as `memset`, `memcpy` and `memmove` do: their write set (`DstW`, the
  callee's stack and the destination's doublewords, the contracts' of `Shared/Contracts/Mem.lean`), the destination's
  numbers that `DstOk` gives where there are bytes (`DstNums`), and the frame and the static data kept by a store
  into the destination.

  ## Main definitions

  * `DstW`, `DstNums`

  ## Main results

  * `DstNums.of`: the numbers from `DstOk`
  * `DstNums.byte_ok`, `DstNums.dword_ok`: a byte or an aligned doubleword store into the destination keeps the frame
    over `DstW` and the static data
  * `DstNums.post_of`: `Fill` (`Proof/Runtime/MemsetBytesT.lean`) to the end is `memset`'s postcondition
-/

import Rv64mc.Proof.Shared.Contracts.Mem
import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.TacticH.SymTH

namespace Rv64mc.Proof.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetBytesT (Fill)

/-- **The write set of a callee writing `n` bytes from `dst`**, its stack pointer `sp`: its stack and the
destination's doublewords, from `dst` rounded down to `dst + n`. -/
abbrev DstW (env : EnvH) (sp dst : Word) (n : Nat) : Word → Prop :=
  StackW env sp (fun a => dst.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < dst.toNat + n)

/-- The destination's bytes, where there are some, in a window apart from the static data, as numbers. -/
def DstNums (env : EnvH) (sp dst : Word) (n : Nat) : Prop :=
  0 < n ∧ dst.toNat + n < 2 ^ 64 ∧
    ((env.staticHi.toNat ≤ dst.toNat / 8 * 8 ∧ sp.toNat ≤ dst.toNat / 8 * 8) ∨ dst.toNat + n ≤ env.staticLo.toNat)

namespace DstNums

variable {env : EnvH} {sp dst : Word} {n : Nat} {m M : MachineState}

/-- `DstOk`'s numbers, where there are bytes. -/
theorem of {top : Word} (hw : WindowsH env top m) (hsp : env.stackLimit.toNat ≤ sp.toNat) (h : DstOk env sp dst n)
    (hn : 0 < n) : DstNums env sp dst n := by
  have hW := hw.winFacts
  unfold WinFacts at hW
  have := env.layout
  rcases h with h | h | h
  · omega
  · refine ⟨hn, by omega, .inl ⟨?_, h.1⟩⟩
    have := env.alloc_ok
    omega
  · exact ⟨hn, by omega, .inr (by omega)⟩

/-- A byte store inside the destination keeps the frame and the static data. -/
theorem byte_ok (hd : DstNums env sp dst n) (hF : FrameW (DstW env sp dst n) m M) (hS : env.Static M) {x : Word}
    (h1 : dst.toNat ≤ x.toNat) (h2 : x.toNat < dst.toNat + n) (c : BitVec 8) :
    FrameW (DstW env sp dst n) m (M.setByte x c) ∧ env.Static (M.setByte x c) := by
  have ha := toNat_alignToDword' x
  refine ⟨hF.setByte (.inr ⟨by omega, by omega⟩), EnvH.static_setByte hS ?_⟩
  unfold DstNums at hd
  omega

/-- An aligned doubleword store inside the destination keeps the frame and the static data. -/
theorem dword_ok (hd : DstNums env sp dst n) (hF : FrameW (DstW env sp dst n) m M) (hS : env.Static M) {x : Word}
    (h1 : dst.toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ dst.toNat + n) (v : Word) :
    FrameW (DstW env sp dst n) m (M.setMem x v) ∧ env.Static (M.setMem x v) := by
  refine ⟨hF.setMem (.inr ⟨by omega, by omega⟩), EnvH.static_setMem hS ?_⟩
  unfold DstNums at hd
  omega

/-- `Fill` to the end is `memset`'s postcondition. -/
theorem post_of {c : BitVec 8} (hd : DstNums env sp dst n) (h : Fill m M dst.toNat n c (dst.toNat + n)) :
    (∀ k, k < n → M.getByte (dst + BitVec.ofNat 64 k) = c) ∧
      ∀ a : Word, ¬ (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + n) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) → M.getByte a = m.getByte a := by
  have := h.setPost hd.2.1
  exact ⟨this.1, fun a ha _ => this.2 a (by unfold InRange; omega)⟩

end DstNums

end Rv64mc.Proof.Shared
