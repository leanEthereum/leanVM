/-
  LeanVM.Guest.CoreMode.PairBits

  The pairing check with its oracle and stores as bits built from their lists, equal to `pairOk` on their tries.
-/

module

import LeanVM.Guest.CoreMode.PairRun
import LeanVM.Guest.CoreMode.FrameKEq
public import LeanVM.Guest.CoreMode.FrameK
public import LeanVM.Guest.CoreMode.PairDefs

/-!
# The pairing's oracle and stores from their lists

`pairOk` reads the oracle `O` and the stores `S` as bits (`PairCtx.ofH`'s `bitsT`), from the tries `offsT Ol` and
`offsT Sl`: the kernel builds each trie and then walks it. `pairOkB` builds the same bits from the lists at once
(`FK.ofNatsR`), as the frame walk does (`bitsT_offsT`), so a generated check decides it (`pairOk_of_B`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Bridge LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie)

@[expose] public section

/-- **The bits of a trie of offsets are its list's**, its keys stored (`FK.keysOk`). -/
theorem bitsT_offsT {l : List ℕ} (hk : FK.keysOk l = true) : bitsT (offsT l) 0 1 = FK.ofNatsR l := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h := FK.has_offsT hk j
  simp only [has, Bits.has] at h
  rw [← hasB_eq, hasB_bitsT, FK.ofNatsR_eq, hasP, Check.getF_eq, h]

/-- **`pairOk` with its oracle and stores given by their lists `Ol` and `Sl`**. -/
noncomputable def pairOkB (X : AlignCtx) (H : HCert) (Ol Sl : List ℕ) (body : List Stmt)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  FK.keysOk Ol && FK.keysOk Sl &&
    (⟨X, H.readT, H.farK, FK.ofNatsR Ol, FK.ofNatsR Sl⟩ : PairCtx).seq fun P ↦ alignPre P.X d && (pairRunK P body code d).isSome

theorem pairOk_of_B {X : AlignCtx} {H : HCert} {O S : Trie Unit} {Ol Sl : List ℕ} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hO : O = offsT Ol)
    (hS : S = offsT Sl) (h : pairOkB X H Ol Sl body code d = true) : pairOk X H O S body code d = true := by
  simp only [pairOkB, Bool.and_eq_true] at h
  obtain ⟨⟨hkO, hkS⟩, h⟩ := h
  rw [PairCtx.seq_eq] at h
  rw [pairOk, PairCtx.seq_eq, PairCtx.ofH, hO, hS, bitsT_offsT hkO, bitsT_offsT hkS]
  exact h

/-- `pairOk_of_B` of a compiled function's code, read from its chunks by the recursors (`Core.flatR`), where
`CompiledFunction.code` flattens them through `List.append`'s structural recursion at each instruction. -/
theorem pairOk_of_BC {X : AlignCtx} {H : HCert} {O S : Trie Unit} {Ol Sl : List ℕ} {body : List Stmt}
    {c : CompiledFunction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hO : O = offsT Ol) (hS : S = offsT Sl)
    (h : pairOkB X H Ol Sl body (flatR c.chunks) d = true) : pairOk X H O S body c.code d = true :=
  pairOk_of_B hO hS (by rwa [flatR_eq] at h)

end

end LeanVM.Guest.CoreMode
