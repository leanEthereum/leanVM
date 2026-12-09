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

`pairOk` reads the oracles `O`, `S`, `OT` and `ST` as bits (`PairCtx.ofH`'s `bitsT`), from the tries `offsT Ol`,
`offsT Sl`, `offsT OTl` and `offsT STl`: the kernel builds each trie and then walks it. `pairOkB` builds the same bits from the lists at once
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

/-- **`pairOk` with its oracles given by their lists `Ol`, `Sl`, `OTl` and `STl`**. -/
noncomputable def pairOkB (X : AlignCtx) (H : HCert) (Ol Sl OTl STl : List ℕ) (body : List Stmt)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  FK.keysOk Ol && FK.keysOk Sl && FK.keysOk OTl && FK.keysOk STl &&
    (⟨X, H.readT, FK.ofNatsR Ol, FK.ofNatsR Sl, FK.ofNatsR OTl, FK.ofNatsR STl, H.tv⟩ : PairCtx).seq fun P ↦
      alignPre P.X d && (pairRunK P body code d).isSome

theorem pairOk_of_B {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {Ol Sl OTl STl : List ℕ} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hO : O = offsT Ol)
    (hS : S = offsT Sl) (hOT : OT = offsT OTl) (hST : ST = offsT STl)
    (h : pairOkB X H Ol Sl OTl STl body code d = true) :
    pairOk X H O S OT ST body code d = true := by
  simp only [pairOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hkO, hkS⟩, hkOT⟩, hkST⟩, h⟩ := h
  rw [PairCtx.seq_eq] at h
  rw [pairOk, PairCtx.seq_eq, PairCtx.ofH, hO, hS, hOT, hST, bitsT_offsT hkO, bitsT_offsT hkS, bitsT_offsT hkOT,
    bitsT_offsT hkST]
  exact h

/-- `pairOk_of_B` of a compiled function's code, read from its chunks by the recursors (`Core.flatR`), where
`CompiledFunction.code` flattens them through `List.append`'s structural recursion at each instruction. -/
theorem pairOk_of_BC {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {Ol Sl OTl STl : List ℕ}
    {body : List Stmt} {c : CompiledFunction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hO : O = offsT Ol)
    (hS : S = offsT Sl) (hOT : OT = offsT OTl) (hST : ST = offsT STl)
    (h : pairOkB X H Ol Sl OTl STl body (flatR c.chunks) d = true) : pairOk X H O S OT ST body c.code d = true :=
  pairOk_of_B hO hS hOT hST (by rwa [flatR_eq] at h)

end

end LeanVM.Guest.CoreMode
