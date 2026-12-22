module

public import ProverAsm.Bus.X64.Balance.Decompose.Nib
public import ProverAsm.Bus.X64.Balance.Decompose.Blocks0

/-!
# `prove_balance`'s blocks loop: the inputs it reads at a block

The blocks loop reads a side's block (40 bytes, `BlocksAt`) and its owner entry `owners[s][b]` (`OwnersAt`), both
inputs. `BalancePre` gives them in every memory that keeps the inputs, so their bytes are inputs (`inputs_words`):
data memory now, not wrapping, apart from the frame and the result, not outer memory (`input_region`).

`owners_vec`: `owners[s]`' buffer is the same in every such memory (its address is an input word), its entries
`OptPairAt` there.

`fresh_bk`: a cut of the blocks loop whose new regions (from 7) are read-only and each such a range, or
`.LCPI332_6`, has them `Fresh2`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open LeanVM.Protocol.Verifier

@[expose] public section

/-- `cBk0 s`'s regions: `c0`'s, `.LCPI332_6` (ghost 140), the block (85), the owner entry's tag (90). -/
theorem cBk0_regions (s : Nat) (g : Nat → BitVec 64) : (cBk0 s).regions g =
    [(g 17, fsz + 72), (g 5, 120), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8), (g 22, 8), (g 140, 16),
      (g 85, 40), (g 90, 8)] := rfl

theorem cBk0_ro (s : Nat) : (cBk0 s).ro = c0.ro ++ [7, 8, 9] := rfl
theorem cBk0_born (s : Nat) : (cBk0 s).born = [] := rfl

/-- A `usize` at `x + o`, as bytes at `x + (o + i)`. -/
theorem usize_bytes {d : DataMem} {x : BitVec 64} {o v : Nat} (h : UsizeAt d (x + BitVec.ofNat 64 o) v) :
    ∀ i < 8, d.get? (x + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := fun i hi => by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact bytes_of_usizeAt h i hi

/-- An `Option<(usize, usize)>`'s tag is a `usize`. -/
theorem OptPairAt.tag {d : DataMem} {x : BitVec 64} {o : Option (Nat × Nat)} (h : OptPairAt d x o) :
    ∃ v, UsizeAt d x v := by
  cases o with
  | none => exact ⟨0, h⟩
  | some q => exact ⟨1, h.1⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **`n` words from `x` that every memory agreeing on the inputs holds `usize`s at** are inputs. -/
theorem inputs_words {x : BitVec 64} {n : Nat}
    (hU : ∀ j < n, ∀ d : DataMem, (∀ p, a.inputs p → d.get? p = m0.dmem.get? p) →
      ∃ v, UsizeAt d (x + BitVec.ofNat 64 (8 * j)) v) {i : Nat} (hi : i < 8 * n) :
    a.inputs (x + BitVec.ofNat 64 i) := by
  have e := off_off x (8 * (i / 8)) (i % 8)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at e
  rw [← e]
  exact inputs_of_usize (m0 := m0) (fun d hd => hU (i / 8) (by omega) d hd) (by omega)

/-- **Side `s`'s blocks** in every memory that keeps the inputs. -/
theorem side_blocks (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) {d : DataMem}
    (hd : InputsKept a m0 d) : BlocksAt d (sideBlocks m0 s).1 (sideBlks a s) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcl, -⟩ := h
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact (hcl d hd).1
  · exact (hcl d hd).2.2.1
  · exact (hcl d hd).2.2.2.2.1

/-- **A block's 40 bytes are inputs.** -/
theorem block_inputs (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) {b : Nat}
    (hb : b < (sideBlks a s).length) {i : Nat} (hi : i < 40) :
    a.inputs (off (sideBlocks m0 s).1 (40 * b) + BitVec.ofNat 64 i) := by
  refine inputs_words (m0 := m0) (n := 5) (fun j hj d hd => ?_) (by omega)
  obtain ⟨⟨p, ⟨cap, h0, h8, h16, -⟩, -⟩, h24, h32⟩ := (side_blocks h hs hd).2 b hb
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact ⟨cap, by simpa using h0⟩
  · exact ⟨_, h8⟩
  · exact ⟨_, h16⟩
  · exact ⟨_, h24⟩
  · exact ⟨_, h32⟩

/-- **A block of side `s` does not wrap.** -/
theorem block_nowrap (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) {b : Nat}
    (hb : b < (sideBlks a s).length) : NoWrap (off (sideBlocks m0 s).1 (40 * b)) 40 := by
  have hnw := (side_blocks h hs (fun _ _ => rfl)).1
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  have : 40 * b + 40 ≤ 40 * (sideBlks a s).length := by omega
  omega

/-- **`owners[s]`** in every memory that keeps the inputs, at one buffer. -/
theorem owners_vec (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) :
    ∃ p, ∀ d, InputsKept a m0 d → VecAt d (off (ownersAt m0) (24 * s)) p (sideOwners a s).length ∧
      ∀ b (hb : b < (sideOwners a s).length), OptPairAt d (off p (24 * b)) (sideOwners a s)[b] := by
  have hcl := h.2.2.2.2.2.2.2.2.1
  have hv : ∀ d, InputsKept a m0 d → ∃ p, VecAt d (off (ownersAt m0) (24 * s)) p (sideOwners a s).length ∧
      ∀ b (hb : b < (sideOwners a s).length), OptPairAt d (off p (24 * b)) (sideOwners a s)[b] :=
    fun d hd => (hcl d hd).2.2.2.2.2.2.2.2.2.2.1.2.2 s hs
  obtain ⟨p, hp0, -⟩ := hv m0.dmem fun _ _ => rfl
  refine ⟨p, fun d hd => ?_⟩
  obtain ⟨q, hq, he⟩ := hv d hd
  suffices hpq : q = p by subst hpq; exact ⟨hq, he⟩
  obtain ⟨-, -, h8, -⟩ := id hq
  obtain ⟨-, -, h8', -⟩ := hp0
  have hin : ∀ i < 8, d.get? (off (off (ownersAt m0) (24 * s)) 8 + BitVec.ofNat 64 i) =
      m0.dmem.get? (off (off (ownersAt m0) (24 * s)) 8 + BitVec.ofNat 64 i) := fun i hi => by
    refine hd _ ?_
    have e : off (off (ownersAt m0) (24 * s)) 8 + BitVec.ofNat 64 i = ownersAt m0 + BitVec.ofNat 64 (24 * s + 8 + i) := by
      simp only [off, off_off]
    rw [e]
    exact owners_inputs h (by omega)
  have w1 := word_of_usizeAt h8
  have w2 := word_of_usizeAt (UsizeAt.of_eq h8' hin)
  rw [w1] at w2
  have := congrArg BitVec.toNat w2
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)] at this
  exact BitVec.eq_of_toNat_eq this

end

end

end ProverAsm.Bus.X64.Balance.Decompose
