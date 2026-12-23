module

public import ProverAsm.Commit.X64.Keep.Post
public import ProverAsm.Commit.X64.Keep.JInst

/-!
# `commit_keeping`'s windows: the model's part of `J`

`keepX … pin i st done` is the caller's part of `J`'s model (`merkleModelX`'s `X`) at the blocks `pin` after `i`
windows: the builder `st` is `new`'s (`builder0`) with the blocks of `2^k` rows of the windows done so far absorbed
in some order, `k` the block log of `transform`'s calls (`keepLog`, `TransformArgs.blockLog` of `keepArgs`), and
`done` those blocks. The windows go from the last (`keepArgs`' first row `2^(N - b) · (w - 1)`, `w` the windows
left), so after `i` of `2^b` windows the blocks absorbed are the tasks from `2^(N - k - b) · (2^b - i)` on.

- `keepX_zero`: it holds of `new`'s builder, no block done.
- `keepX_finish`: after all `2^b` windows (`b` the pin's), `finish` returns `commitKeeping`'s tree, whose
  nodes are the committed word's (`commitKeeping_spec`).
-/

namespace ProverAsm.Commit.X64.Keep

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The block log of `transform`'s calls along the windows, `T` workers (`(keepArgs …).blockLog T`). -/
abbrev keepLog (T : Nat) (m0 : MachineData) : Nat :=
  chosenLog T (codeLogOf m0) (rwOf m0) (proveCommitLoc.rate m0)

/-- The codeword's blocks of `2^k` rows as `commitKeeping` absorbs them. -/
def keepRows (msg : List K) (m0 : MachineData) (k : Nat) : Nat → List (List UInt8) :=
  let logN := proveCommitLoc.logN m0
  let nLanes := msg.toArray.size >>> (logN - 6)
  let rw := ProverAsm.Model.Merkle.rowWordsOf nLanes
  commitRows (encodeBuf (ProverAsm.Model.Ntt.AdditiveNtt.standard (logN - 6 + proveCommitLoc.rate m0)) msg.toArray
    nLanes rw (logN - 6) (proveCommitLoc.rate m0)) rw k

/-- **What the windows absorbed** at the blocks `pin` after `i` windows, `T` workers, the batch width `lanes`: at
most `2^b` windows (`b` the pin's), and `st` `new`'s builder with the windows' blocks of `2^k` rows absorbed in some
order `order`, `done` those blocks: the windows go from the last, so after `i` windows the blocks from
`tw · (2^b - i)` on, `tw = 2^(N - k - b)` a window. -/
def keepX (T lanes : Nat) (m0 : MachineData) (msg : List K) (pin : JPins) : Nat → Builder → (Nat → Bool) → Prop :=
  fun i st done =>
    let N := codeLogOf m0
    let k := keepLog T m0
    i ≤ 2 ^ pin.b ∧ ∃ order : List Nat,
      order.Perm (List.range' (2 ^ (N - k - pin.b) * (2 ^ pin.b - i)) (2 ^ (N - k - pin.b) * i)) ∧
      st = Builder.absorbAll keccakF1600 k (keepRows msg m0 k) order (builder0 lanes m0) ∧
      ∀ g, done g = true ↔ g ∈ order

variable {T lanes : Nat} {m0 : MachineData} {msg : List K} {pin : JPins}

/-- **Before the windows** `new`'s builder, no block done. -/
theorem keepX_zero : keepX T lanes m0 msg pin 0 (builder0 lanes m0) (fun _ => false) :=
  ⟨Nat.zero_le _, [], by simp, rfl, by simp⟩

/-- The block log is at most the codeword's log. -/
theorem keepLog_le : keepLog T m0 ≤ codeLogOf m0 := by
  unfold keepLog chosenLog
  dsimp only
  split <;> omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}

/-- `new`'s builder is `commitKeeping`'s. -/
theorem builder0_eq (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    builder0 lanes m0 = Builder.new (2 ^ (proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0))
      (ProverAsm.Model.Merkle.rowWordsOf (msg.toArray.size >>> (proveCommitLoc.logN m0 - 6)))
      (msg.toArray.size >>> (proveCommitLoc.logN m0 - 6)) 64 lanes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlen, -⟩ := h
  have hnl : nLanesOf m0 = msg.toArray.size >>> (proveCommitLoc.logN m0 - 6) := by
    rw [nLanesOf, hlen, List.size_toArray, Nat.shiftRight_eq_div_pow]
  rw [builder0, hnl, codeLogOf]
  rfl

/-- **After all `2^b` windows `finish` returns the committed word's tree**: what the windows absorbed after `2^b`
windows, `b` the pin's (its window of as many words), gives a tree `finish` returns of `2^N` leaves, cut at
`cutOf N`, with the committed word's nodes from the cut up (`commitKeeping_spec`), the batch width in `1..512`. -/
theorem keepX_finish (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hl0 : 0 < lanes)
    (hl : lanes ≤ 512) (hbb : keepLog T m0 + pin.b ≤ codeLogOf m0)
    (hcut : cutFrom ≤ 2 ^ codeLogOf m0 → cutLevels ≤ keepLog T m0) :
    ∀ b st done, b ≤ 1 → winWords m0 b = winWords m0 pin.b → keepX T lanes m0 msg pin (2 ^ b) st done →
      ∃ t, st.finish = some t ∧ t.numLeaves = 2 ^ codeLogOf m0 ∧ t.cut = cutOf (codeLogOf m0) ∧
        ∀ j i, t.cut ≤ j → j ≤ codeLogOf m0 → i < 2 ^ (codeLogOf m0 - j) →
          t.node j i = treeNode (codeLogOf m0)
            (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) j i := by
  rintro b st done hb hw ⟨hi, order, hperm, hst, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlen, h6, hρ, h57, ⟨nL, hsize, hn1, hn64⟩, -⟩ := id h
  have hrw : 0 < rwOf m0 := by
    have hnl : nLanesOf m0 = nL := by rw [nLanesOf, hlen, hsize, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    simp only [rwOf, hnl, ProverAsm.Statement.Commit.X64.rowWordsOf]
    omega
  have hN : 2 ≤ codeLogOf m0 := by rw [codeLogOf]; omega
  -- the window's words are the pin's: `b` is the pin's
  have hbp : b = pin.b := by
    have e : 2 ^ (codeLogOf m0 - b) = 2 ^ (codeLogOf m0 - pin.b) :=
      Nat.eq_of_mul_eq_mul_right hrw (show 2 ^ (codeLogOf m0 - b) * rwOf m0 =
        2 ^ (codeLogOf m0 - pin.b) * rwOf m0 from hw)
    have e2 := Nat.pow_right_injective (le_refl 2) e
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hi
    omega
  subst hbp
  have hk := keepLog_le (T := T) (m0 := m0)
  have hperm' : order.Perm (List.range (2 ^ (codeLogOf m0 - keepLog T m0))) := by
    rw [Nat.sub_self, Nat.mul_zero, ← Nat.pow_add, show codeLogOf m0 - keepLog T m0 - pin.b + pin.b =
      codeLogOf m0 - keepLog T m0 by omega, ← List.range_eq_range'] at hperm
    exact hperm
  obtain ⟨t, ht, -, hc, hn, hnode⟩ := ProverAsm.Contract.Commit.Equiv.commitKeeping_spec msg
    (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) lanes (keepLog T m0) order nL hsize hn1 hn64 hl0 hl
    (by omega) hk hcut hperm'
  refine ⟨t, ?_, hn, hc, hnode⟩
  subst hst
  rw [← ht, builder0_eq h]
  simp only [commitKeeping, keepRows, initialFoldingFactor]
  rfl

end

#guard_axioms keepX_zero
#guard_axioms keepX_finish

end

end ProverAsm.Commit.X64.Keep
