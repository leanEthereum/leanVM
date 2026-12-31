/-
  LeanVM.Guest.B1.Merkle.CapRef

  `verify_merkle_cap`'s reference function, at every cap depth, and its meaning.
-/

module

public import LeanVM.Guest.Ref.Verified
public import LeanVM.Guest.B1.Merkle.Meaning
import LeanVM.Guest.Ref.Keccak
import LeanVM.Core.Vc
import Mathlib.Tactic.Ring

/-!
# `verify_merkle_cap`, from its source

`capRef depth` is `verify_merkle_cap(cap, flags, depth)` of `LeanVM/Guest/Program/` read line
by line (`LeanVM.Guest.Ref.Lang`): the `Const` depth a Lean argument, each `unroll` an `unroll`,
each `if const` an `if`, the frame run `runs` and the flags read the names of `CapName`. The
size of `runs` (the `StackBuf` chosen per depth) is not read: a cell is a name, and a run's size
constrains nothing.
`hash2_iff_tops`: a `Cmd.hash2` holds exactly when its four read cells have zero top limbs and
its outputs are their digest. `capRef_sem` is its meaning at every depth, bundled as `capVerified`; `B1/Merkle/CapLinks.lean`
ties the deployed specializations to it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref

@[expose] public section

/-- The names of `verify_merkle_cap`. -/
inductive CapName where
  | cap
  | flags
  /-- Cell `i` of the frame run `runs`. -/
  | runs (i : ℕ)
  /-- The flag read at `node`. -/
  | flag (node : ℕ)
  /-- `root_i`, read at depth zero. -/
  | root (i : ℕ)
  deriving DecidableEq

instance : Coded CapName where
  code
    | .cap => 0
    | .flags => 1
    | .runs i => 3 * i + 2
    | .flag node => 3 * node + 3
    | .root i => 3 * i + 4

/-- `verify_merkle_cap(cap, flags, depth)`. -/
def capRef (depth : ℕ) : Func CapName :=
  let nLeaves := 2 ^ depth
  let cap : Tm CapName := .v .cap
  let flags : Tm CapName := .v .flags
  let runs (i : ℕ) : Tm CapName := .v (.runs i)
  let keccak (l r out : ℕ) : Cmd CapName :=
    .hash2 (runs l) (runs (l + 1)) (runs r) (runs (r + 1)) (runs out) (runs (out + 1))
  { params := [.cap, .flags]
    body :=
      if depth ≠ 0 then
        (unroll 1 (2 * nLeaves) fun node ↦
          let at_ := 2 * (node - 1)
          [.load (runs at_) cap (2 * node), .load (runs (at_ + 1)) cap (2 * node + 1)]) ++
        unroll 1 nLeaves fun node ↦
          let left := 2 * (2 * node - 1)
          let right := left + 2
          let at_ := 2 * (node - 1)
          if node = 1 then [keccak left right at_]
          else
            [.load (.v (.flag node)) flags node,
              .ifNz (.v (.flag node))
                [.load (.const (word 0 0)) flags (2 * node),
                  .load (.const (word 0 0)) flags (2 * node + 1)]
                [keccak left right at_]]
      else [.load (.v (.root 0)) cap 2, .load (.v (.root 1)) cap 3]
    rets := if depth ≠ 0 then [runs 0, runs 1] else [.v (.root 0), .v (.root 1)] }

/-- A `Cmd.hash2` reads four cells with zero top limbs (`KECCAK` rejects others). -/
theorem hash2_tops {l0 l1 r0 r1 o0 o1 : E}
    (h : KeccakWords (hash2Ins l0 l1 r0 r1) [o0, o1] hash2Flags) :
    l0.limb 2 = 0 ∧ l1.limb 2 = 0 ∧ r0.limb 2 = 0 ∧ r1.limb 2 = 0 := by
  have ht := ((keccakHolds_cells (odd := false) rfl).mp h.2.2).1.1
  exact ⟨by simpa [cellsOf, hash2Ins, hash2Msgs] using ht 0, by simpa [cellsOf, hash2Ins, hash2Msgs] using ht 1,
    by simpa [cellsOf, hash2Ins, hash2Msgs] using ht 2, by simpa [cellsOf, hash2Ins, hash2Msgs] using ht 3⟩

/-- **`Cmd.hash2` is the pair's hash on cells with zero top limbs** (`Ref.hash2_iff`). -/
theorem hash2_iff_tops {l0 l1 r0 r1 o0 o1 : E} :
    KeccakWords (hash2Ins l0 l1 r0 r1) [o0, o1] hash2Flags ↔
      (l0.limb 2 = 0 ∧ l1.limb 2 = 0 ∧ r0.limb 2 = 0 ∧ r1.limb 2 = 0) ∧ HashesPair l0 l1 r0 r1 o0 o1 :=
  ⟨fun h ↦ ⟨hash2_tops h, Ref.hash2_pair h⟩, fun ⟨⟨h0, h1, h2, h3⟩, h⟩ ↦ (Ref.hash2_iff h0 h1 h2 h3).mpr h⟩

/-- Four consecutive cells' top limbs, one by one. -/
theorem tops4_iff (c : ℕ → E) (k : ℕ) :
    (∀ j < 4, (c (4 * k + j)).limb 2 = 0) ↔
      (c (4 * k)).limb 2 = 0 ∧ (c (4 * k + 1)).limb 2 = 0 ∧ (c (4 * k + 2)).limb 2 = 0 ∧
        (c (4 * k + 3)).limb 2 = 0 :=
  ⟨fun h ↦ ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩,
    fun ⟨h0, h1, h2, h3⟩ j hj ↦
      match j, hj with
      | 0, _ => h0
      | 1, _ => h1
      | 2, _ => h2
      | 3, _ => h3⟩

/-- A node `k`'s hash, in the reference's indices (its children's cells from `2 (2k - 1) + 2`, its
own from `2 (k - 1) + 2`) and in the meaning's (`4k`, `2k`). -/
theorem capHash_shift (c : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    ((c (2 * (2 * k - 1) + 2)).limb 2 = 0 ∧ (c (2 * (2 * k - 1) + 1 + 2)).limb 2 = 0 ∧
        (c (2 * (2 * k - 1) + 2 + 2)).limb 2 = 0 ∧ (c (2 * (2 * k - 1) + 2 + 1 + 2)).limb 2 = 0) ∧
      HashesPair (c (2 * (2 * k - 1) + 2)) (c (2 * (2 * k - 1) + 1 + 2)) (c (2 * (2 * k - 1) + 2 + 2))
        (c (2 * (2 * k - 1) + 2 + 1 + 2)) (c (2 * (k - 1) + 2)) (c (2 * (k - 1) + 1 + 2)) ↔
    (∀ j < 4, (c (4 * k + j)).limb 2 = 0) ∧
      HashesPair (c (4 * k)) (c (4 * k + 1)) (c (4 * k + 2)) (c (4 * k + 3)) (c (2 * k)) (c (2 * k + 1)) := by
  rw [tops4_iff, show 2 * (2 * k - 1) + 2 + 1 + 2 = 4 * k + 3 by omega,
    show 2 * (2 * k - 1) + 2 + 2 = 4 * k + 2 by omega, show 2 * (2 * k - 1) + 1 + 2 = 4 * k + 1 by omega,
    show 2 * (2 * k - 1) + 2 = 4 * k by omega, show 2 * (k - 1) + 1 + 2 = 2 * k + 1 by omega,
    show 2 * (k - 1) + 2 = 2 * k by omega]

/-- The names' words, from the cap's cells and the flags. -/
def capVal (cap flags : E) (cell fl : ℕ → E) : CapName → E
  | .cap => cap
  | .flags => flags
  | .runs i | .root i => cell (i + 2)
  | .flag k => fl k

/-- **`verify_merkle_cap`'s reference function is its meaning**, at every depth. -/
theorem capRef_sem (D : ℕ) (rd : Reader) (args rets : List E) :
    (capRef D).Sem rd args rets ↔ MeaningVerifyMerkleCap D rd args rets := by
  have h4 : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    show MeaningVerifyMerkleCap D rd [ρ .cap, ρ .flags] _
    rw [MeaningVerifyMerkleCap]
    by_cases hD : D = 0
    · subst hD
      obtain ⟨h2, h3, -⟩ := hb
      refine ⟨fun k ↦ ρ (.root (k - 2)), fun _ ↦ 0, fun k _ hk ↦ ?_, fun k _ hk ↦ by omega,
        fun k _ hk ↦ by omega, fun k _ hk ↦ by omega, rfl⟩
      obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
      exacts [h2, h3]
    · simp only [capRef, ne_eq, hD, not_false_eq_true, ↓reduceIte, ref_norm, hash2_iff_tops, and_true] at hb
      obtain ⟨hA, hB⟩ := hb
      refine ⟨fun k ↦ ρ (.runs (k - 2)), fun k ↦ ρ (.flag k), fun k h2 hk ↦ ?_, fun k h2 hk ↦ ?_,
        fun k h1 hk hf ↦ ?_, fun k h2 hk hf ↦ ?_, by simp [capRef, hD, Tm.eval]⟩
      · obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2 * n ∨ k = 2 * n + 1 := ⟨k / 2, by omega⟩
        · have := (hA n (by omega) (by omega)).1
          rwa [show 2 * (n - 1) = 2 * n - 2 by omega] at this
        · have := (hA n (by omega) (by omega)).2
          rwa [show 2 * (n - 1) + 1 = 2 * n + 1 - 2 by omega] at this
      · have := hB k (by omega) hk
        rw [ite_neg' (by omega)] at this
        exact ⟨this.1, this.2.1⟩
      · have := hB k h1 hk
        by_cases e : k = 1
        · rw [ite_pos' e] at this
          exact (capHash_shift (fun i ↦ ρ (.runs (i - 2))) h1).mp this
        · rw [ite_neg' e] at this
          exact (capHash_shift (fun i ↦ ρ (.runs (i - 2))) h1).mp (this.2.2.2 (hf.resolve_left e))
      · have := hB k (by omega) hk
        rw [ite_neg' (by omega), word_zero] at this
        exact this.2.2.1 hf
  · intro hm
    obtain ⟨cap, flags, rfl⟩ : ∃ cap flags, args = [cap, flags] := by
      match args, hm with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [MeaningVerifyMerkleCap] at hm
    obtain ⟨cell, fl, hcell, hfl, hhash, hpin, rfl⟩ := hm
    by_cases hD : D = 0
    · subst hD
      exact ⟨capVal cap flags cell fl, rfl,
        ⟨hcell 2 le_rfl (by norm_num), hcell 3 (by norm_num) (by norm_num), trivial⟩, rfl⟩
    · refine ⟨capVal cap flags cell fl, rfl, ?_, by simp [capRef, hD, Tm.eval, capVal]⟩
      simp only [capRef, ne_eq, hD, not_false_eq_true, ↓reduceIte, ref_norm, hash2_iff_tops, and_true,
        capVal]
      refine ⟨fun n h1 h2 ↦ ⟨?_, ?_⟩, fun n h1 h2 ↦ ?_⟩
      · rw [show 2 * (n - 1) + 2 = 2 * n by omega]
        exact hcell _ (by omega) (by omega)
      · rw [show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega]
        exact hcell _ (by omega) (by omega)
      · by_cases e : n = 1
        · rw [ite_pos' e]
          exact (capHash_shift cell h1).mpr (hhash n h1 h2 (.inl e))
        · rw [ite_neg' e]
          refine ⟨(hfl n (by omega) h2).1, (hfl n (by omega) h2).2, fun h0 ↦ ?_, fun hne ↦ ?_⟩
          · simpa only [word_zero] using hpin n (by omega) h2 h0
          · exact (capHash_shift cell h1).mpr (hhash n h1 h2 (.inr hne))

/-- `verify_merkle_cap`, verified at every cap depth. -/
def capVerified : Verified ℕ CapName := ⟨capRef, MeaningVerifyMerkleCap, capRef_sem⟩

end
end LeanVM.Guest.B1
