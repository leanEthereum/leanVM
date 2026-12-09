/-
  LeanVM.Guest.B1.Merkle.CapRef

  `verify_merkle_cap`'s reference function, at every cap depth, and its meaning.
-/

module

public import LeanVM.Guest.Ref.Verified
public import LeanVM.Guest.B1.Merkle.Meaning
import Mathlib.Tactic.Ring
import LeanVM.Guest.Ref.Keccak

/-!
# `verify_merkle_cap`, from its source

`capRef depth` is `verify_merkle_cap(cap, flags, depth)` of `guests/lean_ethereum.py` read line
by line (`LeanVM.Guest.Ref.Lang`): the `Const` depth a Lean argument, each `unroll` an `unroll`,
each `if const` an `if`, the frame run `runs` and the flags read the names of `CapName`. The
size of `runs` (the `StackBuf` chosen per depth) is not read: a cell is a name, and a run's size
constrains nothing.
`capRef_sem` is its relation at every depth (`MeaningVerifyMerkleCapR`), bundled as `capVerified`; `B1/Merkle/CapLinks.lean`
ties the deployed specializations to it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref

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

/-- The names' words, from the cap's cells and the flags. -/
def capVal (cap flags : E) (cell fl : ℕ → E) : CapName → E
  | .cap => cap
  | .flags => flags
  | .runs i | .root i => cell (i + 2)
  | .flag k => fl k

/-- A hash's cells renamed by equal indices. -/
private theorem hashesPairR_idx {rd : Reader} (F : ℕ → E) {a b c d e f a' b' c' d' e' f' : ℕ}
    (h : HashesPairR rd (F a) (F b) (F c) (F d) (F e) (F f)) (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') (h5 : e = e') (h6 : f = f') :
    HashesPairR rd (F a') (F b') (F c') (F d') (F e') (F f') := by
  subst h1 h2 h3 h4 h5 h6; exact h

/-- **`verify_merkle_cap`'s reference function is its relation**, at every depth. -/
theorem capRef_sem (D : ℕ) (rd : Reader) (args rets : List E) :
    (capRef D).Sem rd args rets ↔ MeaningVerifyMerkleCapR D rd args rets := by
  have h4 : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    show MeaningVerifyMerkleCapR D rd [ρ .cap, ρ .flags] _
    rw [MeaningVerifyMerkleCapR, MeaningCapWith]
    by_cases hD : D = 0
    · subst hD
      obtain ⟨h2, h3, -⟩ := hb
      refine ⟨fun k ↦ ρ (.root (k - 2)), fun _ ↦ 0, fun k _ hk ↦ ?_, fun k _ hk ↦ by omega,
        fun k _ hk ↦ by omega, fun k _ hk ↦ by omega, rfl⟩
      obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
      exacts [h2, h3]
    · simp only [capRef, ne_eq, hD, not_false_eq_true, ↓reduceIte, ref_norm, and_true] at hb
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
          exact hashesPairR_idx (fun i ↦ ρ (.runs i)) this (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
        · rw [ite_neg' e] at this
          exact hashesPairR_idx (fun i ↦ ρ (.runs i)) (this.2.2.2 (hf.resolve_left e)) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      · have := hB k (by omega) hk
        rw [ite_neg' (by omega), word_zero] at this
        exact this.2.2.1 hf
  · intro hm
    obtain ⟨cap, flags, rfl⟩ : ∃ cap flags, args = [cap, flags] := by
      match args, hm with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [MeaningVerifyMerkleCapR, MeaningCapWith] at hm
    obtain ⟨cell, fl, hcell, hfl, hhash, hpin, rfl⟩ := hm
    by_cases hD : D = 0
    · subst hD
      exact ⟨capVal cap flags cell fl, rfl,
        ⟨hcell 2 le_rfl (by norm_num), hcell 3 (by norm_num) (by norm_num), trivial⟩, rfl⟩
    · refine ⟨capVal cap flags cell fl, rfl, ?_, by simp [capRef, hD, Tm.eval, capVal]⟩
      simp only [capRef, ne_eq, hD, not_false_eq_true, ↓reduceIte, ref_norm, and_true,
        capVal]
      refine ⟨fun n h1 h2 ↦ ⟨?_, ?_⟩, fun n h1 h2 ↦ ?_⟩
      · rw [show 2 * (n - 1) + 2 = 2 * n by omega]
        exact hcell _ (by omega) (by omega)
      · rw [show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega]
        exact hcell _ (by omega) (by omega)
      · by_cases e : n = 1
        · rw [ite_pos' e]
          exact hashesPairR_idx cell (hhash n h1 h2 (.inl e)) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · rw [ite_neg' e]
          refine ⟨(hfl n (by omega) h2).1, (hfl n (by omega) h2).2, fun h0 ↦ ?_, fun hne ↦ ?_⟩
          · simpa only [word_zero] using hpin n (by omega) h2 h0
          · exact hashesPairR_idx cell (hhash n h1 h2 (.inr hne)) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)

/-- `verify_merkle_cap`, verified at every cap depth. -/
def capVerified : Verified ℕ CapName := ⟨capRef, MeaningVerifyMerkleCapR, capRef_sem⟩

/-- **A table reader's relation is the meaning**: its `KECCAK`s hash. -/
theorem MeaningVerifyMerkleCapR.sound {D : ℕ} {rd : Reader} (hf : rd.free = false) {args rets : List E}
    (h : MeaningVerifyMerkleCapR D rd args rets) : MeaningVerifyMerkleCap D rd args rets :=
  MeaningCapWith.mono (fun _ _ _ _ _ _ ↦ hash2_pair hf) h

/-- **The meaning is a free reader's relation**: its `KECCAK`s hold of any words. -/
theorem MeaningVerifyMerkleCap.toR {D : ℕ} {rd : Reader} (hf : rd.free = true) {args rets : List E}
    (h : MeaningVerifyMerkleCap D rd args rets) : MeaningVerifyMerkleCapR D rd args rets :=
  MeaningCapWith.mono (fun _ _ _ _ _ _ _ ↦ ⟨0, by simp [hash2Msgs], by simp, Or.inl hf⟩) h

end
end LeanVM.Guest.B1
