module

public import ProverAsm.Commit.X64.Keep.Model
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Inv

/-!
# `commit_keeping`'s Merkle absorbs: the context

The Merkle sink's instance (`Ctx`) of `commit_keeping` at a start `m0`: `new`'s tree of `2^N` leaves (`N` the
codeword's log), cut at `new`'s cut, the blocks of `2^k` rows (`k` the block log of `transform`'s calls,
`keepLog`) of the codeword's rows (`keepRows`), hashed by `new`'s leaf hasher to the committed word's leaves
(`commitRows_leaf`).

- `keepLog_cut`: from `2^12` leaves on, the block log holds the cut's `4` levels: `transform`'s deep pass hands
  rows over itself there (`0 < deep_start < N`), in blocks of at least `2^8` rows.
- `exists_keepCtx`: the context, its fields the start's.
-/

namespace ProverAsm.Commit.X64.Keep

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle LeanVM.Parameters LeanVM.Semantics

@[expose] public section

section
variable [Host] {rt : Runtime} {S T lanes : Nat} {σ0 : RtState} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

omit [Host] in
/-- `2^k ≤ n` gives `k ≤ log2 n`. -/
theorem le_log2_of_pow_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n :=
  (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) h))).mpr h

omit [Host] in
/-- A cache budget of `2^17` words or more fits `2^11` rows of at most `64` words. -/
theorem planFit_ge {w r : Nat} (hw : 2 ^ 17 ≤ w) (hr0 : 0 < r) (hr : r ≤ 64) : 11 ≤ planFit w r := by
  refine le_log2_of_pow_le (Nat.le_trans ?_ (Nat.le_max_left _ _))
  exact (Nat.le_div_iff_mul_le hr0).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hr) (by omega))

omit [Host] in
/-- **From `2^12` layers' worth of rows the chosen block log is at least `4`**: the deep pass starts strictly
inside the `N` layers (`1 ≤ start < N`), so the block log is at least `min(fit(L2, r), N - par_log) ≥ 8`. -/
theorem chosenLog_ge {T N r ρ : Nat} (hN : 12 ≤ N) (hρ1 : 1 ≤ ρ) (hρ : ρ < N) (hr0 : 0 < r) (hr : r ≤ 64) :
    4 ≤ chosenLog T N r ρ := by
  have h17 := planFit_ge (le_refl _) hr0 hr
  have h18 := planFit_ge (w := 2 ^ 18) (by decide) hr0 hr
  have hpar : planParLog T N ≤ N - 8 := by
    unfold planParLog; simp only [hN, ↓reduceIte]; exact Nat.min_le_right _ _
  unfold chosenLog planDeepStart
  dsimp only
  generalize planFit (2 ^ 17) r = f17 at *
  generalize planFit (2 ^ 18) r = f18 at *
  generalize planParLog T N = pl at *
  have hdeep : 1 ≤ (if N - ρ ≤ f18 then f18 else f17) := by split <;> omega
  generalize (if N - ρ ≤ f18 then f18 else f17) = dp at *
  have hds1 : 0 < max (max (N - dp) pl) ρ := by omega
  have hds2 : max (max (N - dp) pl) ρ < N := by omega
  generalize max (max (N - dp) pl) ρ = ds at *
  simp only [hds1, hds2, and_self, ↓reduceIte]
  omega

omit [Host] in
/-- A larger cache budget fits as many rows or more. -/
theorem planFit_mono {w w' r : Nat} (hw : w ≤ w') : planFit w r ≤ planFit w' r := by
  unfold planFit
  have h0 : max (w / r) 2 ≠ 0 := by omega
  refine le_log2_of_pow_le ((Nat.log2_self_le h0).trans ?_)
  exact Nat.max_le.mpr ⟨(Nat.div_le_div_right hw).trans (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

omit [Host] in
/-- **When the plan rebuilds from the lanes the block log leaves a layer**: the deep pass starts strictly inside
the layers, past a layer, so a block of `2^k` rows fits a window of half the domain. -/
theorem chosenLog_lt {T N r ρ : Nat} (hρ1 : 1 ≤ ρ) (hr : RebuildsFromLanes T N r ρ) : chosenLog T N r ρ + 1 ≤ N := by
  have hm := planFit_mono (w := 2 ^ 17) (w' := 2 ^ 18) (r := r) (by decide)
  obtain ⟨h1, -, h3, h4⟩ := hr
  unfold chosenLog
  dsimp only at h1 h3 h4 ⊢
  unfold planDeepStart at h1 h3 h4 ⊢
  dsimp only at h1 h3 h4 ⊢
  generalize planFit (2 ^ 17) r = f17 at *
  generalize planFit (2 ^ 18) r = f18 at *
  generalize planParLog T N = pl at *
  have hdeep : f17 ≤ (if N - ρ ≤ f18 then f18 else f17) := by split <;> omega
  generalize (if N - ρ ≤ f18 then f18 else f17) = dp at *
  generalize hds : max (max (N - dp) pl) ρ = ds at *
  have hds1 : 0 < ds := by omega
  have hds2 : ds < N := by omega
  simp only [hds1, hds2, and_self, ↓reduceIte]
  omega

/-- **The block log and the by-halves flag within the codeword's log**: the flag `0`, or `1` when the plan
rebuilds from the lanes (`chosenLog_lt`). -/
theorem keepLog_add_b (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {b : Nat}
    (hb : b = 0 ∨ b = 1 ∧ RebuildsFromLanes T (codeLogOf m0) (rwOf m0) (proveCommitLoc.rate m0)) :
    keepLog T m0 + b ≤ codeLogOf m0 := by
  rcases hb with rfl | ⟨rfl, hr⟩
  · rw [Nat.add_zero]; exact keepLog_le
  · exact chosenLog_lt (plan_vals h).2.2.1 hr

/-- **From `2^12` leaves on, the block log holds the cut's levels** (`chosenLog_ge`). -/
theorem keepLog_cut (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    cutFrom ≤ 2 ^ codeLogOf m0 → cutLevels ≤ keepLog T m0 := by
  intro hc
  obtain ⟨hLρ, -, hρ1, hrw8, hrw64, -, -⟩ := plan_vals h
  have h6 : 6 < proveCommitLoc.logN m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlr : logRowsOf m0 = proveCommitLoc.logN m0 - 6 := rfl
  have h12 : 12 ≤ codeLogOf m0 := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    change 2 ^ 12 ≤ _ at hc
    omega
  exact chosenLog_ge h12 hρ1 (by omega) (by omega) hrw64

omit [Host] in
/-- **The Merkle sink's context of `commit_keeping`** at a start `m0` (`T` workers, the message `msg`, the batch
width `lanes`): `new`'s tree of `2^N` leaves and cut, the block log `keepLog`, the batch width, the committed
word, `new`'s leaf hasher, the codeword's blocks of rows. -/
structure KeepCtx [Kraken.Labels] (cx : Ctx) (T lanes : Nat) (m0 : MachineData) (msg : List K) : Prop where
  hh : cx.sh.h = codeLogOf m0
  hb : cx.sh.b = keepLog T m0
  hc : cx.sh.c = (builder0 lanes m0).cut
  hl : cx.sh.lanes = lanes
  hπ : cx.π = keccakF1600
  hword : cx.word = committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg
  hlh : cx.lh = (builder0 lanes m0).leaves
  hrows : cx.rows = keepRows msg m0 (keepLog T m0)

/-- **`commit_keeping`'s start has its Merkle sink's context** (`KeepCtx`), the batch width in `1..512`. -/
theorem exists_keepCtx (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hl0 : 0 < lanes)
    (hl : lanes ≤ 512) : ∃ cx : Ctx, KeepCtx cx T lanes m0 msg := by
  suffices hx : ∃ cx : Ctx, cx.sh.h = codeLogOf m0 ∧ cx.sh.b = keepLog T m0 ∧ cx.sh.c = (builder0 lanes m0).cut ∧
      cx.sh.lanes = lanes ∧ cx.π = keccakF1600 ∧
      cx.word = committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg ∧
      cx.lh = (builder0 lanes m0).leaves ∧ cx.rows = keepRows msg m0 (keepLog T m0) by
    obtain ⟨cx, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
    exact ⟨cx, h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨-, h57, -, -, -, -, -⟩ := plan_vals h
  obtain ⟨nL, hsize, -, hn64⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk := keepLog_le (T := T) (m0 := m0)
  have hcut := keepLog_cut h
  have hnl : msg.toArray.size >>> (proveCommitLoc.logN m0 - 6) = nL := by
    rw [List.size_toArray, hsize, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hsz : msg.toArray.size = nL * 2 ^ (proveCommitLoc.logN m0 - 6) := by rw [List.size_toArray, hsize]
  have hcb : (builder0 lanes m0).cut ≤ keepLog T m0 := by
    simp only [builder0, Builder.new]
    split
    · exact hcut (by assumption)
    · exact Nat.zero_le _
  have hc8 : (builder0 lanes m0).cut ≤ 8 := by
    simp only [builder0, Builder.new]
    split <;> decide
  have hlen : ∀ β, (keepRows msg m0 (keepLog T m0) β).length = 2 ^ keepLog T m0 := fun _ => by
    simp [keepRows, commitRows]
  have hleaf : ∀ β < 2 ^ (codeLogOf m0 - keepLog T m0), ∀ i < 2 ^ keepLog T m0,
      (builder0 lanes m0).leaves.hash keccakF1600 ((keepRows msg m0 (keepLog T m0) β).getD i []) =
        specNode keccakF1600 (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) 0
          (β * 2 ^ keepLog T m0 + i) := by
    intro β hβ i hi
    rw [builder0_eq h]
    unfold keepRows
    rw [hnl]
    exact commitRows_leaf keccakF1600 msg.toArray msg.toArray (proveCommitLoc.logN m0) (proveCommitLoc.rate m0)
      (keepLog T m0) nL hsz hn64 (fun _ => rfl) (by unfold codeLogOf at h57; omega) hk β hβ i hi
  have h62 : codeLogOf m0 ≤ 62 := by omega
  generalize keepLog T m0 = kb at hk hcb hlen hleaf ⊢
  exact ⟨⟨⟨codeLogOf m0, kb, (builder0 lanes m0).cut, lanes, hl0, hl, h62, hcb, hk, hc8⟩, keccakF1600,
    committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg, (builder0 lanes m0).leaves,
    keepRows msg m0 kb, hlen, hleaf⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

#guard_axioms keepLog_cut
#guard_axioms keepLog_add_b
#guard_axioms exists_keepCtx

end

end ProverAsm.Commit.X64.Keep
