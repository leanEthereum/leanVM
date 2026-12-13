/-
  Guest.Functions.Tables.VerifyTables.Fresh

  `verify_tables`' first stream words: the four framework column values, the bytecode share and
  its first round's two coefficients, and the first round's challenge squeezed after them.
-/

module

public import Guest.Functions.Tables.VerifyTables.EvalsT
import Guest.Functions.FiatShamir.Templates
import Guest.Functions.Common.Run
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
public import Guest.Functions.Common.Sponge
public import Guest.Functions.Tables.Perms
import Mathlib.Tactic.IntervalCases

/-!
# The bus's first stream words

The framework decomposition reads, in block order, the memory block's two values (push side), the
final memory and bytecode counts (pull side), each `fs_next` into the rate; a permutation takes
the four. The bytecode's share `S` and its first round's `c0`, `c2` follow, and the round's
challenge is the squeeze after them (a grind of `ROUND2_GRIND_BITS = 0` is no nonce).
`vt_fresh`: from the pointer `fs0` naming `S0` (its state's cells `8 .. 12` loaded), the seven
words absorbed on `S0`, then one squeeze; the squeeze's output run is a run of its state, and its
address (`fs_ptr`) a pointer to it.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript
open Common

@[expose] public section

/-! ## Absorbing -/

theorem fs_absorbAll_append (s : Fs) (l1 l2 : List E) (t : ℕ) :
    s.absorbAll (l1 ++ l2) t = (s.absorbAll l1 t).absorbAll l2 t := by
  simp [Fs.absorbAll, List.foldl_append]

theorem vt_absorbAll_full {s : Fs} (h : s.pend.length = 4) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (⟨s.perm, []⟩ : Fs).absorbAll (x :: xs) t := by
  have h1 : s.pend.length = rateScalars := by rw [h]; rfl
  have h2 : ¬ ([] : List (E × ℕ)).length = rateScalars := by simp [rateScalars]
  have e : s.absorb x t = (⟨s.perm, []⟩ : Fs).absorb x t := by
    simp only [Fs.absorb, h1, h2, ↓reduceIte, List.nil_append]
  exact (Fs.absorbAll_cons s x xs t).trans ((congrArg (fun s' ↦ Fs.absorbAll s' xs t) e).trans
    (Fs.absorbAll_cons _ x xs t).symm)

/-- Absorbing four scalars on a full queue: one permutation, the four waiting. -/
theorem vt_absorb_four (s : Fs) (hs : s.pend.length = 4) (a b c d : E) (t : ℕ) :
    s.absorbAll [a, b, c, d] t = ⟨s.perm, [a, b, c, d].map (·, t)⟩ := by
  rw [vt_absorbAll_full hs, absorbAll_short _ _ _ (by simp)]
  rfl

/-- The padding run (`keccak_pad_run`), whose zeros `vtZ`, `vtZ + 1` the short messages read. -/
theorem vt_padRun {rd : Reader} {σ : Val} (h : VtH rd σ) : PadRunOk σ (vtZ - 1) := by
  obtain ⟨_, hp⟩ := h.sliceAt 1605 (padRunT (vtZ - 1)) (by decide +kernel)
  exact ((holds_padRunT _ _ _).mp hp).1

theorem length_vtCells (bs : List ℕ) : (vtCells bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [vtCells, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- The rate cells of words each packed by `fs_pack`: the words and their tags. -/
theorem vtCells_map {σ : Val} {t : ℕ} : ∀ {bs : List ℕ}, (∀ b ∈ bs, FsPackOk σ (.n b) (b + 1) t) →
    (vtCells bs).map σ = (bs.map fun b ↦ (σ (.n b), t)).flatMap fun p ↦ [p.1, word 0 p.2]
  | [], _ => rfl
  | b :: bs, h => by
    obtain ⟨h1, h2⟩ := h b (by simp)
    have ih := vtCells_map (bs := bs) fun b' hb ↦ h b' (by simp [hb])
    simp only [vtCells, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih, h1, h2]

/-- **The rate a permutation reads** of at most four words packed by `fs_pack`, the padding run's
zeros past them: the rate of the scalars waiting. -/
theorem vt_rate_words {σ : Val} {bs : List ℕ} (hl : bs.length ≤ 4) (h3 : bs.length ≠ 3) {z : ℕ}
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (hp : ∀ b ∈ bs, FsPackOk σ (.n b) (b + 1) dsObserve) :
    (rateIns bs.length (vtCells bs) z).map σ = rateOf (bs.map fun b ↦ (σ (.n b), dsObserve)) := by
  have e := rateIns_words (ps := bs.map fun b ↦ (σ (.n b), dsObserve)) (by simpa using hl)
    (by simpa using h3) (rate := vtCells bs) hz hz1 (by
      rw [List.length_map, List.take_of_length_le (by rw [length_vtCells])]
      exact vtCells_map hp)
  simpa only [List.length_map] using e

/-- **The rate a permutation reads** of three words packed by `fs_pack`: the third one's cells
copied into the tail run `t` (`tail3T`), zeros past them. -/
theorem vt_rate_words_three {σ : Val} {bs : List ℕ} (hl : bs.length = 3) {t : ℕ}
    (ht : Tail3Ok σ ((vtCells bs).getD 4 default) ((vtCells bs).getD 5 default) t)
    (hp : ∀ b ∈ bs, FsPackOk σ (.n b) (b + 1) dsObserve) :
    (rateIns 3 (vtCells bs) t).map σ = rateOf (bs.map fun b ↦ (σ (.n b), dsObserve)) :=
  rateIns_words_three (by simpa using hl) ht (by
    rw [List.take_of_length_le (by rw [length_vtCells, hl])]
    simpa [hl] using vtCells_map hp)

/-! ## The first words -/

/-- The seven words, in their stream order: the memory's two values, the final memory and bytecode
counts, the bytecode share, its first round's `c0` and `c2`. -/
def vtFreshWords (σ : Val) : List E :=
  [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")),
    σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4")),
    σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")),
    σ (.n (val% «verify_tables» "x@7"))]

/-- The carried sponge after them, from the state `S0`. -/
def vtFreshFs (S0 : KeccakState) (σ : Val) : Fs :=
  (⟨S0, []⟩ : Fs).absorbAll (vtFreshWords σ) dsObserve

/-- **The bus's first stream words** and the bytecode sumcheck's first challenge, from the
pointer `fs0` naming `S0`: the second permutation's output run is a run of the state after the
squeeze, its address `fs_ptr` a pointer to it; the copies of the share and the first round's
coefficients the round reads. -/
theorem vt_fresh {rd : Reader} {σ : Val} (h : VtH rd σ) {S0 : KeccakState}
    (ht : PtrOf rd (σ (.n (val% «verify_tables» "sp@1"))) S0) :
    ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1"))) (vtFreshWords σ) ∧
      σ (.n (val% «verify_tables» "nxt[0]@2")) = (vtFreshFs S0 σ).squeeze.1 ∧
      StateAt rd (σ (.n (val% «verify_tables» "s35.u1.s0#4"))) (vtFreshFs S0 σ).squeeze.2.state ∧
      σ (.n (val% «verify_tables» "bc_msg[0]")) = σ (.n (val% «verify_tables» "x@5")) ∧
      σ (.n (val% «verify_tables» "bc_msg[1]")) = σ (.n (val% «verify_tables» "x@6")) ∧
      σ (.n (val% «verify_tables» "bc_msg[2]")) = σ (.n (val% «verify_tables» "x@7")) := by
  obtain ⟨_, f0⟩ := h.sliceAt 777 (fsNextT (.n (val% «verify_tables» "cursor@1")) 0 (val% «verify_tables» "x@1")) (by decide +kernel)
  obtain ⟨_, f1⟩ := h.sliceAt 782 (fsNextT (.n (val% «verify_tables» "cursor@1")) 1 (val% «verify_tables» "x@2")) (by decide +kernel)
  obtain ⟨_, f2⟩ := h.sliceAt 1160 (fsNextT (.n (val% «verify_tables» "cursor@1")) 2 (val% «verify_tables» "x@3")) (by decide +kernel)
  obtain ⟨_, f3⟩ := h.sliceAt 1175 (fsNextT (.n (val% «verify_tables» "cursor@1")) 3 (val% «verify_tables» "x@4")) (by decide +kernel)
  obtain ⟨_, f4⟩ := h.sliceAt 1611 (fsNextT (.n (val% «verify_tables» "cursor@1")) 4 (val% «verify_tables» "x@5")) (by decide +kernel)
  obtain ⟨_, f5⟩ := h.sliceAt 1615 (fsNextT (.n (val% «verify_tables» "cursor@1")) 5 (val% «verify_tables» "x@6")) (by decide +kernel)
  obtain ⟨_, f6⟩ := h.sliceAt 1619 (fsNextT (.n (val% «verify_tables» "cursor@1")) 6 (val% «verify_tables» "x@7")) (by decide +kernel)
  rw [holds_fsNextT] at f0 f1 f2 f3 f4 f5 f6
  obtain ⟨⟨l0, p0⟩, -⟩ := f0
  obtain ⟨⟨l1, p1⟩, -⟩ := f1
  obtain ⟨⟨l2, p2⟩, -⟩ := f2
  obtain ⟨⟨l3, p3⟩, -⟩ := f3
  obtain ⟨⟨l4, p4⟩, -⟩ := f4
  obtain ⟨⟨l5, p5⟩, -⟩ := f5
  obtain ⟨⟨l6, p6⟩, -⟩ := f6
  have d5 := h.atomAt 1614 (.copy (.n (val% «verify_tables» "bc_msg[0]")) (.n (val% «verify_tables» "x@5"))) (by decide +kernel)
  have d6 := h.atomAt 1618 (.copy (.n (val% «verify_tables» "bc_msg[1]")) (.n (val% «verify_tables» "x@6"))) (by decide +kernel)
  have d7 := h.atomAt 1622 (.copy (.n (val% «verify_tables» "bc_msg[2]")) (.n (val% «verify_tables» "x@7"))) (by decide +kernel)
  simp only [Atom.Holds] at d5 d6 d7
  have hz := vt_padRun h
  -- the first permutation, from the pointer's five loads
  obtain ⟨_, hl⟩ := h.sliceAt 1600 (stLoadT (.n (val% «verify_tables» "sp@1")) (val% «verify_tables» "s29.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0")) (by decide +kernel)
  rw [holds_stLoadT] at hl
  have r1 := vt_rate_words (bs := [val% «verify_tables» "x@1", val% «verify_tables» "x@2", val% «verify_tables» "x@3", val% «verify_tables» "x@4"]) (by simp) (by simp) hz (by decide) fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨_, ht3⟩ := h.sliceAt 1623 (tail3T (.n (val% «verify_tables» "rate[4]@2")) (.n (val% «verify_tables» "rate[5]@2")) (val% «verify_tables» "s31.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s4.t.s0#0")) (by decide +kernel)
  rw [holds_tail3T] at ht3
  have r2 := vt_rate_words_three (bs := [val% «verify_tables» "x@5", val% «verify_tables» "x@6", val% «verify_tables» "x@7"]) (by simp) ht3.1 fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  have k1 := perm_ptr (o := val% «verify_tables» "nxt[0]@1") (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r1 ht hl.1 (h.sliceAt 1610 _ (by decide +kernel))
  have k2 := perm_next (o := val% «verify_tables» "nxt[0]@2") (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r2 k1 (h.sliceAt 1627 _ (by decide +kernel))
  have ha := h.atomAt 1635 (.frameAddr (.n (val% «verify_tables» "s35.u1.s0#4")) (vRun (val% «verify_tables» "nxt[0]@2") 13)) (by decide +kernel)
  have hF : vtFreshFs S0 σ = ⟨(⟨S0, [val% «verify_tables» "x@1", val% «verify_tables» "x@2", val% «verify_tables» "x@3", val% «verify_tables» "x@4"].map fun b ↦ (σ (.n b), dsObserve)⟩ : Fs).perm,
      [val% «verify_tables» "x@5", val% «verify_tables» "x@6", val% «verify_tables» "x@7"].map fun b ↦ (σ (.n b), dsObserve)⟩ := by
    rw [vtFreshFs, show vtFreshWords σ = [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")),
        σ (.n (val% «verify_tables» "x@4"))] ++ [σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7"))] from rfl,
      fs_absorbAll_append, absorbAll_short ⟨S0, []⟩ _ _ (by simp), vt_absorbAll_full (by simp),
      absorbAll_short _ _ _ (by simp)]
    rfl
  refine ⟨fun k hk => ?_, by rw [hF]; exact runOf_cell0 k2, by rw [hF]; exact addrT_stateAt (by simp) ha k2,
    d5, d6, d7⟩
  simp only [vtFreshWords, List.length_cons, List.length_nil] at hk
  interval_cases k
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6

end
end LeanVM.Guest.Functions.Tables
