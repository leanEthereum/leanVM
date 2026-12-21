/-
  LeanVM.Guest.B1.Tables.Vt.Fresh

  `verify_tables`' first stream words: the five framework column values, the bytecode share and
  its first round's two coefficients, and the first round's challenge squeezed after them.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Common.Sponge
public import LeanVM.Guest.B1.Tables.Perms
import Mathlib.Tactic.IntervalCases

/-!
# The bus's first stream words

The framework decomposition reads, in block order, the memory block's three values (push side),
the final memory and bytecode counts (pull side), each `fs_next` into the rate; a permutation takes
the first four. The bytecode's share `S` and its first round's `c0`, `c2` follow, and the round's
challenge is the squeeze after the last four (`challenge_from_state`).
`vt_fresh`: from the pointer `fs0` naming `S0` (its state's cells `8 .. 12` loaded), the eight
words absorbed on `S0`, then one squeeze; the squeeze's output run is a run of its state, and its
address (`fs_ptr`) a pointer to it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
  obtain ⟨_, hp⟩ := h.sliceAt (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1")
    (padRunT (vtZ - 1)) (by decide +kernel)
  exact ((holds_padRunT _ _ _).mp hp).1

theorem length_vtCells (bs : List ℕ) : (vtCells bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [vtCells, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- The rate cells of words each packed by `fs_pack`, `KECCAK` cells (their top limbs zero): the
words' cells with their tags. -/
theorem vtCells_map {σ : Val} {t : ℕ} : ∀ {bs : List ℕ}, (∀ b ∈ bs, FsPackOk σ (.n b) (b + 1) t) →
    (∀ v ∈ vtCells bs, (σ v).limb 2 = 0) → (vtCells bs).map σ = pendCells (bs.map fun b ↦ (σ (.n b), t))
  | [], _, _ => rfl
  | b :: bs, h, hz => by
    have hc : (σ (.n (b + 6)), σ (.n (b + 8))) = Keccak.scalarCells (σ (.n b)) t :=
      fsPackT_cells (h b (by simp)) (hz _ (by simp [vtCells]))
    have ih := vtCells_map (bs := bs) (fun b' hb ↦ h b' (by simp [hb]))
      fun v hv ↦ hz v (by simp only [vtCells, List.flatMap_cons, List.mem_append]; exact Or.inr hv)
    simp only [vtCells, pendCells, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih, ← hc]

/-- **The rate a permutation reads** of at most four words packed by `fs_pack`, the padding run's
zeros past them, its cells `KECCAK` cells: the rate of the scalars waiting. -/
theorem vt_rate_words {σ : Val} {bs : List ℕ} (hl : bs.length ≤ 4) (h3 : bs.length ≠ 3) {z : ℕ}
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (hp : ∀ b ∈ bs, FsPackOk σ (.n b) (b + 1) dsObserve)
    (hk : ∀ v ∈ rateIns bs.length (vtCells bs) z, (σ v).limb 2 = 0) :
    (rateIns bs.length (vtCells bs) z).map σ = rateOf (bs.map fun b ↦ (σ (.n b), dsObserve)) := by
  have ht : (vtCells bs).take (2 * bs.length) = vtCells bs :=
    List.take_of_length_le (by rw [length_vtCells])
  have hc : ∀ v ∈ vtCells bs, (σ v).limb 2 = 0 := fun v hv ↦ hk v (by
    match h : bs.length, hl, h3 with
    | 0, _, _ => simp [List.length_eq_zero_iff.mp h, vtCells] at hv
    | 1, _, _ =>
      exact List.mem_append_left _ (by rw [List.take_of_length_le (by rw [length_vtCells, h])]; exact hv)
    | 2, _, _ =>
      exact List.mem_append_left _ (by rw [List.take_of_length_le (by rw [length_vtCells, h])]; exact hv)
    | 4, _, _ => show v ∈ (vtCells bs).take 8; rw [List.take_of_length_le (by rw [length_vtCells, h])]; exact hv)
  have e := rateIns_words (ps := bs.map fun b ↦ (σ (.n b), dsObserve)) (by simpa using hl)
    (by simpa using h3) (rate := vtCells bs) hz hz1 (by
      rw [List.length_map, ht]
      exact vtCells_map hp hc)
  simpa only [List.length_map] using e

/-- **The rate a permutation reads** of three words packed by `fs_pack`: the third one's cells
copied into the tail run `t` (`tail3T`), zeros past them, its cells `KECCAK` cells. -/
theorem vt_rate_words_three {σ : Val} {bs : List ℕ} (hl : bs.length = 3) {t : ℕ}
    (ht : Tail3Ok σ ((vtCells bs).getD 4 default) ((vtCells bs).getD 5 default) t)
    (hp : ∀ b ∈ bs, FsPackOk σ (.n b) (b + 1) dsObserve)
    (hk : ∀ v ∈ rateIns 3 (vtCells bs) t, (σ v).limb 2 = 0) :
    (rateIns 3 (vtCells bs) t).map σ = rateOf (bs.map fun b ↦ (σ (.n b), dsObserve)) := by
  have hc : ∀ v ∈ vtCells bs, (σ v).limb 2 = 0 := by
    match bs, hl with
    | [b0, b1, b2], _ =>
      have h4 := hk (.n t) (by simp [rateIns])
      have h5 := hk (.n (t + 1)) (by simp [rateIns])
      rw [ht.1] at h4
      rw [ht.2.1] at h5
      intro v hv
      simp only [vtCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hk _ (by simp [rateIns, vtCells])
      · exact hk _ (by simp [rateIns, vtCells])
      · exact hk _ (by simp [rateIns, vtCells])
      · exact hk _ (by simp [rateIns, vtCells])
      · exact h4
      · exact h5
  exact rateIns_words_three (by simpa using hl) ht (by
    rw [List.take_of_length_le (by rw [length_vtCells, hl])]
    simpa [hl] using vtCells_map hp hc)

/-! ## The first words -/

/-- The eight words, in their stream order: the memory's three values, the final memory and
bytecode counts, the bytecode share, its first round's `c0` and `c2`. -/
def vtFreshWords (σ : Val) : List E :=
  [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")),
    σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4")),
    σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")),
    σ (.n (val% «verify_tables» "x@7")), σ (.n (val% «verify_tables» "x@8"))]

/-- The carried sponge after them, from the state `S0`. -/
def vtFreshFs (S0 : KeccakState) (σ : Val) : Fs :=
  (⟨S0, []⟩ : Fs).absorbAll (vtFreshWords σ) dsObserve

/-- **The bus's first stream words** and the bytecode sumcheck's first challenge, from the
pointer `fs0` naming `S0`: four words a permutation; the second permutation's challenge is the
squeeze after them, its output run a run of the state after the squeeze, its address `fs_ptr` a
pointer to it; the copies of the share and the first round's coefficients the round reads. -/
theorem vt_fresh {rd : Reader} {σ : Val} (h : VtH rd σ) {S0 : KeccakState}
    (ht : PtrOf rd (σ (.n (val% «verify_tables» "sp@1"))) S0) :
    ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1"))) (vtFreshWords σ) ∧
      σ (.n (val% «verify_tables» "challenge@1")) = (vtFreshFs S0 σ).squeeze.1 ∧
      StateAt rd (σ (.n (val% «verify_tables» "bfs0@1~4"))) (vtFreshFs S0 σ).squeeze.2.state ∧
      σ (.n (val% «verify_tables» "bc_msg[0]")) = σ (.n (val% «verify_tables» "x@6")) ∧
      σ (.n (val% «verify_tables» "bc_msg[1]")) = σ (.n (val% «verify_tables» "x@7")) ∧
      σ (.n (val% «verify_tables» "bc_msg[2]")) = σ (.n (val% «verify_tables» "x@8")) := by
  obtain ⟨_, f0⟩ := h.sliceAt (pos% «verify_tables» "x@1") (fsNextT (.n (val% «verify_tables» "cursor@1")) 0 (val% «verify_tables» "x@1"))
    (by decide +kernel)
  obtain ⟨_, f1⟩ := h.sliceAt (pos% «verify_tables» "x@2") (fsNextT (.n (val% «verify_tables» "cursor@1")) 1 (val% «verify_tables» "x@2"))
    (by decide +kernel)
  obtain ⟨_, f2⟩ := h.sliceAt (pos% «verify_tables» "x@3") (fsNextT (.n (val% «verify_tables» "cursor@1")) 2 (val% «verify_tables» "x@3"))
    (by decide +kernel)
  obtain ⟨_, f3⟩ := h.sliceAt (pos% «verify_tables» "x@4") (fsNextT (.n (val% «verify_tables» "cursor@1")) 3 (val% «verify_tables» "x@4"))
    (by decide +kernel)
  obtain ⟨_, f4⟩ := h.sliceAt (pos% «verify_tables» "x@5") (fsNextT (.n (val% «verify_tables» "cursor@1")) 4 (val% «verify_tables» "x@5"))
    (by decide +kernel)
  obtain ⟨_, f5⟩ := h.sliceAt (pos% «verify_tables» "x@6") (fsNextT (.n (val% «verify_tables» "cursor@1")) 5 (val% «verify_tables» "x@6"))
    (by decide +kernel)
  obtain ⟨_, f6⟩ := h.sliceAt (pos% «verify_tables» "x@7") (fsNextT (.n (val% «verify_tables» "cursor@1")) 6 (val% «verify_tables» "x@7"))
    (by decide +kernel)
  obtain ⟨_, f7⟩ := h.sliceAt (pos% «verify_tables» "x@8") (fsNextT (.n (val% «verify_tables» "cursor@1")) 7 (val% «verify_tables» "x@8"))
    (by decide +kernel)
  rw [holds_fsNextT] at f0 f1 f2 f3 f4 f5 f6 f7
  obtain ⟨⟨l0, p0⟩, -⟩ := f0
  obtain ⟨⟨l1, p1⟩, -⟩ := f1
  obtain ⟨⟨l2, p2⟩, -⟩ := f2
  obtain ⟨⟨l3, p3⟩, -⟩ := f3
  obtain ⟨⟨l4, p4⟩, -⟩ := f4
  obtain ⟨⟨l5, p5⟩, -⟩ := f5
  obtain ⟨⟨l6, p6⟩, -⟩ := f6
  obtain ⟨⟨l7, p7⟩, -⟩ := f7
  have d5 := h.atomAt (pos% «verify_tables» "bc_msg[0]") (.copy (.n (val% «verify_tables» "bc_msg[0]")) (.n (val% «verify_tables» "x@6"))) (by decide +kernel)
  have d6 := h.atomAt (pos% «verify_tables» "bc_msg[1]") (.copy (.n (val% «verify_tables» "bc_msg[1]")) (.n (val% «verify_tables» "x@7"))) (by decide +kernel)
  have d7 := h.atomAt (pos% «verify_tables» "bc_msg[2]") (.copy (.n (val% «verify_tables» "bc_msg[2]")) (.n (val% «verify_tables» "x@8"))) (by decide +kernel)
  simp only [Atom.Holds] at d5 d6 d7
  have hz := vt_padRun h
  -- the first permutation, from the pointer's five loads
  obtain ⟨_, hl⟩ := h.sliceAt (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0")
    (stLoadT (.n (val% «verify_tables» "sp@1")) (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0")) (by decide +kernel)
  rw [holds_stLoadT] at hl
  have r1 := vt_rate_words (bs := [(val% «verify_tables» "x@1"), (val% «verify_tables» "x@2"), (val% «verify_tables» "x@3"), (val% «verify_tables» "x@4")])
    (by simp) (by simp) hz (by decide) fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have r2 := vt_rate_words (bs := [(val% «verify_tables» "x@5"), (val% «verify_tables» "x@6"), (val% «verify_tables» "x@7"), (val% «verify_tables» "x@8")])
    (by simp) (by simp) hz (by decide) fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have k1 := perm_ptr (o := (val% «verify_tables» "nxt[0]@1")) (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r1 ht hl.1 (h.sliceAt (pos% «verify_tables» "nxt[0]@1") _ (by decide +kernel))
  have k2 := perm_next (o := (val% «verify_tables» "nxt[0]@2")) (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r2 k1 (h.sliceAt (pos% «verify_tables» "nxt[0]@2") _ (by decide +kernel))
  obtain ⟨_, hc⟩ := h.sliceAt (pos% «verify_tables» "challenge@1~0")
    (challengeT (.n (val% «verify_tables» "nxt[0]@2")) (.n ((val% «verify_tables» "nxt[0]@2") + 1)) (val% «verify_tables» "challenge@1~0")) (by decide +kernel)
  rw [holds_challengeT] at hc
  have ha := h.atomAt (pos% «verify_tables» "bfs0@1~4") (.frameAddr (.n (val% «verify_tables» "bfs0@1~4")) (vRun (val% «verify_tables» "nxt[0]@2") 13)) (by decide +kernel)
  have hF : vtFreshFs S0 σ = ⟨(⟨S0, [(val% «verify_tables» "x@1"), (val% «verify_tables» "x@2"), (val% «verify_tables» "x@3"), (val% «verify_tables» "x@4")].map fun b ↦ (σ (.n b), dsObserve)⟩ : Fs).perm,
      [(val% «verify_tables» "x@5"), (val% «verify_tables» "x@6"), (val% «verify_tables» "x@7"), (val% «verify_tables» "x@8")].map fun b ↦ (σ (.n b), dsObserve)⟩ := by
    rw [vtFreshFs, show vtFreshWords σ = [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")),
        σ (.n (val% «verify_tables» "x@4"))] ++ [σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7")), σ (.n (val% «verify_tables» "x@8"))] from rfl,
      fs_absorbAll_append, absorbAll_short ⟨S0, []⟩ _ _ (by simp), vt_absorbAll_full (by simp),
      absorbAll_short _ _ _ (by simp)]
    rfl
  refine ⟨fun k hk => ?_, ?_, by rw [hF]; exact addrT_stateAt (by simp) ha k2, d5, d6, d7⟩
  · simp only [vtFreshWords, List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact l0
    · exact l1
    · exact l2
    · exact l3
    · exact l4
    · exact l5
    · exact l6
    · exact l7
  · rw [hF, Fs.squeeze]
    exact runOf_challenge k2 hc.1

end
end LeanVM.Guest.B1.Tables
