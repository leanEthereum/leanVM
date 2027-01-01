/-
  LeanVM.Guest.B1.KeccakGkr.Plain

  B1 of `keccak_plain_rounds`: its two specializations are plain sumcheck rounds of degree two on
  the carried sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Interface
public import LeanVM.Core.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Pack.P2.Core
public import LeanVM.Guest.Pack.P12.Core
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Core.Vc
public import LeanVM.Guest.B1.Fs.Steps
import LeanVM.KernelRfl
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `keccak_plain_rounds`

`keccak_plain_rounds(fs0, cursor, value, point, n)`: its specializations `__L6` and `__L4` run
`n` rounds, each `c₀`, `c₂` read and packed by `fs_next`, one permutation (the first from the four
words loaded through `fs0`), the challenge `c` stored at `point[i]` and the claim
`c₀ + c·((claim + c₂) + c·c₂)`, and return a pointer to the last state, the cursor `·g^(2n)` and
the claim. `vc` computes each body's condition; `PlRounds` is that condition, which
the kernel compares with the computed one (`kernel_rfl`), and `plRounds_some_iff` its meaning
(`plainRun`) after the first round, by induction on the rounds.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak (cellsOfState)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `n` plain rounds from round `i` on the claim `v` and the source `st`, then the returned run
and `k` of its address and the final claim: each round's words read at `cur`, its permutation
(`PermFrom`), its challenge stored at `point`, the claim folded at it. -/
def PlRounds (rd : Reader) (fs0 cur point : E) (k : E → E → Prop) :
    ℕ → ℕ → E → Option KeccakState → Prop
  | _, 0, v, some S => RetRun rd S fun x ↦ k x v
  | _, 0, _, none => False
  | i, n + 1, v, st =>
    ∃ c0, LoadHolds rd cur (2 * i) c0 ∧ ∃ l0, IsInK l0 ∧ IsInK l0 ∧
      ∃ c2, LoadHolds rd cur (2 * i + 1) c2 ∧ ∃ l2, IsInK l2 ∧ IsInK l2 ∧
      PermFrom rd fs0 (scalarRate [c0, c2] [l0, l2] 1 ++ List.replicate 4 0) st fun S ↦
        LoadHolds rd point i (cellsOfState S false 0 + y * y * cellsOfState S false 1) ∧
        PlRounds rd fs0 cur point k (i + 1) n
          (c0 + (cellsOfState S false 0 + y * y * cellsOfState S false 1) *
            ((v + c2) + (cellsOfState S false 0 + y * y * cellsOfState S false 1) * c2)) (some S)

/-- A round of `plainRun` from a sponge with nothing waiting: the permutation of its two words, its
challenge `cell₀ + y²·cell₁`. -/
theorem plainRun_cons_eq (S0 : KeccakState) (c0 c2 : E) (rest : List (E × E)) (v : E) :
    plainRun ((c0, c2) :: rest) v ⟨S0, []⟩ =
      let P := (⟨S0, [(c0, dsObserve), (c2, dsObserve)]⟩ : Fs).perm
      let r := cellsOfState P false 0 + y * y * cellsOfState P false 1
      let res := plainRun rest (c0 + r * ((v + c2) + r * c2)) ⟨P, []⟩
      (r :: res.1, res.2.1, res.2.2) := by
  have h : ((⟨S0, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve =
      ⟨S0, [(c0, dsObserve), (c2, dsObserve)]⟩ := by
    rw [absorb_short S0 [] (by simp) _ dsObserve, absorb_short S0 _ (by simp) _ dsObserve]
    rfl
  rw [plainRun, h]
  simp only [Fs.squeeze, Keccak.challengeOf_cells]

/-- **`PlRounds` from a state is `plainRun`**: `n` rounds from round `i`, their words read from
`cur[2i]`, their challenges stored from `point[i]`. -/
theorem plRounds_some_iff (rd : Reader) (fs0 cur point : E) (k : E → E → Prop) :
    ∀ (n i : ℕ) (v : E) (S : KeccakState),
      PlRounds rd fs0 cur point k i n v (some S) ↔
        ∃ rounds : List (E × E), rounds.length = n ∧
          ReadsAt rd (cur * gen ^ (2 * i)) (rounds.flatMap fun c ↦ [c.1, c.2]) ∧
          ReadsAt rd (point * gen ^ i) (plainRun rounds v ⟨S, []⟩).1 ∧
          RetRun rd (plainRun rounds v ⟨S, []⟩).2.2.state fun x ↦ k x (plainRun rounds v ⟨S, []⟩).2.1
  | 0, i, v, S => by
    rw [PlRounds]
    constructor
    · intro h
      exact ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, h⟩
    · rintro ⟨rounds, hl, -, -, h⟩
      rw [List.length_eq_zero_iff.mp hl] at h
      exact h
  | n + 1, i, v, S => by
    have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
    rw [PlRounds, packedPair_iff]
    constructor
    · rintro ⟨c0, h0, c2, h2', hp⟩
      rw [permFrom_iff (pend := [(c0, 1), (c2, 1)]) (by simp), startOf_some] at hp
      obtain ⟨hpt, hrest⟩ := hp
      obtain ⟨rounds, hl, hm, hp', hr⟩ := (plRounds_some_iff rd fs0 cur point k n (i + 1) _ _).mp hrest
      refine ⟨(c0, c2) :: rounds, by simp [hl], ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, readsAt_two_pow, h2]
        exact ⟨h0, h2', hm⟩
      · simp only [plainRun_cons_eq]
        exact readsAt_cons_pow.mpr ⟨hpt, hp'⟩
      · simp only [plainRun_cons_eq]
        exact hr
    · rintro ⟨_ | ⟨⟨c0, c2⟩, rounds⟩, hl, hm, hp', hr⟩
      · simp at hl
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, readsAt_two_pow, h2] at hm
      simp only [plainRun_cons_eq] at hp' hr
      obtain ⟨hpt, hp'⟩ := readsAt_cons_pow.mp hp'
      refine ⟨c0, hm.1, c2, hm.2.1, ?_⟩
      rw [permFrom_iff (pend := [(c0, 1), (c2, 1)]) (by simp), startOf_some]
      exact ⟨hpt, (plRounds_some_iff rd fs0 cur point k n (i + 1) _ _).mpr
        ⟨rounds, by simpa using hl, hm.2.2, hp', hr⟩⟩

/-- A specialization's condition as `PlRounds` is its meaning. -/
theorem plain_iff (n : ℕ) (hn : 2 * (n + 1) < 64) (rd : Reader) (rets : List E)
    {fs0 cur value point : E} {C : Prop}
    (h : C ↔ PlRounds rd fs0 cur point (fun x v ↦ [x, cur * word (2 ^ (2 * (n + 1))) 0, v] = rets) 0 (n + 1)
      value none) :
    C ↔ MeaningPlainRounds (n + 1) rd [fs0, cur, value, point] rets := by
  rw [h, PlRounds, packedPair_iff, MeaningPlainRounds, word_two_pow hn]
  constructor
  · rintro ⟨c0, h0, c2, h2, hp⟩
    rw [permFrom_iff (pend := [(c0, 1), (c2, 1)]) (by simp)] at hp
    obtain ⟨ws, hw, hpt, hrest⟩ := hp
    obtain ⟨rounds, hl, hm, hp', hr⟩ := (plRounds_some_iff rd fs0 cur point _ n 1 _ _).mp hrest
    obtain ⟨p, hs, hr⟩ := retRun_iff.mp hr
    refine ⟨(c0, c2) :: rounds, by simp [hl], ?_, ws, hw, ?_, p, ?_, ?_⟩
    · rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, ← mul_one cur,
        ← pow_zero gen, readsAt_two_pow]
      exact ⟨by simpa [dsObserve] using h0, by simpa [dsObserve] using h2, by simpa [dsObserve] using hm⟩
    · simp only [Fs.ofWords, plainRun_cons_eq]
      rw [← mul_one point, ← pow_zero gen, readsAt_cons_pow]
      exact ⟨by simpa [dsObserve] using hpt, by simpa [dsObserve] using hp'⟩
    · simp only [Fs.ofWords, plainRun_cons_eq]
      exact hs
    · simp only [Fs.ofWords, plainRun_cons_eq]
      exact hr.symm
  · rintro ⟨_ | ⟨⟨c0, c2⟩, rounds⟩, hl, hm, ws, hw, hp', p, hs, hr⟩
    · simp at hl
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, ← mul_one cur,
      ← pow_zero gen, readsAt_two_pow] at hm
    simp only [Fs.ofWords, plainRun_cons_eq] at hp' hs hr
    rw [← mul_one point, ← pow_zero gen, readsAt_cons_pow] at hp'
    refine ⟨c0, by simpa [dsObserve] using hm.1, c2, by simpa [dsObserve] using hm.2.1, ?_⟩
    rw [permFrom_iff (pend := [(c0, 1), (c2, 1)]) (by simp)]
    refine ⟨ws, hw, by simpa [dsObserve] using hp'.1, (plRounds_some_iff rd fs0 cur point _ n 1 _ _).mpr
      ⟨rounds, by simpa [dsObserve] using hl, by simpa [dsObserve] using hm.2.2, by simpa [dsObserve] using hp'.2,
        retRun_iff.mpr ⟨p, hs, hr.symm⟩⟩⟩

/-- **`keccak_plain_rounds__L6` is its meaning**, in every program that finds it. -/
theorem plain6_holdsP (P : Program)
    [Finds P fn_idx% «keccak_plain_rounds__L6» Fn.«keccak_plain_rounds__L6».core]
    (rd : Reader) (args rets : List E) :
    P.Rel rd fn_idx% «keccak_plain_rounds__L6» args rets ↔ MeaningPlainRounds 6 rd args rets := by
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«keccak_plain_rounds__L6».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨value, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq] <;>
    first | exact plain_iff 5 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

/-- **`keccak_plain_rounds__L4` is its meaning**, in every program that finds it. -/
theorem plain4_holdsP (P : Program)
    [Finds P fn_idx% «keccak_plain_rounds__L4» Fn.«keccak_plain_rounds__L4».core]
    (rd : Reader) (args rets : List E) :
    P.Rel rd fn_idx% «keccak_plain_rounds__L4» args rets ↔ MeaningPlainRounds 4 rd args rets := by
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«keccak_plain_rounds__L4».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨value, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq] <;>
    first | exact plain_iff 3 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

/-- **`keccak_plain_rounds`' specializations are their meanings**, in every program that finds
them. -/
theorem keccak_plain_rounds_holdsP (P : Program)
    [Finds P fn_idx% «keccak_plain_rounds__L6» Fn.«keccak_plain_rounds__L6».core]
    [Finds P fn_idx% «keccak_plain_rounds__L4» Fn.«keccak_plain_rounds__L4».core] :
    keccak_plain_rounds_SpecP P := by
  intro n hn rd args rets
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact plain4_holdsP P rd args rets
  · exact plain6_holdsP P rd args rets

theorem find_plain6 : coreProgram.find? fn_idx% «keccak_plain_rounds__L6» = some
    fn% «keccak_plain_rounds__L6» :=
  coreProgram_find?_at (j := idx% «keccak_plain_rounds__L6») rfl

theorem find_plain4 : coreProgram.find? fn_idx% «keccak_plain_rounds__L4» = some
    fn% «keccak_plain_rounds__L4» :=
  coreProgram_find?_at (j := idx% «keccak_plain_rounds__L4») rfl

instance finds_plain6 :
    Finds coreProgram fn_idx% «keccak_plain_rounds__L6» Fn.«keccak_plain_rounds__L6».core :=
  ⟨find_plain6⟩

instance finds_plain4 :
    Finds coreProgram fn_idx% «keccak_plain_rounds__L4» Fn.«keccak_plain_rounds__L4».core :=
  ⟨find_plain4⟩

/-- **`keccak_plain_rounds`' specializations are their meanings** at the guest's `coreProgram`. -/
theorem keccak_plain_rounds_holds : keccak_plain_rounds_Spec :=
  keccak_plain_rounds_holdsP coreProgram

end
end LeanVM.Guest.B1.VerifySub
