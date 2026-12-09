/-
  LeanVM.Guest.B1.Fs.SqueezePoint

  B1 for `squeeze_point_from`: a run of challenges after a given first, nothing waiting.
-/

module

public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc
import Mathlib.Tactic.IntervalCases

/-!
# `squeeze_point_from`

`squeeze_point_from__L{n}(fs0, first, point)` (`guests/lean_ethereum.py`) stores `first` at
`point[0]`, then squeezes `n - 1` challenges from the token `fs0` (`squeeze(sp, no_rate, 0)`: a
permutation of the zero rate, the pad run's zeros), storing each at `point[x + 1]`, and returns the
last token.

`vc` computes each deployed function's condition: `first` stored, then round by round the
permutation (`PermV`) and its challenge stored. `SpfRounds` is that condition for `n` rounds from
round `k`, which the kernel compares with the computed one (`kernel_rfl`), and `spfRounds_iff` its
meaning (`SqueezesR`), by induction on `n`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A run from `p·g^j`, read one word at a time. -/
theorem readsAt_cons_pow {rd : Reader} {p x : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (x :: xs) ↔
      LoadHolds rd p j x ∧ ReadsAt rd (p * gen ^ (j + 1)) xs := by
  simp only [ReadsAt, List.length_cons, Nat.forall_lt_succ_left', List.getElem_cons_zero,
    List.getElem_cons_succ, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem readsAt_cons_zero {rd : Reader} {p x : E} {xs : List E} :
    ReadsAt rd p (x :: xs) ↔ LoadHolds rd p 0 x ∧ ReadsAt rd (p * gen ^ (0 + 1)) xs := by
  have h := readsAt_cons_pow (rd := rd) (p := p) (x := x) (xs := xs) (j := 0)
  rwa [pow_zero, mul_one] at h

/-- `n` squeezes from round `k` on the token `t`, returning `rets`: each round's permutation of
the zero rate (`PermV`), its challenge stored at `point[k + 1]`. -/
def SpfRounds (rd : Reader) (point : E) (rets : List E) : ℕ → ℕ → E → Prop
  | _, 0, t => [t] = rets
  | k, n + 1, t =>
    3 ≤ 3 ∧ ∃ r d t1, PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] t r d t1 ∧
      LoadHolds rd.read point (k + 1) r ∧ SpfRounds rd point rets (k + 1) n t1

/-- **`SpfRounds` is `SqueezesR`**: `n` squeezes from round `k`, their challenges stored from
`point[k + 1]`. -/
theorem spfRounds_iff (rd : Reader) (point : E) (rets : List E) :
    ∀ (n k : ℕ) (t : E), SpfRounds rd point rets k n t ↔
      ∃ (rs : List E) (t' : E), SqueezesR rd n t rs t' ∧ ReadsAt rd (point * gen ^ (k + 1)) rs ∧
        rets = [t']
  | 0, _, t => ⟨fun h => ⟨[], t, ⟨rfl, rfl⟩, readsAt_nil _ _, h.symm⟩,
      fun ⟨_, _, ⟨h1, h2⟩, _, h⟩ => by subst h1 h2; exact h.symm⟩
  | n + 1, k, t => by
    have hz : PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] = fun t r d t1 ↦ PermR rd t (obsMsgs [] 0) r d t1 := by
      funext t r d t1
      exact propext (permV_iff rfl t r d t1)
    simp only [SpfRounds, spfRounds_iff rd point rets n (k + 1), SqueezesR, hz, le_refl, true_and]
    constructor
    · rintro ⟨r, d, t1, hp, hr, rs, t', hs, hrs, hret⟩
      exact ⟨r :: rs, t', ⟨r, d, t1, rs, hp, rfl, hs⟩, readsAt_cons_pow.mpr ⟨hr, hrs⟩, hret⟩
    · rintro ⟨_, t', ⟨r, d, t1, rs, hp, rfl, hs⟩, hrs, hret⟩
      obtain ⟨hr, hrs⟩ := readsAt_cons_pow.mp hrs
      exact ⟨r, d, t1, hp, hr, rs, t', hs, hrs, hret⟩

/-- A deployed `squeeze_point_from__L{n}`'s condition as its rounds' is its meaning. -/
theorem spf_iff (n : ℕ) (rd : Reader) (rets : List E) {fs0 first point : E}
    {C : Prop} (h : C ↔ LoadHolds rd.read point 0 first ∧ SpfRounds rd point rets 0 (n - 1) fs0) :
    C ↔ MeaningSqueezePointFrom n rd [fs0, first, point] rets := by
  rw [h, spfRounds_iff, MeaningSqueezePointFrom]
  constructor
  · rintro ⟨h0, rs, t', hs, hrs, hret⟩
    exact ⟨rs, t', hs, readsAt_cons_zero.mpr ⟨h0, hrs⟩, hret⟩
  · rintro ⟨rs, t', hs, hrs, hret⟩
    obtain ⟨h0, hrs⟩ := readsAt_cons_zero.mp hrs
    exact ⟨h0, rs, t', hs, hrs, hret⟩

private theorem spf_holds_6 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 6) args rets ↔ MeaningSqueezePointFrom 6 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 6) (j := idx% «squeeze_point_from__L6»)
    (f := Fn.«squeeze_point_from__L6».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 6 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_7 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 7) args rets ↔ MeaningSqueezePointFrom 7 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 7) (j := idx% «squeeze_point_from__L7»)
    (f := Fn.«squeeze_point_from__L7».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 7 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_8 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 8) args rets ↔ MeaningSqueezePointFrom 8 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 8) (j := idx% «squeeze_point_from__L8»)
    (f := Fn.«squeeze_point_from__L8».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 8 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_9 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 9) args rets ↔ MeaningSqueezePointFrom 9 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 9) (j := idx% «squeeze_point_from__L9»)
    (f := Fn.«squeeze_point_from__L9».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 9 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_10 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 10) args rets ↔ MeaningSqueezePointFrom 10 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 10) (j := idx% «squeeze_point_from__L10»)
    (f := Fn.«squeeze_point_from__L10».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 10 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_11 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 11) args rets ↔ MeaningSqueezePointFrom 11 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 11) (j := idx% «squeeze_point_from__L11»)
    (f := Fn.«squeeze_point_from__L11».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 11 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_12 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 12) args rets ↔ MeaningSqueezePointFrom 12 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 12) (j := idx% «squeeze_point_from__L12»)
    (f := Fn.«squeeze_point_from__L12».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 12 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_13 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 13) args rets ↔ MeaningSqueezePointFrom 13 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 13) (j := idx% «squeeze_point_from__L13»)
    (f := Fn.«squeeze_point_from__L13».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 13 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_14 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 14) args rets ↔ MeaningSqueezePointFrom 14 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 14) (j := idx% «squeeze_point_from__L14»)
    (f := Fn.«squeeze_point_from__L14».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 14 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_15 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 15) args rets ↔ MeaningSqueezePointFrom 15 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 15) (j := idx% «squeeze_point_from__L15»)
    (f := Fn.«squeeze_point_from__L15».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 15 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_16 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 16) args rets ↔ MeaningSqueezePointFrom 16 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 16) (j := idx% «squeeze_point_from__L16»)
    (f := Fn.«squeeze_point_from__L16».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 16 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_17 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 17) args rets ↔ MeaningSqueezePointFrom 17 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 17) (j := idx% «squeeze_point_from__L17»)
    (f := Fn.«squeeze_point_from__L17».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 17 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_18 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 18) args rets ↔ MeaningSqueezePointFrom 18 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 18) (j := idx% «squeeze_point_from__L18»)
    (f := Fn.«squeeze_point_from__L18».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 18 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_19 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 19) args rets ↔ MeaningSqueezePointFrom 19 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 19) (j := idx% «squeeze_point_from__L19»)
    (f := Fn.«squeeze_point_from__L19».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 19 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_20 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 20) args rets ↔ MeaningSqueezePointFrom 20 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 20) (j := idx% «squeeze_point_from__L20»)
    (f := Fn.«squeeze_point_from__L20».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 20 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_21 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 21) args rets ↔ MeaningSqueezePointFrom 21 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 21) (j := idx% «squeeze_point_from__L21»)
    (f := Fn.«squeeze_point_from__L21».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 21 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_22 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 22) args rets ↔ MeaningSqueezePointFrom 22 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 22) (j := idx% «squeeze_point_from__L22»)
    (f := Fn.«squeeze_point_from__L22».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 22 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_23 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 23) args rets ↔ MeaningSqueezePointFrom 23 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 23) (j := idx% «squeeze_point_from__L23»)
    (f := Fn.«squeeze_point_from__L23».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 23 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_24 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 24) args rets ↔ MeaningSqueezePointFrom 24 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 24) (j := idx% «squeeze_point_from__L24»)
    (f := Fn.«squeeze_point_from__L24».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 24 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_25 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 25) args rets ↔ MeaningSqueezePointFrom 25 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 25) (j := idx% «squeeze_point_from__L25»)
    (f := Fn.«squeeze_point_from__L25».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 25 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_26 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 26) args rets ↔ MeaningSqueezePointFrom 26 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 26) (j := idx% «squeeze_point_from__L26»)
    (f := Fn.«squeeze_point_from__L26».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 26 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_27 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 27) args rets ↔ MeaningSqueezePointFrom 27 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 27) (j := idx% «squeeze_point_from__L27»)
    (f := Fn.«squeeze_point_from__L27».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 27 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_28 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 28) args rets ↔ MeaningSqueezePointFrom 28 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 28) (j := idx% «squeeze_point_from__L28»)
    (f := Fn.«squeeze_point_from__L28».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 28 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_29 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 29) args rets ↔ MeaningSqueezePointFrom 29 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 29) (j := idx% «squeeze_point_from__L29»)
    (f := Fn.«squeeze_point_from__L29».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 29 rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_30 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 30) args rets ↔ MeaningSqueezePointFrom 30 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 30) (j := idx% «squeeze_point_from__L30»)
    (f := Fn.«squeeze_point_from__L30».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact spf_iff 30 rd rets (by kernel_rfl) | exact Iff.rfl

/-- `squeeze_point_from__L{n}`'s core IR is its meaning, for every deployed `n`. -/
def squeeze_point_from_Spec : Prop := squeeze_point_from_SpecP coreProgram

/-- **`squeeze_point_from`'s core IR is its meaning**, at every deployed `n`. -/
theorem squeeze_point_from_holds : squeeze_point_from_Spec := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  interval_cases i
  · exact spf_holds_6
  · exact spf_holds_7
  · exact spf_holds_8
  · exact spf_holds_9
  · exact spf_holds_10
  · exact spf_holds_11
  · exact spf_holds_12
  · exact spf_holds_13
  · exact spf_holds_14
  · exact spf_holds_15
  · exact spf_holds_16
  · exact spf_holds_17
  · exact spf_holds_18
  · exact spf_holds_19
  · exact spf_holds_20
  · exact spf_holds_21
  · exact spf_holds_22
  · exact spf_holds_23
  · exact spf_holds_24
  · exact spf_holds_25
  · exact spf_holds_26
  · exact spf_holds_27
  · exact spf_holds_28
  · exact spf_holds_29
  · exact spf_holds_30

end
end LeanVM.Guest.B1
