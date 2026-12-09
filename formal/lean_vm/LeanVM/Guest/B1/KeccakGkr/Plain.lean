/-
  LeanVM.Guest.B1.KeccakGkr.Plain

  B1 of `keccak_plain_rounds`: its two specializations are plain sumcheck rounds of degree two on
  the carried sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Interface
public import LeanVM.Guest.CoreFind
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Pack.P2.Core
public import LeanVM.Guest.Pack.P12.Core
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Vc
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `keccak_plain_rounds`

`keccak_plain_rounds(fs0, cursor, value, point, tabs, n)`: its specializations `__L6` and `__L4`
run `n` rounds, each `c₀`, `c₂` read and packed by `fs_next`, one permutation (a grind of `0`
bits), the challenge stored at `point[i]` and the claim `c₀ + c·((claim + c₂) + c·c₂)`, and return
the last token, the cursor `·g^(2n)` and the claim. `vc` computes each body's condition, which the
meaning is rewritten to.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem word_4096 : word 4096 0 = gen ^ (2 * 6) := by
  rw [show (4096 : ℕ) = 2 ^ (2 * 6) from rfl]; exact word_two_pow (by decide)

theorem word_256 : word 256 0 = gen ^ (2 * 4) := by
  rw [show (256 : ℕ) = 2 ^ (2 * 4) from rfl]; exact word_two_pow (by decide)

/-- The rewriting of a specialization's meaning to `vc`'s condition. -/
macro "plain_vc" : tactic => `(tactic| (
  simp only [PlainRunR, plainMsgs, PermR, KeccakAt, word_dsObserve, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, List.length_nil, List.length_cons, List.replicate,
    List.nil_append, List.cons_append, @eq_comm _ _, forall_const,
    List.getD_cons_zero, List.getD_cons_succ, exists_and_left, le_refl, true_and]))

/-- **`keccak_plain_rounds__L6` is its meaning**, in every program that finds it. -/
theorem plain6_holdsP (P : Program)
    [Finds P fn_idx% «keccak_plain_rounds__L6» Fn.«keccak_plain_rounds__L6».core]
    (rd : Reader) (args rets : List E) :
    P.Rel rd fn_idx% «keccak_plain_rounds__L6» args rets ↔ MeaningPlainRounds 6 rd args rets := by
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«keccak_plain_rounds__L6».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨value, _ | ⟨point, _ | ⟨tabs, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_4096] <;>
    simp only [MeaningPlainRounds]
  plain_vc

/-- **`keccak_plain_rounds__L4` is its meaning**, in every program that finds it. -/
theorem plain4_holdsP (P : Program)
    [Finds P fn_idx% «keccak_plain_rounds__L4» Fn.«keccak_plain_rounds__L4».core]
    (rd : Reader) (args rets : List E) :
    P.Rel rd fn_idx% «keccak_plain_rounds__L4» args rets ↔ MeaningPlainRounds 4 rd args rets := by
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«keccak_plain_rounds__L4».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨value, _ | ⟨point, _ | ⟨tabs, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_256] <;>
    simp only [MeaningPlainRounds]
  plain_vc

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
