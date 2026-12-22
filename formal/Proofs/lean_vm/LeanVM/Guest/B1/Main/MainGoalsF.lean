/-
  LeanVM.Guest.B1.Main.MainGoalsF

  `main`'s first callees on an honest run: the loops writing the hinted claims (`main_loop0`,
  `main_loop1`, `main_loop2`), the claim lists' cells and bytes, and `main`'s honest buffers.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Main.MainGoals
import LeanVM.Protocol.Verifier.Load
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Memory.Uniform
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.B1.Digest.Lists
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find

/-!
# `main`'s first loops, checked

`main_loop0`, `main_loop1`, `main_loop2` write the hinted duplicate claims of the three lists: each block is
atoms and one heap hint, no load. `mfLoop_pure`: the three place nothing and call only one another.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1.Digest

@[expose] public section

theorem mfL1_idx : coreProgram.find? fn_idx% «main_loop0» = some fn% «main_loop0» := find% «main_loop0»

theorem mfL2_idx : coreProgram.find? fn_idx% «main_loop1» = some fn% «main_loop1» := find% «main_loop1»

theorem mfLp_idx : coreProgram.find? fn_idx% «main_loop2» = some fn% «main_loop2» := find% «main_loop2»

theorem mfL1_shape : loopShapeF fn% «main_loop0» fn_idx% «main_loop0» = true := by decide +kernel

theorem mfL2_shape : loopShapeF fn% «main_loop1» fn_idx% «main_loop1» = true := by decide +kernel

theorem mfLp_shape : loopShapeF fn% «main_loop2» fn_idx% «main_loop2» = true := by decide +kernel

/-- `main`'s first three loops. -/
def mfLoopSet : List FnId := [fn_idx% «main_loop0», fn_idx% «main_loop1», fn_idx% «main_loop2»]

/-- Every member of `mfLoopSet` places nothing and calls members only. -/
noncomputable def mfLoopOk : Bool :=
  mfLoopSet.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList mfLoopSet fn.body
    | none => true

theorem mfLoop_ok : mfLoopOk = true := by decide +kernel

theorem mfLoop_pure : coreProgram.PureIn mfLoopSet := by
  intro g hg fn hf
  have h := List.all_eq_true.mp mfLoop_ok g hg
  rw [hf] at h
  exact h

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s first callees on an honest run

* `mfL1_rel`, `mfL2_rel`, `mfLp_rel`: the loops are atoms and a heap hint, so they hold on every memory
  (`mfLoop_rel`, at an explicit valuation of each block);
* `mf_reads`: buffer `i` of `hLmain` holds `hOwn`'s list `i`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtD Returns bufL completeAt_of_rel_pureD)

@[expose] public section

/-! ## The loops -/

/-- **A duplicate slots' loop runs from its first slot**: `f`, of the shape of a loop with the parameters
`[x, N, a, b]`, holds from `1` to `g^m` when its block holds under the valuation `σ x N` at every counter `x` and
end `N`. -/
theorem mfLoop_rel {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) (hs : loopShapeF fn f = true)
    {rd : Reader} {a b : E} (σ : E → E → Val)
    (hblk : ∀ x N, fn.params.map (σ x N) = [x, N, a, b] ∧
      ∀ s ∈ loopPre fn, Stmt.Holds (coreProgram.Rel rd) rd (σ x N) s True (fun rs => rs = []))
    {m : ℕ} (hm : m ≠ 0) : coreProgram.Rel rd f [1, gen ^ m, a, b] [] := by
  have h := loopF_complete hf hs rfl (fun j _ => ⟨σ (gen ^ j) (gen ^ m), hblk _ _⟩) 0 (by omega)
  rwa [pow_zero] at h

/-- `main_loop0`'s and `main_loop1`'s valuation at the counter `x`, the end `N`, the table `a` and
the declared count's `b`: the slot is `claimCells` cells, at `a · (b · x)^5`. -/
def mfσ1 (x N a b : E) : Val :=
  let d := b * x
  B1.Val.ofArgs [x, N, a, b, d, d * d, d * d * (d * d), d * d * (d * d) * d, a * (d * d * (d * d) * d),
    word 2 0, x * word 2 0, x * word 2 0 + N, word 2 0, x * word 2 0]

/-- `main_loop2`'s valuation at the counter `x`, the end `N`, the table `a` and the declared count's `b`: the
slot is `pcsCells` cells, at `a · (b · x)^3`. -/
def mfσp (x N a b : E) : Val :=
  let d := b * x
  B1.Val.ofArgs [x, N, a, b, d, d * d, d * d * d, a * (d * d * d),
    word 2 0, x * word 2 0, x * word 2 0 + N, word 2 0, x * word 2 0]

theorem mfL1_rel (rd : Reader) (a b : E) {m : ℕ} (hm : m ≠ 0) :
    coreProgram.Rel rd fn_idx% «main_loop0» [1, gen ^ m, a, b] [] := by
  refine mfLoop_rel mfL1_idx mfL1_shape (fun x N => mfσ1 x N a b) (fun x N => ⟨rfl, ?_⟩) hm
  rw [show loopPre fn% «main_loop0» = (core% «main_loop0» body).take 11 from rfl]
  intro t ht
  simp only [core_eq% «main_loop0» body, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact And.intro rfl trivial | exact And.intro trivial trivial

theorem mfL2_rel (rd : Reader) (a b : E) {m : ℕ} (hm : m ≠ 0) :
    coreProgram.Rel rd fn_idx% «main_loop1» [1, gen ^ m, a, b] [] := by
  refine mfLoop_rel mfL2_idx mfL2_shape (fun x N => mfσ1 x N a b) (fun x N => ⟨rfl, ?_⟩) hm
  rw [show loopPre fn% «main_loop1» = (core% «main_loop1» body).take 11 from rfl]
  intro t ht
  simp only [core_eq% «main_loop1» body, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact And.intro rfl trivial | exact And.intro trivial trivial

theorem mfLp_rel (rd : Reader) (a b : E) {m : ℕ} (hm : m ≠ 0) :
    coreProgram.Rel rd fn_idx% «main_loop2» [1, gen ^ m, a, b] [] := by
  refine mfLoop_rel mfLp_idx mfLp_shape (fun x N => mfσp x N a b) (fun x N => ⟨rfl, ?_⟩) hm
  rw [show loopPre fn% «main_loop2» = (core% «main_loop2» body).take 10 from rfl]
  intro t ht
  simp only [core_eq% «main_loop2» body, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact And.intro rfl trivial | exact And.intro trivial trivial

/-! ## Lengths -/

theorem mf_length_flatMap {α : Type} {k : ℕ} (f : α → List E) (hf : ∀ a, (f a).length = k) :
    ∀ l : List α, (l.flatMap f).length = k * l.length
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf,
      mf_length_flatMap f hf l, Nat.mul_add, Nat.mul_one]
    omega

/-! ## `main`'s buffers -/

theorem mf_mem_bufL : ∀ (b : ℕ) (sizes : List ℕ) (cs : List (List E)) (i : ℕ),
    i < sizes.length → i < cs.length →
      ((Memory.bases b sizes).getD i 0, cs.getD i []) ∈ bufL b sizes cs
  | _, [], _, _, h, _ => absurd h (by simp)
  | _, _ :: _, [], _, _, h => absurd h (by simp)
  | b, s :: ss, c :: cs, 0, _, _ => by simp [bufL, Memory.bases]
  | b, s :: ss, c :: cs, i + 1, h1, h2 => by
    have := mf_mem_bufL (b + s) ss cs i (by simpa using h1) (by simpa using h2)
    simp only [bufL, Memory.bases, List.zip_cons_cons, List.getD_cons_succ, List.mem_cons] at this ⊢
    exact Or.inr this

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- `main`'s buffer `i`'s first word. -/
abbrev mfB (i : ℕ) : ℕ := (Memory.bases (fp + fs fn_idx% «main») (mSizes (hData iv s w))).getD i 0

theorem mf_mem {i : ℕ} (hi : i < 11) :
    (mfB fs fp iv s w i, (hOwn iv s w).getD i []) ∈ bufL (fp + fs fn_idx% «main») (mSizes (hData iv s w))
      (hOwn iv s w) :=
  mf_mem_bufL _ _ _ i (by simp only [mSizes, List.length_cons, List.length_nil]; omega)
    (by simp only [hOwn, List.length_cons, List.length_nil]; omega)

/-- **Buffer `i` holds `main`'s honest words.** -/
theorem mf_reads {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {i : ℕ} (hi : i < 11) :
    ReadsAt rd (gen ^ mfB fs fp iv s w i) ((hOwn iv s w).getD i []) :=
  Da.reads_of_memL (memL_append.mp h).1 (mf_mem fs fp iv s w hi)

end
end LeanVM.Guest.B1.Main
