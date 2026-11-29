/-
  LeanVM.Compiler.CompileChecked

  The back end with the completeness conditions inside: `lowerProgram`, then the decidable
  per-function checks the whole-program completeness theorems take, an error naming the first
  function that fails one.
-/

module

public import LeanVM.Compiler.Compile
public import LeanVM.Compiler.Complete.Program
public import LeanVM.Compiler.Moded
public import LeanVM.Compiler.LoopCheck

/-!
# The checked back end

`compileChecked p` is `lowerProgram p` when every function of `p` passes `fnCheck`, and an error
naming the first function that does not and the check it fails otherwise. The checks are the
components of `Complete.FnConds`: scoped (`scopedB`), no direct self call (`noSelfCallB`), a loop
helper exactly when named one (`isLoopName`), the temporaries of its placement apart
(`tmpsApartB`, at every placement of its name), and a name shorter than 256 bytes, so that no
function is named a phantom's tail key (`Memory.tailKey`); and, besides `FnConds`, moded
(`modedB`, `Compiler/Moded.lean`): its instructions read frame cells written by then, its loads of
values not yet known tied to their core loads; and of the loop shape (`loopFnB`, `loopB`,
`Compiler/LoopCheck.lean`, for the program's loop table): a loop helper has main's loop shape and
its calls' reservations are its callees' runs; both of which the executor's completeness takes.
Last, every placement reads its jump tables (a chain's stages', a fused dispatch's) within the
slots (`tablesB`): the executor's table reads stay in the tables it wrote.

`compileChecked_ok`: a program the checked back end accepts is compiled (`lowerProgram`) and its
every function passes `FnConds` in every world over it, so the whole-program completeness
theorems need no separate per-function hypothesis; `compileChecked_moded`: and every placement of
it passes `modedB`; `compileChecked_loop`: and every function `loopFnB`, every placement `loopB`;
`compileChecked_slots`: and every placement `tablesB`.

Not among the checks: a pointer discipline and a load-safety check. The pointer discipline is
decidable, but it does not give `Tree.Placed` (a run with pointers stored in memory can be valid
only because two pointers coincide), and `Tree.LoadsIn` is not decided by the program (loads at
offsets the prover chooses). Both stay hypotheses of a program's end theorem.
-/

namespace LeanVM.Compiler

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **The per-function checks** of `tf` in a program of loop table `lps` placed as `pls`: `none`
if it passes them, else the function and the first check it fails. -/
def fnCheck (lps : Loops) (pls : List Placed) (tf : TracedFn) : Option String :=
  if !Complete.scopedB tf then
    some s!"{tf.core.name}: not scoped ({match Complete.scopedE tf with | .error e => e | .ok _ => ""})"
  else if !Complete.noSelfCallB tf then some s!"{tf.core.name}: calls itself"
  else if isLoopName tf.core.name != tf.core.loop then
    some s!"{tf.core.name}: a loop helper by its name but not by its source, or the converse"
  else if !(pls.all fun pf => pf.fn.name != tf.core.name || Complete.tmpsApartB tf pf) then
    some s!"{tf.core.name}: its placement's temporaries are not apart"
  else if !Nat.blt tf.core.name.utf8ByteSize 256 then
    some s!"{tf.core.name}: a name of 256 bytes or more"
  else if !(pls.all fun pf => pf.fn.name != tf.core.name || modedB tf pf) then
    some s!"{tf.core.name}: not moded"
  else if !(Complete.loopFnB lps tf &&
      pls.all fun pf => pf.fn.name != tf.core.name || Complete.loopB lps tf pf) then
    some s!"{tf.core.name}: not of the loop shape, or a loop count not its callee's run"
  else none

/-- **The checked back end**: the labelled code and the jump table slots of `lowerProgram`, if
every function passes `fnCheck` and every placement reads its jump tables within the slots
(`tablesB`). -/
def compileChecked (p : List TracedFn) : Except String (List Lowered × Array KVal) :=
  match lowerProgram p with
  | .error e => .error e
  | .ok r =>
    match placeProgram p with
    | .error e => .error e
    | .ok (pls, _) =>
      match p.findSome? (fnCheck (loopTable p) pls) with
      | some e => .error e
      | none =>
        if pls.all (fun pf => tablesB r.2.size pf.fn.body) then .ok r
        else .error "a jump table read past the slots"

theorem fnCheck_none {lps : Loops} {pls : List Placed} {tf : TracedFn} (h : fnCheck lps pls tf = none) :
    Complete.scopedB tf = true ∧ Complete.noSelfCallB tf = true ∧
      isLoopName tf.core.name = tf.core.loop ∧
      (∀ pf ∈ pls, pf.fn.name = tf.core.name → Complete.tmpsApartB tf pf = true) ∧
      tf.core.name.utf8ByteSize < 256 ∧
      (∀ pf ∈ pls, pf.fn.name = tf.core.name → modedB tf pf = true) ∧
      (Complete.loopFnB lps tf = true ∧
        ∀ pf ∈ pls, pf.fn.name = tf.core.name → Complete.loopB lps tf pf = true) := by
  unfold fnCheck at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i h1 h2 h3 h4 h5 h6 h7
  simp only [Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, ne_eq, not_not] at h1 h2 h3
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h4 h6
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h7
  simp only [Bool.not_eq_true', Bool.not_eq_false, Nat.blt_eq] at h5
  refine ⟨h1, h2, h3, fun pf hpf hn => ?_, h5, fun pf hpf hn => ?_, h7.1, fun pf hpf hn => ?_⟩
  · rcases h4 pf hpf with h | h
    · exact absurd hn h
    · exact h
  · rcases h6 pf hpf with h | h
    · exact absurd hn h
    · exact h
  · rcases h7.2 pf hpf with h | h
    · exact absurd hn h
    · exact h

/-- **What the checked back end gives**: the code is `lowerProgram`'s, and in every world over
the program every function passes the per-function completeness conditions. -/
theorem compileChecked_ok {p : List TracedFn} {r : List Lowered × Array KVal}
    (h : compileChecked p = .ok r) :
    lowerProgram p = .ok r ∧
      ∀ {κ₀ : ℕ} (W : World κ₀), W.p = p → ∀ tf ∈ W.p, Complete.FnConds W tf := by
  unfold compileChecked at h
  split at h
  · exact absurd h (by simp)
  rename_i r' hl
  split at h
  · exact absurd h (by simp)
  rename_i pls t hpp
  split at h
  · exact absurd h (by simp)
  rename_i hf
  split at h
  swap
  · exact absurd h (by simp)
  cases h
  refine ⟨hl, fun W hW tf htf => ?_⟩
  subst hW
  obtain ⟨hs, hn, hlp, ht, hsh, -, -⟩ := fnCheck_none (List.findSome?_eq_none_iff.mp hf tf htf)
  have hpl : W.placed = pls := by simp [World.placed, hpp]
  exact ⟨hs, hn, hlp, fun pf hpa => ht pf (hpl ▸ hpa.1) hpa.2, hsh⟩

/-- **The checked back end's functions are moded**: every placement of every function passes
`modedB`. -/
theorem compileChecked_moded {p : List TracedFn} {r : List Lowered × Array KVal}
    (h : compileChecked p = .ok r) :
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = p → ∀ tf ∈ W.p, ∀ pf, Complete.World.PlacedAs W tf pf → modedB tf pf = true := by
  unfold compileChecked at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i pls t hpp
  split at h
  · exact absurd h (by simp)
  rename_i hf
  split at h
  swap
  · exact absurd h (by simp)
  intro κ₀ W hW tf htf pf hpa
  subst hW
  obtain ⟨-, -, -, -, -, hm, -⟩ := fnCheck_none (List.findSome?_eq_none_iff.mp hf tf htf)
  have hpl : W.placed = pls := by simp [World.placed, hpp]
  exact hm pf (hpl ▸ hpa.1) hpa.2

/-- **The checked back end's functions pass the loop-shape check**: every function passes
`loopFnB` and every placement of it `loopB`, for the program's loop table. -/
theorem compileChecked_loop {p : List TracedFn} {r : List Lowered × Array KVal}
    (h : compileChecked p = .ok r) :
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = p → ∀ tf ∈ W.p, Complete.loopFnB (loopTable W.p) tf = true ∧
      ∀ pf, Complete.World.PlacedAs W tf pf → Complete.loopB (loopTable W.p) tf pf = true := by
  unfold compileChecked at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i pls t hpp
  split at h
  · exact absurd h (by simp)
  rename_i hf
  split at h
  swap
  · exact absurd h (by simp)
  intro κ₀ W hW tf htf
  subst hW
  obtain ⟨-, -, -, -, -, -, hf1, hl⟩ := fnCheck_none (List.findSome?_eq_none_iff.mp hf tf htf)
  have hpl : W.placed = pls := by simp [World.placed, hpp]
  exact ⟨hf1, fun pf hpa => hl pf (hpl ▸ hpa.1) hpa.2⟩

/-- **The checked back end's placements read their jump tables within the slots.** -/
theorem compileChecked_slots {p : List TracedFn} {r : List Lowered × Array KVal}
    (h : compileChecked p = .ok r) :
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = p → ∀ tf ∈ W.p, ∀ pf, Complete.World.PlacedAs W tf pf →
      tablesB r.2.size pf.fn.body = true := by
  unfold compileChecked at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i pls t hpp
  split at h
  · exact absurd h (by simp)
  split at h
  swap
  · exact absurd h (by simp)
  rename_i ht
  cases h
  intro κ₀ W hW tf htf pf hpa
  subst hW
  have hpl : W.placed = pls := by simp [World.placed, hpp]
  exact List.all_eq_true.mp ht pf (hpl ▸ hpa.1)

theorem fnCheck_none_of {lps : Loops} {pls : List Placed} {tf : TracedFn} (hs : Complete.scopedB tf = true)
    (hn : Complete.noSelfCallB tf = true) (hlp : isLoopName tf.core.name = tf.core.loop)
    (ht : ∀ pf ∈ pls, pf.fn.name = tf.core.name → Complete.tmpsApartB tf pf = true)
    (hsh : tf.core.name.utf8ByteSize < 256)
    (hm : ∀ pf ∈ pls, pf.fn.name = tf.core.name → modedB tf pf = true)
    (hF : Complete.loopFnB lps tf = true)
    (hL : ∀ pf ∈ pls, pf.fn.name = tf.core.name → Complete.loopB lps tf pf = true) :
    fnCheck lps pls tf = none := by
  have ha : (pls.all fun pf => pf.fn.name != tf.core.name || Complete.tmpsApartB tf pf) = true := by
    rw [List.all_eq_true]
    intro pf hpf
    by_cases h : pf.fn.name = tf.core.name
    · simp [ht pf hpf h]
    · simp [h]
  have hb : Nat.blt tf.core.name.utf8ByteSize 256 = true := Nat.blt_eq.mpr hsh
  have hmb : (pls.all fun pf => pf.fn.name != tf.core.name || modedB tf pf) = true := by
    rw [List.all_eq_true]
    intro pf hpf
    by_cases h : pf.fn.name = tf.core.name
    · simp [hm pf hpf h]
    · simp [h]
  have hlb : (pls.all fun pf => pf.fn.name != tf.core.name || Complete.loopB lps tf pf) = true := by
    rw [List.all_eq_true]
    intro pf hpf
    by_cases h : pf.fn.name = tf.core.name
    · simp [hL pf hpf h]
    · simp [h]
  unfold fnCheck
  rw [hs, hn, hlp, ha, hb, hmb, hF, hlb]
  simp

/-- **The checked back end accepts exactly** the programs `lowerProgram` compiles whose every
function passes the per-function conditions and every placement is moded and passes the
loop-shape check. -/
theorem compileChecked_of {κ₀ : ℕ} (W : World κ₀) {r : List Lowered × Array KVal}
    (hl : lowerProgram W.p = .ok r) (hC : ∀ tf ∈ W.p, Complete.FnConds W tf)
    (hM : ∀ tf ∈ W.p, ∀ pf, Complete.World.PlacedAs W tf pf → modedB tf pf = true)
    (hF : ∀ tf ∈ W.p, Complete.loopFnB (loopTable W.p) tf = true)
    (hL : ∀ tf ∈ W.p, ∀ pf, Complete.World.PlacedAs W tf pf →
      Complete.loopB (loopTable W.p) tf pf = true)
    (hT : ∀ pf ∈ W.placed, tablesB r.2.size pf.fn.body = true) :
    compileChecked W.p = .ok r := by
  have hpp : ∃ t, placeProgram W.p = .ok (W.placed, t) := by
    unfold lowerProgram at hl
    split at hl
    · cases hl
    cases h : placeProgram W.p with
    | error e => rw [h] at hl; exact absurd hl (by simp)
    | ok q => exact ⟨q.2, by simp [World.placed, h]⟩
  obtain ⟨t, hpp⟩ := hpp
  have hf : W.p.findSome? (fnCheck (loopTable W.p) W.placed) = none := by
    rw [List.findSome?_eq_none_iff]
    intro tf htf
    have c := hC tf htf
    exact fnCheck_none_of c.isScoped c.noSelf c.loopNamed (fun pf hpf hn => c.tmps pf ⟨hpf, hn⟩)
      c.short (fun pf hpf hn => hM tf htf pf ⟨hpf, hn⟩) (hF tf htf)
      fun pf hpf hn => hL tf htf pf ⟨hpf, hn⟩
  simp only [compileChecked, hl, hpp, hf, List.all_eq_true.mpr hT, ↓reduceIte]

/-- A world's code is the checked back end's, padded to its size: `World.Compiled`. -/
theorem compiled_of_checked {κ₀ : ℕ} {W : World κ₀}
    (h : compileChecked W.p = .ok (W.fns, W.slots))
    (hs : (assemble W.fns W.slots).size = 2 ^ W.logSize) : W.Compiled :=
  ⟨(compileChecked_ok h).1, hs⟩

end
end LeanVM.Compiler
