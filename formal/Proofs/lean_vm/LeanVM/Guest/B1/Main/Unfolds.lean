/-
  LeanVM.Guest.B1.Main.Unfolds

  A call relation that unfolds, and the loops under it.
-/

module

public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.B1.Main.LoopsShared
public import LeanVM.Guest.B1.Digest.Steps
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.Value.Bits

/-!
# Loops under a call relation that unfolds

A call relation **unfolds** (`Unfolds`) when a call holds only where the callee's body does at
some valuation, its calls in the same relation. `loop_stepC`, `loop_soundC` are
`loop_stepF`, `loop_sound` under such a relation, `guard_soundC` a `guardOk` block's call under it; `loop_stepV`, `body_ofV` read the
body at a frame map's valuation (`UnfoldsV`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-- **A call relation of the program that unfolds**: a call holds only when the callee's body
holds at some valuation of its parameters, its own calls in the same relation. -/
def Unfolds (rd : Reader) (C : CallRel) : Prop :=
  ∀ f args rets, C f args rets → ∃ (fn : Fn) (σ : Val), coreProgram.find? f = some fn ∧
    fn.params.map σ = args ∧ Stmt.HoldsList C rd σ fn.body False (fun rs => rs = rets)

/-- A call relation unfolding at a frame map unfolds. -/
theorem unfolds_of_V {rd : Reader} {C : CallRel} {V : FrameMap} (h : UnfoldsV rd C V) :
    Unfolds rd C := fun f args rets hc => by
  obtain ⟨fn, hf, hp, hb⟩ := h f args rets hc
  exact ⟨fn, V f args rets, hf, hp, hb⟩

variable {rd : Reader} {C : CallRel}

/-- `loop_sound` under `C`. -/
theorem loop_soundC {f : FnId} {ps : List E} {N : E} {m : ℕ} {B : E → Prop}
    (hm : m < ordG) (hN : N = gen ^ m)
    (hstep : ∀ x, C f (x :: ps) [] → B x ∧ (x * gen + N ≠ 0 → C f (x * gen :: ps) []))
    (h : 1 + N ≠ 0 → C f (1 :: ps) []) : ∀ j < m, B (gen ^ j) := by
  have key : ∀ t k, k + t = m → C f (gen ^ k :: ps) [] → ∀ j, k ≤ j → j < m → B (gen ^ j) := by
    intro t
    induction t with
    | zero => intro k hk _ j h1 h2; omega
    | succ t ih =>
      intro k hk hrun j h1 h2
      obtain ⟨hB, hnext⟩ := hstep _ hrun
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hB
      · have hne : gen ^ k * gen + N ≠ 0 := by
          intro he
          rw [gen_pow_add_eq_zero_iff, hN] at he
          have := gen_pow_inj hm (by unfold ordG at hm; omega) he
          omega
        have := hnext hne
        rw [gen_pow_mul_gen] at this
        exact ih (k + 1) (by omega) this j hlt h2
  intro j hj
  have h1 := h (by rw [hN]; exact one_add_gen_pow_ne_zero (by omega) hm)
  rw [← pow_zero gen] at h1
  exact key m 0 (by omega) h1 j (Nat.zero_le j) hj

/-- A `guardOk` block's call holds under `C` while `1 + N ≠ 0`. -/
theorem guard_soundC {σ : Val} {P : List Stmt} {gc : V} {f : FnId} {one N : V}
    {rest : List V} (h : guardOk P gc f one N rest = true)
    (hall : ∀ s ∈ P, Stmt.Holds C rd σ s True (fun rs => rs = [])) :
    1 + σ N ≠ 0 → C f (1 :: σ N :: rest.map σ) [] := by
  simp only [guardOk, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ha⟩, h1⟩ := h
  have hat := atoms_of_flat hall
  have hcall := callIf_of_flat hall hc
  split at ha
  · rename_i p q hpq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨hp1, rfl⟩ := ha
    intro hne
    have hgc : σ gc = 1 + σ q := by rw [addOf_sound hpq hat, const_sound hp1 hat, word_one]
    have := hcall.2 (by rw [hgc]; exact hne)
    rwa [List.map_cons, List.map_cons, const_sound h1 hat, word_one] at this
  · exact absurd ha (by simp)

/-- **A loop helper's body at a valuation**: its counter and other parameters, its block, and,
while `x·g ≠ N`, the call at `x·g`. -/
theorem loop_of_body {f : FnId} {fn : Fn} (hok : loopShapeF fn f = true) {x : E} {ps : List E}
    {σ : Val} (hp : fn.params.map σ = x :: ps)
    (hb : Stmt.HoldsList C rd σ fn.body False (fun rs => rs = [])) :
    σ (V.n 0) = x ∧ fn.params.tail.map σ = ps ∧
      (∀ s ∈ loopPre fn, Stmt.Holds C rd σ s True (fun rs => rs = [])) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h2, hpar⟩, hok⟩ := hok
  unfold loopPre
  split at hok
  · rename_i pre c g args hsl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hgf, hlen⟩, htail⟩, hg⟩, hc⟩ := hok
    obtain ⟨hbody, hflat⟩ := splitLoopF_eq hsl
    rw [hbody] at hb
    obtain ⟨hall, -, hcall⟩ := holds_loopBodyF hflat hb
    have hat := atoms_of_flat hall
    obtain ⟨hx0, hps, hN⟩ := loop_params h2 hpar hp
    refine ⟨hx0, hps, by simpa [hsl] using hall, fun hne => ?_⟩
    split at hc
    · rename_i p q hpq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hp', rfl⟩ := hc
      have hcv : σ c = x * gen + ps.headD 0 := by
        rw [addOf_sound hpq hat, genMul_sound hp' hat, hx0, hN]
      have := hcall (by rw [hcv]; exact hne)
      have hargs := loop_args hlen h2 hg hat htail hx0 hps
      rwa [hargs, hgf] at this
    · exact absurd hc (by simp)
  · exact absurd hok (by simp)

/-- `loop_stepF` under a call relation that unfolds. -/
theorem loop_stepC (hC : Unfolds rd C) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hok : loopShapeF fn f = true) {x : E} {ps : List E} (h : C f (x :: ps) []) :
    ∃ σ : Val, σ (V.n 0) = x ∧ fn.params.tail.map σ = ps ∧
      (∀ s ∈ loopPre fn, Stmt.Holds C rd σ s True (fun rs => rs = [])) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  obtain ⟨fn', σ, hf', hp, hb⟩ := hC _ _ _ h
  rw [hf] at hf'
  cases hf'
  exact ⟨σ, loop_of_body hok hp hb⟩

/-- **`loop_stepF` at the frame map's valuation** `Vm f (x :: ps) []`. -/
theorem loop_stepV {Vm : FrameMap} (hVm : UnfoldsV rd C Vm) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hok : loopShapeF fn f = true) {x : E} {ps : List E}
    (h : C f (x :: ps) []) :
    Vm f (x :: ps) [] (V.n 0) = x ∧ fn.params.tail.map (Vm f (x :: ps) []) = ps ∧
      (∀ s ∈ loopPre fn, Stmt.Holds C rd (Vm f (x :: ps) []) s True (fun rs => rs = [])) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  obtain ⟨fn', hf', hp, hb⟩ := hVm _ _ _ h
  rw [hf] at hf'
  cases hf'
  exact loop_of_body hok hp hb

/-- **The body of a called function at the frame map's valuation.** -/
theorem body_ofV {Vm : FrameMap} (hVm : UnfoldsV rd C Vm) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {args rets : List E} (h : C f args rets) :
    fn.params.map (Vm f args rets) = args ∧
      Stmt.HoldsList C rd (Vm f args rets) fn.body False (fun rs => rs = rets) := by
  obtain ⟨fn', hf', hp, hb⟩ := hVm _ _ _ h
  rw [hf] at hf'
  cases hf'
  exact ⟨hp, hb⟩

end
end LeanVM.Guest.B1.Main
