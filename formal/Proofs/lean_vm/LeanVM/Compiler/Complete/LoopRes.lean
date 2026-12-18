/-
  LeanVM.Compiler.Complete.LoopRes

  The loop-shape check's soundness: on a valid run of a program the checked back end accepts,
  every call site reserves its callee's run (`LoopRes`), and a fused dispatch calls no loop helper
  through at most `maxCells` slots.
-/

module

public import LeanVM.Compiler.Complete.Reserve
public import LeanVM.Core.Memory.StaticSound
import LeanVM.Core.Value.FieldBits

/-!
# The reservations of a checked program's calls

`loopRes_of_checked`: in the context of `ReserveStmt`'s call clause (an instance of a run on a
memory covering the honest writes, the `j`-th call of its path, taken or not, into the callee run `k`, a call site of
that callee whose argument cells hold the call's arguments), the call site's loop count is `k`'s
(`LoopRes`). `dispatch_static`: a fused dispatch's callees are no loop helpers, at most `maxCells`
of them. `loop_last_self`: a loop helper's path ends at its closing call.

The pieces:

* `startL_sound` (`startL`): on a path whose events hold, every call of `f` passes the constant
  `g^st` as its first argument.
* `skipL_sound` (`skipL`): on a path whose events hold, an untaken call of `f` passes the
  constant `g^s` as its second argument too (its guard, the sum of its first two arguments, is
  zero), and there is none for a callee of a constant count.
* `chain_run`: a valid run of a loop helper of main's loop shape (`loopShape`) from `g^a` is a
  chain (`chainLen`) of `L` iterations ending in its phantom, its end `g^(a + L)`, and `a + L` the
  constant exit bound if it has one below the order of `g` and above `a`. Each iteration's counter
  is the one before times `g` (`isStep_val`), its closing call taken until the counter reaches the
  end (`e_add_eq_zero_iff`), the first time below the order of `g` (`ofK_gpow_ne`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Core.Value
open LeanVM.Guest.Memory

public section

/-! ## The start of a loop's calls -/

section Start

variable {rd : Reader} {σ : Val} {f : FnId} {st : ℕ}

/-- The first argument of a call is the value of `g^st`, `st < 2^20`. -/
def StartP (σ : Val) (st : ℕ) (args : List V) : Prop :=
  ∃ a, args.head? = some a ∧ σ a = ofK (addressOfIndex st) ∧ st < 2 ^ 20

/-- The constants `env` hold under `σ`. -/
def EnvHolds (σ : Val) (env : List (V × E)) : Prop := ∀ q ∈ env, σ q.1 = q.2

/-- What `start_sound` concludes of an outcome: if its events hold, its calls of `f` start at
`g^st`. -/
def StartOut (rd : Reader) (σ : Val) (f : FnId) (st : ℕ) (o : Out) : Prop :=
  (∀ e ∈ o.evs, e.Holds rd σ) → ∀ args rets, Ev.call f args rets ∈ o.evs → StartP σ st args

theorem evs_pre_mem {es : List Ev} {e : Ev} : ∀ {o : Out}, e ∈ (o.pre es).evs → e ∈ es ∨ e ∈ o.evs
  | .fall _, h => by simpa only [Out.pre, Out.evs, List.mem_append] using h
  | .ret _ _, h => by simpa only [Out.pre, Out.evs, List.mem_append] using h
  | .stuck, h => by simp [Out.pre, Out.evs] at h

theorem mem_evs_pre {es : List Ev} {e : Ev} : ∀ {o : Out}, e ∈ o.evs → e ∈ (o.pre es).evs
  | .fall _, h => by simp only [Out.pre, Out.evs, List.mem_append] at h ⊢; exact Or.inr h
  | .ret _ _, h => by simp only [Out.pre, Out.evs, List.mem_append] at h ⊢; exact Or.inr h
  | .stuck, h => by simp [Out.evs] at h

theorem evs_pre (es : List Ev) : ∀ o : Out, o = .stuck ∨ (o.pre es).evs = es ++ o.evs
  | .fall _ => Or.inr rfl
  | .ret _ _ => Or.inr rfl
  | .stuck => Or.inl rfl

theorem startArg_sound {env : List (V × E)} (henv : EnvHolds σ env) {args : List V}
    (h : startArg st env args = true) : StartP σ st args := by
  unfold startArg at h
  rcases ha : args.head? with _ | a
  · simp [ha] at h
  · rcases hl : lookupV a env with _ | w
    · simp [ha, hl] at h
    · simp only [ha, hl, Option.any_some] at h
      have hc := constOk_spec h
      exact ⟨a, ha, (henv _ (lookupV_mem hl)).trans hc.1, hc.2⟩

theorem pick_evs {x : V} {args rets : List V} {e : Ev} : ∀ (gs : List FnId) (j : ℕ),
    e ∈ (pick σ x args rets j gs).evs → ∃ g ∈ gs, e = .call g args rets
  | [], _, h => by simp [pick, Out.evs] at h
  | g :: gs, j, h => by
      unfold pick at h
      split_ifs at h
      · simp only [Out.evs, List.mem_singleton] at h
        exact ⟨g, List.mem_cons_self, h⟩
      · obtain ⟨g', hg', rfl⟩ := pick_evs gs (j + 1) h
        exact ⟨g', List.mem_cons_of_mem _ hg', rfl⟩

theorem envAfter_cases (env : List (V × E)) (s : Stmt) :
    envAfter env s = env ∨ ∃ x w, s = .atom (.const x w) ∧ envAfter env s = (x, w) :: env := by
  cases s with
  | atom a =>
      cases a with
      | const x w => exact Or.inr ⟨x, w, rfl, rfl⟩
      | _ => exact Or.inl rfl
  | _ => exact Or.inl rfl

mutual
theorem startS_sound : ∀ (s : Stmt) (env : List (V × E)), EnvHolds σ env →
    startS f st env s = true → StartOut rd σ f st (walk1 σ s)
  | .atom _, _, _, _, _, _, _, he => by simp [walk1, Out.evs] at he
  | .ite c z n, env, henv, h, hh, args, rets, he => by
      simp only [startS, Bool.and_eq_true] at h
      rw [walk1] at hh he
      rcases evs_pre_mem he with he | he
      · simp at he
      · by_cases h0 : σ c = 0
        · simp only [h0, ↓reduceIte] at hh he
          exact startL_sound z env henv h.1 (fun e he' => hh e (mem_evs_pre he')) args rets he
        · simp only [h0, ↓reduceIte] at hh he
          exact startL_sound n env henv h.2 (fun e he' => hh e (mem_evs_pre he')) args rets he
  | .match_ x arms, env, henv, h, hh, args, rets, he => by
      rw [walk1] at hh he
      exact startA_sound x arms 0 env henv h hh args rets he
  | .call g a r, env, henv, h, _, args, rets, he => by
      simp only [walk1, Out.evs, List.mem_singleton, Ev.call.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [startS, bne_self_eq_false, Bool.false_or] at h
      exact startArg_sound henv h
  | .callIf c g a, env, henv, h, _, args, rets, he => by
      simp only [walk1, Out.evs, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with he | he
      · cases he
      · by_cases h0 : σ c = 0
        · simp only [h0, ↓reduceIte] at he; cases he
        · simp only [h0, ↓reduceIte, Ev.call.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          simp only [startS, bne_self_eq_false, Bool.false_or] at h
          exact startArg_sound henv h
  | .dispatch x gs a r, env, henv, h, _, args, rets, he => by
      rw [walk1] at he
      obtain ⟨g, hg, he⟩ := pick_evs gs 0 he
      simp only [Ev.call.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hc : gs.contains f = true := List.contains_iff_mem.mpr hg
      simp only [startS, hc, Bool.not_true, Bool.false_or] at h
      exact startArg_sound henv h
  | .ret _, _, _, _, _, _, _, he => by simp [walk1, Out.evs] at he

theorem startL_sound : ∀ (ss : List Stmt) (env : List (V × E)), EnvHolds σ env →
    startL f st env ss = true → StartOut rd σ f st (walk σ ss)
  | [], _, _, _, _, _, _, he => by simp [walk, Out.evs] at he
  | s :: ss, env, henv, h, hh, args, rets, he => by
      simp only [startL, Bool.and_eq_true] at h
      rw [walk] at hh he
      rcases hw1 : walk1 σ s with es1 | ⟨es1, vs⟩ | _
      · rw [hw1, Out.seq] at hh he
        rcases evs_pre es1 (walk σ ss) with hst | heq
        · rw [hst] at he; simp [Out.pre, Out.evs] at he
        · rw [heq] at hh he
          have hh1 : ∀ e ∈ es1, e.Holds rd σ := fun e h' => hh e (List.mem_append_left _ h')
          rcases List.mem_append.mp he with he | he
          · exact startS_sound s env henv h.1 (by rw [hw1]; exact hh1) args rets (by rw [hw1]; exact he)
          · have henv' : EnvHolds σ (envAfter env s) := by
              rcases envAfter_cases env s with he' | ⟨x, w, rfl, he'⟩
              · rw [he']; exact henv
              · rw [he']
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · simp only [walk1, Out.fall.injEq] at hw1
                  exact hh1 (.atom (.const x w)) (by rw [← hw1]; exact List.mem_singleton_self _)
                · exact henv q hq
            exact startL_sound ss _ henv' h.2 (fun e h' => hh e (List.mem_append_right _ h'))
              args rets he
      · rw [hw1, Out.seq] at hh he
        exact startS_sound s env henv h.1 (by rw [hw1]; exact hh) args rets (by rw [hw1]; exact he)
      · rw [hw1, Out.seq] at he; simp [Out.evs] at he

theorem startA_sound (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) (env : List (V × E)),
    EnvHolds σ env → startA f st env arms = true → StartOut rd σ f st (walkArms σ x j arms)
  | [], _, _, _, _, _, _, _, he => by simp [walkArms, Out.evs] at he
  | a :: as, j, env, henv, h, hh, args, rets, he => by
      simp only [startA, Bool.and_eq_true] at h
      rw [walkArms] at hh he
      by_cases hx : σ x = ofK (addressOfIndex j)
      · simp only [hx, ↓reduceIte] at hh he
        exact startL_sound a env henv h.1 hh args rets he
      · simp only [hx, ↓reduceIte] at hh he
        exact startA_sound x as (j + 1) env henv h.2 hh args rets he
end

/-- A taken call of a path is one of its events. -/
theorem call_mem_of_calls {es : List Ev} {j : ℕ} {c : Call} (hc : (calls es)[j]? = some c)
    (ht : c.taken = true) : Ev.call c.f c.args c.rets ∈ es := by
  obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hc)
  cases e with
  | call g a r => cases hce; exact he
  | skip g a => cases hce; cases ht
  | _ => cases hce

/-- An untaken call of a path is one of its events. -/
theorem skip_mem_of_calls {es : List Ev} {j : ℕ} {c : Call} (hc : (calls es)[j]? = some c)
    (ht : c.taken = false) : Ev.skip c.f c.args ∈ es := by
  obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hc)
  cases e with
  | call g a r => cases hce; cases ht
  | skip g a => cases hce; exact he
  | _ => cases hce

/-! ## The untaken calls of a loop -/

/-- The `add` atoms `ads` hold under `σ`. -/
def AddsHold (σ : Val) (ads : List (V × V × V)) : Prop := ∀ q ∈ ads, σ q.1 = σ q.2.1 + σ q.2.2

/-- What `skip_sound` concludes of an outcome: if its events hold, its untaken calls of `f` pass
as their second argument the constant `g^s` for `st = some s`, and there are none for
`st = none`. -/
def SkipOut (rd : Reader) (σ : Val) (f : FnId) (st : Option ℕ) (o : Out) : Prop :=
  (∀ e ∈ o.evs, e.Holds rd σ) → ∀ args, Ev.skip f args ∈ o.evs →
    ∃ s, st = some s ∧ ∃ a0 a1 rest, args = a0 :: a1 :: rest ∧ σ a1 = ofK (addressOfIndex s) ∧
      s < 2 ^ 20

theorem sameV_sound {env : List (V × E)} (henv : EnvHolds σ env) {a b : V}
    (h : sameV env a b = true) : σ a = σ b := by
  unfold sameV at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2]
  · rcases ha : lookupV a env with _ | w
    · simp [ha] at h
    rcases hb : lookupV b env with _ | w'
    · simp [ha, hb] at h
    simp only [ha, hb, sameW, Bool.and_eq_true, decide_eq_true_eq] at h
    have hw : w = w' := E.ext fun i => by
      match i with
      | ⟨0, _⟩ => exact h.1.1
      | ⟨1, _⟩ => exact h.1.2
      | ⟨2, _⟩ => exact h.2
    have h1 : σ a = w := henv _ (lookupV_mem ha)
    have h2 : σ b = w' := henv _ (lookupV_mem hb)
    rw [h1, h2, hw]

theorem guardOk_sound {env : List (V × E)} {ads : List (V × V × V)} (henv : EnvHolds σ env)
    (hads : AddsHold σ ads) {cv : V} {args : List V} (h : guardOk env ads cv args = true)
    (h0 : σ cv = 0) : ∃ a0 a1 rest, args = a0 :: a1 :: rest ∧ σ a1 = σ a0 := by
  rcases hl : lookupV cv ads with _ | ⟨x, y⟩
  · rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [guardOk, hl] at h
  rcases args with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
  · simp [guardOk] at h
  · simp [guardOk] at h
  simp only [guardOk, hl, Bool.or_eq_true, Bool.and_eq_true] at h
  have hxy : σ x = σ y := by
    have := hads _ (lookupV_mem hl)
    exact e_add_eq_zero_iff.mp (this.symm.trans h0)
  refine ⟨a0, a1, rest, rfl, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← sameV_sound henv h2, ← sameV_sound henv h1, hxy]
  · rw [← sameV_sound henv h1, ← sameV_sound henv h2, hxy]

theorem addsAfter_cases (ads : List (V × V × V)) (s : Stmt) :
    addsAfter ads s = ads ∨ ∃ d a b, s = .atom (.add d a b) ∧ addsAfter ads s = (d, a, b) :: ads := by
  cases s with
  | atom a =>
      cases a with
      | add d a b => exact Or.inr ⟨d, a, b, rfl, rfl⟩
      | _ => exact Or.inl rfl
  | _ => exact Or.inl rfl

mutual
theorem skipS_sound {st : Option ℕ} : ∀ (s : Stmt) (env : List (V × E)) (ads : List (V × V × V)),
    EnvHolds σ env → AddsHold σ ads → skipS f st env ads s = true → SkipOut rd σ f st (walk1 σ s)
  | .atom _, _, _, _, _, _, _, _, he => by simp [walk1, Out.evs] at he
  | .ite c z n, env, ads, henv, hads, h, hh, args, he => by
      simp only [skipS, Bool.and_eq_true] at h
      rw [walk1] at hh he
      rcases evs_pre_mem he with he | he
      · simp at he
      · by_cases h0 : σ c = 0
        · simp only [h0, ↓reduceIte] at hh he
          exact skipL_sound z env ads henv hads h.1 (fun e he' => hh e (mem_evs_pre he')) args he
        · simp only [h0, ↓reduceIte] at hh he
          exact skipL_sound n env ads henv hads h.2 (fun e he' => hh e (mem_evs_pre he')) args he
  | .match_ x arms, env, ads, henv, hads, h, hh, args, he => by
      rw [walk1] at hh he
      exact skipA_sound x arms 0 env ads henv hads h hh args he
  | .call _ _ _, _, _, _, _, _, _, _, he => by simp [walk1, Out.evs] at he
  | .callIf c g a, env, ads, henv, hads, h, _, args, he => by
      simp only [walk1, Out.evs, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with he | he
      · cases he
      · by_cases h0 : σ c = 0
        · simp only [h0, ↓reduceIte, Ev.skip.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [skipS, bne_self_eq_false, Bool.false_or] at h
          cases st with
          | none => simp at h
          | some s =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨a', ha', hσ, hs⟩ := startArg_sound henv h.1
              obtain ⟨a0, a1, rest, rfl, h10⟩ := guardOk_sound henv hads h.2 h0
              simp only [List.head?_cons, Option.some.injEq] at ha'
              exact ⟨s, rfl, a0, a1, rest, rfl, h10.trans (by rw [ha']; exact hσ), hs⟩
        · simp only [h0, ↓reduceIte] at he; cases he
  | .dispatch x gs a r, _, _, _, _, _, _, _, he => by
      rw [walk1] at he
      obtain ⟨g, -, he⟩ := pick_evs gs 0 he
      cases he
  | .ret _, _, _, _, _, _, _, _, he => by simp [walk1, Out.evs] at he

theorem skipL_sound {st : Option ℕ} : ∀ (ss : List Stmt) (env : List (V × E))
    (ads : List (V × V × V)), EnvHolds σ env → AddsHold σ ads → skipL f st env ads ss = true →
    SkipOut rd σ f st (walk σ ss)
  | [], _, _, _, _, _, _, _, he => by simp [walk, Out.evs] at he
  | s :: ss, env, ads, henv, hads, h, hh, args, he => by
      simp only [skipL, Bool.and_eq_true] at h
      rw [walk] at hh he
      rcases hw1 : walk1 σ s with es1 | ⟨es1, vs⟩ | _
      · rw [hw1, Out.seq] at hh he
        rcases evs_pre es1 (walk σ ss) with hst | heq
        · rw [hst] at he; simp [Out.pre, Out.evs] at he
        · rw [heq] at hh he
          have hh1 : ∀ e ∈ es1, e.Holds rd σ := fun e h' => hh e (List.mem_append_left _ h')
          rcases List.mem_append.mp he with he | he
          · exact skipS_sound s env ads henv hads h.1 (by rw [hw1]; exact hh1) args
              (by rw [hw1]; exact he)
          · have henv' : EnvHolds σ (envAfter env s) := by
              rcases envAfter_cases env s with he' | ⟨x, w, rfl, he'⟩
              · rw [he']; exact henv
              · rw [he']
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · simp only [walk1, Out.fall.injEq] at hw1
                  exact hh1 (.atom (.const x w)) (by rw [← hw1]; exact List.mem_singleton_self _)
                · exact henv q hq
            have hads' : AddsHold σ (addsAfter ads s) := by
              rcases addsAfter_cases ads s with he' | ⟨d, a, b, rfl, he'⟩
              · rw [he']; exact hads
              · rw [he']
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · simp only [walk1, Out.fall.injEq] at hw1
                  exact hh1 (.atom (.add d a b)) (by rw [← hw1]; exact List.mem_singleton_self _)
                · exact hads q hq
            exact skipL_sound ss _ _ henv' hads' h.2 (fun e h' => hh e (List.mem_append_right _ h'))
              args he
      · rw [hw1, Out.seq] at hh he
        exact skipS_sound s env ads henv hads h.1 (by rw [hw1]; exact hh) args (by rw [hw1]; exact he)
      · rw [hw1, Out.seq] at he; simp [Out.evs] at he

theorem skipA_sound {st : Option ℕ} (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ)
    (env : List (V × E)) (ads : List (V × V × V)), EnvHolds σ env → AddsHold σ ads →
    skipA f st env ads arms = true → SkipOut rd σ f st (walkArms σ x j arms)
  | [], _, _, _, _, _, _, _, _, he => by simp [walkArms, Out.evs] at he
  | a :: as, j, env, ads, henv, hads, h, hh, args, he => by
      simp only [skipA, Bool.and_eq_true] at h
      rw [walkArms] at hh he
      by_cases hx : σ x = ofK (addressOfIndex j)
      · simp only [hx, ↓reduceIte] at hh he
        exact skipL_sound a env ads henv hads h.1 hh args he
      · simp only [hx, ↓reduceIte] at hh he
        exact skipA_sound x as (j + 1) env ads henv hads h.2 hh args he
end

end Start

/-! ## A loop's run -/

theorem kidsValid_snoc {P : Core.Program} {rd : Reader} {σ : Val} :
    ∀ {cs : List Call} {c : Call} {ks : List Tree}, Tree.KidsValid P rd σ (cs ++ [c]) ks →
      ∃ ks1 k, ks = ks1 ++ [k] ∧ k.name = c.f ∧
        (if c.taken then k.Valid P rd (c.args.map σ) (c.rets.map σ)
          else (∃ f σ', k = .phantom f σ') ∧ Phantom P k (c.args.map σ))
  | [], _, [], h => h.elim
  | [], _, [k], ⟨hn, hv, _⟩ => ⟨[], k, rfl, hn, hv⟩
  | [], _, _ :: _ :: _, ⟨_, _, h⟩ => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, k :: _, ⟨_, _, h⟩ => by
      obtain ⟨ks1, k', rfl, h1, h2⟩ := kidsValid_snoc h
      exact ⟨k :: ks1, k', rfl, h1, h2⟩

/-- The callee of each frame set up: a valid run for an entered call, a phantom for another. -/
theorem kid_get {P : Core.Program} {rd : Reader} {σ : Val} :
    ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rd σ cs ks → ∀ (i : ℕ) (c : Call),
      cs[i]? = some c → ∃ k, ks[i]? = some k ∧ k.name = c.f ∧
        (if c.taken then k.Valid P rd (c.args.map σ) (c.rets.map σ)
          else (∃ f σ', k = .phantom f σ') ∧ Phantom P k (c.args.map σ))
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, k :: _, ⟨hn, hk, _⟩, 0, _, hc => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨k, rfl, hn, hk⟩
  | _ :: _, _ :: _, ⟨_, _, h⟩, i + 1, c, hc => by
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact kid_get h i c hc

theorem chainLenLast_snoc (f : FnId) : ∀ (ks : List Tree) (k : Tree),
    chainLenLast f (ks ++ [k]) = chainLen f k
  | [], k => by rw [List.nil_append, chainLenLast]
  | [k'], k => by rw [List.cons_append, List.nil_append, chainLenLast, chainLenLast]
  | k' :: k'' :: ks, k => by
      rw [List.cons_append, List.cons_append, chainLenLast, ← List.cons_append]
      exact chainLenLast_snoc f (k'' :: ks) k

/-- **A loop's run**: a valid run of a loop helper of the loop shape at the end `endc`, from the
counter `g^a`, is a chain of `L` iterations ending in its phantom, its end `g^(a + L)`, `a + L`
the constant end if it has one, above `a` and below the order of `g`. -/
theorem chain_run {P : Core.Program} {rd : Reader} {f : FnId} {fn : Fn} {endc : Option ℕ}
    {pre : List Stmt} (hf : P.find? f = some fn) (hs : loopShape fn endc = some pre) :
    ∀ (n : ℕ) (t : Tree) (args rets : List E) (a : ℕ), t.count ≤ n → t.Valid P rd args rets →
      t.name = f → args.getD 0 0 = ofK (addressOfIndex a) →
      (∀ e, endc = some e → a < e ∧ e < 2 ^ 64 - 1) →
      ∃ L, chainLen f t = some L ∧ endOf endc args = ofK (addressOfIndex (a + L)) ∧
        ∀ e, endc = some e → a + L = e
  | 0, t, _, _, _, hc, _, _, _, _ => by have := count_pos t; omega
  | _ + 1, .phantom .., _, _, _, _, hv, _, _, _ => hv.elim
  | n + 1, .node f' σ bufs kids, args, rets, a, hc, hv, hn, h0, hord => by
      simp only [Tree.name] at hn
      subst hn
      obtain ⟨fn', hf', hp, es, vs, hw, -, hes, hk⟩ := hv
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      have hname := Program.id_of_find? hf
      obtain ⟨c, i', p0, prest, hps, hbody, hnr, hst, x, y, hadd, hxy⟩ := loopShape_spec hs
      rw [hname] at hbody
      rw [hbody, walk_append] at hw
      rcases walk_noRet (σ := σ) pre hnr with ⟨es1, hw1⟩ | hw1
      swap
      · rw [hw1] at hw; simp [Out.seq] at hw
      rw [hw1] at hw
      have hwt : walk σ [.callIf c f' (i' :: prest), .ret []] =
          .ret [.inK c, if σ c = 0 then .skip f' (i' :: prest) else .call f' (i' :: prest) []] [] := by
        simp [walk, walk1, Out.seq, Out.pre]
      rw [hwt] at hw
      simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hes1 : HoldsAll rd σ es1 := fun e he => hes e (List.mem_append_left _ he)
      have hcalls : calls [Ev.inK c, if σ c = 0 then .skip f' (i' :: prest)
          else .call f' (i' :: prest) []] = [⟨f', i' :: prest, [], !decide (σ c = 0)⟩] := by
        by_cases h0c : σ c = 0 <;> simp only [h0c, ↓reduceIte, decide_true, decide_false,
          Bool.not_true, Bool.not_false] <;> rfl
      rw [calls_append', hcalls] at hk
      obtain ⟨ks1, tk, rfl, htn, htv⟩ := kidsValid_snoc hk
      have hargs : args = σ p0 :: prest.map σ := by rw [← hp, hps, List.map_cons]
      have hp0 : σ p0 = ofK (addressOfIndex a) := by rw [← h0, hargs]; rfl
      have hi' : σ i' = ofK (addressOfIndex (a + 1)) := by
        rw [isStep_val hnr hw1 hes1 hst, hp0, ← ofK_mul, gpow_succ']
      have hyv : ∀ {z : V}, isEnd pre prest.head? endc z = true → σ z = endOf endc args := by
        intro z hz
        obtain ⟨h1, h2⟩ := isEnd_val hnr hw1 hes1 hz
        cases endc with
        | some e' => exact h2 e' rfl
        | none =>
            have := h1 rfl
            cases prest with
            | nil => cases this
            | cons y' ys =>
                simp only [List.head?_cons, Option.some.injEq] at this
                subst this
                simp [endOf, hargs]
      have hcv : σ c = σ x + σ y := defAtom_holds hnr hw1 hes1 hadd
      have hc0 : σ c = 0 ↔ ofK (addressOfIndex (a + 1)) = endOf endc args := by
        rw [hcv, e_add_eq_zero_iff]
        rcases hxy with ⟨hsx, hey⟩ | ⟨hsy, hex⟩
        · rw [isStep_val hnr hw1 hes1 hsx, hp0, ← ofK_mul, gpow_succ', hyv hey]
        · rw [isStep_val hnr hw1 hes1 hsy, hp0, ← ofK_mul, gpow_succ', hyv hex]
          exact eq_comm
      have hlast : chainLen f' (.node f' σ bufs (ks1 ++ [tk])) = (chainLen f' tk).map (· + 1) := by
        rw [chainLen, ite_eq_left rfl, chainLenLast_snoc]
      rw [hlast]
      by_cases h0c : σ c = 0
      · simp only [h0c, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htv
        obtain ⟨⟨g', σ', rfl⟩, -⟩ := htv
        simp only [Tree.name] at htn
        subst htn
        have hend := hc0.mp h0c
        refine ⟨1, by simp [chainLen], hend.symm, fun e he => ?_⟩
        obtain ⟨hae, heo⟩ := hord e he
        subst he
        by_contra hne
        exact Memory.ofK_gpow_ne (show a + 1 < e by omega) heo hend
      · simp only [h0c, decide_false, Bool.not_false, ↓reduceIte] at htv
        have hcnt : tk.count ≤ n := by
          have := countKids_le (k := tk) (ks := ks1 ++ [tk]) (by simp)
          rw [Tree.count] at hc
          omega
        have hget : ((i' :: prest).map σ).getD 0 0 = ofK (addressOfIndex (a + 1)) := by
          simpa using hi'
        have hendeq : endOf endc ((i' :: prest).map σ) = endOf endc args := by
          cases endc with
          | some _ => rfl
          | none => simp [endOf, hargs]
        have hord' : ∀ e, endc = some e → a + 1 < e ∧ e < 2 ^ 64 - 1 := by
          intro e he
          obtain ⟨hae, heo⟩ := hord e he
          refine ⟨?_, heo⟩
          rcases Nat.lt_or_ge (a + 1) e with h | h
          · exact h
          · exfalso
            apply h0c
            rw [hc0]
            subst he
            rw [show a + 1 = e by omega]
            rfl
        obtain ⟨L, hL, hE, hA⟩ := chain_run hf hs n tk _ _ (a + 1) hcnt htv htn hget hord'
        refine ⟨L + 1, by rw [hL]; rfl, ?_, fun e he => ?_⟩
        · rw [← hendeq, hE, show a + 1 + L = a + (L + 1) by omega]
        · have := hA e he
          omega

/-! ## The program's loops -/

variable {κ₀ : ℕ} {W : World κ₀}

/-- **A function of a checked program is a loop helper exactly when the loop table has it**: a
loop helper by its source is one by its name (`FnConds.loopNamed`), which the table holds. -/
theorem core_loop_eq (hc : compileChecked W.p = .ok (W.fns, W.slots)) (g : FnId) :
    W.core.loop g = (loopTable W.p).contains g := by
  rcases hf : W.core.find? g with _ | fn
  · rw [show W.core.loop g = false by simp [Program.loop, hf], eq_comm, Bool.eq_false_iff]
    intro hg
    obtain ⟨tf, htf, hid, -⟩ := loopTable_contains.mp hg
    unfold World.core Program.find? at hf
    have := List.find?_eq_none.mp hf tf.core (List.mem_map_of_mem htf)
    simp [hid] at this
  · obtain ⟨tf, htf, rfl, hid⟩ := core_find hf
    rw [Program.loop_of_find? hf, ← ((compileChecked_ok hc).2 W rfl tf htf).loopNamed]
    cases hn : isLoopName tf.name
    · rw [eq_comm, Bool.eq_false_iff]
      intro hg
      obtain ⟨tf', htf', hid', hl'⟩ := loopTable_contains.mp hg
      rw [eq_of_name (nodup_of_checked hc) htf' htf (hid'.trans hid.symm), hn] at hl'
      cases hl'
    · exact (loopTable_contains.mpr ⟨tf, htf, hid, hn⟩).symm

/-- A function the loop table lacks is no loop helper of a checked program. -/
theorem core_loop_false (hc : compileChecked W.p = .ok (W.fns, W.slots)) {g : FnId}
    (hg : (loopTable W.p).contains g = false) : W.core.loop g = false := by
  rw [core_loop_eq hc, hg]

/-- **A loop helper's path ends at its closing call**, taken or not. -/
theorem loop_last_self (hc : compileChecked W.p = .ok (W.fns, W.slots)) {tf : TracedFn}
    (htf : tf ∈ W.p) (hl : W.core.loop tf.core.id = true) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ tf.core.body = .ret es vs) :
    ∃ en e cl, es = en ++ [e] ∧ e.call? = some cl ∧ cl.f = tf.core.id := by
  have htl : tf.core.loop = true := by
    rcases hf : W.core.find? tf.core.id with _ | fn
    · simp [Program.loop, hf] at hl
    · obtain ⟨tf', htf', rfl, hid⟩ := core_find hf
      obtain rfl : tf' = tf := eq_of_name (nodup_of_checked hc) htf' htf hid
      rw [← Program.loop_of_find? hf]
      exact hl
  have hfn := (compileChecked_loop hc W rfl tf htf).1
  unfold loopFnB at hfn
  rw [htl, Bool.not_true, Bool.false_or] at hfn
  rcases hli : (loopTable W.p)[tf.core.id]? with _ | li
  · rw [hli] at hfn; cases hfn
  rw [hli] at hfn
  obtain ⟨pre, hpre⟩ := Option.isSome_iff_exists.mp hfn
  obtain ⟨c, i', p0, prest, -, hbody, hnr, -⟩ := loopShape_spec hpre
  rw [hbody, walk_append] at hw
  rcases walk_noRet (σ := σ) pre hnr with ⟨es1, hw1⟩ | hw1
  swap
  · rw [hw1] at hw; simp [Out.seq] at hw
  rw [hw1] at hw
  have hwt : walk σ [.callIf c tf.core.id (i' :: prest), .ret []] =
      .ret [.inK c, if σ c = 0 then .skip tf.core.id (i' :: prest)
        else .call tf.core.id (i' :: prest) []] [] := by
    simp [walk, walk1, Out.seq, Out.pre]
  rw [hwt] at hw
  simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  refine ⟨es1 ++ [.inK c], if σ c = 0 then .skip tf.core.id (i' :: prest)
    else .call tf.core.id (i' :: prest) [], ⟨tf.core.id, i' :: prest, [], !decide (σ c = 0)⟩,
    by simp, ?_, rfl⟩
  by_cases h0 : σ c = 0 <;> simp [h0, Ev.call?]

/-- **A checked program's dispatches**: a fused dispatch calls no loop helper, through at most
`maxCells` slots. -/
theorem dispatch_static (hc : compileChecked W.p = .ok (W.fns, W.slots)) {tf : TracedFn}
    (htf : tf ∈ W.p) {pf : Placed} (hpa : World.PlacedAs W tf pf) {d : List FnId × Cell × Cell}
    (hd : d ∈ dispatchSites pf.fn.body) :
    (∀ g ∈ d.1, W.core.loop g = false) ∧ d.1.length ≤ LeanVM.Prover.Exec.maxCells := by
  have hL := ((compileChecked_loop hc W rfl tf htf).2 pf hpa)
  simp only [loopB, Bool.and_eq_true, List.all_eq_true] at hL
  have hd' := (hL.1.2 d hd).1
  simp only [dispatchOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Nat.ble_eq] at hd'
  exact ⟨fun g hg => core_loop_false hc (hd'.1 g hg), by unfold LeanVM.Prover.Exec.maxCells; exact hd'.2⟩

/-- **The reservation of a checked program's call is its callee's run**: in the context of
`ReserveStmt`'s call clause, the call site's loop count is the callee run's (`LoopRes`), for a
call taken or not (an untaken call's callee run is its phantom, of no iterations). -/
theorem loopRes_of_checked (hc : compileChecked W.p = .ok (W.fns, W.slots)) {hdr : E × E}
    {rd : Reader} {T : Tree} (h : HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [])
    {L : MemoryImage (logMem (T.total W.fsB))}
    (hL : LeanVM.Guest.Memory.Covers W.core W.fsB W.hdrB W.cellsB hdr T L)
    (h28 : logMem (T.total W.fsB) ≤ 28) {I : Memory.Inst}
    (hI : I ∈ honestInsts W.core W.fsB W.hdrB hdr T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {tf : TracedFn} (htf : tf ∈ W.p)
    (hname : tf.core.id = f) {pf : Placed} (hpa : World.PlacedAs W tf pf) {es : List Ev}
    {vs : List V} (hw : walk σ tf.core.body = .ret es vs) {j : ℕ} {c : Call} {k : Tree}
    {kp : ℕ × ℕ} (hcj : (calls es)[j]? = some c) (hk : kids[j]? = some k)
    (hkp : (kidPos W.fsB W.core.loop (I.fp, I.cur) f bufs (kids.map (Tree.sz W.fsB W.core.loop)))[j]? =
      some kp)
    {cs : CallSite} (hcs : cs ∈ callSites pf.fn.body) (hcf : cs.callee = c.f)
    (hcl : cs.args.length = c.args.length)
    (hargs : ∀ i (hi : i < c.args.length) (hi' : i < cs.args.length),
      LeanVM.Prover.Exec.refMem L (I.fp + cs.args[i]) = σ c.args[i]) :
    LoopRes W.core.loop (LeanVM.Prover.Exec.refMem L) I.fp cs k := by
  -- the instance runs `tf`'s body on the path `es`, its events holding
  obtain ⟨args, rets, hv⟩ : ∃ args rets, I.t.Valid W.core L.read args rets := by
    rcases hL.inst_good h.toHonest hI with hg | ⟨f', σ', hp⟩
    · exact hg
    · rw [ht] at hp; cases hp
  rw [ht] at hv
  obtain ⟨fn, hf, -, es', vs', hw', -, hes, hkv⟩ := hv
  obtain ⟨tf', htf', rfl, hname'⟩ := core_find hf
  obtain rfl : tf = tf' := (eq_of_name (nodup_of_checked hc) htf' htf (hname'.trans hname.symm)).symm
  rw [hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs' := by simpa using hw'
  -- the callee's run, or its phantom for an untaken call
  obtain ⟨k', hk', hkn, hkv'⟩ := kid_get hkv j c hcj
  rw [hk] at hk'
  obtain rfl := Option.some.inj hk'
  obtain ⟨fn2, hf2⟩ : ∃ fn2, W.core.find? c.f = some fn2 := by
    by_cases htk : c.taken = true
    · rw [ite_eq_left htk] at hkv'
      cases k with
      | phantom => exact hkv'.elim
      | node f2 σ2 bufs2 kids2 =>
          obtain ⟨fn2, hf2, -⟩ := hkv'
          simp only [Tree.name] at hkn
          exact ⟨fn2, hkn ▸ hf2⟩
    · rw [ite_eq_right htk] at hkv'
      obtain ⟨-, fn2, hf2, -⟩ := hkv'
      exact ⟨fn2, hkn ▸ hf2⟩
  have hloop := core_loop_eq hc c.f
  obtain ⟨tf2, htf2, rfl, hname2⟩ := core_find hf2
  -- the checks
  have hsites := ((compileChecked_loop hc W rfl tf htf).2 pf hpa)
  simp only [loopB, Bool.and_eq_true, List.all_eq_true] at hsites
  have hsite := (hsites.1.1 cs hcs).1
  have hfn := (compileChecked_loop hc W rfl tf2 htf2).1
  unfold LoopRes
  unfold siteOk at hsite
  rcases hcl0 : cs.loop with _ | cnt
  · rw [hcl0] at hsite
    rw [hcf, hloop]
    simpa [hcf] using hsite
  rw [hcl0, Bool.and_eq_true] at hsite
  obtain ⟨hln, hsite⟩ := hsite
  rw [hcf] at hln hsite
  have hlp : W.core.loop c.f = true := hloop.trans hln
  -- the callee's shape at the table's end
  have htl : tf2.core.loop = true := by
    rw [← Program.loop_of_find? hf2]; exact hlp
  unfold loopFnB at hfn
  rw [htl, Bool.not_true, Bool.false_or, hname2] at hfn
  rcases hli : (loopTable W.p)[c.f]? with _ | li
  · rw [hli] at hfn; cases hfn
  rw [hli] at hfn hsite
  obtain ⟨pre, hpre⟩ := Option.isSome_iff_exists.mp hfn
  -- a taken call's start
  have hrun : c.taken = true → ∀ st, startL c.f st [] tf.core.body = true → StartP σ st c.args :=
    fun htk st hst => startL_sound (rd := L.read) tf.core.body []
      (fun _ h => (List.not_mem_nil h).elim) hst (by rw [hw]; exact hes) c.args c.rets
      (by rw [hw]; exact call_mem_of_calls hcj htk)
  -- an untaken call's end, its start
  have hskip : c.taken = false → ∀ st, skipL c.f st [] [] tf.core.body = true →
      ∃ s, st = some s ∧ ∃ a0 a1 rest, c.args = a0 :: a1 :: rest ∧
        σ a1 = ofK (addressOfIndex s) ∧ s < 2 ^ 20 :=
    fun htk st hst => skipL_sound (rd := L.read) tf.core.body [] []
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim) hst
      (by rw [hw]; exact hes) c.args (by rw [hw]; exact skip_mem_of_calls hcj htk)
  have hstart : ∀ st, StartP σ st c.args →
      (c.args.map σ).getD 0 0 = ofK (addressOfIndex st) := by
    rintro st ⟨a, ha, hσ, -⟩
    cases hca : c.args with
    | nil => rw [hca] at ha; cases ha
    | cons a' as =>
        rw [hca] at ha
        simp only [List.head?_cons, Option.some.injEq] at ha
        subst ha
        simpa using hσ
  have hcnt : k.count ≤ k.count := le_rfl
  cases cnt with
  | constant n =>
      rcases hhi : li.hi with _ | hi
      · simp [hhi] at hsite
      simp only [hhi, Option.map_some, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hsite
      obtain ⟨⟨⟨⟨h2n, hnh⟩, hho⟩, hst⟩, hsk⟩ := hsite
      by_cases htk : c.taken = true
      swap
      · obtain ⟨s, hs, -⟩ := hskip (by simpa using htk) none hsk
        cases hs
      rw [ite_eq_left htk] at hkv'
      rw [hhi] at hpre
      obtain ⟨L, hL, -, hA⟩ := chain_run hf2 hpre k.count k _ _ (hi + 1 - n) hcnt hkv' hkn
        (hstart _ (hrun htk _ hst)) (fun e he => by cases he; exact ⟨by omega, hho⟩)
      have := hA hi rfl
      exact ⟨hcf ▸ hlp, L, hcf ▸ hL, by omega⟩
  | bound cell st =>
      rcases hhi : li.hi with _ | hi
      swap
      · simp [hhi] at hsite
      simp only [hhi, Option.map_some, Bool.and_eq_true, beq_iff_eq] at hsite
      obtain ⟨⟨hcell, hst⟩, hsk⟩ := hsite
      -- the end, in the call's second argument cell
      have h1 : 1 < cs.args.length := by
        by_contra hlt
        rw [List.getElem?_eq_none (by omega)] at hcell
        cases hcell
      have hcell' : cs.args[1] = cell := by
        rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hcell
        exact hcell
      by_cases htk : c.taken = true
      swap
      · -- untaken: the phantom, its end the start
        obtain ⟨s, hs, a0, a1, rest, hca, ha1, hs20⟩ := hskip (by simpa using htk) (some st) hsk
        obtain rfl := Option.some.inj hs
        rw [ite_eq_right htk] at hkv'
        obtain ⟨⟨g', σ', rfl⟩, -⟩ := hkv'
        simp only [Tree.name] at hkn
        subst hkn
        have hget : ∀ hi : 1 < c.args.length, c.args[1] = a1 := by intro hi; simp [hca]
        refine ⟨hcf ▸ hlp, 0, by rw [hcf]; simp [chainLen], ?_, ?_⟩
        · rw [← hcell', hargs 1 (by omega) h1, hget, ha1, Nat.add_zero]
        · unfold LeanVM.Prover.Exec.maxCells
          omega
      rw [ite_eq_left htk] at hkv'
      rw [hhi] at hpre
      have hsp := hrun htk _ hst
      obtain ⟨L, hL, hE, -⟩ := chain_run hf2 hpre k.count k _ _ st hcnt hkv' hkn
        (hstart _ hsp) (fun e he => by cases he)
      refine ⟨hcf ▸ hlp, L, hcf ▸ hL, ?_, ?_⟩
      · rw [← hcell', hargs 1 (by omega) h1]
        simp only [endOf] at hE
        rw [← hE]
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show 1 < c.args.length by omega)]
      · -- within `maxCells`: the run's frames fit the memory, two words each at least
        have hTU := le_two_pow_logMem (T.total W.fsB)
        have hU : 2 ^ logMem (T.total W.fsB) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) h28
        obtain ⟨J, hJ, hJt, hJfp, -⟩ := honest_kid hI (by rw [ht]; exact hk)
        have hfps := honest_kidFps hI
        rw [ht] at hfps
        rw [hfps, List.getElem?_map] at hJfp
        simp only [Memory.Tree.name, Memory.Tree.bufs, Memory.Tree.kids, hkp, Option.map_some,
          Option.some.injEq] at hJfp
        have hJend := (honest_end hJ).1
        rw [hJt, ← hJfp] at hJend
        have h2 := h.cells.two_le J hJ
        rw [hJt] at h2
        have hblk := block_chain (fs := W.fsB) hlp k L (hcf ▸ hL)
        have hfs : W.fsB c.f = k.fsz W.fsB := by
          cases k with
          | phantom => exact hkv'.elim
          | node f2 σ2 bufs2 kids2 =>
              simp only [Tree.name] at hkn
              simp [Tree.fsz, hkn]
        have hmul : 2 * L ≤ W.fsB c.f * L := Nat.mul_le_mul_right L (hfs ▸ h2)
        obtain ⟨-, -, -, hst20⟩ := hsp
        unfold LeanVM.Prover.Exec.maxCells
        omega

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.loopRes_of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.loopRes_of_checked

/-- info: 'LeanVM.Compiler.Complete.dispatch_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.dispatch_static

/-- info: 'LeanVM.Compiler.Complete.loop_last_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.loop_last_self
