/-
  LeanVM.Guest.Budget.Shape

  A call tree's shape for counting: which callees a function enters, each counted by its static
  certificate at known arguments or by its own shape, and the bound such a tree's weight has.
-/

module

public import LeanVM.Guest.Budget.FlatShape
public import LeanVM.Guest.Budget.Weighs
public import LeanVM.Guest.Memory.StaticWords

/-!
# Counting a tree by its shape

A static certificate bounds a function whose loops end at constants or at its parameters, and a
dispatch by the sum of its arms' slopes. A function that reads a loop's end or a selector from
memory has none, or a loose one. Its tree is counted by its shape instead.

`Shp` is a shape: a call counted by its certificate at arguments of known exponents (`leaf`), a
loop helper's run between two known exponents (`loop`), a call whose entered callees have given
shapes in call order (`node`, with the words of its own `HeapBuf`s), and a call not entered
(`skip`).

* `Shp.Holds P s t`: the tree `t` has the shape `s`. A `node` is `FlatShape`, so a function's
  completeness gives it from its callees' trees.
* `Shp.eval α cert ω s`: the shape's bound from the certificates `cert` and the frames' weights
  `ω`, counting words when `α` holds (then a node's `HeapBuf`s, a loop's phantom frame and a call
  not entered, its tail frame, count too). `none` if a certificate is missing, a precondition fails
  or an argument it reads has no known exponent.
* `Shp.weight_le`: a valid tree of a shape weighs at most the shape's bound, under certificates
  checked at `ω`.
* `Shp.leaf_total_le`, `Shp.loop_total_le`: a leaf's and a loop's words within their bounds, from
  certificates checked counting words. A node's words are its completeness's, callee by callee.

The module is about any program and reads no data.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **A call tree's shape.** -/
inductive Shp where
  /-- A call of `f` counted by its certificate, its argument `q.1` the word `g^q.2` for each `q` of
  `es`. -/
  | leaf (f : FnId) (es : List (ℕ × ℕ))
  /-- A run of the loop helper `f` from `g^a` to `g^e`, counted by its certificate per iteration. -/
  | loop (f : FnId) (a e : ℕ)
  /-- A call of `f` whose own `HeapBuf`s hold `heap` words and whose callees have the shapes
  `kids`, in call order. -/
  | node (f : FnId) (heap : ℕ) (kids : List Shp)
  /-- A call of `f` set up and not entered. -/
  | skip (f : FnId)

/-- **Every valid run of `t` has the word `g^q.2` as its argument `q.1`**, for each `q` of `es`. -/
def ArgsAt (P : Core.Program) (es : List (ℕ × ℕ)) (t : Tree) : Prop :=
  ∀ (rd : Reader) (args rets : List E), t.Valid P rd args rets →
    ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)

/-- A tree valid at arguments of the exponents `es` has them at every valid run. -/
theorem ArgsAt.of_valid {P : Core.Program} {es : List (ℕ × ℕ)} {t : Tree} {rd : Reader}
    {args rets : List E} (hv : t.Valid P rd args rets)
    (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) : ArgsAt P es t :=
  fun _ _ _ hv' q hq ↦ by rw [← valid_args_eq hv hv']; exact ha q hq

mutual
/-- **The tree has the shape.** -/
def Shp.Holds (P : Core.Program) : Shp → Tree → Prop
  | .leaf f es => fun t ↦ t.name = f ∧ ArgsAt P es t
  | .loop f a e => fun t ↦ t.name = f ∧ ArgsAt P [(0, a), (1, e)] t
  | .node f _ kids => fun t ↦ FlatShape P f (Shp.HoldsL P kids) t
  | .skip _ => fun _ ↦ False

/-- The shapes' predicates, in order. -/
def Shp.HoldsL (P : Core.Program) : List Shp → List (Tree → Prop)
  | [] => []
  | s :: ss => s.Holds P :: Shp.HoldsL P ss
end

theorem Shp.length_holdsL (P : Core.Program) :
    ∀ kids : List Shp, (Shp.HoldsL P kids).length = kids.length
  | [] => rfl
  | _ :: ss => by rw [Shp.HoldsL, List.length_cons, Shp.length_holdsL P ss, List.length_cons]

/-! ## The bound -/

/-- The exponent `es` gives argument `k`. -/
def expAt : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | q :: es, k => bif Nat.beq q.1 k then some q.2 else expAt es k

theorem expAt_mem : ∀ {es : List (ℕ × ℕ)} {k e : ℕ}, expAt es k = some e → (k, e) ∈ es
  | q :: es, k, e, h => by
    rw [expAt] at h
    cases hq : Nat.beq q.1 k
    · rw [hq, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (expAt_mem h)
    · rw [hq, Bool.cond_true, Option.some.injEq] at h
      rw [← h, ← Nat.eq_of_beq_eq_true hq]
      exact List.mem_cons_self

/-- **A leaf's bound**: its certificate's, at the exponents `es`, each below the order of `g`,
giving every argument the certificate reads, and meeting its preconditions. -/
def leafEval (c : Cert) (es : List (ℕ × ℕ)) : Option ℕ :=
  match c with
  | .stat pre b _ =>
    bif es.all (fun q ↦ Nat.blt q.2 (2 ^ 64 - 1)) &&
        (pre.all (fun q ↦ match expAt es q.1 with
          | some e => preLt q.2 e
          | none => false) &&
        b.cs.all (fun q ↦ (expAt es q.1).isSome))
    then some (b.c + (b.cs.map fun q ↦ q.2 * (expAt es q.1).getD 0).sum) else none
  | _ => none

/-- **A loop's bound**: its certificate's per iteration, constant and ending at its argument `1`,
over the `e - a` iterations from `g^a` to `g^e`. -/
def loopEval (c : Cert) (a e : ℕ) : Option ℕ :=
  match c with
  | .loop none [] ⟨K, []⟩ _ =>
    bif Nat.blt a e && Nat.blt e (2 ^ 64 - 1) then some ((e - a) * K) else none
  | _ => none

mutual
/-- **The shape's bound** from the certificates `cert` and the frames' weights `ω`, counting words
when `α` holds. -/
def Shp.eval (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) : Shp → Option ℕ
  | .leaf f es => leafEval (cert f) es
  | .loop f a e => (loopEval (cert f) a e).map fun n ↦ n + bif α then ω f else 0
  | .node f heap kids =>
    (Shp.evalL α cert ω kids).map fun n ↦ ω f + (bif α then heap else 0) + n
  | .skip f => some (bif α then ω (tailKey f) else 0)

/-- The shapes' bounds, summed. -/
def Shp.evalL (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) : List Shp → Option ℕ
  | [] => some 0
  | s :: ss =>
    match s.eval α cert ω, Shp.evalL α cert ω ss with
    | some a, some b => some (a + b)
    | _, _ => none
end

/-! ## Soundness -/

/-- **A leaf's bound is its certificate's at the arguments**, whose preconditions hold. -/
theorem leafEval_spec {c : Cert} {es : List (ℕ × ℕ)} {n : ℕ} (h : leafEval c es = some n)
    {args : List E} (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) :
    ∃ pre b ks, c = .stat pre b ks ∧ ArgsPre pre args ∧ b.eval args = n := by
  rcases c with _ | ⟨pre, b, ks⟩ | _
  · simp [leafEval] at h
  · refine ⟨pre, b, ks, rfl, ?_⟩
    rw [leafEval] at h
    cases hc : (es.all (fun q ↦ Nat.blt q.2 (2 ^ 64 - 1)) &&
        (pre.all (fun q ↦ match expAt es q.1 with
          | some e => preLt q.2 e
          | none => false) &&
        b.cs.all (fun q ↦ (expAt es q.1).isSome)))
    · rw [hc, Bool.cond_false] at h; cases h
    · rw [hc, Bool.cond_true, Option.some.injEq] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      obtain ⟨hlt, hpre, hcs⟩ := hc
      have hexp : ∀ {k e : ℕ}, expAt es k = some e →
          e < 2 ^ 64 - 1 ∧ args.getD k 0 = ofK (addressOfIndex e) := fun {k e} hk ↦
        ⟨Nat.blt_eq.mp (hlt (k, e) (expAt_mem hk)), ha (k, e) (expAt_mem hk)⟩
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · have hq' := hpre q hq
        rcases hk : expAt es q.1 with _ | e
        · rw [hk] at hq'; cases hq'
        · rw [hk] at hq'
          exact ⟨e, hq', (hexp hk).1, (hexp hk).2⟩
      · rw [← h, Aff.eval]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
        rcases hk : expAt es q.1 with _ | e
        · have := hcs q hq; rw [hk] at this; cases this
        · rw [Option.getD_some, argExp, (hexp hk).2, logG_spec (hexp hk).1]
  · simp [leafEval] at h

/-- **A loop's bound is its certificate's**, constant per iteration and ending at its argument
`1`. -/
theorem loopEval_spec {c : Cert} {a e n : ℕ} (h : loopEval c a e = some n) :
    ∃ K ks, c = .loop none [] ⟨K, []⟩ ks ∧ a < e ∧ e < 2 ^ 64 - 1 ∧ n = (e - a) * K := by
  rcases c with _ | _ | ⟨endc, pre, ⟨K, cs⟩, ks⟩
  · simp [loopEval] at h
  · simp [loopEval] at h
  · rcases endc with _ | _
    · rcases pre with _ | _
      · rcases cs with _ | _
        · rw [loopEval] at h
          cases hc : (Nat.blt a e && Nat.blt e (2 ^ 64 - 1))
          · rw [hc, Bool.cond_false] at h; cases h
          · rw [hc, Bool.cond_true, Option.some.injEq] at h
            simp only [Bool.and_eq_true, Nat.blt_eq] at hc
            exact ⟨K, ks, rfl, hc.1, hc.2, h.symm⟩
        · simp [loopEval] at h
      · simp [loopEval] at h
    · simp [loopEval] at h

section Weight

variable {P : Core.Program} {cert : FnId → Cert} {ω : FnId → ℕ}

mutual
/-- **A valid tree of a shape weighs at most the shape's bound**, under certificates checked at
`ω`. -/
theorem Shp.weight_le (hchk : Checked P false cert ω) :
    ∀ (s : Shp) {n : ℕ}, s.eval false cert ω = some n → ∀ {rd : Reader} {t : Tree}
      {args rets : List E}, s.Holds P t → t.Valid P rd args rets → t.BufsOk P → t.weight ω ≤ n
  | .leaf f es, n, h, rd, t, args, rets, hs, hv, hb => by
    rw [Shp.eval] at h
    rw [Shp.Holds] at hs
    obtain ⟨pre, b, ks, hcf, hpre, hev⟩ := leafEval_spec h (hs.2 rd args rets hv)
    exact (weight_le_of_stat hchk hcf hs.1 hv hb hpre).trans hev.le
  | .loop f a e, n, h, rd, t, args, rets, hs, hv, hb => by
    rw [Shp.eval, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    rw [Shp.Holds] at hs
    obtain ⟨K, ks, hcf, hae, heo, rfl⟩ := loopEval_spec hm
    have ha := hs.2 rd args rets hv
    have := weight_le_of_loop hchk hcf hs.1 hv hb (ha (0, a) (by simp))
      (show endOf none args = _ from ha (1, e) (by simp)) hae heo
      (fun _ hq ↦ (List.not_mem_nil hq).elim)
    simpa [Aff.eval] using this
  | .node f heap kids, n, h, rd, t, args, rets, hs, hv, hb => by
    rw [Shp.eval, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    rw [Shp.Holds] at hs
    obtain ⟨Ws, hlen, hsum, hW⟩ := Shp.weight_leL hchk kids hm
    have := FlatShape.weight_le ω Ws hs hv hb (by rw [Shp.length_holdsL, hlen]) hW
    simp only [Bool.cond_false, Nat.add_zero]
    omega
  | .skip f, n, h, rd, t, args, rets, hs, hv, hb => by
    rw [Shp.Holds] at hs
    exact hs.elim

/-- The shapes' bounds, one a shape, each bounding the trees of its shape. -/
theorem Shp.weight_leL (hchk : Checked P false cert ω) :
    ∀ (kids : List Shp) {n : ℕ}, Shp.evalL false cert ω kids = some n →
      ∃ Ws : List ℕ, Ws.length = kids.length ∧ Ws.sum = n ∧
        ∀ i (hT : i < (Shp.HoldsL P kids).length) (hW : i < Ws.length) (rd : Reader) (t : Tree)
          (args rets : List E), t.Valid P rd args rets → t.BufsOk P →
            (Shp.HoldsL P kids)[i] t → t.weight ω ≤ Ws[i]
  | [], n, h => by
    rw [Shp.evalL, Option.some.injEq] at h
    exact ⟨[], rfl, by simpa using h, fun i hT ↦ by simp [Shp.HoldsL] at hT⟩
  | s :: ss, n, h => by
    rw [Shp.evalL] at h
    rcases hs : s.eval false cert ω with _ | a
    · rw [hs] at h; cases h
    · rcases hss : Shp.evalL false cert ω ss with _ | b
      · rw [hs, hss] at h; cases h
      · rw [hs, hss, Option.some.injEq] at h
        obtain ⟨Ws, hlen, hsum, hW⟩ := Shp.weight_leL hchk ss hss
        refine ⟨a :: Ws, by simp [hlen], by simp [hsum, h], fun i hT hWi rd t args rets hv hb hTi ↦ ?_⟩
        cases i with
        | zero =>
          simp only [Shp.HoldsL, List.getElem_cons_zero] at hTi ⊢
          exact Shp.weight_le hchk s hs hTi hv hb
        | succ i =>
          simp only [Shp.HoldsL, List.getElem_cons_succ] at hTi ⊢
          exact hW i (by simpa [Shp.HoldsL] using hT) (by simpa using hWi) rd t args rets hv hb hTi
end

end Weight

/-! ## Words -/

section Words

variable {P : Core.Program} {cert : FnId → Cert} {fs : FnId → ℕ} {X : FnId → Prop}

/-- **A leaf's words within its bound**, under certificates checked counting words. -/
theorem Shp.leaf_total_le (htl : ∀ f, fs (tailKey f) ≤ fs f) (hchk : CheckedExcept P true cert fs X)
    (hX : HandOk P fs cert X) {f : FnId} {es : List (ℕ × ℕ)} {n : ℕ}
    (h : (Shp.leaf f es).eval true cert fs = some n) {rd : Reader} {t : Tree} {args rets : List E}
    (hn : t.name = f) (hv : t.Valid P rd args rets) (hb : t.BufsOk P)
    (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) : t.total fs ≤ n := by
  rw [Shp.eval] at h
  obtain ⟨pre, b, ks, hcf, hpre, hev⟩ := leafEval_spec h ha
  exact (total_le_of_stat htl hchk hX hcf hn hv hb hpre).trans hev.le

/-- **A loop's run's words within its bound**: its iterations' and its phantom frame. -/
theorem Shp.loop_total_le (htl : ∀ f, fs (tailKey f) ≤ fs f) (hchk : CheckedExcept P true cert fs X)
    (hX : HandOk P fs cert X) {f : FnId} {a e n : ℕ}
    (h : (Shp.loop f a e).eval true cert fs = some n) {rd : Reader} {t : Tree} {args rets : List E}
    (hn : t.name = f) (hv : t.Valid P rd args rets) (hb : t.BufsOk P)
    (ha : args.getD 0 0 = ofK (addressOfIndex a)) (he : args.getD 1 0 = ofK (addressOfIndex e)) :
    t.total fs ≤ n := by
  rw [Shp.eval, Option.map_eq_some_iff] at h
  obtain ⟨m, hm, rfl⟩ := h
  obtain ⟨K, ks, hcf, hae, heo, rfl⟩ := loopEval_spec hm
  have := total_le_of_loop htl hchk hX hcf hn hv hb ha (show endOf none args = _ from he) hae heo
    (fun _ hq ↦ (List.not_mem_nil hq).elim)
  simpa [Aff.eval] using this

end Words

end
end LeanVM.Guest.Budget
