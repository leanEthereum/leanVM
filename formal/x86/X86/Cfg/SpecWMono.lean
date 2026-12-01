module

public import X86.Sym.Walk

/-!
# The executor's writes only grow

Along a walk, the bytes the symbolic state's writes cover only grow: a store adds a write and drops only writes it
covers, an indexed store adds writes, and nothing else changes `SState.mem` (`stepD_le`). So the writes of every state
a walk passes through are among its leaves' (`walk_le`), and a leaf's `writesWithin` bounds every step of the walk
that reaches it.
-/

namespace X86.Sym

@[expose] public section

/-- Every byte a write of `ws` covers, a write of `ws'` in the same region covers. -/
def MemLe (ws ws' : List Write) : Prop :=
  ∀ w ∈ ws, ∀ j, w.off ≤ j → j < w.off + w.n → ∃ w' ∈ ws', w'.r = w.r ∧ w'.off ≤ j ∧ j < w'.off + w'.n

theorem MemLe.refl (ws : List Write) : MemLe ws ws := fun w hw _ h1 h2 => ⟨w, hw, rfl, h1, h2⟩

theorem MemLe.trans {a b c : List Write} (h1 : MemLe a b) (h2 : MemLe b c) : MemLe a c := by
  intro w hw j hj1 hj2
  obtain ⟨w', hw', hr, h1', h2'⟩ := h1 w hw j hj1 hj2
  obtain ⟨w'', hw'', hr', h1'', h2''⟩ := h2 w' hw' j h1' h2'
  exact ⟨w'', hw'', hr'.trans hr, h1'', h2''⟩

theorem MemLe.of_subset {ws ws' : List Write} (h : ∀ w ∈ ws, w ∈ ws') : MemLe ws ws' :=
  fun w hw _ h1 h2 => ⟨w, h w hw, rfl, h1, h2⟩

theorem memLe_store (S : SState) (r o n : Nat) (v : Sym) : MemLe S.mem (S.store r o n v).mem := by
  intro w hw j h1 h2
  by_cases hc : w.r = r ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n
  · exact ⟨⟨r, o, n, v⟩, List.mem_cons_self, hc.1.symm, show o ≤ j by omega, show j < o + n by omega⟩
  · refine ⟨w, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw, ?_⟩), rfl, h1, h2⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact hc

theorem memLe_storeSlots (S : SState) (r o s n : Nat) (x v : Sym) (B : Nat) :
    MemLe S.mem (S.storeSlots r o s n x v B).mem :=
  MemLe.of_subset fun _ hw => List.mem_append_right _ hw

/-- Every result of `o` covers what `ws` covers. -/
def GrowsO {β : Type} (get : β → SState) (ws : List Write) (o : Option β) : Prop :=
  ∀ b, o = some b → MemLe ws (get b).mem

theorem grows_none {β : Type} {get : β → SState} {ws : List Write} : GrowsO get ws none := fun _ h => by cases h

theorem grows_some {β : Type} {get : β → SState} {ws : List Write} {b : β} (h : MemLe ws (get b).mem) :
    GrowsO get ws (some b) := fun _ hb => by cases hb; exact h

theorem grows_bind {α β : Type} {get : β → SState} {ws : List Write} {o : Option α} {f : α → Option β}
    (h : ∀ a, o = some a → GrowsO get ws (f a)) : GrowsO get ws (o >>= f) := fun b hb => by
  obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.mp hb
  exact h a ha b hf

theorem grows_bindS {β : Type} {get : β → SState} {ws : List Write} {o : Option SState} {f : SState → Option β}
    (ho : GrowsO id ws o) (h : ∀ S', MemLe ws S'.mem → GrowsO get ws (f S')) : GrowsO get ws (o >>= f) :=
  fun b hb => by
    obtain ⟨S', hS, hf⟩ := Option.bind_eq_some_iff.mp hb
    exact h S' (ho S' hS) b hf

theorem grows_store {ws : List Write} {S : SState} (h : MemLe ws S.mem) {r o n : Nat} {v : Sym} :
    MemLe ws (S.store r o n v).mem := h.trans (memLe_store S r o n v)

theorem grows_storeSlots {ws : List Write} {S : SState} (h : MemLe ws S.mem) {r o s n : Nat} {x v : Sym} {B : Nat} :
    MemLe ws (S.storeSlots r o s n x v B).mem := h.trans (memLe_storeSlots S r o s n x v B)

/-- Closes `GrowsO get ws o` for a composition of the executor's state updates, `MemLe ws S.mem` in context. -/
syntax "grows_auto" : tactic
macro_rules
  | `(tactic| grows_auto) => `(tactic| repeat' (first
    | assumption
    | exact grows_none
    | exact grows_store ‹_›
    | exact grows_storeSlots ‹_›
    | refine grows_some ?_
    | refine grows_bindS ?_ fun _ _ => ?_
    | refine grows_bind fun _ _ => ?_
    | split))

theorem setR_grows {ws : List Write} {S : SState} (h : MemLe ws S.mem) {w : Width} (r : Reg w) (u : Sym) :
    GrowsO id ws (S.setR r u) := by
  unfold SState.setR
  grows_auto

theorem storeAt_grows {ws : List Write} {S : SState} (h : MemLe ws S.mem) (a : Sym) (n : Nat) (v : Sym) :
    GrowsO id ws (S.storeAt a n v) := by
  unfold SState.storeAt
  grows_auto

theorem writeDst_grows {ws : List Write} {S : SState} (h : MemLe ws S.mem) {w : Width} (d : Dst w) (u : Sym) :
    GrowsO id ws (S.writeDst d u) := by
  unfold SState.writeDst
  split
  · exact setR_grows h _ _
  · exact grows_bind fun _ _ => storeAt_grows h _ _ _

theorem vstore_grows {ws : List Write} {S : SState} (h : MemLe ws S.mem) (a : Sym) (v : VSym) (w : AvxWidth) :
    GrowsO id ws (S.vstore a v w) := by
  unfold SState.vstore
  split
  · exact grows_bindS (storeAt_grows h _ _ _) fun _ h1 => storeAt_grows h1 _ _ _
  · exact grows_bindS (storeAt_grows h _ _ _) fun _ h1 => grows_bindS (storeAt_grows h1 _ _ _) fun _ h2 =>
      grows_bindS (storeAt_grows h2 _ _ _) fun _ h3 => storeAt_grows h3 _ _ _
  · exact grows_none

theorem vwrite_grows {ws : List Write} {S : SState} (h : MemLe ws S.mem) {w : AvxWidth} (d : AvxDst w) (u : VSym) :
    GrowsO id ws (S.vwrite d u) := by
  unfold SState.vwrite
  split
  · exact grows_some h
  · exact grows_bind fun _ _ => vstore_grows h _ _ _

theorem vwriteA_grows {ws : List Write} {S : SState} (h : MemLe ws S.mem) {w : AvxWidth} (d : AvxDst w) (u : VSym) :
    GrowsO id ws (S.vwriteA d u) := by
  unfold SState.vwriteA
  split
  · exact grows_some h
  · refine grows_bind fun _ _ => ?_
    split
    · exact vstore_grows h _ _ _
    · exact grows_none

/-- `grows_auto` with the state updates' lemmas. -/
syntax "grows_step" : tactic
macro_rules
  | `(tactic| grows_step) => `(tactic| repeat' (first
    | assumption
    | exact grows_none
    | exact setR_grows ‹_› _ _
    | exact storeAt_grows ‹_› _ _ _
    | exact writeDst_grows ‹_› _ _
    | exact vwrite_grows ‹_› _ _
    | exact vwriteA_grows ‹_› _ _
    | refine grows_some ?_
    | refine grows_bindS ?_ fun _ _ => ?_
    | refine grows_bind fun _ _ => ?_
    | split))

/-- **A scalar instruction's writes grow.** -/
theorem stepOp_grows {w : Width} (op : Operation w) (S : SState) : GrowsO Prod.fst S.mem (stepOp op S) := by
  have h0 := MemLe.refl S.mem
  cases op <;> first
    | exact grows_none
    | (simp only [stepOp, Step.mov, Step.movx, Step.push, Step.pop, Step.setcc, Step.cmovcc, Step.lea, Step.add,
        Step.sub, Step.adc, Step.sbb, Step.logic, Step.cmp, Step.test, Step.bt, Step.bts, Step.inc, Step.dec, Step.neg,
        Step.not, Step.imul, Step.mul, Step.mulW, Step.shift, Step.shiftD, Step.bswap, Step.shiftX, Step.rorx,
        Step.andn, Step.blsr, Step.bzhi, Step.zcnt, Step.popcnt, Step.mulx, Step.movbe, Step.call, Step.ret,
        fall]; grows_step)

/-- **A vector instruction's writes grow.** -/
theorem stepAvx_grows {w : AvxWidth} (op : AvxOperation w) (S : SState) : GrowsO Prod.fst S.mem (stepAvx op S) := by
  have h0 := MemLe.refl S.mem
  cases op <;> first
    | exact grows_none
    | (simp only [stepAvx, Step.vmov, Step.vmovA, Step.vbin, Step.vun, Step.vunN, Step.vbroadcast128,
        Step.vextract, Step.vinsert, Step.vblendv, Step.vmovIn, Step.vmovq, Step.vmovOut, Step.vpextrq, Step.vptest,
        fall]; grows_step)

/-- **A directive's writes grow.** -/
theorem stepD_le {d : Directive} {S S' : SState} {x : Exit} (h : stepD d S = some (S', x)) : MemLe S.mem S'.mem := by
  unfold stepD at h
  split at h
  · cases h
    exact MemLe.refl _
  · exact stepOp_grows _ S _ h
  · exact stepAvx_grows _ S _ h
  · cases h

/-! ## Walks -/

/-- A continuation's leaves: some, each covering what `S` covers. -/
abbrev RecLe (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → lv ≠ [] ∧ ∀ lf ∈ lv, MemLe S.mem lf.S.mem

theorem single_le (cs : List (SBool × Bool)) (S : SState) (st : Stop) :
    [Leaf.mk cs S st] ≠ [] ∧ ∀ lf ∈ [Leaf.mk cs S st], MemLe S.mem lf.S.mem :=
  ⟨List.cons_ne_nil _ _, fun lf h => by rw [List.mem_singleton] at h; subst h; exact MemLe.refl _⟩

theorem goOn_le {cuts : List Nat} {rec} (hrec : RecLe rec) {cs j ds S lv} (h : goOn cuts rec cs j ds S = some lv) :
    lv ≠ [] ∧ ∀ lf ∈ lv, MemLe S.mem lf.S.mem := by
  unfold goOn at h
  split at h
  · cases h
    exact single_le _ _ _
  · exact hrec _ _ _ _ _ h

theorem goTo_le {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {rec} (hrec : RecLe rec)
    {cs i l S lv} (h : goTo code jt cuts rec cs i l S = some lv) : lv ≠ [] ∧ ∀ lf ∈ lv, MemLe S.mem lf.S.mem := by
  unfold goTo at h
  split at h
  · cases h
    exact single_le _ _ _
  · split at h
    · split at h
      · exact goOn_le hrec h
      · cases h
    · cases h

theorem le_after {S S' : SState} {lv : List Leaf} (h : MemLe S.mem S'.mem)
    (hl : lv ≠ [] ∧ ∀ lf ∈ lv, MemLe S'.mem lf.S.mem) : lv ≠ [] ∧ ∀ lf ∈ lv, MemLe S.mem lf.S.mem :=
  ⟨hl.1, fun lf hlf => h.trans (hl.2 lf hlf)⟩

/-- **A walk's leaves cover what every state before them covers**, and there is one. -/
theorem walk_le (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) :
    ∀ fuel, RecLe (walk code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S lv h
    cases ds with
    | nil => simp [walk] at h
    | cons d ds =>
      simp only [walk] at h
      split at h
      · rename_i S' hd
        exact le_after (stepD_le hd) (goOn_le ih h)
      · rename_i S' l hd
        exact le_after (stepD_le hd) (goTo_le ih h)
      · rename_i S' l hd
        exact le_after (stepD_le hd) (goTo_le ih h)
      · rename_i S' l hd
        exact le_after (stepD_le hd) (goOn_le ih h)
      · rename_i S' c l hc1 hc2 hd
        cases ha : goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i l S' with
        | none => simp [ha] at h
        | some a =>
          cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            have h1 := goTo_le ih ha
            have h2 := goOn_le ih hb
            refine le_after (stepD_le hd) ⟨fun he => h1.1 (List.append_eq_nil_iff.mp he).1, fun lf hlf => ?_⟩
            rcases List.mem_append.mp hlf with hlf | hlf
            · exact h1.2 lf hlf
            · exact h2.2 lf hlf
      · rename_i S' l hd
        cases h
        exact le_after (stepD_le hd) (single_le _ _ _)
      · rename_i S' a hd
        cases h
        exact le_after (stepD_le hd) (single_le _ _ _)
      · cases h
        exact single_le _ _ _

/-- A write a state covers, a later one covers. -/
theorem Written.of_le {env : Env} {S S' : SState} {a : BitVec 64} (h : Written env S a)
    (hle : MemLe S.mem S'.mem) : Written env S' a := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨w', hw', hr, h1', h2'⟩ := hle w hw (a.toNat - b.toNat) (by omega) (by omega)
  exact ⟨w', hw', b, sz, by rw [hr]; exact hb, by omega, by omega⟩

end

end X86.Sym
