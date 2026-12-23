/-
  LeanVM.Guest.CoreMode.Fn.pcs_claim.Sem

  The obligations (`CoreMode.SemF`) of the semantic contracts of `pcs_claim`'s cells.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Data
public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Walk
public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The claim's cells written

* `pair_semF`, `odd_semF`: the stores of `pcs_pair` and `pcs_odd_value`;
* `loop0_semF`: the step's `pcs_pair`, then the tail call's cells;
* `loop1_semF`: the elements it reads are owed at its entry, its tail call's the same;
* `claim_semF`: `pcs_claim` owes `loop1` the elements `el[1]` to `el[n]`, which its pairs' loop wrote.

Each states what it reads of the body as a Bool check, run by the kernel on the body (`*_facts`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-! ## What the checks read of a body -/

/-- The body has the statement at its top level. -/
@[expose] def hasB (body : List Stmt) (s : Stmt) : Bool := body.any fun t ↦ stmtsEqb [t] [s]

theorem hasB_mem {body : List Stmt} {s : Stmt} (h : hasB body s = true) : s ∈ body := by
  obtain ⟨t, ht, he⟩ := List.any_eq_true.mp h
  obtain rfl : t = s := by simpa using stmtsEqb_sound he
  exact ht

/-- A body ends in `ret []` after statements that do not return. -/
@[expose] def endsB (body : List Stmt) : Bool :=
  stmtsEqb body (body.dropLast ++ [.ret []]) && Stmt.noRetListS body.dropLast

/-- **A returning path of such a body** falls through the statements before its `ret []`. -/
theorem ends_walk {body : List Stmt} (h : endsB body = true) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) : walk σ body.dropLast = .fall es ∧ vs = [] := by
  simp only [endsB, Bool.and_eq_true] at h
  exact walk_body h.2 ((stmtsEqb_sound h.1) ▸ hw)

/-- A top-level atom of the body is an event of its path. -/
theorem atom_ev {body : List Stmt} {a : Atom} (h : hasB body.dropLast (.atom a) = true) {es : List Ev}
    (hw : walk σ body.dropLast = .fall es) : Ev.atom a ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := walk_mem hw (hasB_mem h)
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)

/-- A top-level call of the body is an event of its path. -/
theorem call_ev {body : List Stmt} {f : FnId} {args rets : List V}
    (h : hasB body.dropLast (.call f args rets) = true) {es : List Ev} (hw : walk σ body.dropLast = .fall es) :
    Ev.call f args rets ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := walk_mem hw (hasB_mem h)
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)

/-- A top-level conditional call of the body whose guard is not `0` is an event of its path. -/
theorem callIf_ev {body : List Stmt} {c : V} {f : FnId} {args : List V}
    (h : hasB body.dropLast (.callIf c f args) = true) (hc : σ c ≠ 0) {es : List Ev}
    (hw : walk σ body.dropLast = .fall es) : Ev.call f args [] ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := walk_mem hw (hasB_mem h)
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; simp [hc])

/-- A store is a write of its cell. -/
theorem stored {sigOf : FnId → HSig} {H : HCert} {ws0 : List E} {es : List Ev} {d p : V} {off : ℕ}
    (h : Ev.atom (.load d p off) ∈ es) : WrittenS sigOf H σ ws0 es (cellAt σ p off) :=
  .inr ⟨_, h, rfl⟩

/-! ## `pcs_pair` and `pcs_odd_value` -/

/-- What `pair_semF` reads of `pcs_pair`. -/
@[expose] def pairB (f : Fn) : Bool :=
  f.params == [.n 0, .n 1, .n 2, .n 3] && endsB f.body &&
    hasB f.body.dropLast (.atom (.load (.n 4) (.n 1) 0)) && hasB f.body.dropLast (.atom (.load (.n 9) (.n 1) 1)) &&
    hasB f.body.dropLast (.atom (.load (.n 17) (.n 2) 2)) && hasB f.body.dropLast (.atom (.load (.n 20) (.n 2) 3)) &&
    hasB f.body.dropLast (.atom (.load (.n 24) (.n 2) 4)) &&
    (callsL f.body.dropLast == [(fn_idx% «pcs_element», [.n 0, .n 4], [.n 5, .n 6, .n 7, .n 8]),
      (fn_idx% «pcs_element», [.n 0, .n 9], [.n 10, .n 11, .n 12, .n 13])])

theorem pair_facts : (coreProgram.find? (fn_idx% «pcs_pair»)).any pairB = true := by decide +kernel

/-- What `odd_semF` reads of `pcs_odd_value`. -/
@[expose] def oddB (f : Fn) : Bool :=
  f.params == [.n 0, .n 1, .n 2, .n 3] && endsB f.body &&
    hasB f.body.dropLast (.atom (.load (.n 4) (.n 1) 0)) && hasB f.body.dropLast (.atom (.load (.n 12) (.n 3) 0)) &&
    hasB f.body.dropLast (.atom (.load (.n 15) (.n 3) 1)) && hasB f.body.dropLast (.atom (.load (.n 8) (.n 3) 2)) &&
    (callsL f.body.dropLast == [(fn_idx% «pcs_element», [.n 0, .n 4], [.n 5, .n 6, .n 7, .n 8])])

theorem odd_facts : (coreProgram.find? (fn_idx% «pcs_odd_value»)).any oddB = true := by decide +kernel

/-- **A function of stores alone**: its contract has no entry set, its callees none, and its return set is written. -/
theorem straight_semF {Cf : CFun} {rd : Reader} {S : SemC} (hsm : Cf.sm Cf.fn.id = some S)
    (hnp : S.np = Cf.fn.params.length) (hnr : S.nr = 0) (hends : endsB Cf.fn.body = true)
    (hcal : ∀ c ∈ callsL Cf.fn.body.dropLast, c.1 ≠ Cf.fn.id ∧ Cf.sm c.1 = none) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = [])
    (hret : ∀ es, walk σ Cf.fn.body.dropLast = .fall es → ∀ y, S.post rd (Cf.fn.params.map σ) y →
      WrittenS Cf.sigOf Cf.H σ (Cf.fn.params.map σ) es y) : SemF Cf rd σ := by
  -- a call event names a callee without a contract
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      g ≠ Cf.fn.id ∧ Cf.sm g = none := fun hw he ↦
    hcal (_, _, _) (walk_calls _ (ends_walk hends hw).1 he)
  refine
    { own := fun S' hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S' hw hS ↦ ?_
      tail := fun pre args es vs S' hw _ ↦
        absurd rfl (hcall hw (List.mem_append_right _ List.mem_cons_self)).1
      ret := fun es vs S' hw hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨hnp, fun es vs hw ↦ by rw [(ends_walk hends hw).2, hnr]; rfl⟩
  · rw [(hcall hw (List.mem_append_right _ List.mem_cons_self)).2] at hS
    cases hS
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨hf, rfl⟩ := ends_walk hends hw
    rw [List.map_nil, List.append_nil] at hy
    exact .inl (hret es hf y hy)

/-- **`pcs_pair`'s obligations.** -/
theorem pair_semF {Cf : CFun} {rd : Reader} (hfind : coreProgram.find? (fn_idx% «pcs_pair») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some pairSem) (hsme : Cf.sm (fn_idx% «pcs_element») = none) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : pairB Cf.fn = true := by simpa [hfind] using pair_facts
  simp only [pairB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, he⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_pair» := Program.id_of_find? hfind
  refine straight_semF hsm (by rw [hp]; rfl) rfl he (fun c hcm ↦ ?_) hxpre hxpost fun es hw y hy ↦ ?_
  · rw [hc] at hcm
    have h1 : c.1 = fn_idx% «pcs_element» := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl
      · rfl
      · rfl
    rw [h1, hid]
    exact ⟨by decide, hsme⟩
  · rw [hp] at hy
    change pairCells (σ (.n 1)) (σ (.n 2)) y at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact stored (atom_ev h0 hw)
      · exact stored (atom_ev h1 hw)
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact stored (atom_ev h2 hw)
      · exact stored (atom_ev h3 hw)
      · exact stored (atom_ev h4 hw)

/-- **`pcs_odd_value`'s obligations.** -/
theorem odd_semF {Cf : CFun} {rd : Reader} (hfind : coreProgram.find? (fn_idx% «pcs_odd_value») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some oddSem) (hsme : Cf.sm (fn_idx% «pcs_element») = none) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : oddB Cf.fn = true := by simpa [hfind] using odd_facts
  simp only [oddB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, h0⟩, h1⟩, h2⟩, h3⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_odd_value» := Program.id_of_find? hfind
  refine straight_semF hsm (by rw [hp]; rfl) rfl he (fun c hcm ↦ ?_) hxpre hxpost fun es hw y hy ↦ ?_
  · rw [hc] at hcm
    have h1 : c.1 = fn_idx% «pcs_element» := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rw [hcm]
    rw [h1, hid]
    exact ⟨by decide, hsme⟩
  · rw [hp] at hy
    change y = (σ (.n 1)).limb 0 * addressOfIndex 0 ∨ ∃ i < 3, y = (σ (.n 3)).limb 0 * addressOfIndex i at hy
    rcases hy with rfl | ⟨i, hi, rfl⟩
    · exact stored (atom_ev h0 hw)
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact stored (atom_ev h1 hw)
      · exact stored (atom_ev h2 hw)
      · exact stored (atom_ev h3 hw)

/-! ## The pairs' loop -/

/-- What `loop0_semF` reads of `pcs_claim_loop0`. -/
@[expose] def loop0B (f : Fn) : Bool :=
  f.params == [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5] && endsB f.body &&
    hasB f.body.dropLast (.atom (.mul (.n 6) (.n 0) (.n 0))) &&
    hasB f.body.dropLast (.atom (.mul (.n 7) (.n 3) (.n 6))) &&
    hasB f.body.dropLast (.atom (.mul (.n 8) (.n 4) (.n 6))) &&
    hasB f.body.dropLast (.atom (.mul (.n 9) (.n 8) (.n 0))) &&
    hasB f.body.dropLast (.call (fn_idx% «pcs_pair») [.n 2, .n 7, .n 9, .n 10] []) &&
    hasB f.body.dropLast (.atom (.const (.n 11) (word 2 0))) &&
    hasB f.body.dropLast (.atom (.mul (.n 12) (.n 0) (.n 11))) &&
    hasB f.body.dropLast (.atom (.add (.n 13) (.n 12) (.n 1))) &&
    hasB f.body.dropLast (.atom (.const (.n 14) (word 2 0))) &&
    hasB f.body.dropLast (.atom (.mul (.n 15) (.n 0) (.n 14))) &&
    hasB f.body.dropLast (.callIf (.n 13) (fn_idx% «pcs_claim_loop0») [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5]) &&
    (callsL f.body.dropLast == [(fn_idx% «pcs_pair», [.n 2, .n 7, .n 9, .n 10], []),
      (fn_idx% «pcs_claim_loop0», [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5], [])])

theorem loop0_facts : (coreProgram.find? (fn_idx% «pcs_claim_loop0»)).any loop0B = true := by decide +kernel

/-- **The pairs' loop's obligations.** -/
theorem loop0_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «pcs_claim_loop0») = some Cf.fn) (hsm : Cf.sm Cf.fn.id = some loop0Sem)
    (hsmp : Cf.sm (fn_idx% «pcs_pair») = some pairSem) (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hb : loop0B Cf.fn = true := by simpa [hfind] using loop0_facts
  simp only [loop0B, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, he⟩, m6⟩, m7⟩, m8⟩, m9⟩, cp⟩, c11⟩, m12⟩, a13⟩, c14⟩, m15⟩, cl⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_claim_loop0» := Program.id_of_find? hfind
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] := by rw [hp]; rfl
  have hne : fn_idx% «pcs_pair» ≠ Cf.fn.id := by rw [hid]; decide
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      (g = fn_idx% «pcs_pair» ∧ args = [.n 2, .n 7, .n 9, .n 10] ∧ rets = []) ∨
        (g = Cf.fn.id ∧ args = [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5] ∧ rets = []) := fun hw hev ↦ by
    have := walk_calls _ (ends_walk he hw).1 hev
    rw [hc] at this
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rw [hid]
    exact this
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ hg pre args rets es vs S hw hS ↦ ?_
      tail := fun pre args es vs S hw hS ↦ ?_
      ret := fun es vs S hw hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hp]; rfl, fun es vs hw ↦ by rw [(ends_walk he hw).2]; rfl⟩
  · -- `pcs_pair` has no entry set
    rcases hcall hw (List.mem_append_right _ List.mem_cons_self) with ⟨rfl, rfl, rfl⟩ | ⟨h, -⟩
    · rw [hsmp, Option.some.injEq] at hS
      subst hS
      exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
    · exact absurd h hg
  · -- the tail call has no entry set
    rcases hcall hw (List.mem_append_right _ List.mem_cons_self) with ⟨h, -⟩ | ⟨-, rfl, -⟩
    · exact absurd h.symm hne
    · rw [hsm, Option.some.injEq] at hS
      subst hS
      exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨hf, rfl⟩ := ends_walk he hw
    have hat : ∀ {a : Atom}, hasB Cf.fn.body.dropLast (.atom a) = true → a.Holds rd σ := fun h ↦
      hholds _ _ hw _ (atom_ev h hf)
    have e6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := hat m6
    have e7 : σ (.n 7) = σ (.n 3) * σ (.n 6) := hat m7
    have e8 : σ (.n 8) = σ (.n 4) * σ (.n 6) := hat m8
    have e9 : σ (.n 9) = σ (.n 8) * σ (.n 0) := hat m9
    have e11 : σ (.n 11) = gen := (hat c11).trans word_gen
    have e12 : σ (.n 12) = σ (.n 0) * σ (.n 11) := hat m12
    have e13 : σ (.n 13) = σ (.n 12) + σ (.n 1) := hat a13
    have e14 : σ (.n 14) = gen := (hat c14).trans word_gen
    have e15 : σ (.n 15) = σ (.n 0) * σ (.n 14) := hat m15
    obtain ⟨k, p, hkp, hp32, hm, hpairs, j, hkj, hjp, hcells⟩ := hy
    rw [List.map_nil, List.append_nil, hps] at hm hpairs hcells
    change σ (.n 0) = gen ^ k at hm
    change σ (.n 1) = gen ^ p at hpairs
    change pairCells (σ (.n 3) * gen ^ (2 * j)) (σ (.n 4) * gen ^ (3 * j)) y at hcells
    rcases Nat.lt_or_ge k j with hlt | hge
    · -- a later pair: the tail call's
      have hg : σ (.n 13) ≠ 0 := by
        rw [e13, e12, e11, hm, hpairs, ← pow_succ, ne_eq, e_add_eq_zero_iff]
        intro h
        have := gen_pow_inj (a := k + 1) (b := p) (lt_of_lt_of_le (by omega : k + 1 < 2 ^ 33) (by decide))
          (lt_trans hp32 (by decide)) h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5], [], loop0Sem,
        by rw [hid]; exact callIf_ev cl hg hf, hsm, k + 1, p, by omega, hp32, ?_, ?_, j, by omega, hjp, ?_⟩))
      · change σ (.n 15) = gen ^ (k + 1)
        rw [e15, e14, hm, pow_succ]
      · exact hpairs
      · exact hcells
    · -- the step's pair
      obtain rfl : j = k := by omega
      refine .inr (.inl (.inr ⟨_, _, _, pairSem, call_ev cp hf, hsmp, ?_⟩))
      change pairCells (σ (.n 7)) (σ (.n 9)) y
      rw [e7, e9, e8, e6, hm]
      rw [show σ (.n 3) * (gen ^ j * gen ^ j) = σ (.n 3) * gen ^ (2 * j) by rw [two_mul, pow_add],
        show σ (.n 4) * (gen ^ j * gen ^ j) * gen ^ j = σ (.n 4) * gen ^ (3 * j) by
          rw [show 3 * j = j + j + j by omega, pow_add, pow_add]; ring]
      exact hcells

end

end LeanVM.Guest.CoreMode.Own.pcs_claim
