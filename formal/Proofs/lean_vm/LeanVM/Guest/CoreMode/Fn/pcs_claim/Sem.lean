/-
  LeanVM.Guest.CoreMode.Fn.pcs_claim.Sem

  The obligations (`CoreMode.SemF`) of the semantic contracts of `pcs_claim`'s cells.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Data
public import LeanVM.Guest.CoreMode.Fn.pcs_claim.Walk
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
public import LeanVM.Guest.B1.Pcs.HashShape
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The claim's cells written

* `pair_semF`, `odd_semF`: the stores of `pcs_pair` and `pcs_odd_value`;
* `loop0_semF`: the step's `pcs_pair`, then the tail call's cells;
* `loop1_semF`: the elements it reads are owed at its entry, its tail call's the same;
* `claim_semF`: `pcs_claim` owes `loop1` the elements `el[1]` to `el[n]`, which its pairs' loop
  wrote.

Each states what it reads of the body as a Bool check, run by the kernel on the body (`*_facts`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Core.Value
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.CoreMode.Own.opening_queries (stmt_mem_walk)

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

/-- A top-level atom of a block is an event of its path. -/
theorem atom_ev {l : List Stmt} {a : Atom} (h : hasB l (.atom a) = true) {es : List Ev}
    (hw : walk σ l = .fall es) :
    Ev.atom a ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := stmt_mem_walk hw (hasB_mem h)
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)

/-- A top-level call of a block is an event of its path. -/
theorem call_ev {l : List Stmt} {f : FnId} {args rets : List V}
    (h : hasB l (.call f args rets) = true) {es : List Ev} (hw : walk σ l = .fall es) :
    Ev.call f args rets ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := stmt_mem_walk hw (hasB_mem h)
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)

/-- A top-level conditional call of a block whose guard is not `0` is an event of its path. -/
theorem callIf_ev {l : List Stmt} {c : V} {f : FnId} {args : List V}
    (h : hasB l (.callIf c f args) = true) (hc : σ c ≠ 0) {es : List Ev}
    (hw : walk σ l = .fall es) : Ev.call f args [] ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := stmt_mem_walk hw (hasB_mem h)
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; simp [hc])

/-- A store is a write of its cell. -/
theorem stored {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {ws0 : List E} {es : List Ev}
    {d p : V} {off : ℕ} (h : Ev.atom (.load d p off) ∈ es) :
    WrittenS sigOf H rd σ ws0 es (cellAt σ p off) :=
  .inr ⟨_, h, rfl⟩

/-! ## `pcs_pair` and `pcs_odd_value` -/

/-- What `pair_semF` reads of `pcs_pair`. -/
@[expose] def pairB (f : Fn) : Bool :=
  f.params == [.n 0, .n 1, .n 2, .n 3] && endsB f.body &&
    hasB f.body.dropLast (.atom (.load (.n 4) (.n 1) 0)) && hasB f.body.dropLast
        (.atom (.load (.n 9) (.n 1) 1)) &&
    hasB f.body.dropLast (.atom (.load (.n 17) (.n 2) 2)) && hasB f.body.dropLast
        (.atom (.load (.n 20) (.n 2) 3)) &&
    hasB f.body.dropLast (.atom (.load (.n 24) (.n 2) 4)) &&
    (callsL f.body.dropLast == [(fn_idx% «pcs_element», [.n 0, .n 4], [.n 5, .n 6, .n 7, .n 8]),
      (fn_idx% «pcs_element», [.n 0, .n 9], [.n 10, .n 11, .n 12, .n 13])])

theorem pair_facts : (coreProgram.find? (fn_idx% «pcs_pair»)).any pairB = true := by decide +kernel

/-- What `odd_semF` reads of `pcs_odd_value`. -/
@[expose] def oddB (f : Fn) : Bool :=
  f.params == [.n 0, .n 1, .n 2, .n 3] && endsB f.body &&
    hasB f.body.dropLast (.atom (.load (.n 4) (.n 1) 0)) && hasB f.body.dropLast
        (.atom (.load (.n 12) (.n 3) 0)) &&
    hasB f.body.dropLast (.atom (.load (.n 15) (.n 3) 1)) && hasB f.body.dropLast
        (.atom (.load (.n 8) (.n 3) 2)) &&
    (callsL f.body.dropLast == [(fn_idx% «pcs_element», [.n 0, .n 4], [.n 5, .n 6, .n 7, .n 8])])

theorem odd_facts : (coreProgram.find? (fn_idx% «pcs_odd_value»)).any oddB = true := by
  decide +kernel

/-- **A function of stores alone**: its contract has no entry set, its callees none, and its return
set is written. -/
theorem straight_semF {Cf : CFun} {rd : Reader} {S : SemC} (hsm : Cf.sm Cf.fn.id = some S)
    (hnp : S.np = Cf.fn.params.length) (hnr : S.nr = 0) (hends : endsB Cf.fn.body = true)
    (hcal : ∀ c ∈ callsL Cf.fn.body.dropLast, c.1 ≠ Cf.fn.id ∧ Cf.sm c.1 = none)
    (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = [])
    (hret : ∀ es, walk σ Cf.fn.body.dropLast = .fall es → ∀ y, S.post rd (Cf.fn.params.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y) : SemF Cf rd σ := by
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
theorem pair_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «pcs_pair») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some pairSem) (hsme : Cf.sm (fn_idx% «pcs_element») = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : pairB Cf.fn = true := by simpa [hfind] using pair_facts
  simp only [pairB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, he⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_pair» := Program.id_of_find? hfind
  refine straight_semF hsm (by rw [hp]; rfl) rfl he (fun c hcm ↦ ?_)
      hxpre hxpost fun es hw y hy ↦ ?_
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
theorem odd_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «pcs_odd_value») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some oddSem) (hsme : Cf.sm (fn_idx% «pcs_element») = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : oddB Cf.fn = true := by simpa [hfind] using odd_facts
  simp only [oddB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, h0⟩, h1⟩, h2⟩, h3⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_odd_value» := Program.id_of_find? hfind
  refine straight_semF hsm (by rw [hp]; rfl) rfl he (fun c hcm ↦ ?_)
      hxpre hxpost fun es hw y hy ↦ ?_
  · rw [hc] at hcm
    have h1 : c.1 = fn_idx% «pcs_element» := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rw [hcm]
    rw [h1, hid]
    exact ⟨by decide, hsme⟩
  · rw [hp] at hy
    change y = (σ (.n 1)).limb 0 * addressOfIndex 0 ∨ ∃ i < 3, y = (σ (.n 3)).limb 0 *
        addressOfIndex i at hy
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
    hasB f.body.dropLast
        (.callIf (.n 13) (fn_idx% «pcs_claim_loop0») [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5]) &&
    (callsL f.body.dropLast == [(fn_idx% «pcs_pair», [.n 2, .n 7, .n 9, .n 10], []),
      (fn_idx% «pcs_claim_loop0», [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5], [])])

theorem loop0_facts : (coreProgram.find? (fn_idx% «pcs_claim_loop0»)).any loop0B = true := by
  decide +kernel

/-- **The pairs' loop's obligations.** -/
theorem loop0_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «pcs_claim_loop0») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some loop0Sem) (hsmp : Cf.sm (fn_idx% «pcs_pair») = some pairSem)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hb : loop0B Cf.fn = true := by simpa [hfind] using loop0_facts
  simp only [loop0B, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, he⟩, m6⟩, m7⟩, m8⟩, m9⟩, cp⟩, c11⟩, m12⟩, a13⟩, c14⟩, m15⟩, cl⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_claim_loop0» := Program.id_of_find? hfind
  have hps : Cf.fn.params.map σ =
      [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] := by rw [hp]; rfl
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
        have := gen_pow_inj (a := k + 1) (b := p)
            (lt_of_lt_of_le (by omega : k + 1 < 2 ^ 33) (by decide))
          (lt_trans hp32 (by decide)) h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5], [], loop0Sem,
        by rw [hid]; exact callIf_ev cl hg hf, hsm, k + 1, p, by omega, hp32, ?_, ?_, j, by
          omega, hjp, ?_⟩))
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

/-! ## The points' loop -/

/-- What `loop1_semF` reads of `pcs_claim_loop1`. -/
@[expose] def loop1B (f : Fn) : Bool :=
  f.params == [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9] && endsB f.body &&
    (callsL f.body.dropLast ==
        [(fn_idx% «pcs_ood_coordinate», [.n 5, .n 6, .n 7, .n 8, .n 9, .n 0], [.n 13]),
      (fn_idx% «pcs_claim_loop1»,
          [.n 19, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9], [])])

theorem loop1_facts : (coreProgram.find? (fn_idx% «pcs_claim_loop1»)).any loop1B = true := by
  decide +kernel

/-- **The points' loop's obligations**: its run exempt at entry and its tail call's entry set are
its own entry set. -/
theorem loop1_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «pcs_claim_loop1») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some loop1Sem) (hsmc : Cf.sm (fn_idx% «pcs_ood_coordinate») = none)
    (hxpre : ∀ q ∈ Cf.xpre, q = loop1Xpre) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : loop1B Cf.fn = true := by simpa [hfind] using loop1_facts
  simp only [loop1B, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨hp, he⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «pcs_claim_loop1» := Program.id_of_find? hfind
  have hps : Cf.fn.params.map σ =
      [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7),
      σ (.n 8), σ (.n 9)] := by rw [hp]; rfl
  have hne : fn_idx% «pcs_ood_coordinate» ≠ Cf.fn.id := by rw [hid]; decide
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      g = fn_idx% «pcs_ood_coordinate» ∨ g = Cf.fn.id ∧
        args = [.n 19, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9] ∧ rets = [] :=
            fun hw hev ↦ by
    have := walk_calls _ (ends_walk he hw).1 hev
    rw [hc] at this
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rw [hid]
    exact this.imp_left (·.1)
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ hg pre args rets es vs S hw hS ↦ ?_
      tail := fun pre args es vs S hw hS ↦ ?_
      ret := fun es vs S hw hS y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hp]; rfl, fun es vs hw ↦ by rw [(ends_walk he hw).2]; rfl⟩
  · rcases hcall hw (List.mem_append_right _ List.mem_cons_self) with rfl | ⟨h, -⟩
    · rw [hsmc] at hS
      cases hS
    · exact absurd h hg
  · rcases hcall hw (List.mem_append_right _ List.mem_cons_self) with h | ⟨-, rfl, -⟩
    · exact absurd h.symm hne
    · rw [hsm, Option.some.injEq] at hS
      subst hS
      refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl (.inl ⟨_, hsm, ?_⟩))⟩
      change ∃ n < capE, σ (.n 1) = gen ^ n ∧ ∃ j < n, y = (σ (.n 3)).limb 0 *
          addressOfIndex (j + 1) at hy
      change ∃ n < capE, (Cf.fn.params.map σ).getD 1 0 = gen ^ n ∧ ∃ j < n,
        y = ((Cf.fn.params.map σ).getD 3 0).limb 0 * addressOfIndex (j + 1)
      rw [hps]
      exact hy
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact hy.elim
  · obtain rfl := hxpre q hq
    obtain ⟨ylo, yhi, j, -, hhi, -, hj, rfl⟩ := hy
    simp only [loop1Xpre, idxC, baseC] at hhi ⊢
    have h1 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 1 = σ (.n 1) := by rw [hps]; rfl
    have h3 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 3 = σ (.n 3) := by rw [hps]; rfl
    simp only [CCell.valW, prodW, pow_one, mul_one, one_mul, h1, h3] at hhi ⊢
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one] at hhi
    obtain ⟨hyE, hng⟩ := rep_spec hhi
    refine .inl ⟨_, hsm, ?_⟩
    change ∃ n < capE, (Cf.fn.params.map σ).getD 1 0 = gen ^ n ∧ ∃ j < n,
      _ = ((Cf.fn.params.map σ).getD 3 0).limb 0 * addressOfIndex (j + 1)
    rw [hps]
    refine ⟨yhi, hyE, by rw [gen_pow_eq_ofK]; exact hng, j, hj, ?_⟩
    change (σ (.n 3) * ofK (addressOfIndex 1) * ofK (addressOfIndex j)).limb 0 =
      (σ (.n 3)).limb 0 * addressOfIndex (j + 1)
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
        addressOfIndex, ← pow_add,
      Nat.add_comm 1 j]

/-! ## `pcs_claim` -/

/-- A `match` of a block: the arm its selector's word names is walked. -/
theorem walkArms_arm {x : V} :
    ∀ (arms : List (List Stmt)) (j : ℕ) {es : List Ev}, walkArms σ x j arms = .fall es →
    ∃ r < arms.length, σ x = ofK (addressOfIndex (j + r)) ∧ walk σ (arms.getD r []) = .fall es
  | [], _, _, h => by simp [walkArms] at h
  | a :: as, j, es, h => by
    unfold walkArms at h
    split_ifs at h with hx
    · exact ⟨0, by simp, hx, h⟩
    · obtain ⟨r, hr, hσ, hw⟩ := walkArms_arm as (j + 1) h
      exact ⟨r +
          1, by simpa using hr, by rw [hσ, show j + 1 + r = j + (r + 1) by omega], by
          simpa using hw⟩

/-- An arm sets the value `v` to the word `w`: a copy of a constant. -/
@[expose] def pinB (arm : List Stmt) (v : ℕ) (w : E) : Bool :=
  arm.any fun
    | .atom (.copy d s) => d == .n v && hasB arm (.atom (.const s w))
    | _ => false

theorem pin_val {rd : Reader} {arm : List Stmt} {v : ℕ} {w : E} (h : pinB arm v w = true)
    {es : List Ev} (hw : walk σ arm = .fall es) (hh : ∀ e ∈ es, e.Holds rd σ) : σ (.n v) = w := by
  obtain ⟨st, hst, h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i d s
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hc⟩ := h
    have hcp : Ev.atom (.copy (.n v) s) ∈ es := by
      obtain ⟨es1, h1, hsub⟩ := stmt_mem_walk hw hst
      simp only [walk1, Out.fall.injEq] at h1
      exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)
    have e1 : σ (.n v) = σ s := hh _ hcp
    have e2 : σ s = w := hh _ (atom_ev hc hw)
    exact e1.trans e2
  · cases h

/-- Arm `r` of `pcs_claim`'s `match` on the size `n = 16 + r`: the parity and `claimShape n`'s
words. -/
@[expose] def armB (r : ℕ) (arm : List Stmt) : Bool :=
  hasB arm (.atom (.const (.n 102) (word ((16 + r) % 2) 0))) &&
    pinB arm 107 ((B1.Pcs.claimShape (16 + r)).getD 0 0) && pinB arm 109
        ((B1.Pcs.claimShape (16 + r)).getD 2 0) &&
    pinB arm 111 ((B1.Pcs.claimShape (16 + r)).getD 3 0) && pinB arm 113
        ((B1.Pcs.claimShape (16 + r)).getD 4 0) &&
    pinB arm 115 ((B1.Pcs.claimShape (16 + r)).getD 5 0) && pinB arm 117
        ((B1.Pcs.claimShape (16 + r)).getD 6 0)

/-- `pcs_claim`'s `match` on the size, at its place in the body. -/
@[expose] def matchB (l : List Stmt) : Bool :=
  match l[81]? with
  | some (Stmt.match_ x arms) => x == V.n 0 && arms.length == 17 &&
      (List.range 17).all fun r ↦ armB r (arms.getD r [])
  | _ => false

/-- The parity's branch for an odd size: `pcs_odd_value` hints the value into the record's cell
`out[6]` and writes the claim's last three cells. -/
@[expose] def claimOdd : List Stmt :=
  [.atom (.const (.n 227) (word 64 0)), .atom (.mul (.n 228) (.n 4) (.n 227)),
    .call (fn_idx% «pcs_odd_value») [.n 1, .n 228, .n 223, .n 224] []]

/-- The parity's branch for an even size: the claim's last cell stored, then the value `el[n + 1]`
copied to the record's cell `out[6]`. -/
@[expose] def claimEven : List Stmt :=
  [.atom (.load (.n 229) (.n 223) 0), .atom (.load (.n 229) (.n 224) 2),
      .atom (.mul (.n 230) (.n 5) (.n 65)),
    .atom (.load (.n 231) (.n 230) 1), .atom (.load (.n 231) (.n 4) 6)]

/-- The calls of `pcs_claim`. -/
@[expose] def claimCalls : List CallT :=
  [(fn_idx% «pcs_lane», [.n 1, .n 14], [.n 19, .n 20, .n 21, .n 22, .n 23]),
    (fn_idx% «pcs_lane», [.n 1, .n 15], [.n 28, .n 29, .n 30, .n 31, .n 32]),
    (fn_idx% «pcs_lane», [.n 1, .n 16], [.n 37, .n 38, .n 39, .n 40, .n 41]),
    (fn_idx% «pcs_lane», [.n 1, .n 17], [.n 46, .n 47, .n 48, .n 49, .n 50]),
    (fn_idx% «pcs_lane», [.n 1, .n 18], [.n 55, .n 56, .n 57, .n 58, .n 59]),
    (fn_idx% «pcs_claim_loop0», [.n 220, .n 107, .n 1, .n 5, .n 222, .n 9], []),
    (fn_idx% «pcs_odd_value», [.n 1, .n 228, .n 223, .n 224], []),
    (fn_idx% «pcs_keccak», [.n 6, .n 111, .n 113, .n 103, .n 104], [.n 232, .n 233, .n 234]),
    (fn_idx% «pcs_shake», [.n 236, .n 115, .n 117, .n 105], [.n 237, .n 238, .n 239]),
    (fn_idx% «pcs_claim_loop1»,
      [.n 286, .n 65, .n 2, .n 5, .n 3, .n 1, .n 265, .n 274, .n 283, .n 61], [])]

/-- The statements `claim_semF` reads before the first hash. -/
@[expose] def claim95 : List Stmt :=
  [Stmt.atom (.load (.n 7) (.n 6) 0), .atom (.load (.n 8) (.n 6) 1), .atom (.load (.n 80) (.n 6) 2),
      .atom (.load (.n 89) (.n 6) 3), .atom (.const (.n 64) (word 65536 0)),
          .atom (.mul (.n 65) (.n 0) (.n 64)),
      .atom (.const (.n 218) (word 1 0)), .atom (.add (.n 219) (.n 218) (.n 107)),
      .atom (.const (.n 220) (word 1 0)), .atom (.const (.n 221) (word 4 0)),
      .atom (.mul (.n 222) (.n 6) (.n 221)),
      .callIf (.n 219) (fn_idx% «pcs_claim_loop0») [.n 220, .n 107, .n 1, .n 5, .n 222, .n 9],
      .atom (.mul (.n 224) (.n 6) (.n 109)), .atom (.const (.n 225) (word 1 0)),
      .atom (.add (.n 226) (.n 102) (.n 225)), .ite (.n 226) claimOdd claimEven]

/-- The statements between the two hashes. -/
@[expose] def claim98 : List Stmt :=
    [.atom (.const (.n 235) (word 4 0)), .atom (.mul (.n 236) (.n 6) (.n 235))]

/-- What `claim_semF` reads of `pcs_claim`'s body before its `ret`. -/
@[expose] def claimB (f : Fn) : Bool :=
  endsB f.body && matchB f.body.dropLast && (callsL f.body.dropLast == claimCalls) &&
    claim95.all (hasB (f.body.dropLast.take 95)) && claim98.all (hasB (f.body.dropLast.take 98))

theorem claim_facts : (coreProgram.find? (fn_idx% «pcs_claim»)).any claimB = true := by
  decide +kernel

/-- No call of `g` among the first `k` statements. -/
@[expose] def freshB (l : List Stmt) (k : ℕ) (g : FnId) :
    Bool := (callsL (l.take k)).all fun c ↦ c.1 != g

theorem claim_fresh : (coreProgram.find? (fn_idx% «pcs_claim»)).any (fun f ↦
    freshB f.body.dropLast 95 (fn_idx% «pcs_keccak») && freshB f.body.dropLast 95
    (fn_idx% «pcs_shake») &&
      freshB f.body.dropLast 98 (fn_idx% «pcs_shake») &&
      freshB f.body.dropLast 95 (fn_idx% «pcs_claim_loop1»)) = true := by decide +kernel

/-- **The events of the first `k` statements come before a later call.** -/
theorem before_call {l : List Stmt} {k : ℕ} {g : FnId} (hf : freshB l k g = true) {pre es : List Ev}
    {args rets : List V} (hw : walk σ l = .fall (pre ++ Ev.call g args rets :: es)) :
    ∃ eA, walk σ (l.take k) = .fall eA ∧ ∀ e ∈ eA, e ∈ pre := by
  obtain ⟨eA, eB, hA, h⟩ := walk_take hw k
  refine ⟨eA, hA, (CoreMode.Own.opening_queries.prefix_of_mem h fun hm ↦ ?_).1⟩
  have := List.all_eq_true.mp hf _ (walk_calls _ hA hm)
  simp at this

/-- A cell past a moved pointer. -/
theorem limb_gen_mul (x : E) (a b : ℕ) :
    (x * gen ^ a).limb 0 * addressOfIndex b = x.limb 0 * addressOfIndex (a + b) := by
  rw [gen_pow_eq_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
      addressOfIndex, ← pow_add]

/-- **The arm of the size**: a path through the `match` walks the arm `r` its selector's word names,
and has the arm's constants. -/
theorem claim_arm {rd : Reader} {l : List Stmt} (hm : matchB l = true) {eA : List Ev} {k : ℕ}
    (hk81 : 81 < k) (hA : walk σ (l.take k) = .fall eA) (hh : ∀ e ∈ eA, e.Holds rd σ) :
    ∃ r < 17, σ (.n 0) = gen ^ r ∧ σ (.n 102) = word ((16 + r) % 2) 0 ∧
      σ (.n 107) = (B1.Pcs.claimShape (16 + r)).getD 0 0 ∧ σ (.n 109) =
          (B1.Pcs.claimShape (16 + r)).getD 2 0 ∧
      σ (.n 111) = (B1.Pcs.claimShape (16 + r)).getD 3 0 ∧ σ (.n 113) =
          (B1.Pcs.claimShape (16 + r)).getD 4 0 ∧
      σ (.n 115) = (B1.Pcs.claimShape (16 + r)).getD 5 0 ∧ σ (.n 117) =
          (B1.Pcs.claimShape (16 + r)).getD 6 0 := by
  unfold matchB at hm
  split at hm
  · rename_i x arms heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, hlen⟩, harms⟩ := hm
    have hmem : Stmt.match_ (.n 0) arms ∈ l.take k :=
      List.mem_of_getElem? (i := 81) (by rw [List.getElem?_take_of_lt hk81]; exact heq)
    obtain ⟨es1, hw1, hsub⟩ := stmt_mem_walk hA hmem
    rw [walk1] at hw1
    obtain ⟨r, hr, hσ, hwa⟩ := walkArms_arm arms 0 hw1
    rw [hlen] at hr
    rw [Nat.zero_add, ← gen_pow_eq_ofK] at hσ
    have ha := List.all_eq_true.mp harms r (List.mem_range.mpr hr)
    simp only [armB, Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨a2, a7⟩, a9⟩, a11⟩, a13⟩, a15⟩, a17⟩ := ha
    have hha : ∀ e ∈ es1, e.Holds rd σ := fun e he ↦ hh e (hsub e he)
    exact ⟨r, hr, hσ, hha _ (atom_ev a2 hwa), pin_val a7 hwa hha, pin_val a9 hwa hha,
        pin_val a11 hwa hha,
      pin_val a13 hwa hha, pin_val a15 hwa hha, pin_val a17 hwa hha⟩
  · cases hm

/-- **The size's words before the first hash**: at the size `n = 16 + r` the selector is `g^r`, the
size's word `g^n`, the pairs' bound `g^(n / 2 + 1)`, and the parity's guard is `0` exactly where `n`
is odd. -/
theorem claim_size {rd : Reader} {f : Fn} (hb : claimB f = true) {eC : List Ev}
    (hC : walk σ (f.body.dropLast.take 95) = .fall eC) (hhC : ∀ e ∈ eC, e.Holds rd σ) :
    ∃ r < 17, σ (.n 0) = gen ^ r ∧ σ (.n 65) = gen ^ (16 + r) ∧ σ (.n 107) = gen ^
    ((16 + r) / 2 + 1) ∧
      (σ (.n 226) = 0 ↔ (16 + r) % 2 = 1) ∧
      σ (.n 109) = (B1.Pcs.claimShape (16 + r)).getD 2 0 ∧ σ (.n 111) =
          (B1.Pcs.claimShape (16 + r)).getD 3 0 ∧
      σ (.n 113) = (B1.Pcs.claimShape (16 + r)).getD 4 0 ∧ σ (.n 115) =
          (B1.Pcs.claimShape (16 + r)).getD 5 0 ∧
      σ (.n 117) = (B1.Pcs.claimShape (16 + r)).getD 6 0 := by
  simp only [claimB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨-, hm⟩, -⟩, hat95⟩, -⟩ := hb
  obtain ⟨r, hr, e0, e102, e107, e109, e111, e113, e115, e117⟩ := claim_arm hm (by omega) hC hhC
  have at' : ∀ {a : Atom}, Stmt.atom a ∈ claim95 → a.Holds rd σ := fun h ↦
    hhC _ (atom_ev (List.all_eq_true.mp hat95 _ h) hC)
  have e64 : σ (.n 64) = word 65536 0 :=
      at' (a := .const (.n 64) (word 65536 0)) (by simp [claim95])
  have e65 : σ (.n 65) = σ (.n 0) * σ (.n 64) :=
      at' (a := .mul (.n 65) (.n 0) (.n 64)) (by simp [claim95])
  have e225 : σ (.n 225) = word 1 0 := at' (a := .const (.n 225) (word 1 0)) (by simp [claim95])
  have e226 : σ (.n 226) = σ (.n 102) + σ (.n 225) :=
      at' (a := .add (.n 226) (.n 102) (.n 225)) (by simp [claim95])
  refine ⟨r, hr, e0, ?_, ?_, ?_, e109, e111, e113, e115, e117⟩
  · rw [e65, e64, e0, show word 65536 0 = gen ^
      16 from word_two_pow (a := 16) (by omega), ← pow_add,
      Nat.add_comm r 16]
  · rw [e107]
    exact word_two_pow (a := (16 + r) / 2 + 1) (by omega)
  · rw [e226, e102, e225, e_add_eq_zero_iff]
    rcases Nat.mod_two_eq_zero_or_one (16 + r) with hpar | hpar
    · rw [hpar, word_zero, word_one]
      exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h (by omega)⟩
    · rw [hpar]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **`pcs_claim`'s obligations**: it owes the hashes their message and the points' loop its
elements. -/
theorem claim_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «pcs_claim») = some Cf.fn) (hsm : Cf.sm Cf.fn.id = none)
    (hlane : Cf.sm (fn_idx% «pcs_lane») = none)
    (h0 : Cf.sm (fn_idx% «pcs_claim_loop0») = some loop0Sem)
    (hodd : Cf.sm (fn_idx% «pcs_odd_value») = some oddSem)
    (hk : Cf.sm (fn_idx% «pcs_keccak») = some pcsKeccakSem)
    (hs : Cf.sm (fn_idx% «pcs_shake») = some pcsShakeSem)
    (h1 : Cf.sm (fn_idx% «pcs_claim_loop1») = some loop1Sem) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hb : claimB Cf.fn = true := by simpa [hfind] using claim_facts
  have hfr := claim_fresh
  simp only [hfind, Option.any_some, Bool.and_eq_true] at hfr
  obtain ⟨⟨⟨frk, frs⟩, frs'⟩, fr1⟩ := hfr
  have hb0 := hb
  simp only [claimB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨he, -⟩, hc⟩, hat95⟩, hat98⟩ := hb
  have h95 : ∀ {s : Stmt}, s ∈ claim95 → hasB (Cf.fn.body.dropLast.take 95) s = true :=
    fun h ↦ List.all_eq_true.mp hat95 _ h
  have hid : Cf.fn.id = fn_idx% «pcs_claim» := Program.id_of_find? hfind
  refine
    { own := fun S hS ↦ (by rw [hsm] at hS; cases hS)
      call := fun t g _ _ pre args rets es vs S hw hS ↦ ?_
      tail := fun pre args es vs S _ hS ↦ (by rw [hsm] at hS; cases hS)
      ret := fun es vs S _ hS ↦ (by rw [hsm] at hS; cases hS)
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  obtain ⟨hf, -⟩ := ends_walk he hw
  have hev := hholds _ _ hw
  have hmemc : (g, args, rets) ∈ claimCalls :=
    hc ▸ walk_calls _ hf (List.mem_append_right _ List.mem_cons_self)
  -- the three calls with an entry set
  have main : ∀ {k : ℕ}, 95 ≤ k → freshB Cf.fn.body.dropLast k g = true →
      ∃ r < 17, (∀ t < 2 * ((16 + r) / 2 + 1),
          SemW Cf rd σ pre ((σ (.n 5)).limb 0 * addressOfIndex t)) ∧
        (∀ t ≤ (11 + 3 * (16 + r)) / 2 + 2, WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre
            ((σ (.n 6)).limb 0 * addressOfIndex t) ∨
          SemW Cf rd σ pre ((σ (.n 6)).limb 0 * addressOfIndex t)) ∧
        σ (.n 65) = gen ^ (16 + r) ∧ σ (.n 111) = (B1.Pcs.claimShape (16 + r)).getD 3 0 ∧
        σ (.n 113) = (B1.Pcs.claimShape (16 + r)).getD 4 0 ∧ σ (.n 115) =
            (B1.Pcs.claimShape (16 + r)).getD 5 0 ∧
        σ (.n 117) = (B1.Pcs.claimShape (16 + r)).getD 6 0 := by
    intro k hk95 hfresh
    obtain ⟨eA, hA, hsub⟩ := before_call hfresh hf
    have hh : ∀ e ∈ eA, e.Holds rd σ := fun e he ↦ hev e (List.mem_append_left _ (hsub e he))
    have h95' :
        ∀ {eC : List Ev}, walk σ (Cf.fn.body.dropLast.take 95) = .fall eC → ∀ e ∈ eC, e ∈ eA := by
      intro eC hC e he
      obtain ⟨eC', eD, hC', h⟩ := walk_take hA 95
      rw [List.take_take, Nat.min_eq_left hk95, hC, Out.fall.injEq] at hC'
      rw [h, ← hC']
      exact List.mem_append_left _ he
    obtain ⟨eC, eD, hC, -⟩ := walk_take hA 95
    rw [List.take_take, Nat.min_eq_left hk95] at hC
    have hsubC := h95' hC
    have hhC : ∀ e ∈ eC, e.Holds rd σ := fun e he ↦ hh e (hsubC e he)
    obtain ⟨r, hr, -, h65, h107, h226, e109, e111, e113, e115, e117⟩ := claim_size hb0 hC hhC
    have inpre : ∀ e ∈ eC, e ∈ pre := fun e he ↦ hsub e (hsubC e he)
    have at' : ∀ {a : Atom}, Stmt.atom a ∈ claim95 → Ev.atom a ∈ eC := fun h ↦ atom_ev (h95 h) hC
    have e218 : σ (.n 218) = word 1 0 :=
        hhC _ (at' (a := .const (.n 218) (word 1 0)) (by simp [claim95]))
    have e219 : σ (.n 219) = σ (.n 218) + σ (.n 107) :=
      hhC _ (at' (a := .add (.n 219) (.n 218) (.n 107)) (by simp [claim95]))
    have e220 : σ (.n 220) = word 1 0 :=
        hhC _ (at' (a := .const (.n 220) (word 1 0)) (by simp [claim95]))
    have e221 : σ (.n 221) = word 4 0 :=
        hhC _ (at' (a := .const (.n 221) (word 4 0)) (by simp [claim95]))
    have e222 : σ (.n 222) = σ (.n 6) * σ (.n 221) :=
      hhC _ (at' (a := .mul (.n 222) (.n 6) (.n 221)) (by simp [claim95]))
    have e224 : σ (.n 224) = σ (.n 6) * σ (.n 109) :=
      hhC _ (at' (a := .mul (.n 224) (.n 6) (.n 109)) (by simp [claim95]))
    set n := 16 + r
    have hg4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by omega)
    have h109 : σ (.n 109) = gen ^ ((11 + 3 * n) / 2) := by
      rw [e109]
      have h := B1.Pcs.claimShape_head (n := n) (by omega)
      have := congrArg (·.getD 2 0) h
      simpa [B1.Pcs.claimShape] using this
    have h219 : σ (.n 219) ≠ 0 := by
      rw [e219, e218, word_one, h107, ne_eq, e_add_eq_zero_iff]
      intro h
      have := (gen_pow_eq_one_iff (a := n / 2 + 1)
          (lt_trans (by omega : n / 2 + 1 < 64) (by decide))).mp h.symm
      omega
    have c0 :
        Ev.call (fn_idx% «pcs_claim_loop0») [.n 220, .n 107, .n 1, .n 5, .n 222, .n 9] [] ∈ eC :=
      callIf_ev (h95 (by simp [claim95])) h219 hC
    have loop0 : ∀ y,
        (∃ j, j < n / 2 + 1 ∧ pairCells (σ (.n 5) * gen ^ (2 * j)) (σ (.n 222) * gen ^ (3 * j)) y) →
        SemW Cf rd σ pre y := by
      rintro y ⟨j, hj, hcells⟩
      refine .inr ⟨_, _, _, loop0Sem, inpre _ c0, h0, 0, n / 2 + 1, by omega,
        lt_trans (by omega : n / 2 + 1 < 64) (by decide), ?_, h107, j, Nat.zero_le _, hj, hcells⟩
      change σ (.n 220) = gen ^ 0
      rw [e220, word_one, pow_zero]
    refine ⟨r, hr, fun t ht ↦ ?_, fun t ht ↦ ?_, h65, e111, e113, e115, e117⟩
    · refine loop0 _ ⟨t / 2, by omega, .inl ⟨t % 2, Nat.mod_lt _ (by decide), ?_⟩⟩
      rw [limb_gen_mul, Nat.div_add_mod]
    · have store : ∀ {d p : V} {off : ℕ}, Ev.atom (.load d p off) ∈ eC →
          WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre (cellAt σ p off) :=
              fun h ↦ stored (inpre _ h)
      by_cases t4 : t < 4
      · obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        · exact .inl (store (at' (a := .load (.n 7) (.n 6) 0) (by simp [claim95])))
        · exact .inl (store (at' (a := .load (.n 8) (.n 6) 1) (by simp [claim95])))
        · exact .inl (store (at' (a := .load (.n 80) (.n 6) 2) (by simp [claim95])))
        · exact .inl (store (at' (a := .load (.n 89) (.n 6) 3) (by simp [claim95])))
      by_cases tp : t < 3 * (n / 2 + 1) + 4
      · refine .inr
          (loop0 _ ⟨(t - 4) / 3, by omega, .inr ⟨(t - 4) % 3, Nat.mod_lt _ (by decide), ?_⟩⟩)
        rw [e222, e221, hg4, mul_assoc, ← pow_add, limb_gen_mul]
        congr 2
        omega
      -- the last cells, by the parity
      have hmemI : Stmt.ite (.n 226) claimOdd claimEven ∈ Cf.fn.body.dropLast.take 95 :=
        hasB_mem (h95 (by simp [claim95]))
      obtain ⟨es1, hw1, hsub1⟩ := stmt_mem_walk hC hmemI
      rw [walk1] at hw1
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · have h226' : σ (.n 226) ≠ 0 := fun h ↦ by
          have := h226.mp h
          omega
        rw [ite_eq_right h226'] at hw1
        have ht2 : t = (11 + 3 * n) / 2 + 2 := by omega
        have hl : Ev.atom (.load (.n 229) (.n 224) 2) ∈ es1 := by
          cases hb : walk σ claimEven with
          | fall eb =>
            rw [hb] at hw1
            simp only [Out.pre, Out.fall.injEq] at hw1
            rw [← hw1]
            exact List.mem_append_right _ (atom_ev (by decide) hb)
          | ret _ _ => simp [claimEven, walk, walk1, Out.seq, Out.pre] at hb
          | stuck => simp [claimEven, walk, walk1, Out.seq, Out.pre] at hb
        have := stored (sigOf := Cf.sigOf) (H := Cf.H) (rd := rd)
            (ws0 := Cf.fn.params.map σ) (σ := σ)
          (inpre _ (hsub1 _ hl))
        rw [cellAt, e224, h109, limb_gen_mul] at this
        exact .inl (ht2 ▸ this)
      · rw [ite_eq_left (h226.mpr hpar)] at hw1
        have hl : Ev.call (fn_idx% «pcs_odd_value») [.n 1, .n 228, .n 223, .n 224] [] ∈ es1 := by
          cases hb : walk σ claimOdd with
          | fall eb =>
            rw [hb] at hw1
            simp only [Out.pre, Out.fall.injEq] at hw1
            rw [← hw1]
            exact List.mem_append_right _ (call_ev (by decide) hb)
          | ret _ _ => simp [claimOdd, walk, walk1, Out.seq, Out.pre] at hb
          | stuck => simp [claimOdd, walk, walk1, Out.seq, Out.pre] at hb
        refine .inr
            (.inr ⟨_, _, _, oddSem, inpre _ (hsub1 _ hl), hodd,
              .inr ⟨t - (11 + 3 * n) / 2, by omega, ?_⟩⟩)
        change (σ (.n 6)).limb 0 * addressOfIndex t =
          (σ (.n 224)).limb 0 * addressOfIndex (t - (11 + 3 * n) / 2)
        rw [e224, h109, limb_gen_mul]
        congr 2
        omega
  simp only [claimCalls, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmemc
  rcases hmemc with h | h | h | h | h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  iterate 5
    · obtain ⟨rfl, -, -⟩ := h
      rw [hlane] at hS
      cases hS
  · rw [h0, Option.some.injEq] at hS
    subst hS
    exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
  · rw [hodd, Option.some.injEq] at hS
    subst hS
    exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
  · -- Keccak-256's message
    rw [hk, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    obtain ⟨p, s, i, hp, hst, hpv, hsv, hi, rfl⟩ := hy
    change σ (.n 111) = gen ^ p at hpv
    change σ (.n 113) = gen ^ s at hsv
    obtain ⟨r, hr, -, msg, -, e111, e113, -, -⟩ := main (le_refl 95) frk
    have ok := B1.Pcs.claimShape_ok (n := 16 + r) (by omega) (by omega)
    obtain ⟨⟨-, hp64, -⟩, hlast, -, -, -, -, -, hsel, -⟩ := ok
    have ep : p = B1.Pcs.claimWhole (16 + r) / 2 := by
      refine gen_pow_inj (lt_trans hp (by decide)) (lt_trans hp64 (by decide)) (hpv.symm.trans ?_)
      rw [e111]
      exact word_two_pow hp64
    have es' : s = B1.Pcs.claimSel (16 + r) := by
      refine gen_pow_inj (lt_trans hst (by decide)) (lt_trans hsel (by decide)) (hsv.symm.trans ?_)
      rw [e113]
      exact word_two_pow hsel
    rw [ep, es', hlast] at hi
    refine msg i (le_trans hi ?_)
    unfold B1.Pcs.claimLast
    omega
  · -- SHAKE256's message, two cells past
    rw [hs, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    obtain ⟨p, s, i, hp, hst, hpv, hsv, hi, rfl⟩ := hy
    change σ (.n 115) = gen ^ p at hpv
    change σ (.n 117) = gen ^ s at hsv
    obtain ⟨r, hr, -, msg, -, -, -, e115, e117⟩ := main (le_refl 95) frs
    obtain ⟨-, -, ⟨-, hp64, -⟩, hlast, -, -, -, -, hsel⟩ :=
        B1.Pcs.claimShape_ok (n := 16 + r) (by omega) (by omega)
    obtain ⟨eA, hA, hsub⟩ := before_call frs' hf
    have h235 : σ (.n 235) = word 4 0 :=
      hev _ (List.mem_append_left _
          (hsub _ (atom_ev (List.all_eq_true.mp hat98 (.atom (.const (.n 235) (word 4 0)))
        (by simp [claim98])) hA)))
    have h236 : σ (.n 236) = σ (.n 6) * σ (.n 235) :=
      hev _ (List.mem_append_left _
          (hsub _ (atom_ev (List.all_eq_true.mp hat98 (.atom (.mul (.n 236) (.n 6) (.n 235)))
        (by simp [claim98])) hA)))
    have ep : p = B1.Pcs.claimShakeWhole (16 + r) / 2 := by
      refine gen_pow_inj (lt_trans hp (by decide)) (lt_trans hp64 (by decide)) (hpv.symm.trans ?_)
      rw [e115]
      exact word_two_pow hp64
    have es' : s = B1.Pcs.claimShakeSel (16 + r) := by
      refine gen_pow_inj (lt_trans hst (by decide)) (lt_trans hsel (by decide)) (hsv.symm.trans ?_)
      rw [e117]
      exact word_two_pow hsel
    rw [ep, es', hlast] at hi
    change WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre
        ((σ (.n 236)).limb 0 * addressOfIndex i) ∨
      SemW Cf rd σ pre ((σ (.n 236)).limb 0 * addressOfIndex i)
    rw [h236, h235, show word 4 0 = gen ^ 2 from word_two_pow (a := 2) (by omega), limb_gen_mul]
    refine msg (2 + i) ?_
    unfold B1.Pcs.claimLast at hi
    omega
  · -- the points' loop's elements
    rw [h1, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ .inr ?_⟩
    obtain ⟨m, hm', hng, j, hj, rfl⟩ := hy
    change σ (.n 65) = gen ^ m at hng
    change SemW Cf rd σ pre ((σ (.n 5)).limb 0 * addressOfIndex (j + 1))
    obtain ⟨r, hr, el, -, h65, -⟩ := main (by omega : 95 ≤ 95) fr1
    have : m = 16 + r :=
        gen_pow_inj (lt_trans hm' (by decide)) (lt_trans (by omega : 16 + r < 64) (by decide))
      (hng.symm.trans h65)
    exact el (j + 1) (by omega)

end

end LeanVM.Guest.CoreMode.Own.pcs_claim
