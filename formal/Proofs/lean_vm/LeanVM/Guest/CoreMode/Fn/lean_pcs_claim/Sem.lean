/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Sem

  The obligations (`CoreMode.SemF`) of the semantic contracts of `lean_pcs_claim`'s cells.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Data
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Walk
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
public import LeanVM.Guest.B1.LeanPcs.HashShape
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fam.FoldDefs
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_pair»
import LeanVM.Guest.Data.ValNames.«lean_pcs_odd_value»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_loop0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_loop1»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim»
import Mathlib.Tactic.Ring

/-!
# The claim's cells written

* `pair_semF`, `odd_semF`: the stores of `lean_pcs_pair` and `lean_pcs_odd_value`;
* `loop0_semF`: the step's `lean_pcs_pair`, then the tail call's cells;
* `loop1_semF`: the elements it reads are owed at its entry, its tail call's the same;
* `claim_semF`: `lean_pcs_claim` owes `loop1` the elements `el[1]` to `el[n]`, which its pairs' loop
  wrote.

Each states what it reads of the body as a Bool check, run by the kernel on the body (`*_facts`).
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_claim

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Core.Value
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.CoreMode.Own.opening_queries (stmt_mem_walk)

@[expose] public section

/-- `lean_pcs_pair`'s values the obligations name. -/
abbrev prTabs : V := .n (val% «lean_pcs_pair» "tabs")
abbrev prEl : V := .n (val% «lean_pcs_pair» "el")
abbrev prCells : V := .n (val% «lean_pcs_pair» "cells")
abbrev prX : V := .n (val% «lean_pcs_pair» "x")
abbrev prXNext : V := .n (val% «lean_pcs_pair» "x_next")

/-- `lean_pcs_odd_value`'s. -/
abbrev odTabs : V := .n (val% «lean_pcs_odd_value» "tabs")
abbrev odEl : V := .n (val% «lean_pcs_odd_value» "el_value")
abbrev odAt : V := .n (val% «lean_pcs_odd_value» "at")
abbrev odX : V := .n (val% «lean_pcs_odd_value» "x")
abbrev odS : V := .n (val% «lean_pcs_odd_value» "s")

/-- `lean_pcs_claim_loop0`'s, the loop over the pairs `m`. -/
abbrev l0M : V := .n (val% «lean_pcs_claim_loop0» "xm")
abbrev l0Bound : V := .n (val% «lean_pcs_claim_loop0» "bound")
abbrev l0Tabs : V := .n (val% «lean_pcs_claim_loop0» "tabs")
abbrev l0El : V := .n (val% «lean_pcs_claim_loop0» "el")
abbrev l0Cells : V := .n (val% «lean_pcs_claim_loop0» "cells")
abbrev l0Carry : V := .n (val% «lean_pcs_claim_loop0» "carry")
abbrev l0M2 : V := .n (val% «lean_pcs_claim_loop0» "m2")
abbrev l0PairEl : V := .n (val% «lean_pcs_claim_loop0» "pair_el")
abbrev l0PairCells0 : V := .n (val% «lean_pcs_claim_loop0» "pair_cells~0")
abbrev l0PairCells : V := .n (val% «lean_pcs_claim_loop0» "pair_cells")
abbrev l0PairCarry : V := .n (val% «lean_pcs_claim_loop0» "pair_carry")
abbrev l0Cond0 : V := .n (val% «lean_pcs_claim_loop0» "cond~0")
abbrev l0Cond1 : V := .n (val% «lean_pcs_claim_loop0» "cond~1")
abbrev l0Cond : V := .n (val% «lean_pcs_claim_loop0» "cond")
abbrev l0Next0 : V := .n (val% «lean_pcs_claim_loop0» "next~0")
abbrev l0Next : V := .n (val% «lean_pcs_claim_loop0» "next")

/-- `lean_pcs_claim_loop1`'s, the loop over the coordinates `b`. -/
abbrev l1B : V := .n (val% «lean_pcs_claim_loop1» "xb")
abbrev l1Bound : V := .n (val% «lean_pcs_claim_loop1» "bound")
abbrev l1Point : V := .n (val% «lean_pcs_claim_loop1» "point")
abbrev l1El : V := .n (val% «lean_pcs_claim_loop1» "el")
abbrev l1Oodp : V := .n (val% «lean_pcs_claim_loop1» "oodp")
abbrev l1Tabs : V := .n (val% «lean_pcs_claim_loop1» "tabs")
abbrev l1C0 : V := .n (val% «lean_pcs_claim_loop1» "c0")
abbrev l1C1 : V := .n (val% «lean_pcs_claim_loop1» "c1")
abbrev l1C2 : V := .n (val% «lean_pcs_claim_loop1» "c2")
abbrev l1RootEnd : V := .n (val% «lean_pcs_claim_loop1» "root_end")
abbrev l1Next : V := .n (val% «lean_pcs_claim_loop1» "next")

/-- `lean_pcs_claim`'s. -/
abbrev vNsel : V := .n (val% «lean_pcs_claim» "nsel")
abbrev vTabs : V := .n (val% «lean_pcs_claim» "tabs")
abbrev vOut : V := .n (val% «lean_pcs_claim» "out")
abbrev vEl : V := .n (val% «lean_pcs_claim» "el")
abbrev vMsg : V := .n (val% «lean_pcs_claim» "msg")
abbrev vMsg0 : V := .n (val% «lean_pcs_claim» "msg[0]")
abbrev vMsg1 : V := .n (val% «lean_pcs_claim» "msg[1]")
abbrev vCarry : V := .n (val% «lean_pcs_claim» "carry")
abbrev vNg0 : V := .n (val% «lean_pcs_claim» "ng~0")
abbrev vNg : V := .n (val% «lean_pcs_claim» "ng")
abbrev vCells0 : V := .n (val% «lean_pcs_claim» "cells[0]")
abbrev vCells1 : V := .n (val% «lean_pcs_claim» "cells[1]")
abbrev vOdd : V := .n (val% «lean_pcs_claim» "odd")
abbrev vPairs : V := .n (val% «lean_pcs_claim» "pairs_g")
abbrev vEnd : V := .n (val% «lean_pcs_claim» "end_g")
abbrev vKpairs : V := .n (val% «lean_pcs_claim» "kpairs_g")
abbrev vKsel : V := .n (val% «lean_pcs_claim» "ksel")
abbrev vSpairs : V := .n (val% «lean_pcs_claim» "spairs_g")
abbrev vSsel : V := .n (val% «lean_pcs_claim» "ssel")
abbrev vPairsCond0 : V := .n (val% «lean_pcs_claim» "pairs_cond~0")
abbrev vPairsCond : V := .n (val% «lean_pcs_claim» "pairs_cond")
abbrev vM : V := .n (val% «lean_pcs_claim» "m")
abbrev vCellsG : V := .n (val% «lean_pcs_claim» "cells~0")
abbrev vCells : V := .n (val% «lean_pcs_claim» "cells")
abbrev vLastCarry : V := .n (val% «lean_pcs_claim» "last_carry")
abbrev vAt : V := .n (val% «lean_pcs_claim» "at")
abbrev vOddTest0 : V := .n (val% «lean_pcs_claim» "odd_test~0")
abbrev vOddTest : V := .n (val% «lean_pcs_claim» "odd_test")
abbrev vOutValue0 : V := .n (val% «lean_pcs_claim» "out_value~0")
abbrev vOutValue : V := .n (val% «lean_pcs_claim» "out_value")
abbrev vAt2 : V := .n (val% «lean_pcs_claim» "at[2]")
abbrev vValue0 : V := .n (val% «lean_pcs_claim» "value~0")
abbrev vValue : V := .n (val% «lean_pcs_claim» "value")
abbrev vCells2G : V := .n (val% «lean_pcs_claim» "cells@2~0")
abbrev vCells2 : V := .n (val% «lean_pcs_claim» "cells@2")

/-- The places in `lean_pcs_claim`'s body of its `match` on the size, of the claim's hash and of its
seed's. -/
abbrev sizeAt : ℕ := pos% «lean_pcs_claim» "odd"
abbrev hashAt : ℕ := pos% «lean_pcs_claim» "h01"
abbrev seedAt : ℕ := pos% «lean_pcs_claim» "s01"

end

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

/-! ## `lean_pcs_pair` and `lean_pcs_odd_value` -/

/-- What `pair_semF` reads of `lean_pcs_pair`. -/
@[expose] noncomputable def pairB (f : Fn) : Bool :=
  f.params == [prTabs, prEl, prCells, .n (val% «lean_pcs_pair» "carry")] && endsB f.body &&
    hasB f.body.dropLast (.atom (.load prX prEl 0)) &&
    hasB f.body.dropLast (.atom (.load prXNext prEl 1)) &&
    hasB f.body.dropLast (.atom (.load (.n (val% «lean_pcs_pair» "cells[2]")) prCells 2)) &&
    hasB f.body.dropLast (.atom (.load (.n (val% «lean_pcs_pair» "cells[3]")) prCells 3)) &&
    hasB f.body.dropLast (.atom (.load (.n (val% «lean_pcs_pair» "cells[4]")) prCells 4)) &&
    Res.sitesB (callIn
      [(fn_idx% «lean_pcs_element», [prTabs, prX],
          [.n (val% «lean_pcs_pair» "p"), .n (val% «lean_pcs_pair» "q"), .n (val% «lean_pcs_pair» "r"),
            .n (val% «lean_pcs_pair» "s")]),
        (fn_idx% «lean_pcs_element», [prTabs, prXNext],
          [.n (val% «lean_pcs_pair» "p_next"), .n (val% «lean_pcs_pair» "q_next"),
            .n (val% «lean_pcs_pair» "r_next"), .n (val% «lean_pcs_pair» "s_next")])]) f.body.dropLast

theorem pair_facts : (coreProgram.find? (fn_idx% «lean_pcs_pair»)).any pairB = true := by decide +kernel

/-- What `odd_semF` reads of `lean_pcs_odd_value`. -/
@[expose] noncomputable def oddB (f : Fn) : Bool :=
  f.params == [odTabs, odEl, .n (val% «lean_pcs_odd_value» "carry"), odAt] && endsB f.body &&
    hasB f.body.dropLast (.atom (.load odX odEl 0)) &&
    hasB f.body.dropLast (.atom (.load (.n (val% «lean_pcs_odd_value» "at[0]")) odAt 0)) &&
    hasB f.body.dropLast (.atom (.load (.n (val% «lean_pcs_odd_value» "at[1]")) odAt 1)) &&
    hasB f.body.dropLast (.atom (.load odS odAt 2)) &&
    Res.sitesB (callIn
      [(fn_idx% «lean_pcs_element», [odTabs, odX],
        [.n (val% «lean_pcs_odd_value» "p"), .n (val% «lean_pcs_odd_value» "q"),
          .n (val% «lean_pcs_odd_value» "r"), odS])]) f.body.dropLast

theorem odd_facts : (coreProgram.find? (fn_idx% «lean_pcs_odd_value»)).any oddB = true := by
  decide +kernel

/-- **A function of stores alone**: its contract has no entry set, its callees, those of `L`, none,
and its return set is written. -/
theorem straight_semF {Cf : CFun} {rd : Reader} {S : SemC} (hsm : Cf.sm Cf.fn.id = some S)
    (hnp : S.np = Cf.fn.params.length) (hnr : S.nr = 0) (hends : endsB Cf.fn.body = true)
    {L : List CallT} (hsites : Res.sitesB (callIn L) Cf.fn.body.dropLast = true)
    (hcal : ∀ c ∈ L, c.1 ≠ Cf.fn.id ∧ Cf.sm c.1 = none)
    (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = [])
    (hret : ∀ es, walk σ Cf.fn.body.dropLast = .fall es → ∀ y, S.post rd (Cf.fn.params.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y) : SemF Cf rd σ := by
  -- a call event names a callee without a contract
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      g ≠ Cf.fn.id ∧ Cf.sm g = none := fun hw he ↦
    hcal (_, _, _) (walk_callIn hsites (ends_walk hends hw).1 he)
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

/-- **`lean_pcs_pair`'s obligations.** -/
theorem pair_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «lean_pcs_pair») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some pairSem) (hsme : Cf.sm (fn_idx% «lean_pcs_element») = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : pairB Cf.fn = true := by simpa [hfind] using pair_facts
  simp only [pairB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, he⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «lean_pcs_pair» := Program.id_of_find? hfind
  refine straight_semF hsm (by rw [hp]; rfl) rfl he hc (fun c hcm ↦ ?_)
      hxpre hxpost fun es hw y hy ↦ ?_
  · have h1 : c.1 = fn_idx% «lean_pcs_element» := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl
      · rfl
      · rfl
    rw [h1, hid]
    exact ⟨by decide, hsme⟩
  · rw [hp] at hy
    change pairCells (σ prEl) (σ prCells) y at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact stored (atom_ev h0 hw)
      · exact stored (atom_ev h1 hw)
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact stored (atom_ev h2 hw)
      · exact stored (atom_ev h3 hw)
      · exact stored (atom_ev h4 hw)

/-- **`lean_pcs_odd_value`'s obligations.** -/
theorem odd_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «lean_pcs_odd_value») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some oddSem) (hsme : Cf.sm (fn_idx% «lean_pcs_element») = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : oddB Cf.fn = true := by simpa [hfind] using odd_facts
  simp only [oddB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, h0⟩, h1⟩, h2⟩, h3⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «lean_pcs_odd_value» := Program.id_of_find? hfind
  refine straight_semF hsm (by rw [hp]; rfl) rfl he hc (fun c hcm ↦ ?_)
      hxpre hxpost fun es hw y hy ↦ ?_
  · have h1 : c.1 = fn_idx% «lean_pcs_element» := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rw [hcm]
    rw [h1, hid]
    exact ⟨by decide, hsme⟩
  · rw [hp] at hy
    change y = (σ odEl).limb 0 * addressOfIndex 0 ∨ ∃ i < 3, y = (σ odAt).limb 0 *
        addressOfIndex i at hy
    rcases hy with rfl | ⟨i, hi, rfl⟩
    · exact stored (atom_ev h0 hw)
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact stored (atom_ev h1 hw)
      · exact stored (atom_ev h2 hw)
      · exact stored (atom_ev h3 hw)

/-! ## The pairs' loop -/

/-- What `loop0_semF` reads of `lean_pcs_claim_loop0`. -/
@[expose] noncomputable def loop0B (f : Fn) : Bool :=
  f.params == [l0M, l0Bound, l0Tabs, l0El, l0Cells, l0Carry] && endsB f.body &&
    hasB f.body.dropLast (.atom (.mul l0M2 l0M l0M)) &&
    hasB f.body.dropLast (.atom (.mul l0PairEl l0El l0M2)) &&
    hasB f.body.dropLast (.atom (.mul l0PairCells0 l0Cells l0M2)) &&
    hasB f.body.dropLast (.atom (.mul l0PairCells l0PairCells0 l0M)) &&
    hasB f.body.dropLast
        (.call (fn_idx% «lean_pcs_pair») [l0Tabs, l0PairEl, l0PairCells, l0PairCarry] []) &&
    hasB f.body.dropLast (.atom (.const l0Cond0 (word 2 0))) &&
    hasB f.body.dropLast (.atom (.mul l0Cond1 l0M l0Cond0)) &&
    hasB f.body.dropLast (.atom (.add l0Cond l0Cond1 l0Bound)) &&
    hasB f.body.dropLast (.atom (.const l0Next0 (word 2 0))) &&
    hasB f.body.dropLast (.atom (.mul l0Next l0M l0Next0)) &&
    hasB f.body.dropLast
        (.callIf l0Cond (fn_idx% «lean_pcs_claim_loop0»)
          [l0Next, l0Bound, l0Tabs, l0El, l0Cells, l0Carry]) &&
    Res.sitesB (callIn
      [(fn_idx% «lean_pcs_pair», [l0Tabs, l0PairEl, l0PairCells, l0PairCarry], []),
        (fn_idx% «lean_pcs_claim_loop0», [l0Next, l0Bound, l0Tabs, l0El, l0Cells, l0Carry], [])])
      f.body.dropLast

theorem loop0_facts : (coreProgram.find? (fn_idx% «lean_pcs_claim_loop0»)).any loop0B = true := by
  decide +kernel

/-- **The pairs' loop's obligations.** -/
theorem loop0_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «lean_pcs_claim_loop0») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some loop0Sem) (hsmp : Cf.sm (fn_idx% «lean_pcs_pair») = some pairSem)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hb : loop0B Cf.fn = true := by simpa [hfind] using loop0_facts
  simp only [loop0B, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, he⟩, mM2⟩, mPairEl⟩, mPairCells0⟩, mPairCells⟩, cp⟩, cCond0⟩, mCond1⟩,
      aCond⟩, cNext0⟩, mNext⟩, cl⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «lean_pcs_claim_loop0» := Program.id_of_find? hfind
  have hps : Cf.fn.params.map σ =
      [σ l0M, σ l0Bound, σ l0Tabs, σ l0El, σ l0Cells, σ l0Carry] := by rw [hp]; rfl
  have hne : fn_idx% «lean_pcs_pair» ≠ Cf.fn.id := by rw [hid]; decide
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      (g = fn_idx% «lean_pcs_pair» ∧ args = [l0Tabs, l0PairEl, l0PairCells, l0PairCarry] ∧ rets = []) ∨
        (g = Cf.fn.id ∧ args = [l0Next, l0Bound, l0Tabs, l0El, l0Cells, l0Carry] ∧ rets = []) :=
      fun hw hev ↦ by
    have := walk_callIn hc (ends_walk he hw).1 hev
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
  · -- `lean_pcs_pair` has no entry set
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
    have eM2 : σ l0M2 = σ l0M * σ l0M := hat mM2
    have ePairEl : σ l0PairEl = σ l0El * σ l0M2 := hat mPairEl
    have ePairCells0 : σ l0PairCells0 = σ l0Cells * σ l0M2 := hat mPairCells0
    have ePairCells : σ l0PairCells = σ l0PairCells0 * σ l0M := hat mPairCells
    have eCond0 : σ l0Cond0 = gen := (hat cCond0).trans word_gen
    have eCond1 : σ l0Cond1 = σ l0M * σ l0Cond0 := hat mCond1
    have eCond : σ l0Cond = σ l0Cond1 + σ l0Bound := hat aCond
    have eNext0 : σ l0Next0 = gen := (hat cNext0).trans word_gen
    have eNext : σ l0Next = σ l0M * σ l0Next0 := hat mNext
    obtain ⟨k, p, hkp, hp32, hm, hpairs, j, hkj, hjp, hcells⟩ := hy
    rw [List.map_nil, List.append_nil, hps] at hm hpairs hcells
    change σ l0M = gen ^ k at hm
    change σ l0Bound = gen ^ p at hpairs
    change pairCells (σ l0El * gen ^ (2 * j)) (σ l0Cells * gen ^ (3 * j)) y at hcells
    rcases Nat.lt_or_ge k j with hlt | hge
    · -- a later pair: the tail call's
      have hg : σ l0Cond ≠ 0 := by
        rw [eCond, eCond1, eCond0, hm, hpairs, ← pow_succ, ne_eq, e_add_eq_zero_iff]
        intro h
        have := gen_pow_inj (a := k + 1) (b := p)
            (lt_of_lt_of_le (by omega : k + 1 < 2 ^ 33) (by decide))
          (lt_trans hp32 (by decide)) h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, [l0Next, l0Bound, l0Tabs, l0El, l0Cells, l0Carry], [],
          loop0Sem,
        by rw [hid]; exact callIf_ev cl hg hf, hsm, k + 1, p, by omega, hp32, ?_, ?_, j, by
          omega, hjp, ?_⟩))
      · change σ l0Next = gen ^ (k + 1)
        rw [eNext, eNext0, hm, pow_succ]
      · exact hpairs
      · exact hcells
    · -- the step's pair
      obtain rfl : j = k := by omega
      refine .inr (.inl (.inr ⟨_, _, _, pairSem, call_ev cp hf, hsmp, ?_⟩))
      change pairCells (σ l0PairEl) (σ l0PairCells) y
      rw [ePairEl, ePairCells, ePairCells0, eM2, hm]
      rw [show σ l0El * (gen ^ j * gen ^ j) = σ l0El * gen ^ (2 * j) by rw [two_mul, pow_add],
        show σ l0Cells * (gen ^ j * gen ^ j) * gen ^ j = σ l0Cells * gen ^ (3 * j) by
          rw [show 3 * j = j + j + j by omega, pow_add, pow_add]; ring]
      exact hcells

/-! ## The points' loop -/

/-- What `loop1_semF` reads of `lean_pcs_claim_loop1`. -/
@[expose] noncomputable def loop1B (f : Fn) : Bool :=
  f.params == [l1B, l1Bound, l1Point, l1El, l1Oodp, l1Tabs, l1C0, l1C1, l1C2, l1RootEnd] &&
    endsB f.body &&
    Res.sitesB (callIn
      [(fn_idx% «lean_pcs_ood_coordinate», [l1Tabs, l1C0, l1C1, l1C2, l1RootEnd, l1B],
          [.n (val% «lean_pcs_claim_loop1» "ood_coordinate")]),
        (fn_idx% «lean_pcs_claim_loop1»,
          [l1Next, l1Bound, l1Point, l1El, l1Oodp, l1Tabs, l1C0, l1C1, l1C2, l1RootEnd], [])])
      f.body.dropLast

theorem loop1_facts : (coreProgram.find? (fn_idx% «lean_pcs_claim_loop1»)).any loop1B = true := by
  decide +kernel

/-- **The points' loop's obligations**: its run exempt at entry and its tail call's entry set are
its own entry set. -/
theorem loop1_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «lean_pcs_claim_loop1») = some Cf.fn)
    (hsm : Cf.sm Cf.fn.id = some loop1Sem) (hsmc : Cf.sm (fn_idx% «lean_pcs_ood_coordinate») = none)
    (hxpre : ∀ q ∈ Cf.xpre, q = loop1Xpre) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hb : loop1B Cf.fn = true := by simpa [hfind] using loop1_facts
  simp only [loop1B, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨hp, he⟩, hc⟩ := hb
  have hid : Cf.fn.id = fn_idx% «lean_pcs_claim_loop1» := Program.id_of_find? hfind
  have hps : Cf.fn.params.map σ =
      [σ l1B, σ l1Bound, σ l1Point, σ l1El, σ l1Oodp, σ l1Tabs, σ l1C0, σ l1C1,
      σ l1C2, σ l1RootEnd] := by rw [hp]; rfl
  have hne : fn_idx% «lean_pcs_ood_coordinate» ≠ Cf.fn.id := by rw [hid]; decide
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      g = fn_idx% «lean_pcs_ood_coordinate» ∨ g = Cf.fn.id ∧
        args = [l1Next, l1Bound, l1Point, l1El, l1Oodp, l1Tabs, l1C0, l1C1, l1C2, l1RootEnd] ∧
          rets = [] :=
      fun hw hev ↦ by
    have := walk_callIn hc (ends_walk he hw).1 hev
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
      change ∃ n < capE, σ l1Bound = gen ^ n ∧ ∃ j < n, y = (σ l1El).limb 0 *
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
    have h1 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 1 = σ l1Bound := by rw [hps]; rfl
    have h3 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 3 = σ l1El := by rw [hps]; rfl
    simp only [CCell.valW, prodW, pow_one, mul_one, one_mul, h1, h3] at hhi ⊢
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one] at hhi
    obtain ⟨hyE, hng⟩ := rep_spec hhi
    refine .inl ⟨_, hsm, ?_⟩
    change ∃ n < capE, (Cf.fn.params.map σ).getD 1 0 = gen ^ n ∧ ∃ j < n,
      _ = ((Cf.fn.params.map σ).getD 3 0).limb 0 * addressOfIndex (j + 1)
    rw [hps]
    refine ⟨yhi, hyE, by rw [gen_pow_eq_ofK]; exact hng, j, hj, ?_⟩
    change (σ l1El * ofK (addressOfIndex 1) * ofK (addressOfIndex j)).limb 0 =
      (σ l1El).limb 0 * addressOfIndex (j + 1)
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
        addressOfIndex, ← pow_add,
      Nat.add_comm 1 j]

/-! ## `lean_pcs_claim` -/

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
@[expose] def pinB (arm : List Stmt) (v : V) (w : E) : Bool :=
  arm.any fun
    | .atom (.copy d s) => d == v && hasB arm (.atom (.const s w))
    | _ => false

theorem pin_val {rd : Reader} {arm : List Stmt} {v : V} {w : E} (h : pinB arm v w = true)
    {es : List Ev} (hw : walk σ arm = .fall es) (hh : ∀ e ∈ es, e.Holds rd σ) : σ v = w := by
  obtain ⟨st, hst, h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i d s
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hd, hc⟩ := h
    have hcp : Ev.atom (.copy d s) ∈ es := by
      obtain ⟨es1, h1, hsub⟩ := stmt_mem_walk hw hst
      simp only [walk1, Out.fall.injEq] at h1
      exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)
    have e1 : σ d = σ s := hh _ hcp
    have e2 : σ s = w := hh _ (atom_ev hc hw)
    rw [← hd]
    exact e1.trans e2
  · cases h

/-- Arm `r` of `lean_pcs_claim`'s `match` on the size `n = 16 + r`: the parity and `claimShape n`'s
words. -/
@[expose] def armB (r : ℕ) (arm : List Stmt) : Bool :=
  hasB arm (.atom (.const vOdd (word ((16 + r) % 2) 0))) &&
    pinB arm vPairs ((B1.LeanPcs.claimShape (16 + r)).getD 0 0) &&
    pinB arm vEnd ((B1.LeanPcs.claimShape (16 + r)).getD 2 0) &&
    pinB arm vKpairs ((B1.LeanPcs.claimShape (16 + r)).getD 3 0) &&
    pinB arm vKsel ((B1.LeanPcs.claimShape (16 + r)).getD 4 0) &&
    pinB arm vSpairs ((B1.LeanPcs.claimShape (16 + r)).getD 5 0) &&
    pinB arm vSsel ((B1.LeanPcs.claimShape (16 + r)).getD 6 0)

/-- `lean_pcs_claim`'s `match` on the size, at its place in the body. -/
@[expose] def matchB (l : List Stmt) : Bool :=
  match l[sizeAt]? with
  | some (Stmt.match_ x arms) => x == vNsel && arms.length == 17 &&
      (List.range 17).all fun r ↦ armB r (arms.getD r [])
  | _ => false

/-- The parity's branch for an odd size: `lean_pcs_odd_value` hints the value into the record's cell
`out[6]` and writes the claim's last three cells. -/
@[expose] def claimOdd : List Stmt :=
  [.atom (.const vOutValue0 (word 64 0)), .atom (.mul vOutValue vOut vOutValue0),
    .call (fn_idx% «lean_pcs_odd_value») [vTabs, vOutValue, vLastCarry, vAt] []]

/-- The parity's branch for an even size: the claim's last cell stored, then the value `el[n + 1]`
copied to the record's cell `out[6]`. -/
@[expose] def claimEven : List Stmt :=
  [.atom (.load vAt2 vLastCarry 0), .atom (.load vAt2 vAt 2), .atom (.mul vValue0 vEl vNg),
    .atom (.load vValue vValue0 1), .atom (.load vValue vOut 6)]

/-- A call of `lean_pcs_lane` on the root's lane `root`: its five returns are the values from `lane`. -/
@[expose] def laneCall (root lane : ℕ) : CallT :=
  (fn_idx% «lean_pcs_lane», [vTabs, .n root], (List.range 5).map fun j ↦ .n (lane + j))

/-- The calls of `lean_pcs_claim`. -/
@[expose] def claimCalls : List CallT :=
  [laneCall (val% «lean_pcs_claim» "root[0]") (val% «lean_pcs_claim» "lane@1"),
    laneCall (val% «lean_pcs_claim» "root[1]") (val% «lean_pcs_claim» "lane@2"),
    laneCall (val% «lean_pcs_claim» "root[2]") (val% «lean_pcs_claim» "lane@3"),
    laneCall (val% «lean_pcs_claim» "root[3]") (val% «lean_pcs_claim» "lane@4"),
    laneCall (val% «lean_pcs_claim» "root[4]") (val% «lean_pcs_claim» "lane@5"),
    (fn_idx% «lean_pcs_claim_loop0», [vM, vPairs, vTabs, vEl, vCells, vCarry], []),
    (fn_idx% «lean_pcs_odd_value», [vTabs, vOutValue, vLastCarry, vAt], []),
    (fn_idx% «lean_pcs_shake», [vMsg, vKpairs, vKsel, .n (val% «lean_pcs_claim» "shake_pad")],
      [.n (val% «lean_pcs_claim» "h01"), .n (val% «lean_pcs_claim» "h23"), .n (val% «lean_pcs_claim» "h45")]),
    (fn_idx% «lean_pcs_shake», [vCells2, vSpairs, vSsel, .n (val% «lean_pcs_claim» "shake_pad")],
      [.n (val% «lean_pcs_claim» "s01"), .n (val% «lean_pcs_claim» "s23"), .n (val% «lean_pcs_claim» "s45")]),
    (fn_idx% «lean_pcs_claim_loop1»,
      [.n (val% «lean_pcs_claim» "b"), vNg, .n (val% «lean_pcs_claim» "point"), vEl,
        .n (val% «lean_pcs_claim» "oodp"), vTabs, .n (val% «lean_pcs_claim» "c0"), .n (val% «lean_pcs_claim» "c1"),
        .n (val% «lean_pcs_claim» "c2"), .n (val% «lean_pcs_claim» "root_end")], [])]

/-- The statements `claim_semF` reads before the first hash. -/
@[expose] def claimPre : List Stmt :=
  [Stmt.atom (.load vMsg0 vMsg 0), .atom (.load vMsg1 vMsg 1), .atom (.load vCells0 vMsg 2),
    .atom (.load vCells1 vMsg 3), .atom (.const vNg0 (word 65536 0)), .atom (.mul vNg vNsel vNg0),
    .atom (.const vPairsCond0 (word 1 0)), .atom (.add vPairsCond vPairsCond0 vPairs),
    .atom (.const vM (word 1 0)), .atom (.const vCellsG (word 4 0)),
    .atom (.mul vCells vMsg vCellsG),
    .callIf vPairsCond (fn_idx% «lean_pcs_claim_loop0») [vM, vPairs, vTabs, vEl, vCells, vCarry],
    .atom (.mul vAt vMsg vEnd), .atom (.const vOddTest0 (word 1 0)),
    .atom (.add vOddTest vOdd vOddTest0), .ite vOddTest claimOdd claimEven]

/-- The statements between the two hashes. -/
@[expose] def claimMid : List Stmt :=
  [.atom (.const vCells2G (word 4 0)), .atom (.mul vCells2 vMsg vCells2G)]

/-- What `claim_semF` reads of `lean_pcs_claim`'s body before its `ret`. -/
@[expose] noncomputable def claimB (f : Fn) : Bool :=
  endsB f.body && matchB f.body.dropLast && Res.sitesB (callIn claimCalls) f.body.dropLast &&
    claimPre.all (hasB (f.body.dropLast.take hashAt)) &&
    claimMid.all (hasB (f.body.dropLast.take seedAt))

theorem claim_facts : (coreProgram.find? (fn_idx% «lean_pcs_claim»)).any claimB = true := by
  decide +kernel

/-- No call of `g` among the first `k` statements. -/
@[expose] noncomputable def freshB (l : List Stmt) (k : ℕ) (g : FnId) : Bool :=
  Res.sitesB (fun f _ _ ↦ f != g) (l.take k)

theorem claim_fresh : (coreProgram.find? (fn_idx% «lean_pcs_claim»)).any (fun f ↦
    freshB f.body.dropLast hashAt (fn_idx% «lean_pcs_shake») &&
      freshB f.body.dropLast hashAt (fn_idx% «lean_pcs_claim_loop1»)) = true := by decide +kernel

/-- **The events of the first `k` statements come before a later call.** -/
theorem before_call {l : List Stmt} {k : ℕ} {g : FnId} (hf : freshB l k g = true) {pre es : List Ev}
    {args rets : List V} (hw : walk σ l = .fall (pre ++ Ev.call g args rets :: es)) :
    ∃ eA, walk σ (l.take k) = .fall eA ∧ ∀ e ∈ eA, e ∈ pre := by
  obtain ⟨eA, eB, hA, h⟩ := walk_take hw k
  refine ⟨eA, hA, (CoreMode.Own.opening_queries.prefix_of_mem h fun hm ↦ ?_).1⟩
  have := walk_calls hf hA hm
  simp at this

/-- **The arm of the size**: a path through the `match` walks the arm `r` its selector's word names,
and has the arm's constants. -/
theorem claim_arm {rd : Reader} {l : List Stmt} (hm : matchB l = true) {eA : List Ev} {k : ℕ}
    (hkSize : sizeAt < k) (hA : walk σ (l.take k) = .fall eA) (hh : ∀ e ∈ eA, e.Holds rd σ) :
    ∃ r < 17, σ vNsel = gen ^ r ∧ σ vOdd = word ((16 + r) % 2) 0 ∧
      σ vPairs = (B1.LeanPcs.claimShape (16 + r)).getD 0 0 ∧
      σ vEnd = (B1.LeanPcs.claimShape (16 + r)).getD 2 0 ∧
      σ vKpairs = (B1.LeanPcs.claimShape (16 + r)).getD 3 0 ∧
      σ vKsel = (B1.LeanPcs.claimShape (16 + r)).getD 4 0 ∧
      σ vSpairs = (B1.LeanPcs.claimShape (16 + r)).getD 5 0 ∧
      σ vSsel = (B1.LeanPcs.claimShape (16 + r)).getD 6 0 := by
  unfold matchB at hm
  split at hm
  · rename_i x arms heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, hlen⟩, harms⟩ := hm
    have hmem : Stmt.match_ vNsel arms ∈ l.take k :=
      List.mem_of_getElem? (i := sizeAt) (by rw [List.getElem?_take_of_lt hkSize]; exact heq)
    obtain ⟨es1, hw1, hsub⟩ := stmt_mem_walk hA hmem
    rw [walk1] at hw1
    obtain ⟨r, hr, hσ, hwa⟩ := walkArms_arm arms 0 hw1
    rw [hlen] at hr
    rw [Nat.zero_add, ← gen_pow_eq_ofK] at hσ
    have ha := List.all_eq_true.mp harms r (List.mem_range.mpr hr)
    simp only [armB, Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨aOdd, aPairs⟩, aEnd⟩, aKpairs⟩, aKsel⟩, aSpairs⟩, aSsel⟩ := ha
    have hha : ∀ e ∈ es1, e.Holds rd σ := fun e he ↦ hh e (hsub e he)
    exact ⟨r, hr, hσ, hha _ (atom_ev aOdd hwa), pin_val aPairs hwa hha, pin_val aEnd hwa hha,
        pin_val aKpairs hwa hha,
      pin_val aKsel hwa hha, pin_val aSpairs hwa hha, pin_val aSsel hwa hha⟩
  · cases hm

/-- **The size's words before the first hash**: at the size `n = 16 + r` the selector is `g^r`, the
size's word `g^n`, the pairs' bound `g^(n / 2 + 1)`, and the parity's guard is `0` exactly where `n`
is odd. -/
theorem claim_size {rd : Reader} {f : Fn} (hb : claimB f = true) {eC : List Ev}
    (hC : walk σ (f.body.dropLast.take hashAt) = .fall eC) (hhC : ∀ e ∈ eC, e.Holds rd σ) :
    ∃ r < 17, σ vNsel = gen ^ r ∧ σ vNg = gen ^ (16 + r) ∧ σ vPairs = gen ^ ((16 + r) / 2 + 1) ∧
      (σ vOddTest = 0 ↔ (16 + r) % 2 = 1) ∧
      σ vEnd = (B1.LeanPcs.claimShape (16 + r)).getD 2 0 ∧
      σ vKpairs = (B1.LeanPcs.claimShape (16 + r)).getD 3 0 ∧
      σ vKsel = (B1.LeanPcs.claimShape (16 + r)).getD 4 0 ∧
      σ vSpairs = (B1.LeanPcs.claimShape (16 + r)).getD 5 0 ∧
      σ vSsel = (B1.LeanPcs.claimShape (16 + r)).getD 6 0 := by
  simp only [claimB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, hm⟩, -⟩, hatPre⟩, -⟩ := hb
  obtain ⟨r, hr, eNsel, eOdd, ePairs, eEnd, eKpairs, eKsel, eSpairs, eSsel⟩ :=
    claim_arm hm (by decide) hC hhC
  have at' : ∀ {a : Atom}, Stmt.atom a ∈ claimPre → a.Holds rd σ := fun h ↦
    hhC _ (atom_ev (List.all_eq_true.mp hatPre _ h) hC)
  have eNg0 : σ vNg0 = word 65536 0 := at' (a := .const vNg0 (word 65536 0)) (by simp [claimPre])
  have eNg : σ vNg = σ vNsel * σ vNg0 := at' (a := .mul vNg vNsel vNg0) (by simp [claimPre])
  have eOddTest0 : σ vOddTest0 = word 1 0 :=
    at' (a := .const vOddTest0 (word 1 0)) (by simp [claimPre])
  have eOddTest : σ vOddTest = σ vOdd + σ vOddTest0 :=
    at' (a := .add vOddTest vOdd vOddTest0) (by simp [claimPre])
  refine ⟨r, hr, eNsel, ?_, ?_, ?_, eEnd, eKpairs, eKsel, eSpairs, eSsel⟩
  · rw [eNg, eNg0, eNsel, show word 65536 0 = gen ^
      16 from word_two_pow (a := 16) (by omega), ← pow_add,
      Nat.add_comm r 16]
  · rw [ePairs]
    exact word_two_pow (a := (16 + r) / 2 + 1) (by omega)
  · rw [eOddTest, eOdd, eOddTest0, e_add_eq_zero_iff]
    rcases Nat.mod_two_eq_zero_or_one (16 + r) with hpar | hpar
    · rw [hpar, word_zero, word_one]
      exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h (by omega)⟩
    · rw [hpar]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **`lean_pcs_claim`'s obligations**: it owes the hashes their message and the points' loop its
elements. -/
theorem claim_semF {Cf : CFun} {rd : Reader}
    (hfind : coreProgram.find? (fn_idx% «lean_pcs_claim») = some Cf.fn) (hsm : Cf.sm Cf.fn.id = none)
    (hlane : Cf.sm (fn_idx% «lean_pcs_lane») = none)
    (h0 : Cf.sm (fn_idx% «lean_pcs_claim_loop0») = some loop0Sem)
    (hodd : Cf.sm (fn_idx% «lean_pcs_odd_value») = some oddSem)
    (hs : Cf.sm (fn_idx% «lean_pcs_shake») = some leanPcsShakeSem)
    (h1 : Cf.sm (fn_idx% «lean_pcs_claim_loop1») = some loop1Sem) (hxpre : Cf.xpre = [])
    (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hb : claimB Cf.fn = true := by simpa [hfind] using claim_facts
  have hfr := claim_fresh
  simp only [hfind, Option.any_some, Bool.and_eq_true] at hfr
  obtain ⟨frs, fr1⟩ := hfr
  have hb0 := hb
  simp only [claimB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨he, -⟩, hc⟩, hatPre⟩, hatMid⟩ := hb
  have hPre : ∀ {s : Stmt}, s ∈ claimPre → hasB (Cf.fn.body.dropLast.take hashAt) s = true :=
    fun h ↦ List.all_eq_true.mp hatPre _ h
  have hid : Cf.fn.id = fn_idx% «lean_pcs_claim» := Program.id_of_find? hfind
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
    walk_callIn hc hf (List.mem_append_right _ List.mem_cons_self)
  -- the three calls with an entry set
  have main : ∀ {k : ℕ}, hashAt ≤ k → freshB Cf.fn.body.dropLast k g = true →
      ∃ r < 17, (∀ t < 2 * ((16 + r) / 2 + 1),
          SemW Cf rd σ pre ((σ vEl).limb 0 * addressOfIndex t)) ∧
        (∀ t ≤ (11 + 3 * (16 + r)) / 2 + 2, WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre
            ((σ vMsg).limb 0 * addressOfIndex t) ∨
          SemW Cf rd σ pre ((σ vMsg).limb 0 * addressOfIndex t)) ∧
        σ vNg = gen ^ (16 + r) ∧ σ vKpairs = (B1.LeanPcs.claimShape (16 + r)).getD 3 0 ∧
        σ vKsel = (B1.LeanPcs.claimShape (16 + r)).getD 4 0 ∧
        σ vSpairs = (B1.LeanPcs.claimShape (16 + r)).getD 5 0 ∧
        σ vSsel = (B1.LeanPcs.claimShape (16 + r)).getD 6 0 := by
    intro k hkPre hfresh
    obtain ⟨eA, hA, hsub⟩ := before_call hfresh hf
    have hh : ∀ e ∈ eA, e.Holds rd σ := fun e he ↦ hev e (List.mem_append_left _ (hsub e he))
    have hPre' : ∀ {eC : List Ev}, walk σ (Cf.fn.body.dropLast.take hashAt) = .fall eC →
        ∀ e ∈ eC, e ∈ eA := by
      intro eC hC e he
      obtain ⟨eC', eD, hC', h⟩ := walk_take hA hashAt
      rw [List.take_take, Nat.min_eq_left hkPre, hC, Out.fall.injEq] at hC'
      rw [h, ← hC']
      exact List.mem_append_left _ he
    obtain ⟨eC, eD, hC, -⟩ := walk_take hA hashAt
    rw [List.take_take, Nat.min_eq_left hkPre] at hC
    have hsubC := hPre' hC
    have hhC : ∀ e ∈ eC, e.Holds rd σ := fun e he ↦ hh e (hsubC e he)
    obtain ⟨r, hr, -, eNg, ePairs, hTest, eEnd, eKpairs, eKsel, eSpairs, eSsel⟩ :=
      claim_size hb0 hC hhC
    have inpre : ∀ e ∈ eC, e ∈ pre := fun e he ↦ hsub e (hsubC e he)
    have at' : ∀ {a : Atom}, Stmt.atom a ∈ claimPre → Ev.atom a ∈ eC := fun h ↦ atom_ev (hPre h) hC
    have ePairsCond0 : σ vPairsCond0 = word 1 0 :=
      hhC _ (at' (a := .const vPairsCond0 (word 1 0)) (by simp [claimPre]))
    have ePairsCond : σ vPairsCond = σ vPairsCond0 + σ vPairs :=
      hhC _ (at' (a := .add vPairsCond vPairsCond0 vPairs) (by simp [claimPre]))
    have eM : σ vM = word 1 0 := hhC _ (at' (a := .const vM (word 1 0)) (by simp [claimPre]))
    have eCellsG : σ vCellsG = word 4 0 :=
      hhC _ (at' (a := .const vCellsG (word 4 0)) (by simp [claimPre]))
    have eCells : σ vCells = σ vMsg * σ vCellsG :=
      hhC _ (at' (a := .mul vCells vMsg vCellsG) (by simp [claimPre]))
    have eAt : σ vAt = σ vMsg * σ vEnd :=
      hhC _ (at' (a := .mul vAt vMsg vEnd) (by simp [claimPre]))
    set n := 16 + r
    have hg4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by omega)
    have hEnd : σ vEnd = gen ^ ((11 + 3 * n) / 2) := by
      rw [eEnd]
      have h := B1.LeanPcs.claimShape_head (n := n) (by omega)
      have := congrArg (·.getD 2 0) h
      simpa [B1.LeanPcs.claimShape] using this
    have hPairsCond : σ vPairsCond ≠ 0 := by
      rw [ePairsCond, ePairsCond0, word_one, ePairs, ne_eq, e_add_eq_zero_iff]
      intro h
      have := (gen_pow_eq_one_iff (a := n / 2 + 1)
          (lt_trans (by omega : n / 2 + 1 < 64) (by decide))).mp h.symm
      omega
    have c0 :
        Ev.call (fn_idx% «lean_pcs_claim_loop0») [vM, vPairs, vTabs, vEl, vCells, vCarry] [] ∈ eC :=
      callIf_ev (hPre (by simp [claimPre])) hPairsCond hC
    have loop0 : ∀ y,
        (∃ j, j < n / 2 + 1 ∧ pairCells (σ vEl * gen ^ (2 * j)) (σ vCells * gen ^ (3 * j)) y) →
        SemW Cf rd σ pre y := by
      rintro y ⟨j, hj, hcells⟩
      refine .inr ⟨_, _, _, loop0Sem, inpre _ c0, h0, 0, n / 2 + 1, by omega,
        lt_trans (by omega : n / 2 + 1 < 64) (by decide), ?_, ePairs, j, Nat.zero_le _, hj, hcells⟩
      change σ vM = gen ^ 0
      rw [eM, word_one, pow_zero]
    refine ⟨r, hr, fun t ht ↦ ?_, fun t ht ↦ ?_, eNg, eKpairs, eKsel, eSpairs, eSsel⟩
    · refine loop0 _ ⟨t / 2, by omega, .inl ⟨t % 2, Nat.mod_lt _ (by decide), ?_⟩⟩
      rw [limb_mul_gen_pow, Nat.div_add_mod]
    · have store : ∀ {d p : V} {off : ℕ}, Ev.atom (.load d p off) ∈ eC →
          WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre (cellAt σ p off) :=
              fun h ↦ stored (inpre _ h)
      by_cases t4 : t < 4
      · obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        · exact .inl (store (at' (a := .load vMsg0 vMsg 0) (by simp [claimPre])))
        · exact .inl (store (at' (a := .load vMsg1 vMsg 1) (by simp [claimPre])))
        · exact .inl (store (at' (a := .load vCells0 vMsg 2) (by simp [claimPre])))
        · exact .inl (store (at' (a := .load vCells1 vMsg 3) (by simp [claimPre])))
      by_cases tp : t < 3 * (n / 2 + 1) + 4
      · refine .inr
          (loop0 _ ⟨(t - 4) / 3, by omega, .inr ⟨(t - 4) % 3, Nat.mod_lt _ (by decide), ?_⟩⟩)
        rw [eCells, eCellsG, hg4, mul_assoc, ← pow_add, limb_mul_gen_pow]
        congr 2
        omega
      -- the last cells, by the parity
      have hmemI : Stmt.ite vOddTest claimOdd claimEven ∈ Cf.fn.body.dropLast.take hashAt :=
        hasB_mem (hPre (by simp [claimPre]))
      obtain ⟨es1, hw1, hsub1⟩ := stmt_mem_walk hC hmemI
      rw [walk1] at hw1
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · have hTest' : σ vOddTest ≠ 0 := fun h ↦ by
          have := hTest.mp h
          omega
        rw [ite_eq_right hTest'] at hw1
        have ht2 : t = (11 + 3 * n) / 2 + 2 := by omega
        have hl : Ev.atom (.load vAt2 vAt 2) ∈ es1 := by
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
        rw [cellAt, eAt, hEnd, limb_mul_gen_pow] at this
        exact .inl (ht2 ▸ this)
      · rw [ite_eq_left (hTest.mpr hpar)] at hw1
        have hl :
            Ev.call (fn_idx% «lean_pcs_odd_value») [vTabs, vOutValue, vLastCarry, vAt] [] ∈ es1 := by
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
        change (σ vMsg).limb 0 * addressOfIndex t =
          (σ vAt).limb 0 * addressOfIndex (t - (11 + 3 * n) / 2)
        rw [eAt, hEnd, limb_mul_gen_pow]
        congr 2
        omega
  simp only [claimCalls, laneCall, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at hmemc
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
  · -- the claim hash's message
    rw [hs, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    obtain ⟨p, s, i, hp, hst, hpv, hsv, hi, rfl⟩ := hy
    change σ vKpairs = gen ^ p at hpv
    change σ vKsel = gen ^ s at hsv
    obtain ⟨r, hr, -, msg, -, eKpairs, eKsel, -, -⟩ := main (le_refl _) frs
    have ok := B1.LeanPcs.claimShape_ok (n := 16 + r) (by omega) (by omega)
    obtain ⟨⟨-, hp64, -⟩, hlast, -, -, -, -, -, hsel, -⟩ := ok
    have ep : p = B1.LeanPcs.claimWhole (16 + r) / 2 := by
      refine gen_pow_inj (lt_trans hp (by decide)) (lt_trans hp64 (by decide)) (hpv.symm.trans ?_)
      rw [eKpairs]
      exact word_two_pow hp64
    have es' : s = B1.LeanPcs.claimSel (16 + r) := by
      refine gen_pow_inj (lt_trans hst (by decide)) (lt_trans hsel (by decide)) (hsv.symm.trans ?_)
      rw [eKsel]
      exact word_two_pow hsel
    rw [ep, es', hlast] at hi
    refine msg i (le_trans hi ?_)
    unfold B1.LeanPcs.claimLast
    omega
  · -- the seed's message, two cells past
    rw [hs, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    obtain ⟨p, s, i, hp, hst, hpv, hsv, hi, rfl⟩ := hy
    change σ vSpairs = gen ^ p at hpv
    change σ vSsel = gen ^ s at hsv
    obtain ⟨r, hr, -, msg, -, -, -, eSpairs, eSsel⟩ := main (le_refl _) frs
    obtain ⟨-, -, ⟨-, hp64, -⟩, hlast, -, -, -, -, hsel⟩ :=
        B1.LeanPcs.claimShape_ok (n := 16 + r) (by omega) (by omega)
    obtain ⟨eA, eB, hA, hAB⟩ := walk_take hf seedAt
    have hevA : ∀ e ∈ eA, e.Holds rd σ := fun e he ↦
      hev e (by rw [hAB]; exact List.mem_append_left _ he)
    have eCells2G : σ vCells2G = word 4 0 :=
      hevA _ (atom_ev (List.all_eq_true.mp hatMid (.atom (.const vCells2G (word 4 0)))
        (by simp [claimMid])) hA)
    have eCells2 : σ vCells2 = σ vMsg * σ vCells2G :=
      hevA _ (atom_ev (List.all_eq_true.mp hatMid (.atom (.mul vCells2 vMsg vCells2G))
        (by simp [claimMid])) hA)
    have ep : p = B1.LeanPcs.seedWhole (16 + r) / 2 := by
      refine gen_pow_inj (lt_trans hp (by decide)) (lt_trans hp64 (by decide)) (hpv.symm.trans ?_)
      rw [eSpairs]
      exact word_two_pow hp64
    have es' : s = B1.LeanPcs.seedSel (16 + r) := by
      refine gen_pow_inj (lt_trans hst (by decide)) (lt_trans hsel (by decide)) (hsv.symm.trans ?_)
      rw [eSsel]
      exact word_two_pow hsel
    rw [ep, es', hlast] at hi
    change WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre
        ((σ vCells2).limb 0 * addressOfIndex i) ∨
      SemW Cf rd σ pre ((σ vCells2).limb 0 * addressOfIndex i)
    rw [eCells2, eCells2G, show word 4 0 = gen ^ 2 from word_two_pow (a := 2) (by omega),
        limb_mul_gen_pow]
    refine msg (2 + i) ?_
    unfold B1.LeanPcs.claimLast at hi
    omega
  · -- the points' loop's elements
    rw [h1, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ .inr ?_⟩
    obtain ⟨m, hm', hng, j, hj, rfl⟩ := hy
    change σ vNg = gen ^ m at hng
    change SemW Cf rd σ pre ((σ vEl).limb 0 * addressOfIndex (j + 1))
    obtain ⟨r, hr, el, -, eNg, -⟩ := main (le_refl _) fr1
    have : m = 16 + r :=
        gen_pow_inj (lt_trans hm' (by decide)) (lt_trans (by omega : 16 + r < 64) (by decide))
      (hng.symm.trans eNg)
    exact el (j + 1) (by omega)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_claim
