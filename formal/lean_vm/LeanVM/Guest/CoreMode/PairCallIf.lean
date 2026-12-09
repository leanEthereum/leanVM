/-
  LeanVM.Guest.CoreMode.PairCallIf

  The pairing at a call's `JUMP`, the call a `call` or a `callIf` returning to the next offset.
-/

module

public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Guest.CoreMode.PairSpec
public import LeanVM.Guest.Bridge.JumpCellsDefs
public import LeanVM.Guest.CoreMode.PairC
import LeanVM.Guest.Bridge.JumpCellsSound
import LeanVM.Guest.CoreMode.PairHeap
import LeanVM.Guest.Bridge.Track

/-!
# The pairing at a call or a conditional call

`pair_callAny`: at a `JUMP` never zero, not forward, not a return, through a cell that is neither the
own frame's nor a next frame's, the pairing takes it by its head statement, a `call` or a `callIf` at a site returning to the next offset: the rest at the next offset, the
events up to the call its hints' atoms and reads, then the condition, the call entered or skipped,
atoms writing nothing.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Check (getF)

@[expose] public section

theorem fwdOff_succ (X : AlignCtx) (i : ℕ) : X.fwdOff i (X.entry + i + 1) = some (i + 1) := by
  have h1 : Nat.blt (Nat.add X.entry i) (X.entry + i + 1) = true := Nat.blt_eq.mpr (by simp)
  have h2 : Nat.sub (X.entry + i + 1) X.entry = i + 1 := by simp only [Nat.sub_eq]; omega
  simp only [AlignCtx.fwdOff, h1, h2, Bool.cond_true]
  rfl

variable {H : HCert}

/-- **At a call or a conditional call** (a `JUMP` never zero, not forward, not a return, through a
cell neither the own frame's nor a next frame's): the pairing takes it by its head statement, at a
site `of` to the callee of entry `od`'s pc, the rest at the site's return offset: a `call`, the
events up to it its hints' atoms and reads, then the call, then atoms writing nothing; or a `callIf`
on the jump's condition cell, returning to the next offset, the events up to it its hints' atoms and
reads, then the condition, the call entered or skipped, atoms writing nothing. -/
theorem pair_callAny {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {oc od of : ℕ}
    (hci : code[i]? = some (.jump oc od of)) (hz : X.zeroAt oc = false) (hf : fwdJ X i oc od of = false)
    (hnr : ¬ (od = 0 ∧ of = 1)) (hsf : X.selfAt of = false)
    (hnx : ∀ t f, X.pcAt od = some t → X.entOk t f = true → X.nextAt of = false)
    (hd : ∀ s, getF X.sites of = some s → s.tgt ≠ od) :
    ∃ f args rets s t o pos', X.siteAt of args rets = some s ∧ X.pcAt od = some t ∧ X.entOk t f = true ∧
      X.fwdOff i s.r = some o ∧ pa o = some pos' ∧
      ∃ as : List Atom, List.Forall₂ (Pairs X) (as.filter flowAtom)
        (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      ((Stmt.call f args rets ∈ stmtsOf body ∧
        ∀ {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val} {pre es : List Ev} {vs : List V},
        walk σ pos = .ret es vs → ReadsAt sigOf H rd σ ws0 pre es →
        ∃ (evs : List Ev) (cs : List Atom) (es' : List Ev),
          es = evs ++ Ev.call f args rets :: (cs.map Ev.atom ++ es') ∧ walk σ pos' = .ret es' vs ∧
          (∀ a ∈ cs, stopL a = false) ∧ (∀ a ∈ as, Ev.atom a ∈ evs) ∧
          (∀ e ∈ evs, Quiet e) ∧ (∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x ∨
            ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∧ TokQuiet H rd σ ws0 pre es evs) ∨
       ∃ c, Stmt.callIf c f args ∈ stmtsOf body ∧ X.locAt c.idx = oc ∧ rets = [] ∧
        ∀ {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val} {pre es : List Ev} {vs : List V},
        walk σ pos = .ret es vs → ReadsAt sigOf H rd σ ws0 pre es →
        ∃ (evs : List Ev) (cs : List Atom) (es' : List Ev),
          es = evs ++ Ev.inK c :: (if σ c = 0 then Ev.skip f args else Ev.call f args []) ::
            (cs.map Ev.atom ++ es') ∧
          walk σ pos' = .ret es' vs ∧ (∀ a ∈ cs, stopL a = false) ∧ (∀ a ∈ as, Ev.atom a ∈ evs) ∧
          (∀ e ∈ evs, Quiet e) ∧ (∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x ∨
            ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∧ TokQuiet H rd σ ws0 pre es evs) := by
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, hpairs, hin, hh⟩ := hok.head hat hci hz hf
  cases s with
  | atom a => exact hh.elim
  | ret vs' =>
    obtain ⟨-, h3⟩ := hh
    split at h3
    · rw [hsf] at h3; cases h3.1
    · exact absurd h3 hnr
  | ite c zb nb => exact absurd hh.2.1 (by simp [hsf])
  | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
  | dispatch x fs args rets =>
    obtain ⟨-, -, s, o, hsite, htg, -⟩ := hh
    unfold AlignCtx.siteAt at hsite
    split at hsite
    · rename_i s' hs'
      simp only [Bool.cond_eq_ite] at hsite
      split_ifs at hsite
      cases hsite
      exact absurd htg (hd _ hs')
    · cases hsite
  | call f args rets =>
    obtain ⟨-, s, t, o, hsite, ht, he, ho, p, ⟨cs, hcs, hcpos⟩, hat'⟩ := hh
    refine ⟨f, args, rets, s, t, o, p, hsite, ht, he, ho, hat', as, hpairs,
      Or.inl ⟨hin.mem, fun {sigOf rd ws0 σ pre es vs} hp hrw ↦ ?_⟩⟩
    rw [hpos, hcpos] at hp
    obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
    rw [walk_call_cons] at hes1
    obtain ⟨es2, hes2, rfl⟩ := pre_eq_ret hes1
    obtain ⟨es3, hes3, rfl⟩ := walk_atoms_ret hes2
    refine ⟨(as ++ bs).map Ev.atom, cs, es3, by simp, hes3, hcs, fun a ha ↦ by simp [ha], quiet_atoms _, fun x hx ↦ ?_,
      tokQuiet_atoms hq hbs⟩
    exact written_flowC (rest := Ev.call f args rets :: (cs.map Ev.atom ++ es3))
      (by simpa [List.append_assoc] using hrw) hq hbs hx
  | callIf c f args =>
    obtain ⟨hloc, t, ht, he, p, ⟨cs, hcs, hcpos⟩, hat', hcase⟩ := hh
    obtain ⟨s, hsite, hsr⟩ : ∃ s, X.siteAt of args [] = some s ∧ s.r = X.entry + i + 1 := by
      rcases hcase with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hnx t f ht he] at h; cases h
      · exact h
    refine ⟨f, args, [], s, t, i + 1, p, hsite, ht, he, by rw [hsr]; exact fwdOff_succ X i, hat', as,
      hpairs, Or.inr ⟨c, hin.mem, hloc, rfl, fun {sigOf rd ws0 σ pre es vs} hp hrw ↦ ?_⟩⟩
    rw [hpos, hcpos] at hp
    obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
    rw [walk_callIf_cons] at hes1
    obtain ⟨es2, hes2, rfl⟩ := pre_eq_ret hes1
    obtain ⟨es3, hes3, rfl⟩ := walk_atoms_ret hes2
    refine ⟨(as ++ bs).map Ev.atom, cs, es3, by simp, hes3, hcs, fun a ha ↦ by simp [ha], quiet_atoms _, fun x hx ↦ ?_,
      tokQuiet_atoms hq hbs⟩
    exact written_flowC (rest := Ev.inK c :: (if σ c = 0 then Ev.skip f args else Ev.call f args []) :: (cs.map Ev.atom ++ es3))
      (by simpa [List.append_assoc] using hrw) hq hbs hx

theorem pick_seq_ret {σ : Val} {x : V} {args rets : List V} {k : Out} {es : List Ev} {vs : List V} :
    ∀ (fs : List FnId) (j : ℕ), (pick σ x args rets j fs).seq k = .ret es vs →
      ∃ f ∈ fs, k.pre [.call f args rets] = .ret es vs
  | [], _, h => by simp [pick, Out.seq] at h
  | f :: fs, j, h => by
    unfold pick at h
    split_ifs at h
    · exact ⟨f, List.mem_cons_self, h⟩
    · obtain ⟨f', hf', h'⟩ := pick_seq_ret fs (j + 1) h
      exact ⟨f', List.mem_cons_of_mem _ hf', h'⟩

theorem walk_dispatch_ret {σ : Val} {x : V} {fs : List FnId} {args rets : List V} {ps : List Stmt}
    {es : List Ev} {vs : List V} (h : walk σ (.dispatch x fs args rets :: ps) = .ret es vs) :
    ∃ f ∈ fs, ∃ es', es = Ev.call f args rets :: es' ∧ walk σ ps = .ret es' vs := by
  rw [walk, walk1] at h
  obtain ⟨f, hf, h'⟩ := pick_seq_ret fs 0 h
  obtain ⟨es', h1, rfl⟩ := pre_eq_ret h'
  exact ⟨f, hf, es', rfl, h1⟩

/-- **At a dispatch** (a `JUMP` never zero, not forward, not a return, through a cell that is no pc
and neither the own frame's): the pairing takes it by a head `dispatch` at a site whose target cell is
the jump's, the rest at the site's return offset; on each path, the events up to it its hints' atoms
and reads, then the call of one of its callees, then atoms writing nothing. -/
theorem pair_dispatch {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {oc od of : ℕ}
    (hci : code[i]? = some (.jump oc od of)) (hz : X.zeroAt oc = false) (hf : fwdJ X i oc od of = false)
    (hnr : ¬ (od = 0 ∧ of = 1)) (hsf : X.selfAt of = false) (hpc : X.pcAt od = none) :
    ∃ x fs args rets s o pos', Stmt.dispatch x fs args rets ∈ stmtsOf body ∧ X.siteAt of args rets = some s ∧
      s.tgt = od ∧ X.fwdOff i s.r = some o ∧ pa o = some pos' ∧
      ∃ as : List Atom, List.Forall₂ (Pairs X) (as.filter flowAtom)
        (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      ∀ {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val} {pre es : List Ev} {vs : List V},
        walk σ pos = .ret es vs → ReadsAt sigOf H rd σ ws0 pre es →
        ∃ f ∈ fs, ∃ (evs : List Ev) (cs : List Atom) (es' : List Ev),
          es = evs ++ Ev.call f args rets :: (cs.map Ev.atom ++ es') ∧ walk σ pos' = .ret es' vs ∧
          (∀ a ∈ cs, stopL a = false) ∧ (∀ a ∈ as, Ev.atom a ∈ evs) ∧
          (∀ e ∈ evs, Quiet e) ∧ (∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x ∨
            ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∧ TokQuiet H rd σ ws0 pre es evs := by
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, hpairs, hin, hh⟩ := hok.head hat hci hz hf
  cases s with
  | atom a => exact hh.elim
  | ret vs' =>
    obtain ⟨-, h3⟩ := hh
    split at h3
    · rw [hsf] at h3; cases h3.1
    · exact absurd h3 hnr
  | ite c zb nb => exact absurd hh.2.1 (by simp [hsf])
  | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
  | call f args rets =>
    obtain ⟨-, s, t, o, -, ht, -⟩ := hh
    simp [hpc] at ht
  | callIf c f args =>
    obtain ⟨-, t, ht, -⟩ := hh
    simp [hpc] at ht
  | dispatch x fs args rets =>
    obtain ⟨-, -, s, o, hsite, htg, ho, p, ⟨cs, hcs, hcpos⟩, hat'⟩ := hh
    refine ⟨x, fs, args, rets, s, o, p, hin.mem, hsite, htg, ho, hat', as, hpairs,
      fun {sigOf rd ws0 σ pre es vs} hp hrw ↦ ?_⟩
    rw [hpos, hcpos] at hp
    obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
    obtain ⟨f, hf, es2, rfl, hes2⟩ := walk_dispatch_ret hes1
    obtain ⟨es3, hes3, rfl⟩ := walk_atoms_ret hes2
    refine ⟨f, hf, (as ++ bs).map Ev.atom, cs, es3, by simp, hes3, hcs, fun a ha ↦ by simp [ha], quiet_atoms _, fun x hx ↦ ?_,
      tokQuiet_atoms hq hbs⟩
    exact written_flowC (rest := Ev.call f args rets :: (cs.map Ev.atom ++ es3))
      (by simpa [List.append_assoc] using hrw) hq hbs hx

end

end LeanVM.Guest.CoreMode
