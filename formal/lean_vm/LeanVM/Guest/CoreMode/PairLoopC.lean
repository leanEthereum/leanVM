/-
  LeanVM.Guest.CoreMode.PairLoopC

  The pairing at the jumps of a loop helper whose body has calls: its calls, its tail call, its return.
-/

module

public import LeanVM.Guest.CoreMode.PairLoop

/-!
# The pairing at a loop helper's jumps, its body with calls

For a body whose conditional calls' conditions are at no cell of a nonzero constant: at a `JUMP` on a nonzero
constant through no dispatch's target cell (`pair_callLC`), the pairing takes it by a `call` statement of the body (its site, entry and return offset,
the events up to it, the call event, atoms that write nothing, the position at the return offset); the tail
and return jumps are `PairLoop.lean`'s.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Check (getF)

@[expose] public section

variable {H : HCert}

/-- **At a call** (a `JUMP` on a nonzero constant, not forward, not a return, through no dispatch's target cell)
of a body whose conditional calls are on no cell of a nonzero constant: the pairing takes it by a `call`
statement of the body, as `pair_callAny` does a call's `JUMP` of a function. -/
theorem pair_callLC {X : AlignCtx} {O S : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {oc od of : ℕ}
    (hci : code[i]? = some (.jump oc od of)) (hz : X.zeroAt oc = false) (hnz : X.nzAt oc = true)
    (hf : fwdJ X i oc od of = false) (hnr : ¬ (od = 0 ∧ of = 1)) (hm : X.main = false) (hsf : X.selfAt of = false)
    (hcif : ∀ c f args, Stmt.callIf c f args ∈ stmtsOf body → X.nzAt (X.locAt c.idx) = false)
    (hd : ∀ args rets s, X.siteAt of args rets = some s → s.tgt ≠ od) :
    ∃ f args rets s t o pos', Stmt.call f args rets ∈ stmtsOf body ∧ X.siteAt of args rets = some s ∧
      X.pcAt od = some t ∧ X.entOk t f = true ∧
      X.fwdOff i s.r = some o ∧ pa o = some pos' ∧
      ∃ as : List Atom, List.Forall₂ (Pairs X) (as.filter flowAtom)
        (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      ∀ {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val} {pre es : List Ev} {vs : List V},
        walk σ pos = .ret es vs → ReadsAt sigOf H rd σ ws0 pre es →
        ∃ (evs : List Ev) (cs : List Atom) (es' : List Ev), es = evs ++ Ev.call f args rets :: (cs.map Ev.atom ++ es') ∧
          walk σ pos' = .ret es' vs ∧
          (∀ a ∈ cs, stopL a = false) ∧ (∀ a ∈ as, Ev.atom a ∈ evs) ∧
          (∀ e ∈ evs, Quiet e) ∧ ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x ∨
            ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x := by
  obtain ⟨as, bs, st, rest, hpos, hq, hbs, hpairs, hin, hh⟩ := hok.head hat hci hz hf
  have hs := hin.mem
  obtain ⟨f, args, rets, rfl⟩ : ∃ f args rets, st = .call f args rets := by
    cases st with
    | atom a => exact hh.elim
    | ret vs' =>
      obtain ⟨-, h3⟩ := hh
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h3
      exact absurd h3 hnr
    | ite c z n => exact absurd hh.2.1 (by simp [hsf])
    | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
    | callIf c f args =>
      have := hcif c f args hs
      rw [hh.1, hnz] at this
      cases this
    | dispatch x fs args rets =>
      obtain ⟨-, -, s, o, hsite, htg, -⟩ := hh
      exact absurd htg (hd _ _ s hsite)
    | call f args rets => exact ⟨f, args, rets, rfl⟩
  obtain ⟨-, s, t, o, hsite, hpt, hent, ho, p, ⟨cs, hcs, hcpos⟩, hat'⟩ := hh
  refine ⟨f, args, rets, s, t, o, p, hs, hsite, hpt, hent, ho, hat', as, hpairs,
    fun {sigOf rd ws0 σ pre es vs} hp hrw ↦ ?_⟩
  rw [hpos, hcpos] at hp
  obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
  rw [Bridge.walk_call_cons] at hes1
  obtain ⟨es2, hes2, rfl⟩ := pre_eq_ret hes1
  obtain ⟨es3, hes3, rfl⟩ := walk_atoms_ret hes2
  refine ⟨(as ++ bs).map Ev.atom, cs, es3, by simp, hes3, hcs, fun a ha ↦ by simp [ha], quiet_atoms _, fun x hx ↦ ?_⟩
  exact written_flowC (rest := Ev.call f args rets :: (cs.map Ev.atom ++ es3))
    (by simpa [List.append_assoc] using hrw) hq hbs hx

end

end LeanVM.Guest.CoreMode
