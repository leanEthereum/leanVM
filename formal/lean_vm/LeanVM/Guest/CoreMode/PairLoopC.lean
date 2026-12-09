/-
  LeanVM.Guest.CoreMode.PairLoopC

  The pairing at the jumps of a loop helper whose body has calls: its calls, its tail call, its return.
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
# The pairing at a loop helper's jumps

At a `JUMP` on no constant through a next-frame cell
(`pair_tailL`), the pairing takes it by a `callIf`, the next offset's position a closing `ret []`, the
events to there its hints' atoms and reads, the condition, the call entered or skipped, atoms writing
nothing; at a return jump (`pair_retL`), `pair_retC`'s conclusion.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Check (getF)

@[expose] public section

variable {H : HCert}

/-- **At a loop's tail `JUMP`** (its condition no constant, through a next-frame cell, not to pc cell
`0`), its condition at no nonzero constant's cell: the pairing takes it by a `callIf` of the body, the next offset's position the closing `ret []`,
the events to there its hints' atoms and reads, the condition, the call entered or skipped, atoms writing nothing. -/
theorem pair_tailL {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {oc od of : ℕ}
    (hci : code[i]? = some (.jump oc od of)) (hz : X.zeroAt oc = false) (hnz : X.nzAt oc = false)
    (hsf : X.selfAt of = false) (hnx : X.nextAt of = true) (hod : od ≠ 0) :
    ∃ c f args pos', Stmt.callIf c f args ∈ stmtsOf body ∧ X.locAt c.idx = oc ∧
      (∃ t, X.pcAt od = some t ∧ X.entOk t f = true) ∧
      pa (i + 1) = some pos' ∧ retNil pos' = true ∧
      ∃ as : List Atom, List.Forall₂ (Pairs X) (as.filter flowAtom)
        (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      ∀ {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val} {pre es : List Ev} {vs : List V},
        walk σ pos = .ret es vs → ReadsAt sigOf H rd σ ws0 pre es →
        ∃ (evs : List Ev) (cs : List Atom) (es' : List Ev),
          es = evs ++ Ev.inK c :: (if σ c = 0 then Ev.skip f args else Ev.call f args []) :: (cs.map Ev.atom ++ es') ∧
          walk σ pos' = .ret es' vs ∧ (∀ a ∈ cs, stopL a = false) ∧ (∀ a ∈ as, Ev.atom a ∈ evs) ∧
          (∀ e ∈ evs, Quiet e) ∧ (∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x ∨
            ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∧ TokQuiet H rd σ ws0 pre es evs := by
  have hf : fwdJ X i oc od of = false := by simp [fwdJ, hsf]
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, hpairs, hin, hh⟩ := hok.head hat hci hz hf
  have hs := hin.mem
  obtain ⟨c, f, args, rfl⟩ : ∃ c f args, s = .callIf c f args := by
    cases s with
    | atom a => exact hh.elim
    | callIf c f args => exact ⟨c, f, args, rfl⟩
    | call f args rets => exact absurd hh.1 (by simp [hnz])
    | ret vs' =>
      obtain ⟨-, h3⟩ := hh
      split at h3
      · exact absurd h3.1 (by simp [hsf])
      · exact absurd h3.1 hod
    | ite c z n => exact absurd hh.2.1 (by simp [hsf])
    | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
    | dispatch x fs args rets => exact absurd hh.1 (by simp [hnz])
  obtain ⟨hloc, t, hpt, hent, p, ⟨cs, hcs, hcpos⟩, hat', hcase⟩ := hh
  have hrn : retNil p = true := by
    rcases hcase with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hnx] at h; cases h
  refine ⟨c, f, args, p, hs, hloc, ⟨t, hpt, hent⟩, hat', hrn, as, hpairs,
    fun {sigOf rd ws0 σ pre es vs} hp hrw ↦ ?_⟩
  rw [hpos, hcpos] at hp
  obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
  rw [walk_callIf_cons] at hes1
  obtain ⟨es2, hes2, rfl⟩ := pre_eq_ret hes1
  obtain ⟨es3, hes3, rfl⟩ := walk_atoms_ret hes2
  refine ⟨(as ++ bs).map Ev.atom, cs, es3, by simp, hes3, hcs, fun a ha ↦ by simp [ha], quiet_atoms _, fun x hx ↦ ?_,
    tokQuiet_atoms hq hbs⟩
  exact written_flowC (rest := Ev.inK c :: (if σ c = 0 then Ev.skip f args else Ev.call f args []) :: (cs.map Ev.atom ++ es3))
    (by simpa [List.append_assoc] using hrw) hq hbs hx

/-- **At a return jump** (`od = 0`, `of = 1`, never zero, not forward, cell `0` no constant pc), whatever the
body's statements: `pair_retC`'s conclusion. -/
theorem pair_retL {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {oc : ℕ}
    (hci : code[i]? = some (.jump oc 0 1)) (hz : X.zeroAt oc = false) (hsf : X.selfAt 1 = false)
    (h0 : X.pcAt 0 = none)
    {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val}
    {pre es : List Ev} {vs : List V} (hp : walk σ pos = .ret es vs) (hrw : ReadsAt sigOf H rd σ ws0 pre es) :
    ∃ as : List Atom, List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      (∀ e ∈ es, Quiet e) ∧ ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ es) x → WrittenC sigOf H rd σ ws0 pre x ∨
        ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ es ∧ Writes σ a x := by
  have hf : fwdJ X i oc 0 1 = false := by simp [fwdJ, hsf]
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, hpairs, hin, hh⟩ := hok.head hat hci hz hf
  obtain ⟨vs', rfl⟩ : ∃ vs', s = .ret vs' := by
    cases s with
    | atom a => exact hh.elim
    | callIf c f args =>
      obtain ⟨-, t, ht, -⟩ := hh
      simp [h0] at ht
    | call f args rets =>
      obtain ⟨-, s, t, o, -, ht, -⟩ := hh
      simp [h0] at ht
    | ret vs' => exact ⟨vs', rfl⟩
    | ite c z n => exact absurd hh.2.1 (by simp [hsf])
    | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
    | dispatch x fs args rets => exact absurd rfl hh.2.1
  refine ⟨as, hpairs, ?_⟩
  rw [hpos] at hp
  obtain ⟨es', hes', rfl⟩ := walk_atoms_ret hp
  rw [walk_ret_cons] at hes'
  simp only [Out.ret.injEq] at hes'
  obtain ⟨rfl, -⟩ := hes'
  refine ⟨quiet_app (quiet_atoms _) quiet_nil, ?_⟩
  obtain ⟨-, -, -, hW⟩ := atoms_writtenC (fs := as.filter flowAtom) (ss := .ret vs' :: rest) (pre := pre)
    (es := (as ++ bs).map Ev.atom ++ []) (vs := vs) hp hrw (stop_of_flow hq hbs)
  intro x hx
  rcases hW x (by simpa using hx) with h | ⟨a, ha, -, hwa⟩
  · exact Or.inl h
  · rw [List.mem_filter] at ha
    exact Or.inr ⟨a, ha.1, ha.2, by simp [ha.1], hwa⟩

/-- **At a return jump, the token pass**: the events past the position add no cell (`pair_retL`, its flow atoms
hints). -/
theorem pair_retLT {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) (htok : H.tok = true) {i : ℕ}
    {pos : List Stmt} (hat : pa i = some pos) {oc : ℕ}
    (hci : code[i]? = some (.jump oc 0 1)) (hz : X.zeroAt oc = false) (hsf : X.selfAt 1 = false)
    (h0 : X.pcAt 0 = none)
    {sigOf : FnId → HSig} {rd : Reader} {ws0 : List E} {σ : Val}
    {pre es : List Ev} {vs : List V} (hp : walk σ pos = .ret es vs) (hrw : ReadsAt sigOf H rd σ ws0 pre es) :
    ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ es) x → WrittenC sigOf H rd σ ws0 pre x := by
  have hf : fwdJ X i oc 0 1 = false := by simp [fwdJ, hsf]
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, -, -, hh⟩ := hok.head hat hci hz hf
  obtain ⟨vs', rfl⟩ : ∃ vs', s = .ret vs' := by
    cases s with
    | atom a => exact hh.elim
    | callIf c f args =>
      obtain ⟨-, t, ht, -⟩ := hh
      simp [h0] at ht
    | call f args rets =>
      obtain ⟨-, s, t, o, -, ht, -⟩ := hh
      simp [h0] at ht
    | ret vs' => exact ⟨vs', rfl⟩
    | ite c z n => exact absurd hh.2.1 (by simp [hsf])
    | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
    | dispatch x fs args rets => exact absurd rfl hh.2.1
  rw [hpos] at hp
  obtain ⟨es', hes', rfl⟩ := walk_atoms_ret hp
  rw [walk_ret_cons] at hes'
  simp only [Out.ret.injEq] at hes'
  obtain ⟨rfl, -⟩ := hes'
  intro x hx
  exact written_flowT (rest := []) htok (by simpa using hrw) hq hbs (by simpa using hx)

end

end LeanVM.Guest.CoreMode

/-!
# The pairing at a loop helper's jumps, its body with calls

For a body whose conditional calls' conditions are at no cell of a nonzero constant: at a `JUMP` on a nonzero
constant through no dispatch's target cell (`pair_callLC`), the pairing takes it by a `call` statement of the body (its site, entry and return offset,
the events up to it, the call event, atoms that write nothing, the position at the return offset); the tail
and return jumps are the ones above (`pair_tailL`, `pair_retL`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Check (getF)

@[expose] public section

variable {H : HCert}

/-- **At a call** (a `JUMP` on a nonzero constant, not forward, not a return, through no dispatch's target cell)
of a body whose conditional calls are on no cell of a nonzero constant: the pairing takes it by a `call`
statement of the body, as `pair_callAny` does a call's `JUMP` of a function. -/
theorem pair_callLC {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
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
          (∀ e ∈ evs, Quiet e) ∧ (∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x ∨
            ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∧ TokQuiet H rd σ ws0 pre es evs := by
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
  refine ⟨(as ++ bs).map Ev.atom, cs, es3, by simp, hes3, hcs, fun a ha ↦ by simp [ha], quiet_atoms _, fun x hx ↦ ?_,
    tokQuiet_atoms hq hbs⟩
  exact written_flowC (rest := Ev.call f args rets :: (cs.map Ev.atom ++ es3))
    (by simpa [List.append_assoc] using hrw) hq hbs hx

end

end LeanVM.Guest.CoreMode
