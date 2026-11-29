/-
  LeanVM.Compiler.Complete.ExecCallTS

  A call runs tracked (`ts_call`).
-/

module

public import LeanVM.Compiler.Complete.ExecCallRun
public import LeanVM.Compiler.Complete.LoopRes

/-!
# A call, tracked

The check's state through a call (`call_parse`), the call event's place among the path's calls
(`Env.not_last`: a loop helper's callees but its closing call are no last callee), and the call:
its instructions before its jump (`Ok.call_pre`), the jump, the callee's run (its `InstTracked`
from the instance's environment) and the returned words read back (`Ok.call_post`); an untaken
loop-counted call reserves its phantom and falls through.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

theorem calls_snoc_call {l : List Ev} {e : Ev} {cl : Call} (he : e.call? = some cl) :
    calls (l ++ [e]) = calls l ++ [cl] := by
  simp [calls, List.filterMap_append, he]

/-- What the check's `.call` case gives. -/
theorem call_parse {cx : MCx} {h : List LHint} {c : CallSite} {pos : ℕ} {exit : Bool} {cs cs' : List Stmt}
    {st st' : MSt} (hc : chkS cx (.call h c) pos exit cs st = some (st', cs')) :
    ∃ moved st1 s st2 st3 st4, noHints cx (pos + 2)
        (c.args.length + (if c.loop.isSome then 1 else 0) + 3 + c.rets.length - 1) = true ∧
      callStoreHints (hintsAt cx (pos + 1)) c = some moved ∧ drain cx st cs = some (st1, s :: cs') ∧
      c.tail = false ∧ fireH cx st1 (hintsAt cx pos) = some st2 ∧
      ((∃ f args rets, s = .call f args rets ∧ f = c.callee ∧ cellsIn cx st2 args = true ∧
          args.length = c.args.length ∧ rets.length = c.rets.length ∧
          (rets.zip c.rets).all (fun q => isCell cx q.1 q.2) = true) ∨
        (∃ cv f args, s = .callIf cv f args ∧ f = c.callee ∧ cellsIn cx st2 (cv :: args) = true ∧
          args.length = c.args.length ∧ c.rets = [] ∧ c.loop.isSome = true)) ∧
      fireH cx (st2.add c.entry) moved = some st3 ∧
      (∀ cell s0, c.loop = some (.bound cell s0) → st3.has cell = true) ∧
      storeArgs ({ st3 with res := true }.add c.nfp) c.nfp c.args = some st4 ∧
      (storesSt c st4).has c.oc = true ∧ st' = readRets (storesSt c st4) c.nfp c.args.length c.rets := by
  simp only [chkS] at hc
  obtain ⟨hnh, hc⟩ := ite_none hc
  cases hm : callStoreHints (hintsAt cx (pos + 1)) c with
  | none => simp [hm] at hc
  | some moved =>
  simp only [hm] at hc
  cases h1 : drain cx st cs with
  | none => simp [h1] at hc
  | some p =>
  obtain ⟨st1, cs1⟩ := p
  cases cs1 with
  | nil => simp [h1] at hc
  | cons s rest =>
  simp only [h1] at hc
  obtain ⟨htl, hc⟩ := ite_none hc
  cases h2 : fireH cx st1 (hintsAt cx pos) with
  | none => simp [h2] at hc
  | some st2 =>
  simp only [h2] at hc
  have htl' : c.tail = false := by simpa using htl
  -- the rest after the call's own check
  have key : ∀ st3, fireH cx (st2.add c.entry) moved = some st3 →
      (match (match c.loop with
        | some (.bound cell _) => need (st3.has cell) ({ st3 with res := true }.add c.nfp)
        | _ => some ({ st3 with res := true }.add c.nfp)).bind (storeArgs · c.nfp c.args) with
      | some st =>
          let st := if c.loop.isSome then st.addH c.nfp (2 + c.args.length) else st
          if c.tail && !(st.has 0 && st.has 1 && bufsDone cx st) then none else
          let st := (st.addH c.nfp 1).addH c.nfp 0
          if !st.has c.oc then none else
          some (readRets st c.nfp c.args.length c.rets, rest)
      | none => none) = some (st', cs') →
      ∃ st4, (∀ cell s0, c.loop = some (.bound cell s0) → st3.has cell = true) ∧
        storeArgs ({ st3 with res := true }.add c.nfp) c.nfp c.args = some st4 ∧
        (storesSt c st4).has c.oc = true ∧ st' = readRets (storesSt c st4) c.nfp c.args.length c.rets ∧
        cs' = rest := by
    intro st3 _ hc
    split at hc
    · next st4 h4 =>
      simp only [Option.bind_eq_some_iff] at h4
      obtain ⟨st0, h0, h4⟩ := h4
      have hst0 : st0 = { st3 with res := true }.add c.nfp ∧
          ∀ cell s0, c.loop = some (.bound cell s0) → st3.has cell = true := by
        rcases hl : c.loop with _ | count
        · rw [hl] at h0; simp only [Option.some.injEq] at h0
          exact ⟨h0.symm, fun _ _ h => by cases h⟩
        · cases count with
          | constant n =>
              rw [hl] at h0; simp only [Option.some.injEq] at h0
              exact ⟨h0.symm, fun _ _ h => by cases h⟩
          | bound cell s0 =>
              rw [hl] at h0
              obtain ⟨hcell, e⟩ := need_some h0
              exact ⟨e, fun cell' s' h => by cases h; exact hcell⟩
      obtain ⟨rfl, hcell⟩ := hst0
      dsimp only at hc
      obtain ⟨-, hc⟩ := ite_none hc
      obtain ⟨hoc, hc⟩ := ite_none hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨st4, hcell, h4, by simpa [storesSt] using hoc, rfl, rfl⟩
    · cases hc
  cases s with
  | call f args rets =>
      simp only at hc
      obtain ⟨hok, hc⟩ := ite_none hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hok
      cases h3 : fireH cx (st2.add c.entry) moved with
      | none => simp [h3] at hc
      | some st3 =>
      simp only [h3] at hc
      obtain ⟨st4, hcell, h4, hoc, rfl, rfl⟩ := key st3 h3 hc
      exact ⟨moved, st1, _, st2, st3, st4, by simpa using hnh, rfl, rfl, htl', h2,
        Or.inl ⟨f, args, rets, rfl, hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩,
        h3, hcell, h4, hoc, rfl⟩
  | callIf cv f args =>
      simp only at hc
      obtain ⟨hok, hc⟩ := ite_none hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq,
        List.isEmpty_iff] at hok
      cases h3 : fireH cx (st2.add c.entry) moved with
      | none => simp [h3] at hc
      | some st3 =>
      simp only [h3] at hc
      obtain ⟨st4, hcell, h4, hoc, rfl, rfl⟩ := key st3 h3 hc
      exact ⟨moved, st1, _, st2, st3, st4, by simpa using hnh, rfl, rfl, htl', h2,
        Or.inr ⟨cv, f, args, rfl, hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩,
        h3, hcell, h4, hoc, rfl⟩
  | _ => simp at hc

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A loop helper's callee but its closing call is no last callee.** -/
theorem Env.not_last (hX : X.Ok) (hE : X.Env ck) {en1 : List Ev} {e : Ev} {cl : Call}
    (he : e.call? = some cl) (hpfx : en1 ++ [e] <+: X.es) (hf : cl.f ≠ X.f)
    (hl : X.W.core.loop X.f = true) : (calls en1).length + 1 < X.kids.length := by
  obtain ⟨p, a, -, -, hc, -, -⟩ := hE.comp
  obtain ⟨htf, -, -, -⟩ := fnOf_spec hE.fnOf
  obtain ⟨en0, e0, cl0, hes, he0, hf0⟩ := loop_last_self hc htf hl hX.walk
  rw [(kidsValid_getW hE.kidsValid).1]
  obtain ⟨r, hr⟩ := hpfx
  rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
  · rw [List.append_nil, hes] at hr
    obtain ⟨-, hx⟩ := List.append_inj' hr rfl
    simp only [List.cons.injEq, and_true] at hx
    subst hx
    rw [he] at he0; cases he0; exact absurd hf0 hf
  · have hr2 := hr.trans hes
    rw [List.concat_eq_append, ← List.append_assoc] at hr2
    obtain ⟨-, hx⟩ := List.append_inj' hr2 rfl
    simp only [List.cons.injEq, and_true] at hx
    subst hx
    rw [← hr, List.concat_eq_append]
    simp only [calls, List.filterMap_append, List.length_append]
    have h1 : [e].filterMap Ev.call? = [cl] := by simp [he]
    have h2 : [x].filterMap Ev.call? = [cl0] := by simp [he0]
    rw [h1, h2]
    simp

end IW

end
end LeanVM.Compiler.Complete
