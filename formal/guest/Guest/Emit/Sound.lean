/-
  Guest.Emit.Sound

  The verified emitter's soundness: a body's claim from its statements' claims, and `RunSound` of a
  function whose emitter checks pass.
-/

module

public import Guest.Emit.CallSim
public import Guest.Emit.CtlSim
public import Guest.Emit.FaDefer

/-!
# The body's claim

`blockSim_body`: every block of a body whose calls name callees of their arity (`aritiesL`) and
whose returns return `nret` words (`retsL`) has its claim (`BlockSim`), each statement's from its
kind's lemma: the function level's atoms (`stmtSim_atom`, a frame address's `blockSim_cons_fa`), the bytecode level's `ite` and
`match` (`stmtSim_ite`, `stmtSim_match`), and the calls, conditional calls (`blockSim_cons_callIf`
in place of `blockSim_cons`), dispatches and returns (`Emit/CallSim.lean`). What the claims read
beyond the emitter's run is `BodyHyps`: the function's bounds, its callees' contracts by index and
arity, the return's continuation and the cells' bound.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

public section

variable {E : Env}

/-- **What a body's claims read beyond the emitter's run**, for callees among the signatures `ss`
and returns of `nret` words: the function's bounds, the bounds on memory known before the code's
end (`memsAt`, which the selector tests read), each callee's contract (`CalleeOk`) at the
arity a call names it with, the return's continuation (`RetFacts` outside `main`), `kret []` from a
return to the caller (a tail call's, before `ret []`, the function returning nothing), and the
cells' bound a frame address's claim reads (`blockSim_cons_fa`). -/
structure BodyHyps (E : Env) (Kn : Prop) (ss : List Sig) (nret : ℕ) : Prop where
  ok : EnvOk E
  pre : Kn → BndHolds E.L E.fp E.X.pre
  mem : Kn → ∀ pc < E.code.length, MemIf E.L E.fp (memsAt E.X pc)
  callee : ∀ f na nr, sigIs ss f na nr = true → CalleeOk E Kn f na nr
  ret : ∀ vs : List Core.V, vs.length = nret →
    (E.X.main = false → ∀ st k, RetFacts E st k vs → E.kret (vs.map E.σ)) ∧ (E.X.main = true → E.kret (vs.map E.σ))
  tail : nret = 0 → ∀ k' < E.Kb, ∀ r, retRegs E.L E.fp = some r → SafeReached guestProgram E.L k' r → E.kret []
  cl : ∀ p : Core.V, cellOf E.loc p + 1 < 2 ^ indexDepth

variable {Kn : Prop} {ss : List Sig} {nret : ℕ}

/-- A return's claim, in `main` or not. -/
theorem stmtSim_ret_of (hB : BodyHyps E Kn ss nret) {vs : List Core.V} (hl : vs.length = nret) :
    StmtSim E Kn (.ret vs) := by
  cases hm : E.X.main
  · exact stmtSim_ret hB.ok hm ((hB.ret vs hl).1 hm)
  · exact stmtSim_ret_main ((hB.ret vs hl).2 hm)

/-- An atom's claim before a block's. -/
theorem consSim_atom (hB : BodyHyps E Kn ss nret) (a : Core.Atom) {b : List Core.Stmt} (hb : BlockSim E Kn b) :
    BlockSim E Kn (.atom a :: b) := by
  cases a with
  | frameAddr p run => exact blockSim_cons_fa hB.ok (hB.cl p) hb
  | _ => exact blockSim_cons (stmtSim_atom hB.ok ⟨fun _ _ h ↦ Core.Atom.noConfusion h, trivial⟩) hb

mutual
/-- **A statement's claim before a block's.** -/
theorem consSim_body (hB : BodyHyps E Kn ss nret) : ∀ (s : Core.Stmt) (b : List Core.Stmt),
    aritiesS ss s = true → retsS nret s = true → retsL nret b = true → BlockSim E Kn b → BlockSim E Kn (s :: b)
  | .atom a, _, _, _, _, hb => consSim_atom hB a hb
  | .ite c z n, _, ha, hr, _, hb => by
    simp only [aritiesS, retsS, Bool.and_eq_true] at ha hr
    exact blockSim_cons (stmtSim_ite hB.ok (blockSim_body hB z ha.1 hr.1) (blockSim_body hB n ha.2 hr.2)) hb
  | .match_ x arms, _, ha, hr, _, hb =>
    blockSim_cons (stmtSim_match hB.ok hB.pre hB.mem (armsSim_body hB arms ha hr)) hb
  | .call f args rets, _, ha, _, _, hb => blockSim_cons (stmtSim_call hB.ok (hB.callee _ _ _ ha)) hb
  | .callIf c f args, _, ha, _, hrb, hb => blockSim_cons_callIf hB.ok hb (hB.callee _ _ _ ha) fun ⟨b', hb'⟩ ↦ by
    subst hb'
    simp only [retsL, retsS, Bool.and_eq_true, Nat.beq_eq, List.length_nil] at hrb
    exact hB.tail hrb.1.symm
  | .dispatch x fs args rets, _, ha, _, _, hb =>
    blockSim_cons (stmtSim_dispatch hB.ok hB.pre hB.mem fun j hj ↦
      hB.callee _ _ _ (List.all_eq_true.mp ha _ (List.getElem_mem hj))) hb
  | .ret vs, _, _, hr, _, hb => blockSim_cons (stmtSim_ret_of hB (Nat.eq_of_beq_eq_true hr)) hb
  termination_by s => sizeOf s

/-- **A `match`'s arms' claims.** -/
theorem armsSim_body (hB : BodyHyps E Kn ss nret) : ∀ (arms : List (List Core.Stmt)),
    aritiesA ss arms = true → retsA nret arms = true → ∀ a ∈ arms, BlockSim E Kn a
  | [], _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | a :: as, ha, hr => by
    simp only [aritiesA, retsA, Bool.and_eq_true] at ha hr
    exact List.forall_mem_cons.mpr ⟨blockSim_body hB a ha.1 hr.1, armsSim_body hB as ha.2 hr.2⟩
  termination_by arms => sizeOf arms

/-- **A block's claim** from its statements' kinds' lemmas. -/
theorem blockSim_body (hB : BodyHyps E Kn ss nret) : ∀ (b : List Core.Stmt),
    aritiesL ss b = true → retsL nret b = true → BlockSim E Kn b
  | [], _, _ => blockSim_nil E Kn
  | s :: b, ha, hr => by
    simp only [aritiesL, retsL, Bool.and_eq_true] at ha hr
    exact consSim_body hB s b ha.1 hr.1 hr.2 (blockSim_body hB b ha.2 hr.2)
  termination_by b => sizeOf b
end

/-- **A body ending in a `ret` never uses its continuation.** -/
theorem holdsList_lastRet {C : Core.CallRel} {rd : Core.Reader} {σ : Core.Val} :
    ∀ {b : List Core.Stmt}, lastRet b = true → ∀ {N N' : Prop} {kret : List Common.Parameters.E → Prop},
      Core.Stmt.HoldsList C rd σ b N kret → Core.Stmt.HoldsList C rd σ b N' kret
  | [], h => absurd h (by simp [lastRet])
  | [s], h => by
    cases s with
    | ret vs => exact fun h ↦ h
    | _ => simp [lastRet] at h
  | s :: s' :: b, h => fun hh ↦
    Core.holds_mono (fun _ _ _ h ↦ h) s (holdsList_lastRet (b := s' :: b) (by simpa [lastRet] using h)) (fun _ h ↦ h) hh

end

end LeanVM.Guest.EmitFacts
