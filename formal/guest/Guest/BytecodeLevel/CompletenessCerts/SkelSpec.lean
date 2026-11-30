/-
  Guest.BytecodeLevel.CompletenessCerts.SkelSpec

  What each step of the completeness skeleton checks and the state it leaves, stated apart from
  its kernel form (`natSeq`, `bif`, recursors).
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelClose
public import Guest.BytecodeLevel.CompletenessCerts.SoundSeg

/-!
# The skeleton's steps

Each lemma unfolds one step of `Skel.lean` that returned a state: the step's checks, as the
`Bool`s it computes, and the state it built. `atomStep_spec`, `ctlStep_spec`; the control
statements' `ite_spec`, `match_spec` (a `match` after a chained one, or through its own table
jump), `call_spec`, `dispatch_spec`, `tail_spec`, `callIf_spec`, `ret_spec`; the arms' `openArms_spec`
and `closeArm_spec`.
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory

@[expose] public section

theorem skMk_eq (si c ci : ℕ) (ch dead : Bool) (stk : List Pend) (B nb : ℕ) (es : List ℕ) (uq nm cn : ℕ) :
    skMk si c ci ch dead stk B nb es uq nm cn = some ⟨si, c, ci, ch, dead, stk, B, nb, es, uq, nm, cn⟩ := by
  simp only [skMk, natSeq_eq, boolSeq_eq, listSeq'_eq]

theorem cond_none {α : Type} {b : Bool} {A : Option α} {u : α} (h : (bif b then A else none) = some u) :
    b = true ∧ A = some u := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

variable {X : SX} {st st' : SkSt} {q : ℕ}

/-- The state with its fields. -/
theorem skSt_eta (st : SkSt) :
    st = ⟨st.si, st.c, st.ci, st.ch, st.dead, st.stk, st.B, st.nb, st.es, st.uq, st.nm, st.cn⟩ := rfl

theorem exitAt_spec {k kd x r : ℕ} (h : exitAt X st k kd = some (x, r)) :
    x = segR X.D st.si ∧ r = gv Local.ctlW X.D.T.ctls st.ci ∧ sExit x = k ∧ cKind r = kd ∧
      bits r 20 20 = sStop x ∧ cBlk r = st.B ∧ anc X.D (sBlk x) st.B = true ∧ st.ch = false ∧ st.dead = false := by
  simp only [exitAt, natSeq_eq] at h
  obtain ⟨hb, h⟩ := cond_none h
  cases h
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', and_assoc] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  exact ⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩

theorem atomStep_spec {a : Core.Atom} (h : atomStep X st q a = some st') :
    (atomRow X.D q = 0 ∨ bits (atomRow X.D q) 104 16 = st.B) ∧
      st' = ⟨st.si, st.c, st.ci, st.ch, st.dead, st.stk, st.B, st.nb, st.es, st.uq,
        bif Nat.beq (bits (atomRow X.D q) 180 1) 0 then st.nm else nameV X (atomUses a) st.nm, st.cn⟩ := by
  unfold atomStep at h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.or_eq_true, Nat.beq_eq] at hb
  refine ⟨hb, ?_⟩
  cases h1 : Nat.beq (bits (atomRow X.D q) 180 1) 0
  · rw [h1] at h
    obtain ⟨si, c, ci, ch, dead, stk, B, nb, es, uq, nm, cn⟩ := st
    simp only [natSeq_eq, Bool.cond_false, Option.some.injEq] at h
    exact h.symm
  · rw [h1] at h; exact (Option.some.inj h).symm

theorem ctlStep_spec {s : Stmt} (h : ctlStep X st q s = some st') : atomRow X.D q = 0 ∧ skStep X st q s = some st' := by
  unfold ctlStep at h
  obtain ⟨hb, h⟩ := cond_none h
  exact ⟨Nat.eq_of_beq_eq_true hb, h⟩

/-- **A branch's arms open**: the first's end popped, its pend pushed, its block numbered. -/
theorem openArms_spec {si c0 t n base chn : ℕ} {key : Option (List (List ℕ))} {ct : List ℕ}
    (h : openArms X st q si c0 t n key base ct chn = some st') :
    ∃ e es, st.es = e :: es ∧ slotOk X base 0 (sStart (segR X.D si)) = true ∧ chainRowOk X st.nb ct chn = true ∧
      blkOk X st.nb st.B (q + 1) e q (bif Nat.beq t 0 then Local.kindArm else Local.kindZero) 0 = true ∧
      st' = ⟨si, (key.map fun _ ↦ 0).getD c0, st.ci + 1, false, false,
        ⟨e, n, (key.map fun _ ↦ 0).getD c0, c0, 0, 0, t, key.getD [], key.isSome, false, 0, st.B, st.uq, 0, st.nm,
          base, ct, chn, q⟩ :: st.stk, st.nb, st.nb + 1, es, st.uq, st.nm, 0⟩ := by
  unfold openArms at h
  simp only [natSeq_eq] at h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, and_assoc] at hb
  obtain ⟨h1, h2, h3⟩ := hb
  cases hes : st.es with
  | nil => rw [hes] at h; cases h
  | cons e es =>
    rw [hes] at h h3
    refine ⟨e, es, rfl, h1, h2, h3, ?_⟩
    cases key with
    | none => simp only [skMk_eq, Option.some.injEq] at h; exact h.symm
    | some caps => simp only [skMk_eq, Option.some.injEq] at h; exact h.symm

/-- **An `ite`**: its segment branches on its condition's cell, the zero arm at the next segment, the
nonzero arm at the branch's target. -/
theorem ite_spec {x0 : V} {z m : List Stmt} (h : skStep X st q (.ite x0 z m) = some st') :
    ∃ x r c0, exitAt X st Local.exBr ctlIte = some (x, r) ∧ cAdd st.c (sCnt x) = some c0 ∧
      sStart (segR X.D (st.si + 1)) = sStop x + 1 ∧ cSel r = vcell X x0 ∧ inFr X [cSel r] = true ∧
      openArms X st q (st.si + 1) c0 (sTgt x + 1) 1 none 0 [] 0 = some st' := by
  simp only [skStep, natSeq_eq] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c0, hc, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc] at hb
  exact ⟨x, r, c0, hx, hc, hb.1, hb.2.1, hb.2.2, h⟩

/-- **A `match`**: its selector named; after a chained `match`, its arms from the table the last
arms jumped through; else its own table jump's. -/
theorem match_spec {v : V} {arms : List (List Stmt)} (h : skStep X st q (.match_ v arms) = some st') :
    v.path.isEmpty = true ∧ v.tag = 0 ∧ selOkS X st.nm v = true ∧ 0 < arms.length ∧
    ∃ ct chn, chainPreS X st.nm v (arms.length - 1 + 1) = some (ct, chn) ∧
      ((st.ch = true ∧ cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlChained ∧
          cBlk (gv Local.ctlW X.D.T.ctls st.ci) = st.B ∧ vcell X v = bits st.cn 0 16 ∧
          openArms X st q st.si st.c 0 (arms.length - 1) (armKey X.acs v) (st.cn >>> 16 + 1) ct chn = some st') ∨
       (st.ch = false ∧ ∃ x r c0, exitAt X st Local.exTbl ctlMatch = some (x, r) ∧ cAdd st.c (sCnt x) = some c0 ∧
          cSel r = vcell X v ∧ inFr X [cSel r, cTgt r] = true ∧
          X.P.arms.any (fun a ↦ Nat.beq a.1 v.idx && Nat.beq a.2.1 (cTgt r) && Nat.beq a.2.2 (cBase r)) = true ∧
          openArms X st q (st.si + 1) c0 0 (arms.length - 1) (armKey X.acs v) (cBase r + 1) ct chn = some st')) := by
  simp only [skStep, natSeq_eq] at h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨⟨ct, chn⟩, hch, h⟩ := Local.bindO_eq_some h
  refine ⟨h1, h2, h3, h4, ct, chn, hch, ?_⟩
  cases hc : st.ch
  · rw [hc] at h
    simp only [Bool.cond_false] at h
    obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
    obtain ⟨c0, hc0, h⟩ := Local.bindO_eq_some h
    obtain ⟨hb, h⟩ := cond_none h
    simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc] at hb
    exact .inr ⟨rfl, x, r, c0, hx, hc0, hb.1, hb.2.1, hb.2.2, h⟩
  · rw [hc] at h
    simp only [Bool.cond_true] at h
    obtain ⟨hb, h⟩ := cond_none h
    simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc] at hb
    exact .inl ⟨rfl, hb.1, hb.2.1, hb.2.2, h⟩

/-- **A call**: its segment jumps to the callee, which returns to the next segment. -/
theorem call_spec {f : FnId} {args rets : List V} (h : skStep X st q (.call f args rets) = some st') :
    ∃ x r c, exitAt X st Local.exCall ctlCall = some (x, r) ∧ cAdd st.c (sCnt x) = some c ∧
      sStart (segR X.D (st.si + 1)) = sStop x + 1 ∧ bitK st.uq (cQ r) = false ∧ cR r = sStop x + 1 ∧
      sTgt x = cR r ∧ calleeOk X f args.length rets.length (cTgt r) = true ∧ (f == X.name) = false ∧
      siteOkS X args rets (cQ r) (X.entry + cR r) 0 = true ∧ inFr X (cQ r :: cellsV X (args ++ rets)) = true ∧
      frameOk X st.ci (cellsV X (args ++ rets)) = true ∧
      st' = ⟨st.si + 1, c, st.ci + 1, false, false, st.stk, st.B, st.nb, st.es, setK st.uq (cQ r),
        nameV X rets st.nm, st.cn⟩ := by
  simp only [skStep, natSeq_eq, listSeq'_eq] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c, hc, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', and_assoc] at hb
  simp only [skMk_eq, Option.some.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hb
  exact ⟨x, r, c, hx, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h.symm⟩

/-- **A dispatch**: its segment jumps through its target cell, the callee returning to the next segment. -/
theorem dispatch_spec {v : V} {fs : List FnId} {args rets : List V}
    (h : skStep X st q (.dispatch v fs args rets) = some st') :
    ∃ x r c, exitAt X st Local.exTCall ctlDispatch = some (x, r) ∧ cAdd st.c (sCnt x) = some c ∧
      sStart (segR X.D (st.si + 1)) = sStop x + 1 ∧ bitK st.uq (cQ r) = false ∧ bitK st.uq (cTgt r) = false ∧
      cQ r ≠ cTgt r ∧ cR r = sStop x + 1 ∧ sTgt x = cR r ∧ cSel r = vcell X v ∧ v.path.isEmpty = true ∧
      v.tag = 0 ∧ selOkS X st.nm v = true ∧ tcOkS X (cBase r) args.length rets.length fs 0 = true ∧
      fs.all (fun g ↦ !(g == X.name)) = true ∧ siteOkS X args rets (cQ r) (X.entry + cR r) (cTgt r) = true ∧
      inFr X (cTgt r :: cQ r :: cSel r :: cellsV X (args ++ rets)) = true ∧
      frameOk X st.ci (cellsV X (args ++ rets)) = true ∧
      st' = ⟨st.si + 1, c, st.ci + 1, false, false, st.stk, st.B, st.nb, st.es, setK (setK st.uq (cQ r)) (cTgt r),
        nameV X rets st.nm, st.cn⟩ := by
  simp only [skStep, natSeq_eq, listSeq'_eq] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c, hc, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', and_assoc] at hb
  simp only [skMk_eq, Option.some.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
  exact ⟨x, r, c, hx, hc, h1, h2, h3, fun e ↦ by simp [e] at h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h.symm⟩

/-- **A loop's tail call**: its segment branches on its condition to its own entry at the next
frame, else falls to the next segment. -/
theorem tail_spec {cv : V} {f : FnId} {args : List V} (h : skStep X st q (.callIf cv f args) = some st')
    (hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail) :
    ∃ x r c, exitAt X st Local.exTail ctlTail = some (x, r) ∧ cAdd st.c (sCnt x) = some c ∧ cLe c X.pmax = true ∧
      cSel r = vcell X cv ∧ f = X.name ∧ args.length = X.nargs ∧ X.nret = 0 ∧ X.main = false ∧
      siteS X args [] = none ∧
      st' = ⟨st.si + 1, c, st.ci + 1, false, false, st.stk, st.B, st.nb, st.es, st.uq, st.nm, st.cn⟩ := by
  simp only [skStep, natSeq_eq, hk] at h
  simp only [show Nat.beq ctlTail ctlTail = true from Nat.beq_refl _, Bool.cond_true] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c, hc, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] at hb
  simp only [skMk_eq, Option.some.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hb
  rw [← (exitAt_spec hx).2.1] at h2
  exact ⟨x, r, c, hx, hc, h1, h2, h3, h4, h5, h6, h7, h.symm⟩

/-- **A loop's tail call** is its loop's, its body's last but one position, its condition's cell in
the frame, its fall-through the next segment. -/
theorem tail_spec_end {cv : V} {f : FnId} {args : List V} (h : skStep X st q (.callIf cv f args) = some st')
    (hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail) :
    X.loop = true ∧ q + 2 = X.np ∧ inFr X [cSel (gv Local.ctlW X.D.T.ctls st.ci)] = true ∧
      (cellsV X args).all (cellOkS X) = true ∧ sStart (segR X.D (st.si + 1)) = sStop (segR X.D st.si) + 1 := by
  simp only [skStep, natSeq_eq, hk] at h
  simp only [show Nat.beq ctlTail ctlTail = true from Nat.beq_refl _, Bool.cond_true] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c, hc, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, -⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc] at hb
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, hcl, h11⟩ := hb
  rw [(exitAt_spec hx).1] at h11
  exact ⟨h8, h9, h10, hcl, h11⟩

/-- **A conditional call**: its segment branches on its condition to the callee, else to the next
segment, which leaves to the return point, the segment after. -/
theorem callIf_spec {cv : V} {f : FnId} {args : List V} (h : skStep X st q (.callIf cv f args) = some st')
    (hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) ≠ ctlTail) :
    ∃ x r c1 c2, exitAt X st Local.exCall ctlCallIf = some (x, r) ∧ cAdd st.c (sCnt x) = some c1 ∧
      cAdd c1 (sCnt (segR X.D (st.si + 1))) = some c2 ∧
      sStart (segR X.D (st.si + 1)) = sStop x + 1 ∧ sJoin (segR X.D (st.si + 1)) = cR r + 1 ∧
      anc X.D (sBlk (segR X.D (st.si + 1))) st.B = true ∧ sStart (segR X.D (st.si + 2)) = cR r ∧
      bitK st.uq (cQ r) = false ∧ sTgt x = cR r ∧ cSel r = vcell X cv ∧ inFr X [cSel r] = true ∧
      (cellsV X args).all (cellOkS X) = true ∧ calleeOk X f args.length 0 (cTgt r) = true ∧
      (f == X.name) = false ∧ siteOkS X args [] (cQ r) (X.entry + cR r) 0 = true ∧
      inFr X (cQ r :: cellsV X args) = true ∧ frameOk X st.ci (cellsV X args) = true ∧
      st' = ⟨st.si + 2, c2, st.ci + 1, false, false, st.stk, st.B, st.nb, st.es, setK st.uq (cQ r), st.nm, st.cn⟩ := by
  simp only [skStep, natSeq_eq, listSeq'_eq] at h
  simp only [show Nat.beq (cKind (gv Local.ctlW X.D.T.ctls st.ci)) ctlTail = false from
    Bool.eq_false_iff.mpr fun e ↦ hk (Nat.eq_of_beq_eq_true e), Bool.cond_false] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c1, hc1, h⟩ := Local.bindO_eq_some h
  obtain ⟨c2, hc2, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', and_assoc] at hb
  simp only [skMk_eq, Option.some.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hb
  exact ⟨x, r, c1, c2, hx, hc1, hc2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h.symm⟩

/-- **A return**: its segment leaves to the return registers (`main`: the final ones), within
`Plumb.pmax`, its values' cells after the arguments. -/
theorem ret_spec {vs : List V} (h : skStep X st q (.ret vs) = some st') :
    ∃ x r c, exitAt X st (bif X.main then Local.exFinal else Local.exRet) ctlRet = some (x, r) ∧
      cAdd st.c (sCnt x) = some c ∧ cLe c X.pmax = true ∧ vs.length = X.nret ∧
      Check.runCells (2 + X.nargs) (cellsV X vs) = true ∧ inFr X (cellsV X vs) = true ∧
      st' = ⟨st.si, c, st.ci + 1, false, true, st.stk, st.B, st.nb, st.es, st.uq, st.nm, st.cn⟩ := by
  simp only [skStep, listSeq'_eq] at h
  obtain ⟨⟨x, r⟩, hx, h⟩ := Local.bindO_eq_some h
  obtain ⟨c, hc, h⟩ := Local.bindO_eq_some h
  obtain ⟨hb, h⟩ := cond_none h
  simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc] at hb
  simp only [skMk_eq, Option.some.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := hb
  exact ⟨x, r, c, hx, hc, h1, h2, h3, h4, h.symm⟩

/-- **An arm closes** (`closeArmB`), by its current segment `x`, the arm's own (`own`) or the join's
already: the arm's counts `ca`, its join `J + 1` (`0`: a chained table jump, `ch`), within its cap;
then the branch's next arm opens, or the walk goes on after the branch. -/
theorem closeArmB_spec {p : Pend} {ps : List Pend} {x : ℕ} {own : Bool}
    (h : closeArmB X st p ps x own = some st') :
    ∃ ca J ch, (bif own then cAdd st.c (sCnt x) else some st.c) = some ca ∧
      J = (bif own then (bif Nat.beq (sExit x) Local.exTbl then 0 else sJoin x) else sStart x + 1) ∧
      ch = (own && Nat.beq (sExit x) Local.exTbl) ∧
      (!st.ch && (ch || !Nat.beq J 0) && (Nat.beq p.k 0 || p.ch == ch) && (Nat.beq p.J 0 || Nat.beq p.J J) &&
        (!p.cnt || cLe ca (cOfL (p.caps.headD []))) && (!ch || (!Nat.beq p.chn 0 && Nat.beq (sUsed x) 0)) &&
        Nat.beq (hiOf X.D st.B) st.nb) = true ∧
      ((p.left = 0 ∧ ch = true ∧
          st' = ⟨bif own then st.si + 1 else st.si, bif p.cnt then p.cj else cMax p.cm ca, st.ci, true, false, ps,
            p.par, st.nb, st.es, p.um ||| st.uq, p.nm0, p.chn⟩) ∨
        (p.left = 0 ∧ ch = false ∧ sStart (segR X.D (bif own then st.si + 1 else st.si)) + 1 = J ∧
          st' = ⟨bif own then st.si + 1 else st.si, bif p.cnt then p.cj else cMax p.cm ca, st.ci, false, false, ps,
            p.par, st.nb, st.es, p.um ||| st.uq, p.nm0, 0⟩) ∨
        (p.left ≠ 0 ∧ ∃ e' es', st.es = e' :: es' ∧
          ((Nat.beq p.t 0 || Nat.beq (sStart (segR X.D (bif own then st.si + 1 else st.si)) + 1) p.t) &&
            slotOk X p.base (p.k + 1) (sStart (segR X.D (bif own then st.si + 1 else st.si))) &&
            chainRowOk X st.nb p.ct.tail p.chn &&
            blkOk X st.nb p.par p.e e' p.q (bif Nat.beq p.t 0 then Local.kindArm else Local.kindNonzero) (p.k + 1)) = true ∧
          st' = ⟨bif own then st.si + 1 else st.si, bif p.cnt then 0 else p.c0, st.ci, false, false,
            ⟨e', p.left - 1, p.c0, p.cj, cMax p.cm ca, J, p.t, p.caps.tail, p.cnt, ch, p.k + 1, p.par, p.u0,
              p.um ||| st.uq, p.nm0, p.base, p.ct.tail, p.chn, p.q⟩ :: ps, st.nb, st.nb + 1, es', p.u0, p.nm0, 0⟩)) := by
  unfold closeArmB at h
  obtain ⟨ca, hca, h⟩ := Local.bindO_eq_some h
  simp only [natSeq_eq] at h
  obtain ⟨hb, h⟩ := cond_none h
  refine ⟨ca, _, _, hca, rfl, rfl, hb, ?_⟩
  cases hl : Nat.beq p.left 0
  · have hl' : p.left ≠ 0 := fun e ↦ by simp [e] at hl
    rw [hl] at h
    simp only [Bool.cond_false] at h
    cases hes : st.es with
    | nil => rw [hes] at h; cases h
    | cons e' es' =>
      rw [hes] at h
      simp only [listSeq'_eq] at h
      obtain ⟨hb, h⟩ := cond_none h
      simp only [skMk_eq, Option.some.injEq] at h
      exact .inr (.inr ⟨hl', e', es', rfl, hb, h.symm⟩)
  · rw [hl] at h
    have hl' := Nat.eq_of_beq_eq_true hl
    simp only [Bool.cond_true] at h
    cases hch : (own && Nat.beq (sExit x) Local.exTbl)
    · rw [hch] at h
      simp only [Bool.cond_false] at h
      obtain ⟨hb, h⟩ := cond_none h
      simp only [skMk_eq, Option.some.injEq] at h
      exact .inr (.inl ⟨hl', rfl, Nat.eq_of_beq_eq_true hb, h.symm⟩)
    · rw [hch] at h
      simp only [Bool.cond_true, skMk_eq, Option.some.injEq] at h
      exact .inl ⟨hl', rfl, h.symm⟩

theorem closeArm_spec {p : Pend} {ps : List Pend} (h : closeArm X st p ps = some st') :
    closeArmB X st p ps (segR X.D st.si) (Nat.beq (sBlk (segR X.D st.si)) st.B) = some st' := by
  unfold closeArm at h
  simp only [natSeq_eq] at h
  cases hb : Nat.beq (sBlk (segR X.D st.si)) st.B <;> rw [hb] at h <;> exact h

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
