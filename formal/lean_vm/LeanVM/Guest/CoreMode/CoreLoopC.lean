/-
  LeanVM.Guest.CoreMode.CoreLoopC

  The core route for a loop helper whose body has calls: atoms and calls, its tail call, its return.
-/

module

import LeanVM.Guest.CoreMode.CoreLoop
public import LeanVM.Guest.CoreMode.LoopBC
import LeanVM.Guest.CoreMode.PairLoopC
import LeanVM.Guest.CoreMode.LoopPtr
public import LeanVM.Guest.Mode.InvCert
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreMode.LoopSigP
import LeanVM.Guest.CoreMode.CoreJump
import LeanVM.Guest.CoreMode.PairCallIf
import LeanVM.Guest.CoreMode.PairJumpC
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.PairC
import LeanVM.Guest.CoreMode.PairHeap
import LeanVM.Guest.Mode.SoundOp
import LeanVM.Guest.Bridge.AlignJump
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

/-!
# The core route for a loop helper

A loop helper (`loopBB`, a leaf one's body among them): atoms, calls, branches, `match`es, dispatches and
conditional calls of other functions, its tail call `callIf c f args` to itself, `ret []`; compiled (`loopCodeC`)
to code whose last two `JUMP`s are the tail call's (through a next-frame cell, to the function's entry) and the
return, every other `JUMP` a call's, a dispatch's or one in the frame (`callJ`). `LoopOkC K Cf`: the kernel's
checks, as `CoreOk`'s, with the heap check's loop rules (`HeapCSpec` at a termination fact), the loop's mode
signature translated (`sigOkLP`), the callees' heap signatures (`callsBL`) and the frame walk told the
environment's callee signatures, its own entry's among them. Its body may take the address of a frame run
(`frameAddr`), no frame run cell being guaranteed at return (`fas`), and may read memory beside its `load`s (a
range check, a `touch`, a `frameAddr`) when it guarantees no pointer run (`rdFree`).

`frameSpec_loopC`: such a function meets `FrameSpec` for `CoreAt`: its steps are the function route's
(`heapRd_pair`, `fall_wrk`), its calls `frameSpec_core`'s (`entry_fitB`, `post_wrk`). The tail `JUMP`, whichever way the frame walk hands it over (a tail
call, or a call into the function's own entry), is the loop's tail call (`tail_nextC`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (AlignCtx Zip ZOk fwdJ flowAtom isaFlowHint stmtsOf stmtsSub zok_stmts Pairs
  walk_ret_cons walk_callIf_cons)
open LeanVM.Guest.Check (getF)
open LeanVM.Prover.Exec (Hint St Ctx Fine Moves StepOk HintOk refMem maxCells runOp Mem gpow_inj
  Mem.get_of_written OpModed OnRef Agree)
open LeanVM.Guest.Mode (Names written_of_get written_mono names_inj opOfOff RefOk HintIn Holds entryAbs
  FrameSpec Out HintsAt ResAt RetAll RetHolds HW RW MonoVal BsVal BaseVal IdxVal stOf CodeOk TermAt LTF Back
  TermEntry)

@[expose] public section

variable {κ : ℕ}

/-! ## The shape -/

/-- **A callee's mode signature holds of its heap signature** at a call: `fitB`'s, a heap run it guarantees
also allowed to be a mode pointer run's run (whose cells a pointer run has written). -/
def fitBL (G : Mode.Sig) (h : HSig) (na nr : ℕ) : Bool :=
  (match G.self with
    | some o => decide (o < 2 ^ 28)
    | none => true) &&
    (G.preP.all fun r ↦ monoS G na true (rngM r.1) && h.prePR.any (prunIs r ·) && h.preR.any (rngXIs r.1 ·)) &&
    G.entry.contains 0 && G.entry.contains 1 && h.postP.all (hpAll G (na + nr) G.post) &&
    (h.postPR.all fun p ↦ (G.postP ++ G.postLP).any fun r ↦ monoS G (na + nr) false (rngM r.1) && prunIs r p) &&
    (h.retM.isEmpty && h.postQ.isEmpty) &&
    presIn G na h.pre (hpIn G na true h.preP h.pre) h.pre G.pre &&
    G.preR.all (fun r ↦ (monoS G na true r.q && ((h.preR.any fun q ↦ rngIs r q) ||
      match monoC r.q, runPts ⟨[], 0⟩ r with
      | some c, some l => l.all fun p ↦ cellIn ⟨c.bases, c.off + p.off⟩ h.pre
      | _, _ => false)) || (monoS G na true (rngM r) && h.preR.any (rngXIs r ·))) &&
    h.post.all (fun c ↦ G.post.any (fun m ↦ monoS G (na + nr) false m && monoIs m c) ||
      G.postR.any fun r ↦ monoS G (na + nr) false r.q && ptIn c r) &&
    (h.postR.all fun q ↦ ((G.postR ++ G.postL).any fun r ↦ (monoS G (na + nr) false r.q && rngIs r q) ||
      (monoS G (na + nr) false (rngM r) && rngXIs r q)) ||
      (G.postP ++ G.postLP).any fun r ↦ monoS G (na + nr) false (rngM r.1) && rngXIs r.1 q) && Nat.beq h.ghosts 0

/-- **`fitBL`'s guarantees**: its callee's heap guarantees among its mode signature's. -/
def fitBLpost (G : Mode.Sig) (h : HSig) (na nr : ℕ) : Bool :=
  h.postP.all (hpAll G (na + nr) G.post) &&
    (h.postPR.all fun p ↦ (G.postP ++ G.postLP).any fun r ↦ monoS G (na + nr) false (rngM r.1) && prunIs r p) &&
    (h.retM.isEmpty && h.postQ.isEmpty) &&
    h.post.all (fun c ↦ G.post.any (fun m ↦ monoS G (na + nr) false m && monoIs m c) ||
      G.postR.any fun r ↦ monoS G (na + nr) false r.q && ptIn c r) &&
    (h.postR.all fun q ↦ ((G.postR ++ G.postL).any fun r ↦ (monoS G (na + nr) false r.q && rngIs r q) ||
      (monoS G (na + nr) false (rngM r) && rngXIs r q)) ||
      (G.postP ++ G.postLP).any fun r ↦ monoS G (na + nr) false (rngM r.1) && rngXIs r.1 q)

/-- **`fitBL`'s conjuncts**, by name. -/
structure FitBL (G : Mode.Sig) (h : HSig) (na nr : ℕ) : Prop where
  self : (match G.self with
    | some o => decide (o < 2 ^ 28)
    | none => true) = true
  preP : (G.preP.all fun r ↦ monoS G na true (rngM r.1) && h.prePR.any (prunIs r ·) && h.preR.any (rngXIs r.1 ·)) = true
  ent0 : G.entry.contains 0 = true
  ent1 : G.entry.contains 1 = true
  postP : h.postP.all (hpAll G (na + nr) G.post) = true
  postPR : (h.postPR.all fun p ↦ (G.postP ++ G.postLP).any fun r ↦
    monoS G (na + nr) false (rngM r.1) && prunIs r p) = true
  retM : h.retM.isEmpty = true
  postQ : h.postQ.isEmpty = true
  pre : G.pre.all (fun m ↦ (monoS G na true m && match monoC m with
    | some c => cellIn c h.pre
    | none => false) || hpIn G na true h.preP h.pre m) = true
  preR : G.preR.all (fun r ↦ (monoS G na true r.q && ((h.preR.any fun q ↦ rngIs r q) ||
    match monoC r.q, runPts ⟨[], 0⟩ r with
    | some c, some l => l.all fun p ↦ cellIn ⟨c.bases, c.off + p.off⟩ h.pre
    | _, _ => false)) || (monoS G na true (rngM r) && h.preR.any (rngXIs r ·))) = true
  post : h.post.all (fun c ↦ G.post.any (fun m ↦ monoS G (na + nr) false m && monoIs m c) ||
    G.postR.any fun r ↦ monoS G (na + nr) false r.q && ptIn c r) = true
  postR : (h.postR.all fun q ↦ ((G.postR ++ G.postL).any fun r ↦ (monoS G (na + nr) false r.q && rngIs r q) ||
    (monoS G (na + nr) false (rngM r) && rngXIs r q)) ||
    (G.postP ++ G.postLP).any fun r ↦ monoS G (na + nr) false (rngM r.1) && rngXIs r.1 q) = true
  ghosts : Nat.beq h.ghosts 0 = true

theorem FitBL.of_ok {G : Mode.Sig} {h : HSig} {na nr : ℕ} (hf : fitBL G h na nr = true) : FitBL G h na nr := by
  simp only [fitBL, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨h7, h8⟩⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, presIn_all _ _ (fun _ h ↦ h) h9, h10, h11, h12, h13⟩

theorem fitBLpost_of {G : Mode.Sig} {h : HSig} {na nr : ℕ} (hf : fitBL G h na nr = true) :
    fitBLpost G h na nr = true := by
  have h := FitBL.of_ok hf
  simp only [fitBLpost, Bool.and_eq_true]
  exact ⟨⟨⟨⟨h.postP, h.postPR⟩, ⟨h.retM, h.postQ⟩⟩, h.post⟩, h.postR⟩

/-- **A call's callee in a loop helper**: `fitBL`, or one naming ghosts (the function route's `fitB` at its pointer
bases, `hpArgOk`) with `fitBL`'s guarantees. -/
noncomputable def fitBLC (Cf : CFun) (G : Mode.Sig) (f : FnId) (na nr : ℕ) : Bool :=
  fitBL G (Cf.sigOf f) na nr || (fitB G (Cf.sigOf f) na nr && fitBLpost G (Cf.sigOf f) na nr && hpArgOk Cf G f)

/-- **A call's `JUMP`**, `jumpCallOk` at `fitBLC`. -/
noncomputable def jumpCallOkL (Cf : CFun) : OffsetInstruction → Bool
  | .jump _ od of => match Cf.X.pcAt od with
    | some t => match getF Cf.X.ents t with
      | some f => !(decide (Cf.frame.entry ≤ t) && decide (t < Cf.frame.entry + Cf.frame.len)) &&
        decide (t < 2 ^ 30) && !Cf.X.selfAt of && match Cf.frame.sigs.get t, getF Cf.X.sites of with
        | some G, some s => decide (s.r < 2 ^ 30) &&
            Exec.natSeq s.args.length fun na ↦ Exec.natSeq s.rets.length fun nr ↦
              fitBLC Cf G f na nr && callTokC Cf t f na nr
        | _, _ => false
      | none => true
    | none => true
  | _ => true

theorem jumpCallOkL_spec {Cf : CFun} {oc od of t : ℕ} {f : FnId} (h : jumpCallOkL Cf (.jump oc od of) = true)
    (hpt : Cf.X.pcAt od = some t) (hent : getF Cf.X.ents t = some f) :
    ¬ (Cf.frame.entry ≤ t ∧ t < Cf.frame.entry + Cf.frame.len) ∧ t < 2 ^ 30 ∧ Cf.X.selfAt of = false ∧
      ∃ G s, Cf.frame.sigs.get t = some G ∧ getF Cf.X.sites of = some s ∧ s.r < 2 ^ 30 ∧
        fitBLC Cf G f s.args.length s.rets.length = true ∧ callTokC Cf t f s.args.length s.rets.length = true := by
  simp only [jumpCallOkL, hpt, hent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Exec.natSeq_eq] at h
  obtain ⟨⟨⟨hout, ht⟩, hsf⟩, h⟩ := h
  refine ⟨fun ⟨h1, h2⟩ ↦ by simp [h1, h2] at hout, ht, hsf, ?_⟩
  split at h
  · rename_i G s hG hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨G, s, hG, hs, h1, h2, h3⟩
  · cases h

/-- A conditional call's `JUMP`: its target the entry of a function other than the loop itself. -/
noncomputable def callIfJ (Cf : CFun) (b : ℕ) : Bool :=
  match Cf.X.pcAt b with
  | some t => match getF Cf.X.ents t with
    | some f => !(f == Cf.fn.id)
    | none => false
  | none => false

/-- **A `JUMP` of a loop helper's code before its tail call**: on a constant `0` (never taken), or a
call's: on a nonzero constant, not in the frame, not a return, to a callee whose mode signature holds
of its heap signature (`jumpCallOkL`), or a dispatch's, through its site's target cell (`dspNo`; its callees are
the frame walk's, `tgtOk`); or a conditional call's: on no constant, through a cell neither
the own frame's nor a next frame's nor a dispatch's target, to the entry of another function
(`callIfJ`, `jumpCallOkL`); or a jump in the frame (a branch's, a `match`'s), through no dispatch's
target cell, to no callee (`jumpCallOkL`). -/
noncomputable def callJ (Cf : CFun) : OffsetInstruction → Bool
  | .jump a b c => Cf.X.zeroAt a || (Cf.X.nzAt a && !Cf.X.selfAt c && !(Nat.beq b 0 && Nat.beq c 1) &&
      dspNo Cf.X b c && jumpCallOkL Cf (.jump a b c)) || (Cf.X.selfAt c && dspNo Cf.X b c && jumpCallOkL Cf (.jump a b c)) ||
      (!Cf.X.nzAt a && !Cf.X.selfAt c && !Cf.X.nextAt c && !(Nat.beq b 0 && Nat.beq c 1) && dspNo Cf.X b c &&
        callIfJ Cf b && jumpCallOkL Cf (.jump a b c))
  | _ => true

/-- The last two `JUMP`s of a loop helper's code: the tail call's (`oc`, `od`, `of`) and the return's. -/
noncomputable def tailJ2 (Cf : CFun) (oc od of oc' od' of' : ℕ) : Bool :=
  Nat.beq od' 0 && Nat.beq of' 1 && !Cf.X.zeroAt oc' && Cf.X.nzAt oc' && !Cf.X.zeroAt oc && !Cf.X.nzAt oc &&
    !Cf.X.selfAt of && Cf.X.nextAt of && !Nat.beq od 0 && decide (Cf.X.pcAt od = some Cf.X.entry) &&
    Cf.X.entOk Cf.X.entry Cf.fn.id

/-- **A loop helper's code with calls**: its last two instructions the tail call's `JUMP` (its
condition no constant, through a next-frame cell, to the function's entry) and the return (its
condition a nonzero constant); every other `JUMP` a call's (`callJ`). -/
noncomputable def loopCodeC (Cf : CFun) (code : List OffsetInstruction) : Bool :=
  match code.reverse with
  | .jump oc' od' of' :: .jump oc od of :: pre => tailJ2 Cf oc od of oc' od' of' && pre.all (callJ Cf)
  | _ => false

/-- **The shape around a loop helper**: not `main`, frame cell `1` not its frame pointer, cell `0` no pc, the frame
walk's callee signatures out of its own code, not `main`'s frame, its entry cells and self cell small, the header
among the entry cells, its hints by increasing pc, and no conditional call's condition at a nonzero constant's
cell. -/
noncomputable def loopShapeOk0 (Cf : CFun) : Bool :=
  !Cf.X.main && !Cf.X.selfAt 1 && (Cf.X.pcAt 0).isNone && sigsOut Cf.frame.sigs Cf.frame.entry Cf.frame.len &&
    !Cf.frame.F.fpOne &&
    Cf.frame.sig.entry.all (fun o ↦ decide (o + 1 < 2 ^ Exec.envDepth)) &&
    (match Cf.frame.sig.self with
      | some o => decide (o + 1 < 2 ^ Exec.envDepth) && decide (o < 2 ^ 28)
      | none => true) &&
    Cf.frame.sig.entry.contains 0 && Cf.frame.sig.entry.contains 1 &&
    decide (Cf.frame.entry + Cf.frame.len ≤ 2 ^ 30) && Mode.pcsIncr Cf.frame.hints &&
    stmtsAll (fun s ↦ match s with
      | .callIf c _ _ => !Cf.X.nzAt (Cf.X.locAt c.idx)
      | _ => true) Cf.fn.body

/-- **`loopShapeOk0`'s conjuncts**, by name. -/
structure LoopShape0 (Cf : CFun) : Prop where
  main : Cf.X.main = false
  self1 : Cf.X.selfAt 1 = false
  pc0 : Cf.X.pcAt 0 = none
  sigsOut : sigsOut Cf.frame.sigs Cf.frame.entry Cf.frame.len = true
  fp1 : Cf.frame.F.fpOne = false
  ent : ∀ o ∈ Cf.frame.sig.entry, o + 1 < 2 ^ Exec.envDepth
  self : ∀ o, Cf.frame.sig.self = some o → o + 1 < 2 ^ Exec.envDepth ∧ o < 2 ^ 28
  ent0 : 0 ∈ Cf.frame.sig.entry
  ent1 : 1 ∈ Cf.frame.sig.entry
  len : Cf.frame.entry + Cf.frame.len ≤ 2 ^ 30
  incr : Mode.pcsIncr Cf.frame.hints = true
  cif : ∀ c f args, Stmt.callIf c f args ∈ stmtsOf Cf.fn.body → Cf.X.nzAt (Cf.X.locAt c.idx) = false

theorem LoopShape0.of_ok {Cf : CFun} (h : loopShapeOk0 Cf = true) : LoopShape0 Cf := by
  simp only [loopShapeOk0, stmtsAll_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun o ho ↦ ?_, h8, h9, h10, h11, fun c f args hc ↦ by simpa using h12 _ hc⟩
  rw [ho] at h7
  simpa using h7

/-- **A ghost slot's exponent** (`hiRes`'s ghost case): the bound the word of ghost slot `b` (`np ≤ b < np + ng`),
its exponent by a residual `e(a) < e(GB + b - np)` over its ghost value. -/
def hiG (np ng : ℕ) (res : List CRes) : CIdx → Bool
  | .val b => decide (np ≤ b) && decide (b < np + ng) && res.any fun x ↦ match x with
    | .lt _ b' => decide (b' = .val (GB + (b - np)))
    | _ => false
  | _ => false

/-- **Each linked upper bound of a loop's runs over its caller's cells has an exponent by a residual**: for each mode
precondition run `rngH` translates with an upper bound other than a constant, that bound over the parameters and a
residual `e(a) < e(hi)`. -/
def hiRes (G : Mode.Sig) (gl : List (ℕ × ℕ × ℕ)) (np ng : ℕ) (res : List CRes) : Bool :=
  G.preR.all fun r ↦ match rngH gl r with
    | some q => match q.hi with
      | .num _ => true
      | hi => (hi.vals.all (Nat.blt · np) && res.any fun x ↦ match x with
          | .lt _ b => decide (b = hi)
          | _ => false) || hiG np ng res hi
    | none => true

/-- **Each bound with an offset of a loop's entry runs has an exponent by a residual**: its cell one the tail call
passes on (`ps`), a residual of `res` bounding its parameter's exponent with room for the offset (`expRes`). -/
def offRes (G : Mode.Sig) (ps : List ℕ) (res : List CRes) : Bool :=
  (preBs G).all fun i ↦ match i with
    | .ex (.fr o) c => Nat.beq c 0 || (ps.contains o && res.any (expRes (o - 2) c))
    | _ => true

/-- **The shape around a loop helper with calls** (`loopShapeOk0`), its linked upper bounds (`hiRes`) and its entry
runs' bounds with an offset (`offRes`) with exponents by residuals. -/
noncomputable def loopShapeOkC (Cf : CFun) : Bool :=
  loopShapeOk0 Cf && hiRes Cf.frame.sig Cf.gl Cf.fn.params.length Cf.H.sig.ghosts Cf.H.res &&
    offRes Cf.frame.sig (tailPass Cf.fn.body) Cf.H.res

theorem offRes_spec {G : Mode.Sig} {ps : List ℕ} {res : List CRes} (h : offRes G ps res = true) {o c : ℕ}
    (hi : Mode.Idx.ex (.fr o) c ∈ preBs G) (hc : c ≠ 0) :
    o ∈ ps ∧ ∃ m, CRes.lt (.val (o - 2)) (.num m) ∈ res ∧ m + c ≤ 2 ^ 62 := by
  have h1 := List.all_eq_true.mp h _ hi
  simp only [Bool.or_eq_true, Nat.beq_eq, hc, false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.any_eq_true] at h1
  obtain ⟨hps, r, hr, hrr⟩ := h1
  refine ⟨hps, ?_⟩
  match r, hrr with
  | .lt (.val b') (.num m), hrr =>
    simp only [expRes, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hrr
    obtain ⟨rfl, hmc⟩ := hrr
    exact ⟨m, hr, hmc⟩

theorem hiRes_spec {G : Mode.Sig} {gl : List (ℕ × ℕ × ℕ)} {np ng : ℕ} {res : List CRes}
    (h : hiRes G gl np ng res = true)
    {r : Mode.Rng} (hr : r ∈ G.preR) {q : CRun} (hq : rngH gl r = some q) (hn : ∀ n, q.hi ≠ .num n) :
    ((∀ v ∈ q.hi.vals, v < np) ∧ ∃ a, CRes.lt a q.hi ∈ res) ∨
      ∃ b, q.hi = .val b ∧ np ≤ b ∧ b < np + ng ∧ ∃ a, CRes.lt a (.val (GB + (b - np))) ∈ res := by
  have h1 := List.all_eq_true.mp h r hr
  rw [hq] at h1
  simp only at h1
  have hhi : q.hi = q.hi := rfl
  rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
  · simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, List.any_eq_true] at h1
    obtain ⟨h2, x, hx, h3⟩ := h1
    refine Or.inl ⟨by rw [hhi]; exact h2, ?_⟩
    match x, h3 with
    | .lt a b, h3 =>
      simp only [decide_eq_true_eq] at h3
      exact ⟨a, hhi ▸ h3 ▸ hx⟩
  · unfold hiG at h1
    split at h1
    · rename_i b hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
      obtain ⟨⟨h2, h3⟩, x, hx, h4⟩ := h1
      refine Or.inr ⟨b, hb, h2, h3, ?_⟩
      match x, h4 with
      | .lt a b', h4 =>
        simp only [decide_eq_true_eq] at h4
        exact ⟨a, h4 ▸ hx⟩
    · cases h1

/-- A slot the tail call passes on unchanged has the same word at the next iteration. -/
theorem slotW_pass {σ : Val} {ps args : List V} {G : List E} (hp : ps = (List.range ps.length).map V.n) {b : ℕ}
    (ha : args[b]? = some (V.n b)) (hl : args.length = ps.length) :
    slotW (args.map σ ++ G) b = slotW (ps.map σ ++ G) b := by
  have hb : b < args.length := (List.getElem?_eq_some_iff.mp ha).1
  rw [slotW_lt (by simpa using hb), slotW_lt (by simpa [← hl] using hb), slotW_get (by simpa using hb),
    List.getElem_map, (List.getElem?_eq_some_iff.mp ha).2, slotW_params' hp (by omega)]


/-- An atom whose relation reads memory only through a `load`: no range check, `touch` or `frameAddr`. -/
def rdFree : Stmt → Bool
  | .atom (.rangeCheck ..) | .atom (.touch ..) | .atom (.frameAddr ..) => false
  | _ => true

/-- A loop helper's heap check (`HeapCSpec.loop`) states no guarantee at a word (`postQ`). -/
theorem postQ_of_loop {pows : Exec.PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert}
    (hok : HeapCSpec pows sigOf f H) {G : Mode.Sig} {np : ℕ}
    (ht : ∃ hi ei, G.term = [(.ex (.fr 2) 0, hi)] ∧ H.sig.term = [(.val 0, ei)] ∧ parCell G np 2 = true ∧
      idxT G np hi = some ei) : H.sig.postQ = [] := by
  obtain ⟨-, ei, -, ht, -⟩ := ht
  exact (hok.loop ei ht).2.2.2

/-- A callee guaranteeing no pointer cell, each of its pointer runs' runs among its runs. -/
noncomputable def ptrOkG (Cf : CFun) (g : FnId) : Bool :=
  (Cf.sigOf g).postP.isEmpty && (Cf.sigOf g).postQ.isEmpty &&
    (Cf.sigOf g).postPR.all fun p ↦ runIn p.1 (Cf.sigOf g).postR

/-- A call whose callee guarantees no pointer cell, each of its pointer runs' runs among its runs (`ptrOkG`); a
dispatch, each of its callees. -/
noncomputable def calleePtrOk (Cf : CFun) : Stmt → Bool
  | .call g _ _ => ptrOkG Cf g
  | .callIf _ g _ => g == Cf.fn.id || ptrOkG Cf g
  | .dispatch _ fs _ _ => fs.all (ptrOkG Cf)
  | _ => true

/-- **Each call of the body** (a conditional one of another function, not its tail `callIf`; each callee of a
dispatch) checked by `callChk`; a dispatch's callees those `dsp` lists at each of its sites. -/
noncomputable def callsBL (Cf : CFun) : Bool :=
  stmtsAll (fun s ↦ match s with
    | .call g args _ => callChk Cf g args
    | .callIf _ g args => g == Cf.fn.id || callChk Cf g args
    | .dispatch _ fs args rets => fs.all (callChk Cf · args) &&
        Cf.dsp.all fun p ↦ (Cf.X.siteAt p.1 args rets).isNone || p.2 == fs
    | _ => true) Cf.fn.body

/-- A call statement of the body: a `call`, a conditional call of another function, or a dispatch of one of its
callees. -/
def CallSt (body : List Stmt) (nm : FnId) (f : FnId) (args rets : List V) : Prop :=
  Stmt.call f args rets ∈ stmtsOf body ∨ (rets = [] ∧ (∃ c, Stmt.callIf c f args ∈ stmtsOf body) ∧ f ≠ nm) ∨
    ∃ x fs, Stmt.dispatch x fs args rets ∈ stmtsOf body ∧ f ∈ fs

theorem callsBL_chk {Cf : CFun} (hcb : callsBL Cf = true) {f : FnId} {args rets : List V}
    (hs : CallSt Cf.fn.body Cf.fn.id f args rets) : callChk Cf f args = true := by
  rw [callsBL, stmtsAll_eq] at hcb
  rcases hs with hs | ⟨-, ⟨c, hs⟩, hne⟩ | ⟨x, fs, hs, hf⟩
  · exact List.all_eq_true.mp hcb _ hs
  · have := List.all_eq_true.mp hcb _ hs
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    exact this.resolve_left hne
  · have := List.all_eq_true.mp hcb _ hs
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.mp this.1 f hf

theorem cptr_of {Cf : CFun} (h : stmtsAll (calleePtrOk Cf) Cf.fn.body = true) {f : FnId}
    {args rets : List V} (hs : CallSt Cf.fn.body Cf.fn.id f args rets) : ptrOkG Cf f = true := by
  rw [stmtsAll_eq] at h
  rcases hs with hs | ⟨-, ⟨c, hs⟩, hne⟩ | ⟨x, fs, hs, hf⟩
  · exact List.all_eq_true.mp h _ hs
  · have := List.all_eq_true.mp h _ hs
    simp only [calleePtrOk, Bool.or_eq_true, beq_iff_eq] at this
    exact this.resolve_left hne
  · exact List.all_eq_true.mp (List.all_eq_true.mp h _ hs) f hf

/-- A call `callChk` takes, `callChkM` takes. -/
theorem callChkM_of_callChk {Cf : CFun} {g : FnId} {args : List V} (h : callChk Cf g args = true) :
    callChkM Cf g args = true := by
  simp only [callChk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [callChkM, idxPowG, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨h1, h2.imp_right fun h ↦ ⟨h.1.2, h.2⟩⟩, h3⟩, fun q hq ↦ ⟨Or.inl (h4 q hq).1, Or.inl (h4 q hq).2⟩⟩,
    fun p hp ↦ ⟨Or.inl (h5 p hp).1, Or.inl (h5 p hp).2⟩⟩

/-- **A loop helper's dispatches are checked as a function's** (`dspB`): their callees by `callChk`, the ones `dsp`
lists at their sites. -/
theorem dspB_of_callsBL {Cf : CFun} (h : callsBL Cf = true) : (stmtsOf Cf.fn.body).all (dspB Cf) = true := by
  rw [callsBL, stmtsAll_eq] at h
  refine List.all_eq_true.mpr fun s hs ↦ ?_
  have hc := List.all_eq_true.mp h s hs
  cases s with
  | dispatch x fs args rets =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    simp only [dspB, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun f hf ↦ callChkM_of_callChk (hc.1 f hf), hc.2⟩
  | _ => rfl

/-- **A call's callee runs' bounds have exponents** (`callsBL`'s `idxPowC`). -/
theorem callsBL_spec {Cf : CFun} (hcb : callsBL Cf = true) {f : FnId} {args rets : List V}
    (hs : CallSt Cf.fn.body Cf.fn.id f args rets) :
    (∀ q ∈ (Cf.sigOf f).preR, (idxPowC Cf args q.lo && idxPowC Cf args q.hi) = true) ∧
    ∀ p ∈ (Cf.sigOf f).prePR,
      (idxPowC Cf args p.1.lo && idxPowC Cf args p.1.hi) = true := by
  have := callsBL_chk hcb hs
  simp only [callChk, Bool.and_eq_true] at this
  exact ⟨List.all_eq_true.mp this.1.2, List.all_eq_true.mp this.2⟩

/-- **The tail call names its own ghosts**: each ghost monomial list the certificate gives a call of the function
itself the own ghosts' (`ghostMs`). -/
def tailG (Cf : CFun) : Bool :=
  Cf.H.gargs.all fun p ↦ !(p.1 == Cf.fn.id) || decide (p.2.2 = ghostMs Cf.H.sig.ghosts)

/-- **The kernel's checks of a loop helper on the core route**, and its ties to its mode
certificate `K`, as `CoreOk`'s: its calls' callees' heap signatures (`callsBL`), the frame walk's callee
signatures the environment's. -/
structure LoopOkC (K : Mode.Cert) (Cf : CFun) : Prop where
  heap : HeapCSpecK Cf.pows Cf.sigOfF Cf.fn Cf.hF
  body : loopBB Cf.fn = true
  /-- The frame walk's tables the `match`es' arms. -/
  tgt : tgtOk Cf K.code = true
  /-- The jump table's reads. -/
  jtd : jtdOk Cf K.E K.code = true
  calls : callsBL Cf = true
  top : Cf.fn.body.all topOk = true
  /-- No pointer run guaranteed, or no reader on the body but its `load`s'. -/
  rdFree : (Cf.H.sig.postPR.isEmpty || stmtsAll rdFree Cf.fn.body) = true
  cptr : stmtsAll (calleePtrOk Cf) Cf.fn.body = true
  ders : Cf.H.ders = []
  gw : Cf.H.sig.gw = []
  /-- No frame run cell guaranteed at return. -/
  fas : Cf.H.fas = []
  /-- Its frame runs' cells written at its tail call, where its semantic contract may name them. -/
  fat : faTailOk Cf K.code = true
  code : loopCodeC Cf K.code = true
  pair : pairOk Cf.X Cf.H Cf.frame.O Cf.frame.S Cf.frame.OT Cf.frame.ST Cf.fn.body K.code Cf.d = true
  frame : envOk Cf.frame = true ∧ armsOk Cf.frame = true ∧ FrameAcc Cf.frame K.code
  sig : sigOkLP K.F.sig Cf.H.sig Cf.fn.params.length (tailPass Cf.fn.body) Cf.gl Cf.xpre = true
  /-- Its tail call names its own ghosts. -/
  gtail : tailG Cf = true
  shape : loopShapeOkC Cf = true
  sigE : K.E.sigs.get K.F.entry = some K.F.sig
  /-- Its tokens as its environment's, a self call told them: passed, never returned. -/
  tsigE : Cf.frame.tsigAt K.F.entry = Cf.frame.tsig
  tout0 : Cf.frame.tsig.tout = []
  /-- Its tokens' heap cells its heap signature's token view's. -/
  tsigH : tokOwn Cf = true
  fsig : Cf.frame.sig = K.F.sig
  fsigs : Cf.frame.sigs = K.E.sigs
  fentry : Cf.frame.entry = K.F.entry
  flen : Cf.frame.len = K.code.length
  xentry : Cf.X.entry = K.F.entry
  xlen : Cf.X.len = K.code.length
  dhints : Cf.d.2.2 = Cf.frame.hints
  hints : ∀ i < K.code.length, Mode.hintsAt Data.adviceHints (K.F.entry + i) =
    Mode.hintsAt Cf.frame.hints (K.F.entry + i)
  fetch : Exec.Fetches guestProgram K.F.entry K.code
  small : ∀ i (hi : i < K.code.length), SmallOps K.code[i]
  pows : Cf.pows.Ok
  fpows : Cf.frame.F.pows.Ok
  /-- Its frame walk's residual divisors are its certificate's nonzero residuals (`nzrOk`). -/
  nzrc : nzrOk Cf K.F.res K.code = true
  /-- Its contract is its mode signature's, and its callees'. -/
  hc : Cf.hc = false
  hcs : Cf.hcs = []

/-- A loop helper guarantees no frame run cell. -/
theorem loopC_noFaNeed {K : Mode.Cert} {Cf : CFun} (h : LoopOkC K Cf) : ¬ faNeed Cf = true := by
  simp [faNeed, h.fas]

/-- **The pairing meets its interface** at the core route's positions. -/
theorem LoopOkC.spec {K : Mode.Cert} {Cf : CFun} (h : LoopOkC K Cf) :
    PairSpec Cf.X Cf.H Cf.frame.O Cf.frame.S Cf.frame.OT Cf.frame.ST Cf.fn.body K.code Cf.d (Cf.posAt K.code) :=
  pairOk_spec h.pair

/-- **The pairing at the token pass's certificate** (`CoreOk.specT`). -/
theorem LoopOkC.specT {K : Mode.Cert} {Cf : CFun} (h : LoopOkC K Cf) :
    PairSpec Cf.X (Cf.hF.atK true) Cf.frame.O Cf.frame.S Cf.frame.OT Cf.frame.ST Cf.fn.body K.code Cf.d
      (Cf.posAt K.code) :=
  ⟨h.spec.zero, fun hat ↦ h.spec.step hat⟩

/-- A loop helper returns no word. -/
theorem retN_loopBB {fn : Fn} (h : loopBB fn = true) : retN fn.body = 0 := by
  obtain ⟨pre, c, args, hb, -, hbs⟩ := loopBB_spec h
  have hr : ∀ s ∈ pre, ∀ vs, s ≠ .ret vs := by
    intro s hs vs he
    have := hbs s (Bridge.mem_stmtsOf hs)
    simp [he, isBS] at this
  simp only [retN, hb]
  rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr]
  · rfl
  · intro s hs
    cases s <;> first | rfl | exact absurd rfl (hr _ hs _)

/-! ## The code -/

theorem callJ_spec {Cf : CFun} {a b c : ℕ} (h : callJ Cf (.jump a b c) = true) (hz : Cf.X.zeroAt a = false)
    (hsf : Cf.X.selfAt c = false) :
    Cf.X.selfAt c = false ∧ ¬ (b = 0 ∧ c = 1) ∧ jumpCallOkL Cf (.jump a b c) = true ∧ dspNo Cf.X b c = true ∧
      (Cf.X.nzAt a = true ∨ (Cf.X.nextAt c = false ∧ callIfJ Cf b = true)) := by
  have hr : ∀ (x : Bool), (!(Nat.beq b 0 && Nat.beq c 1) && x) = true → ¬ (b = 0 ∧ c = 1) ∧ x = true :=
    fun x hx ↦ by
      refine ⟨fun ⟨hb, hc⟩ ↦ ?_, by simp only [Bool.and_eq_true] at hx; exact hx.2⟩
      subst hb hc
      simp at hx
  simp only [callJ, hz, hsf, Bool.false_or, Bool.false_and, Bool.or_false, Bool.not_false, Bool.and_true,
    Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_assoc] at h
    obtain ⟨h2, h4⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h4, h5⟩ := hr _ h4
    obtain ⟨hdn, h5⟩ := Bool.and_eq_true_iff.mp h5
    exact ⟨hsf, h4, h5, hdn, Or.inl h2⟩
  · simp only [Bool.and_assoc] at h
    obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hnx, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h4, h⟩ := hr _ h
    obtain ⟨hdn, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hcj, h5⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨hsf, h4, h5, hdn, Or.inr ⟨by simpa using hnx, hcj⟩⟩

/-- **A jump in the frame of a loop helper's code**: through no dispatch's target cell, to no callee. -/
theorem callJ_self {Cf : CFun} {a b c : ℕ} (h : callJ Cf (.jump a b c) = true) (hz : Cf.X.zeroAt a = false)
    (hsf : Cf.X.selfAt c = true) :
    (∀ t f, Cf.X.pcAt b = some t → getF Cf.X.ents t = some f → Cf.X.selfAt c = false) ∧
      ∀ s, getF Cf.X.sites c = some s → s.tgt = b → Cf.X.selfAt c = false := by
  simp only [callJ, hz, hsf, Bool.false_or, Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and,
    Bool.or_false, Bool.and_eq_true] at h
  obtain ⟨hd, hj⟩ := h
  refine ⟨fun t f ht hf ↦ (jumpCallOkL_spec hj ht hf).2.2.1, fun s hs he ↦ ?_⟩
  simp only [dspNo, hs, he, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hd
  exact hd.2

theorem loopCodeC_spec {Cf : CFun} {code : List OffsetInstruction} (h : loopCodeC Cf code = true) :
    ∃ pre oc od of oc', code = pre ++ [.jump oc od of, .jump oc' 0 1] ∧ (∀ ins ∈ pre, callJ Cf ins = true) ∧
      Cf.X.zeroAt oc' = false ∧ Cf.X.nzAt oc' = true ∧ Cf.X.zeroAt oc = false ∧ Cf.X.nzAt oc = false ∧
      Cf.X.selfAt of = false ∧ Cf.X.nextAt of = true ∧ od ≠ 0 ∧ Cf.X.pcAt od = some Cf.X.entry ∧
      Cf.X.entOk Cf.X.entry Cf.fn.id = true := by
  unfold loopCodeC at h
  split at h
  · rename_i oc' od' of' oc od of pre hrev
    simp only [tailJ2, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h3'⟩, h4⟩, h5⟩, h7⟩, hpt⟩, hen⟩, h8⟩ := h
    refine ⟨pre.reverse, oc, od, of, oc', ?_, fun ins hi ↦ h8 ins (List.mem_reverse.mp hi), h1, h2, h3, h3', h4, h5,
      fun h0 ↦ by simp [h0] at h7, hpt, hen⟩
    rw [← List.reverse_reverse code, hrev]
    simp
  · cases h

/-- `loopCodeC` from its parts: the code before the last two `JUMP`s calls' (`callJ`), those two the tail's. -/
theorem loopCodeC_of_parts {Cf : CFun} {pre : List OffsetInstruction} {oc od of oc' od' of' : ℕ}
    (hpre : ∀ ins ∈ pre, callJ Cf ins = true) (ht : tailJ2 Cf oc od of oc' od' of' = true) :
    loopCodeC Cf (pre ++ [.jump oc od of, .jump oc' od' of']) = true := by
  unfold loopCodeC
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    ht, Bool.true_and, List.all_eq_true, List.mem_reverse]
  exact hpre

/-- **A `JUMP` of a loop helper's code with calls** is a call's, before the last two, its tail call's,
second to last, or its return, last. -/
theorem loopCodeC_jump {Cf : CFun} {code pre : List OffsetInstruction} {oc od of oc' : ℕ}
    (hc : code = pre ++ [.jump oc od of, .jump oc' 0 1]) (hpre : ∀ ins ∈ pre, callJ Cf ins = true) {i a b c : ℕ}
    (h : code[i]? = some (.jump a b c)) :
    (i < pre.length ∧ callJ Cf (.jump a b c) = true) ∨ (i = pre.length ∧ a = oc ∧ b = od ∧ c = of) ∨
      (i = pre.length + 1 ∧ a = oc' ∧ b = 0 ∧ c = 1) := by
  subst hc
  rcases lt_trichotomy i pre.length with hi | rfl | hi
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl ⟨hi, hpre _ (List.mem_of_getElem? h)⟩
  · simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
      OffsetInstruction.jump.injEq] at h
    exact Or.inr (Or.inl ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩)
  · rw [List.getElem?_append_right (by omega)] at h
    rcases hk : i - pre.length with _ | _ | k
    · omega
    · rw [hk] at h
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        OffsetInstruction.jump.injEq] at h
      exact Or.inr (Or.inr ⟨by omega, h.1.symm, h.2.1.symm, h.2.2.symm⟩)
    · rw [hk] at h
      simp at h

/-! ## The heap facts -/

/-- **A loop helper's calls give nothing beyond their writes**: its callees' by `callChk`, its own by its
signature. -/
theorem loopC_evM {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {σ : Val} (rd : Reader) {es : List Ev}
    {vs : List V} (hw : walk σ Cf.fn.body = .ret es vs) : ∀ e ∈ es, EvM Cf.sigOf rd σ e := fun e he ↦ by
  have hs := sigLP_of hok.sig
  have hself : Cf.sigOf Cf.fn.id = Cf.H.sig := CFun.sigOf_self _
  cases e with
  | call f args rets =>
    rcases loopB_callEv hw he with hmem | hmem | hmem | ⟨rfl, -⟩
    · exact callChk_evM (callsBL_chk hok.calls (Or.inl hmem)) (by rw [hok.hcs]; rfl) rd σ
    · exact callChk_evM (callsBL_chk hok.calls (Or.inr (Or.inl hmem))) (by rw [hok.hcs]; rfl) rd σ
    · exact callChk_evM (callsBL_chk hok.calls (Or.inr (Or.inr hmem))) (by rw [hok.hcs]; rfl) rd σ
    · simp only [EvM, hself]
      refine ⟨fun k c hkc ↦ ?_, fun i m him ↦ ?_, fun p hp ↦ ?_⟩
      · rw [hs.hretM] at hkc; cases hkc
      · rw [hs.hpostV] at him; cases him
      · rw [hs.hretEq] at hp; cases hp
  | _ => trivial

theorem loopC_evM_pre {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {σ : Val} (rd : Reader) {pre es : List Ev}
    {vs : List V} (hw : walk σ Cf.fn.body = .ret (pre ++ es) vs) : ∀ e ∈ pre, EvM Cf.sigOf rd σ e :=
  fun e he ↦ loopC_evM hok rd hw e (List.mem_append_left _ he)

/-- **The heap facts of an honest path of a loop helper with calls**, its parameter cells holding its
words and its termination fact holding: every event's needs written before it, its guarantees at
return. -/
theorem loopC_heap {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {σ : Val} {rd : Reader} {es : List Ev}
    {vs : List V} (hw : walk σ Cf.fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) (hR : ResF Cf.H σ) {s : St}
    (hP : ParAt K.F.sig Cf.fn.params.length s (Cf.fn.params.map σ)) (hT : ∀ p ∈ K.F.sig.term, LTF s p.1 p.2) :
    ReadsOkC Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es ∧ PostOkW Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es vs := by
  have hs := sigLP_of hok.sig
  have hself : Cf.sigOf Cf.fn.id = Cf.H.sig := CFun.sigOf_self _
  have hM : ∀ e ∈ es, EvM Cf.sigOf rd σ e := loopC_evM hok rd hw
  exact ⟨(hok.heap.wordC.sound_all hok.pows hself hw hh hM (termAt_entryFP hs hP hT)
      hR (derOk_nil hok.ders rd σ) (gwOk_nil hok.gw rd σ)).1,
    hok.heap.wordC.soundW hok.pows hself hw hh hM (termAt_entryFP hs hP hT) hR (derOk_nil hok.ders rd σ)
      (gwOk_nil hok.gw rd σ) hok.fas⟩

/-- **The token pass's facts of an honest path of a loop helper with calls** (`loopC_heap`). -/
theorem loopC_heapT {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {σ : Val} {rd : Reader} {es : List Ev}
    {vs : List V} (hw : walk σ Cf.fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) (hR : ResF Cf.H σ) {s : St}
    (hP : ParAt K.F.sig Cf.fn.params.length s (Cf.fn.params.map σ)) (hT : ∀ p ∈ K.F.sig.term, LTF s p.1 p.2) :
    ReadsOkC (sigK true Cf.sigOfF) (Cf.hF.atK true) rd σ (Cf.fn.params.map σ) es ∧
      PostOkW (sigK true Cf.sigOfF) (Cf.hF.atK true) rd σ (Cf.fn.params.map σ) es vs := by
  have hs := sigLP_of hok.sig
  have hM : ∀ e ∈ es, EvM Cf.sigOf rd σ e := loopC_evM hok rd hw
  have hE : EntryF Cf.hF (Cf.fn.params.map σ) := fun p hp ↦
    termAt_entryFP hs hP hT p (by simpa [CFun.H, HCert.atK, HSig.view_term] using hp)
  have hgw : Cf.hF.sig.gw = [] := by simpa [CFun.H, HCert.atK, HSig.view_gw] using hok.gw
  have h := hok.heap.tok.sound hok.pows (CFun.sigOfF_self _) hw hh hE hR (gwOk_nil hgw rd σ)
  exact ⟨readsOkC_of_P h.1 fun e he ↦ evM_tok (hM e he), h.2 hM⟩

/-! ## The tail call -/

/-- **An atom's relation at another reader**: one agreeing at its `load`'s cell, no other read, and
with the same `KECCAK` table. -/
theorem atom_holds_swap {rd rd' : Reader} {σ : Val} {a : Atom} (hf : rdFree (.atom a) = true)
    (hl : ∀ d p off, a = .load d p off → rd' (cellAt σ p off) = rd (cellAt σ p off))
    (hT : rd'.rows = rd.rows ∧ rd'.out = rd.out ∧ rd'.free = rd.free) (h : a.Holds rd σ) : a.Holds rd' σ := by
  cases a with
  | keccak msgs tok outs imm flags =>
    obtain ⟨r, rows, out, free⟩ := rd
    obtain ⟨r', rows', out', free'⟩ := rd'
    obtain ⟨h1, h2, h3⟩ := hT
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    exact h
  | load d p off => exact ⟨h.1, (hl d p off rfl).trans h.2⟩
  | rangeCheck => simp [rdFree] at hf
  | touch => simp [rdFree] at hf
  | frameAddr => simp [rdFree] at hf
  | _ => exact h

/-- At a cell of `m` holding no value, `memRd m rd` reads `rd`. -/
theorem memRd_none {m : Mem} (rd : Reader) {x : ℕ} (hx : x < maxCells) (hn : m.get x = none) :
    memRd m rd (g ^ x) = rd (g ^ x) := by
  unfold memRd
  dsimp only
  split
  · rename_i h
    obtain ⟨x', hx', he, hw⟩ := h
    obtain rfl := gpow_inj (lt63_of hx) (lt63_of hx') he
    simp [Mem.written, hn] at hw
  · rfl

/-- **The path's events hold at a reader agreeing with the reference at the cells written, and at those holding a
token, at the tail call.** -/
theorem holds_memRd {Cf : CFun} (hrf : stmtsAll rdFree Cf.fn.body = true)
    {img : MemoryImage κ} {m : Mem} {rd : Reader}
    {σ0 : Val} {pre es evs : List Ev} {cs : List Atom} {c : V} {args : List V}
    (hb : walk σ0 Cf.fn.body = .ret (pre ++ es) []) (hh0 : ∀ e ∈ pre ++ es, e.Holds (rdOf img) σ0)
    (heq : es = evs ++ Ev.inK c :: Ev.call Cf.fn.id args [] :: cs.map Ev.atom)
    (hWc : ∀ x, WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → WrK m x)
    (hTc : ∀ x, TokC Cf.sigOfF Cf.hF (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → TokK m x)
    (hcs : ∀ a ∈ cs, stopL a = false) (hsame : ∀ y, WrK m y → rd y = img.read y)
    (hsameT : ∀ y, TokK m y → rd y = img.read y)
    (hT : rd.rows = (rdOf img).rows ∧ rd.out = (rdOf img).out ∧ rd.free = (rdOf img).free) :
    ∀ e ∈ pre ++ es, e.Holds rd σ0 := by
  have hatoms : ∀ a, Ev.atom a ∈ pre ++ es → Stmt.atom a ∈ stmtsOf Cf.fn.body := fun a ha ↦
    Bridge.walk_atomS Cf.fn.body (by rw [hb]; exact ha)
  intro e he
  have h := hh0 e he
  cases e with
  | atom a =>
    refine atom_holds_swap (List.all_eq_true.mp (stmtsAll_eq _ _ ▸ hrf) _ (hatoms a he)) (fun d p off ha ↦ ?_) hT h
    subst ha
    have hin : Ev.atom (.load d p off) ∈ pre ++ evs := by
      rw [heq, ← List.append_assoc] at he
      rcases List.mem_append.mp he with he | he
      · exact he
      rcases List.mem_cons.mp he with he | he
      · cases he
      rcases List.mem_cons.mp he with he | he
      · cases he
      obtain ⟨a', ha', he⟩ := List.mem_map.mp he
      simp only [Ev.atom.injEq] at he
      subst he
      have := hcs _ ha'
      simp [stopL, isLoad] at this
    cases hk : Cf.H.kindOk (.load d p off)
    · -- a token's `load`: its cell holds a token
      refine hsameT _ (hTc _ (Or.inr ⟨_, hin, ?_, rfl⟩))
      revert hk
      simp only [CFun.H, HCert.kindOk, HCert.atK, kindB, Bool.cond_true, Bool.cond_false]
      cases isTvL Cf.hF.tv d <;> decide
    · exact hsame _ (hWc _ (Or.inr ⟨_, hin, hk, rfl⟩))
  | inK c' => simpa only [Ev.Holds] using h
  | call => trivial
  | skip => trivial

/-- **Written at another reader**: the cells the events write, read through a reader agreeing with `rd'`
at the cells written in `m`, where the pointer runs' cells (preconditions' and callees' guarantees')
are among the signatures' runs. -/
theorem writtenC_swap {sigOf : FnId → HSig} {H : HCert} {rd rd' : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {m : Mem} (hW : ∀ x, WrittenC sigOf H rd' σ ws0 es x → WrK m x)
    (hsame : ∀ y, WrK m y → rd y = rd' y) (hpre : H.sig.preP = []) (hpreIn : ∀ p ∈ H.sig.prePR, p.1 ∈ H.sig.preR)
    (hcalls : ∀ f a r, Ev.call f a r ∈ es → ((sigOf f).postP = [] ∧ (sigOf f).postQ = []) ∧
      ∀ p ∈ (sigOf f).postPR, p.1 ∈ (sigOf f).postR) :
    ∀ x, WrittenC sigOf H rd σ ws0 es x → WrK m x := by
  intro x hx
  rcases hx with (hS | hP) | ⟨e, he, hwe⟩
  · exact hW x (Or.inl (Or.inl hS))
  · rcases hP with ⟨p, hp, -⟩ | ⟨p, hp, a, ha, w, hw, o, ho, hx⟩
    · rw [hpre] at hp; cases hp
    · have hwa : WrK m a := hW a (Or.inl (Or.inl (Or.inr ⟨p.1, hpreIn p hp, ha⟩)))
      rw [hsame a hwa] at hw
      exact hW x (Or.inl (Or.inr (Or.inr ⟨p, hp, a, ha, w, hw, o, ho, hx⟩)))
  · cases e with
    | atom a => exact hW x (Or.inr ⟨.atom a, he, hwe⟩)
    | call f a r =>
      obtain ⟨⟨hPf, hQf⟩, hPRf⟩ := hcalls f a r he
      rcases hwe with hS | hP | ⟨p, hp, -⟩
      · exact hW x (Or.inr ⟨_, he, Or.inl hS⟩)
      · rcases hP with ⟨p, hp, -⟩ | ⟨p, hp, b, hb', w, hw, o, ho, hx⟩
        · rw [hPf] at hp; cases hp
        · have hwa : WrK m b := hW b (Or.inr ⟨_, he, Or.inl (Or.inr ⟨p.1, hPRf p hp, hb'⟩)⟩)
          rw [hsame b hwa] at hw
          exact hW x (Or.inr ⟨_, he, Or.inr (Or.inl (Or.inr ⟨p, hp, b, hb', w, hw, o, ho, hx⟩))⟩)
      · rw [hQf] at hp; cases hp
    | _ => cases hwe

/-- **The entry runs' bound cells hold powers of `g`** in a memory agreeing with the reference, the
entry cells written. -/
theorem expM_of {img : MemoryImage κ} (hκ : κ ≤ 28) {m : Mem} (ha : Agree m (refMem img)) {fp : ℕ}
    (hfp : fp < maxCells) {G : Mode.Sig} (hx : ExpW img (expCells G) fp)
    (hw : ∀ o ∈ G.entry, m.written (fp + o) = true) (ps : List ℕ) : ExpM G ps (stOf m fp) := by
  intro o h1 _ h3 h4
  obtain ⟨e, he, hr⟩ := hx o h1
  obtain ⟨u, hu⟩ := Mem.get_of_written (hw o h3)
  exact ⟨e, he, by rw [show (stOf m fp).mem = m from rfl, show (stOf m fp).fp = fp from rfl, hu,
    rd_getA hκ ha hfp h4 hr hu]⟩

/-- **The next frame's cells a call passes on hold the same powers of `g`.** -/
theorem expM_next {img : MemoryImage κ} (hκ : κ ≤ 28) {m : Mem} (ha : Agree m (refMem img)) {fp fp' : ℕ}
    (hfp' : fp' < maxCells) {G : Mode.Sig} (hx : ExpW img (expCells G) fp)
    (hw' : ∀ o ∈ G.entry, m.written (fp' + o) = true) {ps : List ℕ} (hpass : ∀ o ∈ ps, Rd img fp' o = Rd img fp o) :
    ExpM G ps (stOf m fp') := by
  intro o h1 h2 h3 h4
  obtain ⟨e, he, hr⟩ := hx o h1
  obtain ⟨u, hu⟩ := Mem.get_of_written (hw' o h3)
  exact ⟨e, he, by rw [show (stOf m fp').mem = m from rfl, show (stOf m fp').fp = fp' from rfl, hu,
    rd_getA hκ ha hfp' h4 ((hpass o h2).trans hr) hu]⟩

/-- **This iteration returns what the next one does** (`Back`), the tail call's guarantees the next iteration's.
With no reader on the body but its `load`s' (`rdFree`): the heap facts of its path taken again at the reader of the
later memory (`memRd m' (rdOf img)`), its path's events holding there (each `load`'s cell written or holding a token
at the tail call, so holding no value later but the reference's, `TokFree`),
the pointer cells its writes before the tail call name written at the tail call (so both readers agree on them).
With no pointer run guaranteed: its guarantees are cells and runs, written by its events whatever the reader. -/
theorem back_nextC {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {img : MemoryImage κ} (hκ : κ ≤ 28)
    {s s1 s' : St} (hfp1 : s1.fp = s.fp) (hle : s.mem ≤ s'.mem) (hf' : Fine (refMem img) s')
    (hu' : s'.mem.used ≤ 2 ^ κ) {σ0 : Val} {pre es evs : List Ev} {cs : List Atom} {c : V} {args : List V}
    (hb : walk σ0 Cf.fn.body = .ret (pre ++ es) []) (hh0 : ∀ e ∈ pre ++ es, e.Holds (rdOf img) σ0)
    (hR0 : ResF Cf.H σ0) (heq : es = evs ++ Ev.inK c :: Ev.call Cf.fn.id args [] :: cs.map Ev.atom)
    (hWc : ∀ x, WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → WrK s'.mem x)
    (hTc : ∀ x, TokC Cf.sigOfF Cf.hF (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → TokK s'.mem x)
    (hPN : ParAt K.F.sig Cf.fn.params.length (stOf s'.mem s'.fp) (args.map σ0))
    (hP0 : ParAt K.F.sig Cf.fn.params.length (stOf s.mem s.fp) (Cf.fn.params.map σ0))
    (hT : TermAt s.mem s.fp K.F.sig) (hX : ExpM K.F.sig (expCells K.F.sig) (stOf s'.mem s.fp))
    (hcs : ∀ a ∈ cs, stopL a = false) :
    Mode.BackM s'.mem K.F.sig s1.fp s'.fp := by
  intro m' hm' _ _ hTF hR
  have hs := sigLP_of hok.sig
  have hsigf : Cf.sigOf Cf.fn.id = Cf.H.sig := CFun.sigOf_self _
  have hRdB := rdM_memRd m' (rdOf img)
  have hRimg : RdM (rdOf img) s'.mem := rdM_img hκ rfl hf'.agree hu'
  have hWimg : RdW (rdOf img) s'.mem := rdW_img hκ rfl hf'.agree
  have hsame : ∀ y, WrK s'.mem y → memRd m' (rdOf img) y = img.read y := by
    rintro y ⟨x, rfl, hx, hw⟩
    rw [memRd_le hm' _ hx hw]
    exact (hRimg x hx hw).symm
  have hsameT : ∀ y, TokK s'.mem y → memRd m' (rdOf img) y = img.read y := by
    rintro y ⟨x, rfl, hx, ht⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ht
    rw [memRd_none _ hx (hTF x (by rw [hm'.tok x j hj]; rfl))]
    rfl
  have hPN' : ParAt K.F.sig Cf.fn.params.length (stOf m' s'.fp) (args.map σ0) :=
    hPN.mono (s := stOf s'.mem s'.fp) (s' := stOf m' s'.fp) hm' rfl
  have hnext := postSet_of_retAllP hs hPN' hR hRdB.rdW
  -- the path's events
  have hpQ : Cf.H.sig.postQ = [] := postQ_of_loop hok.heap.wordC hs.term
  have hcalls : ∀ f a r, Ev.call f a r ∈ pre ++ es → ((Cf.sigOf f).postP = [] ∧ (Cf.sigOf f).postQ = []) ∧
      ∀ p ∈ (Cf.sigOf f).postPR, p.1 ∈ (Cf.sigOf f).postR := fun f a r he ↦ by
    have hof : ∀ {f : FnId}, ptrOkG Cf f = true → ((Cf.sigOf f).postP = [] ∧ (Cf.sigOf f).postQ = []) ∧
        ∀ p ∈ (Cf.sigOf f).postPR, p.1 ∈ (Cf.sigOf f).postR := fun h ↦ by
      simp only [ptrOkG, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
      exact ⟨h.1, fun p hp ↦ runIn_mem (h.2 p hp)⟩
    rcases loopB_callEv hb he with hm | hm | hm | ⟨rfl, -⟩
    · exact hof (cptr_of hok.cptr (Or.inl hm))
    · exact hof (cptr_of hok.cptr (Or.inr (Or.inl hm)))
    · exact hof (cptr_of hok.cptr (Or.inr (Or.inr hm)))
    · rw [hsigf]
      exact ⟨⟨hs.hpostP, hpQ⟩, hs.inPost⟩
  have hP1 : ParAt K.F.sig Cf.fn.params.length (stOf m' s1.fp) (Cf.fn.params.map σ0) :=
    hP0.mono (s := stOf s.mem s.fp) (s' := stOf m' s1.fp) (Mem.le_trans hle hm') hfp1
  have hT1 : ∀ p ∈ K.F.sig.term, LTF (stOf m' s1.fp) p.1 p.2 := fun p hp ↦ by
    rw [hfp1]; exact Mode.LTF.mem (Mem.le_trans hle hm') (hT p hp)
  have hX1 : ExpM K.F.sig (expCells K.F.sig) (stOf m' s1.fp) := by
    rw [hfp1]; exact hX.mono (s := stOf s'.mem s.fp) (s' := stOf m' s.fp) hm' rfl
  rcases Bool.or_eq_true_iff.mp (Bool.or_comm _ _ ▸ hok.rdFree) with hrf | hnp
  · -- no reader on the path but its `load`s': its heap facts at the later memory's reader
    have hposts :=
      (loopC_heap hok hb (holds_memRd hrf hb hh0 heq hWc hTc hcs hsame hsameT ⟨rfl, rfl, rfl⟩) hR0 hP0 hT).2
    simp only [PostOkW, List.map_nil, List.append_nil] at hposts
    have hWB := writtenC_swap (es := pre ++ evs) hWc hsame hs.hpreP hs.inPre fun f a r he ↦
      hcalls f a r (by rw [heq, ← List.append_assoc]; exact List.mem_append_left _ he)
    have hWall : ∀ x, WrittenC Cf.sigOf Cf.H (memRd m' (rdOf img)) σ0 (Cf.fn.params.map σ0) (pre ++ es) x →
        WrK m' x := by
      intro x hx
      rw [heq, ← List.append_assoc] at hx
      rcases writtenC_append hx with h | ⟨e, he, hwe⟩
      · exact (hWB x h).mono hm'
      · rcases List.mem_cons.mp he with rfl | he
        · cases hwe
        rcases List.mem_cons.mp he with rfl | he
        · simp only [EvW, List.append_nil] at hwe
          rw [hsigf] at hwe
          exact hnext x hwe
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
          exact absurd hwe.2 (no_writes_of_stopL (hcs a ha))
    exact retAll_of_wrkP hs hP1 hT1 hX1 (fun c hc ↦ hWall _ (hposts.1.1 c hc))
      (fun r hr x hx ↦ hWall x (hposts.1.2 r hr x hx)) (rdM_memRd m' (rdOf img)) fun x hx ↦ hWall x (hposts.2.1 x hx)
  · -- no pointer run guaranteed: the guarantees are the events' writes whatever the reader, the tail call's
    -- the next iteration's cells and runs
    have hqPR : Cf.H.sig.postPR = [] := List.isEmpty_iff.mp hnp
    have hposts := (loopC_heap hok hb hh0 hR0 hP0 hT).2
    simp only [PostOkW, List.map_nil, List.append_nil] at hposts
    have hWall : ∀ x, WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ es) x → WrK m' x := by
      intro x hx
      rw [heq, ← List.append_assoc] at hx
      rcases writtenC_append hx with h | ⟨e, he, hwe⟩
      · exact (hWc x h).mono hm'
      · rcases List.mem_cons.mp he with rfl | he
        · cases hwe
        rcases List.mem_cons.mp he with rfl | he
        · simp only [EvW, List.append_nil] at hwe
          rw [hsigf] at hwe
          rcases hwe with h | (⟨p, hp, -⟩ | ⟨p, hp, -⟩) | ⟨p, hp, -⟩
          · exact hnext x (Or.inl h)
          · rw [hs.hpostP] at hp; cases hp
          · rw [hqPR] at hp; cases hp
          · rw [hpQ] at hp; cases hp
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
          exact absurd hwe.2 (no_writes_of_stopL (hcs a ha))
    exact retAll_of_wrkP hs hP1 hT1 hX1 (fun c hc ↦ hWall _ (hposts.1.1 c hc))
      (fun r hr x hx ↦ hWall x (hposts.1.2 r hr x hx)) (rdM_memRd m' (rdOf img)) fun x hx ↦ by
        rcases hx with ⟨p, hp, -⟩ | ⟨p, hp, -⟩
        · rw [hs.hpostP] at hp; cases hp
        · rw [hqPR] at hp; cases hp

theorem slotW_app_ge {l l' G : List E} (hl : l.length = l'.length) {b : ℕ} (hb : l.length ≤ b) :
    slotW (l ++ G) b = slotW (l' ++ G) b := by
  simp only [slotW, List.getD_eq_getElem?_getD, List.getElem?_append_right hb,
    List.getElem?_append_right (hl ▸ hb), hl]

theorem parAt_app {G : Mode.Sig} {np : ℕ} {s : St} {ws gs : List E} (h : ParAt G np s ws) (hl : ws.length = np) :
    ParAt G np s (ws ++ gs) := fun o ho ↦ by
  rw [h o ho, slotW_lt (by have := (parCell_spec ho).2.1; omega)]

theorem loopC_params {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) :
    Cf.fn.params = (List.range Cf.fn.params.length).map V.n :=
  hok.heap.wordC.params

/-- **The caller's linked cells at the next iteration**: its header names the same caller's frame, each linked slot
the same word. -/
theorem glF_next {img : MemoryImage κ} {gl : List (ℕ × ℕ × ℕ)} {fp fp' : ℕ} (h1 : Rd img fp' 1 = Rd img fp 1)
    {ws ws' : List E} (hs : ∀ d b k, (d, b, k) ∈ gl → slotW ws' b = slotW ws b) (h : GlF img gl fp ws) :
    GlF img gl fp' ws' := fun d b k hm ↦ by
  obtain ⟨a, ha1, had, hL⟩ := h d b k hm
  refine ⟨a, h1.trans ha1, had, ?_⟩
  rwa [hs d b k hm]

/-- **The tail call's ghost words are the own ghosts'** (`tailG`), as many as the function has. -/
theorem gargsW_tail {Cf : CFun} (hg : tailG Cf = true) {σ : Val} {args : List V}
    (hn : (gargsOf Cf.H.gargs Cf.fn.id args).length = Cf.H.sig.ghosts) :
    gargsW Cf.H σ Cf.fn.id args = ownG Cf.H.sig σ := by
  have hms : gargsOf Cf.H.gargs Cf.fn.id args = ghostMs Cf.H.sig.ghosts := by
    unfold gargsOf at hn ⊢
    split
    · rename_i p hp
      have hpm := List.mem_of_find?_eq_some hp
      have hpn := List.find?_some hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpn
      have := List.all_eq_true.mp hg p hpm
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at this
      exact this.resolve_left (fun h ↦ h hpn.1)
    · rename_i hp
      rw [hp] at hn
      simp only [List.length_nil] at hn
      simp [ghostMs, ← hn]
  unfold gargsW ownG
  rw [hms]
  simp [ghostMs, valW_baseC, vw]

/-- **A loop's tail call taken**, into frame `s.fp + S` of the honest tree, for a loop helper with
calls, pointer runs included. -/
theorem tail_nextC {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {img : MemoryImage κ} (hκ : κ ≤ 28)
    {s s1 s' : St} (hfp0 : s.fp < maxCells) (hfp1 : s1.fp = s.fp) (hle1 : s.mem ≤ s1.mem)
    (hf' : Fine (refMem img) s') (hle' : s1.mem ≤ s'.mem) (hu' : s'.mem.used ≤ 2 ^ κ) {S : ℕ}
    (hfpS : s'.fp = s.fp + S) (hS : S < 2 ^ 30)
    (hpc' : s'.pc = K.F.entry) (hentry : EntryFr img Cf.frame.sig Cf.frame.tsig s') (hr0 : Rd img s'.fp 0 = Rd img s1.fp 0)
    (hr1 : Rd img s'.fp 1 = Rd img s1.fp 1) (hTE : TermEntry K s') (hjt : RW s' (Mode.jtRng K.E))
    (hwE : ∀ o ∈ K.F.sig.entry, s.mem.written (s.fp + o) = true)
    (hso : ∀ o, K.F.sig.self = some o → o < 2 ^ 28)
    (hent0 : 0 ∈ Cf.frame.sig.entry) (hent1 : 1 ∈ Cf.frame.sig.entry)
    {σ0 : Val} {pre es evs : List Ev} {cs : List Atom} {c : V} {args : List V}
    (hb : walk σ0 Cf.fn.body = .ret (pre ++ es) []) (hh0 : ∀ e ∈ pre ++ es, e.Holds (rdOf img) σ0)
    (hR0 : ResF Cf.H σ0) (hgl0 : GlF img Cf.gl s.fp (Cf.fn.params.map σ0 ++ ownG Cf.H.sig σ0))
    (heq : es = evs ++ Ev.inK c :: Ev.call Cf.fn.id args [] :: cs.map Ev.atom)
    (hrw0 : ReadsOkC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ es))
    (hWc : ∀ x, WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → WrK s'.mem x)
    (hTc : ∀ x, TokC Cf.sigOfF Cf.hF (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → TokK s'.mem x)
    (hnargs : ∀ k (hk : k < args.length), Rd img (s.fp + S) (2 + k) = some (σ0 args[k]))
    (hargs : args.length = Cf.fn.params.length)
    (hP0 : ParAt K.F.sig Cf.fn.params.length (stOf s.mem s.fp) (Cf.fn.params.map σ0))
    (hT : TermAt s.mem s.fp K.F.sig) (hX : ExpM K.F.sig (expCells K.F.sig) (stOf s'.mem s.fp))
    (hXN : ExpM K.F.sig (tailPass Cf.fn.body) (stOf s'.mem s'.fp)) (hcs : ∀ a ∈ cs, stopL a = false)
    (hpass : ∀ b, 2 + b ∈ tailPass Cf.fn.body → args[b]? = some (V.n b)) :
    s'.pc = K.F.entry ∧ (∀ o ∈ K.F.sig.entry, s'.mem.written (s'.fp + o) = true) ∧
      (∀ o < 2, ∃ u, s'.mem.get (s1.fp + o) = some u ∧ s'.mem.get (s'.fp + o) = some u) ∧
      Mode.BackM s'.mem K.F.sig s1.fp s'.fp ∧ Mode.Holds s' (entryAbs K.E K.F.sig) := by
  have hs := sigLP_of hok.sig
  have hle : s.mem ≤ s'.mem := Mem.le_trans hle1 hle'
  have hwN : ∀ o ∈ K.F.sig.entry, s'.mem.written (s'.fp + o) = true := fun o ho ↦ hentry.w o (hok.fsig ▸ ho)
  have hTN : ∀ p ∈ K.F.sig.term, LTF (stOf s'.mem s'.fp) p.1 p.2 :=
    hTE K.F.sig (by rw [hpc']; exact hok.sigE) hwN
  have hPN : ParAt K.F.sig Cf.fn.params.length (stOf s'.mem s'.fp) (args.map σ0) :=
    parAt_of hκ hf'.agree hf'.fp hwN fun b hb' ↦ by
      have hba : b < args.length := by rw [hargs]; exact hb'
      rw [hfpS, slotW_get (by simpa using hba)]
      simpa using hnargs b hba
  have hsigf : Cf.sigOf Cf.fn.id = Cf.H.sig := CFun.sigOf_self _
  have hb0 : s.fp < 2 ^ 28 := by unfold maxCells at hfp0; omega
  refine ⟨hpc', hwN, fun o ho ↦ ?_, back_nextC hok hκ hfp1 hle hf' hu' hb hh0 hR0 heq hWc hTc hPN hP0 hT hX hcs, ?_⟩
  · -- the header copied
    have hwo : ∀ o ∈ K.F.sig.entry, s'.mem.written (s1.fp + o) = true := fun o ho ↦ by
      rw [hfp1]; exact written_mono hle (hwE o ho)
    interval_cases o
    · exact hdr_copy hκ hf'.agree hr0 (hwo 0 (hok.fsig ▸ hent0)) (hwN 0 (hok.fsig ▸ hent0)) (by omega)
        (by rw [hfpS]; omega)
    · exact hdr_copy hκ hf'.agree hr1 (hwo 1 (hok.fsig ▸ hent1)) (hwN 1 (hok.fsig ▸ hent1)) (by omega)
        (by rw [hfpS]; omega)
  · -- the next iteration's entry facts: the tail call's preconditions
    have hreq := hrw0 (pre ++ evs ++ [Ev.inK c]) (.call Cf.fn.id args []) (cs.map Ev.atom)
      (by rw [heq]; simp)
    have hreq := callReq_pre hok.ders hreq
    have hreqS := hreq.2.1
    have hreqP := hreq.2.2
    have hga : gargsW Cf.H σ0 Cf.fn.id args = ownG Cf.H.sig σ0 :=
      gargsW_tail hok.gtail (by rw [hreq.1, hsigf])
    rw [hsigf, hga] at hreqS hreqP
    have hw1 : s'.mem.written (s'.fp + 1) = true := hwN 1 (hok.fsig ▸ hent1)
    have hpN := loopC_params hok
    -- a linked slot: a ghost's, copied, or a parameter's the tail call passes on
    have hsl : ∀ d b k, (d, b, k) ∈ Cf.gl →
        slotW (args.map σ0 ++ ownG Cf.H.sig σ0) b = slotW (Cf.fn.params.map σ0 ++ ownG Cf.H.sig σ0) b := by
      intro d b k hm
      rcases hs.pass _ hm with hb | hb
      · exact slotW_app_ge (by simp [hargs]) (by simpa [hargs] using hb)
      · exact slotW_pass hpN (hpass b hb) hargs
    have hLN : LinkM (stOf s'.mem s'.fp) Cf.gl (args.map σ0 ++ ownG Cf.H.sig σ0) :=
      linkM_of hκ hf'.agree hf'.fp hw1 (glF_next (by rw [hr1, hfp1]) hsl hgl0)
    -- a linked upper bound's exponent, by its residual
    have hE : ∀ r ∈ K.F.sig.preR, ∀ q, rngH Cf.gl r = some q →
        ∃ y, rep ((idxC q.hi).valW (slotW (args.map σ0 ++ ownG Cf.H.sig σ0))) = some y := by
      intro r hr q hq
      obtain ⟨d0, b0, lo0, hi, -, -, hhi, -, -, -, hqe⟩ := rngH_spec hq
      have hqh : q.hi = hi := by rw [hqe]
      rw [hqh]
      rcases hiH_spec hhi with ⟨n, -, rfl, hn⟩ | ⟨d', b', k', -, -, hl', hvw, hvals⟩
      · exact ⟨n, by rw [idxC]; exact rep_const (by rw [capE_eq]; exact hn)⟩
      · have hsh := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok.shape).1).2
        rw [hok.fsig] at hsh
        rcases hiRes_spec hsh hr hq (fun n hn ↦ by
          rw [hqh] at hn; rw [hn] at hvals; simp [CIdx.vals] at hvals) with ⟨hlt, a, ha⟩ | ⟨b, hb, hnb, hbg, a, ha⟩
        · rw [hqh] at hlt ha
          have hb' : b' < Cf.fn.params.length := hlt b' (by rw [hvals]; exact List.mem_singleton_self _)
          obtain ⟨ya, yb, -, hyb, -⟩ := hR0 _ ha
          refine ⟨yb, ?_⟩
          rw [hvw] at hyb
          rw [hvw, hsl _ _ _ (lookup_memL hl'), slotW_lt (by simpa using hb'), slotW_params' hpN hb']
          exact hyb
        · -- a ghost slot's word, its value `GB + b - np`'s
          obtain ⟨ya, yb, -, hyb, -⟩ := hR0 _ ha
          refine ⟨yb, ?_⟩
          rw [hqh] at hb
          rw [hb]
          have hl : (args.map σ0).length = Cf.fn.params.length := by simp [hargs]
          have hg : slotW (args.map σ0 ++ ownG Cf.H.sig σ0) b = vw σ0 (GB + (b - Cf.fn.params.length)) := by
            unfold slotW
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
            simp only [ownG, List.getElem?_map, List.getElem?_range (show b - Cf.fn.params.length < Cf.H.sig.ghosts
              by omega), Option.map_some, Option.getD_some]
          simp only [idxC, valW_baseC] at hyb ⊢
          rw [hg]
          exact hyb
    -- an entry run's bound with an offset: its parameter passed on, its exponent bounded by a residual
    have hO : ∀ i ∈ preBs K.F.sig, idxOff0 i = false →
        IdxTEx K.F.sig Cf.fn.params.length (args.map σ0 ++ ownG Cf.H.sig σ0) i := by
      intro i hi h0 t ht
      rcases idxT_spec ht with ⟨n, rfl, -, -⟩ | ⟨o, c, rfl, rfl, ho, -⟩
      · cases h0
      · have hc : c ≠ 0 := by
          rintro rfl
          cases h0
        have hoff := ((Bool.and_eq_true _ _).mp hok.shape).2
        rw [hok.fsig] at hoff
        obtain ⟨hps, m, hm, hmc⟩ := offRes_spec hoff hi hc
        obtain ⟨h2, hnp, -, -⟩ := parCell_spec ho
        obtain ⟨ya, yb, hya, hyb, hlt⟩ := hR0 _ hm
        rw [idxC, valW_const] at hyb
        obtain ⟨hyb1, hyb2⟩ := rep_spec hyb
        rw [capE_eq] at hyb1
        have hmb : m = yb := gpow_inj_lt (by omega) (by omega) hyb2
        subst hmb
        rw [idxC, valW_baseC] at hya
        obtain ⟨-, hσa⟩ := rep_spec hya
        refine idxEx_idxO (e := ya) (by omega) ?_
        rw [slotW_pass hpN (hpass (o - 2) (by rwa [show 2 + (o - 2) = o by omega])) hargs,
          slotW_lt (by simpa using hnp), slotW_params' hpN hnp]
        exact hσa
    obtain ⟨hpreN, hpreRN, hprePN⟩ := entry_of_preP hs (parAt_app hPN (by simp [hargs])) hLN hTN hXN
      (W := WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs ++ [Ev.inK c]))
      (fun x hx ↦ hWc x (writtenC_noAtom (fun a h ↦ by cases h) (fun f a r h ↦ by cases h) hx)) hreqS hreqP
      (rdM_img hκ rfl hf'.agree hu') hE hO
    refine holds_entryP hwN
      (fun m hm' ↦ Mode.HW.mono (s := stOf s'.mem s'.fp) (s' := s') (Mem.le_refl _) rfl (hpreN m hm'))
      hjt (fun r hr ↦ Mode.RW.mono (s := stOf s'.mem s'.fp) (s' := s') (Mem.le_refl _) rfl (hpreRN r hr))
      (fun q hq ↦ Mode.PW.mono (s := stOf s'.mem s'.fp) (s' := s') (Mem.le_refl _) rfl (hprePN q hq))
      (fun p hp ↦ Mode.LTF.mono (s := stOf s'.mem s'.fp) (s' := s') (Mem.le_refl _) rfl (hTN p hp))
      (fun o ho ↦ ?_)
    obtain ⟨hwo, hro⟩ := hentry.self o (hok.fsig ▸ ho)
    obtain ⟨u, hu⟩ := Mem.get_of_written hwo
    exact ⟨hwo, by rw [hu, rd_get hκ hf' (hso o ho) hro hu]⟩

/-! ## A call -/

/-- **What a call's `JUMP` gives of its callee `f`**, entered at pc `t` from the site `st`: the pc after the jump, an
entry outside the function with a mode signature there, which holds of the callee's heap signature: a call's by
`fitBLC`, a dispatch callee's by the function route's `fitB` at its pointer bases (the frame walk's `dspPc`). -/
def CallJ (Cf : CFun) (pc : ℕ) (f : FnId) (st : B2C.Site) (t : ℕ) : Prop :=
  pc = t ∧ ¬ (Cf.frame.entry ≤ t ∧ t < Cf.frame.entry + Cf.frame.len) ∧ t < 2 ^ 30 ∧
    callTokC Cf t f st.args.length st.rets.length = true ∧ ∃ G, Cf.frame.sigs.get t = some G ∧ st.r < 2 ^ 30 ∧
      (fitBLC Cf G f st.args.length st.rets.length = true ∨
        (fitB G (Cf.sigOf f) st.args.length st.rets.length = true ∧ hpArgOk Cf G f = true))

/-- **A call's `JUMP` taken** in a loop helper with calls: `frameSpec_core`'s call case, a dispatch's included. -/
theorem call_stepC {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {C : Ctx} (hK : CodeOk C K)
    {img : MemoryImage κ} (hκ : κ ≤ 28) {Y : St → Prop} (hU : UsedNext C img Y)
    {s s1 s' : St} {i : ℕ} (hi : i < K.code.length) (hpc : s.pc = K.F.entry + i) (hYs : Y s)
    (hs : Fine (refMem img) s) (hat : CoreIn img Cf K.code i s.mem s.fp)
    (hxw : ExpW img Cf.xc s.fp) {σ0 : Val} (hσ0 : HonF img Cf s.fp σ0)
    (hT : TermAt s.mem s.fp K.F.sig) (hjtR : ∀ s', s.mem ≤ s'.mem → RW s' (Mode.jtRng K.E))
    (e1 : (Mode.hintsAt Cf.frame.hints (Cf.frame.entry + i)).foldlM (Prover.Exec.runHint C) s = .ok s1)
    (he1 : ((C.hints[s.pc]?).getD []).foldlM (Prover.Exec.runHint C) s = .ok s1)
    (hm : Moves (refMem img) s s1) (e' : runOp C s1 (opOfOff K.code[i]) = .ok s') (hf' : Fine (refMem img) s')
    (hle' : s1.mem ≤ s'.mem) (hjo : JumpOut img Cf.frame K.code (∃ c, K.code[i]? = some (.jump c 0 1)) s1 s')
    {oc od of : ℕ} (hci : K.code[i]? = some (.jump oc od of)) (h0 : s1.mem.get (s1.fp + od) = some (ofK (g ^ s'.pc)))
    (h1 : s1.mem.get (s1.fp + of) = some (ofK (g ^ s'.fp))) (hpcs : s'.pc < C.ops.size)
    (hsz : C.ops.size ≤ 2 ^ 30) (hcj : callJ Cf (.jump oc od of) = true) (hz : Cf.X.zeroAt oc = false)
    (hsfc : Cf.X.selfAt of = false) (hcn : ∃ v, s1.mem.get (s1.fp + oc) = some v ∧ v ≠ 0) {Ct : Mode.Cts}
    (hCt : CtOk img Ct K Cf) :
    Out Ct K (CoreAt img Cf K.code) i s1 s' := by
  obtain ⟨-, hentw, hheap⟩ := hat
  obtain ⟨hsf', hr01, hcall, hdn, hkind⟩ := callJ_spec hcj hz hsfc
  have hsh := LoopShape0.of_ok ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok.shape).1).1
  have hend := hsh.len
  obtain ⟨henv, harm, hacc⟩ := hok.frame
  have hpar := hok.heap.wordC.params
  set np := Cf.fn.params.length with hnp
  have hws0 : ∀ {fp : ℕ} {σ : Val}, HonF img Cf fp σ →
      ∀ b < np, Rd img fp (2 + b) = some (slotW (Cf.fn.params.map σ) b) := by
    intro fp σ hσ b hb
    rw [slotW_params' hpar hb]
    exact hσ.par b hb
  have hwE : ∀ o ∈ K.F.sig.entry, s.mem.written (s.fp + o) = true := fun o ho ↦ hentw o (hok.fsig ▸ ho)
  have hPs : ∀ {σ : Val}, HonF img Cf s.fp σ → ParAt K.F.sig np (stOf s.mem s.fp) (Cf.fn.params.map σ) :=
    fun hσ ↦ parAt_of hκ hs.agree hs.fp hwE (hws0 hσ)
  have hrwOf : ∀ σ pre es vs rd, HonF img Cf s.fp σ → walk σ Cf.fn.body = .ret (pre ++ es) vs →
      (∀ e ∈ pre ++ es, e.Holds rd σ) → ReadsAt Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre es :=
    fun σ pre es vs rd hσ hb hh0 ↦ readsAt_of_C (loopC_heap hok hb hh0 (hσ.res hxw) (hPs hσ) hT).1
  have hrwOfT : ∀ σ pre es vs rd, HonF img Cf s.fp σ → walk σ Cf.fn.body = .ret (pre ++ es) vs →
      (∀ e ∈ pre ++ es, e.Holds rd σ) →
      ReadsAt (sigK true Cf.sigOfF) (Cf.hF.atK true) rd σ (Cf.fn.params.map σ) pre es :=
    fun σ pre es vs rd hσ hb hh0 ↦ readsAt_of_C (loopC_heapT hok hb hh0 (hσ.res hxw) (hPs hσ) hT).1
  have hhd : ∀ j, (Cf.d.2.2.lookup (Cf.X.entry + j)).getD [] = Mode.hintsAt Cf.frame.hints (Cf.frame.entry + j) :=
    fun j ↦ by rw [lookupD_hintsAt, hok.dhints, hok.xentry, hok.fentry]
  have hlen : Cf.frame.len = K.code.length := hok.flen
  have hcode : K.code[i] = .jump oc od of := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hci)
  have hsm := hok.small i hi
  rw [hcode] at hsm
  obtain ⟨soc, sod, sof⟩ := hsm
  have hfw : fwdJ Cf.X i oc od of = false := by simp [fwdJ, hsf']
  obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, hh0, -, hW, hSm, hTo⟩ := hheap σ0 hσ0
  -- a callee entered through a pc cell: at that pc, checked by `jumpCallOkL`
  have hJof : ∀ {f : FnId} {st : B2C.Site} {t : ℕ}, Cf.X.pcAt od = some t → Cf.X.entOk t f = true →
      getF Cf.X.sites of = some st → CallJ Cf s'.pc f st t := by
    intro f st t hpt hentF hst
    obtain ⟨hout, ht30, -, G, st', hG, hst', hr30, hfitC, htcC⟩ := jumpCallOkL_spec hcall hpt (entOk_spec hentF)
    rw [hst, Option.some.injEq] at hst'
    subst hst'
    have := rd_get hκ hm.fine sod (by rw [hm.fp]; exact hσ0.jc.pcw od t hpt) h0
    exact ⟨gpow_inj (by omega) (by omega) (pow_of_ofK this), hout, ht30, htcC, G, hG, hr30, Or.inl hfitC⟩
  -- the call's pairing: a `call` on a nonzero constant, a dispatch, or a conditional call (`callIfJ`), entered;
  -- its callee the same for every honest valuation of the frame
  obtain ⟨f, args, rets, st, t, o, pos', hcS, hsite, hJ, hentF, hfo, hat', as, hpairs, hkC⟩ :
      ∃ f args rets st t o pos', CallSt Cf.fn.body Cf.fn.id f args rets ∧ Cf.X.siteAt of args rets = some st ∧
        CallJ Cf s'.pc f st t ∧ Cf.X.entOk t f = true ∧ Cf.X.fwdOff i st.r = some o ∧
        Cf.posAt K.code o = some pos' ∧ ∃ as : List Atom,
        List.Forall₂ (Pairs Cf.X) (as.filter flowAtom)
          (((Cf.d.2.2.lookup (Cf.X.entry + i)).getD []).filter isaFlowHint) ∧
        ∀ {σ : Val} {pre es : List Ev} {vs : List V} {rd : Reader}, HonF img Cf s.fp σ →
          walk σ Cf.fn.body = .ret (pre ++ es) vs → walk σ pos = .ret es vs →
          ReadsAt Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre es →
          ∃ (evs : List Ev) (cs : List Atom) (es' : List Ev),
            es = evs ++ Ev.call f args rets :: (cs.map Ev.atom ++ es') ∧ walk σ pos' = .ret es' vs ∧
            (∀ a ∈ cs, stopL a = false) ∧ (∀ a ∈ as, Ev.atom a ∈ evs) ∧
            (∀ e ∈ evs, Quiet e) ∧ (∀ x, WrittenC Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) (pre ++ evs) x →
              WrittenC Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre x ∨
              ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∧
            TokQuiet Cf.H rd σ (Cf.fn.params.map σ) pre es evs := by
    rcases hkind with hnz | ⟨hnx, hcj'⟩
    · cases hpcod : Cf.X.pcAt od with
      | some t0 =>
        have hd : ∀ args rets s, Cf.X.siteAt of args rets = some s → s.tgt ≠ od := fun _ _ s hs he ↦ by
          simp [dspNo, (siteAt_spec hs).1, he, hpcod] at hdn
        obtain ⟨f, args, rets, st, t, o, pos', hcS, hsite, hpt, hentF, hfo, hat', as, hpairs, hkC⟩ :=
          pair_callLC hok.spec hpos hci hz hnz hfw hr01 hsh.main hsf' hsh.cif hd
        exact ⟨f, args, rets, st, t, o, pos', Or.inl hcS, hsite, hJof hpt hentF (siteAt_spec hsite).1, hentF, hfo,
          hat', as, hpairs, fun _ _ hwp' hrw ↦ hkC hwp' hrw⟩
      | none =>
        -- a dispatch: the callee its target cell names, by `HonF.tgt` the same for every honest valuation
        obtain ⟨x, fs, args, rets, st, o, pos', hmem, hsite, htg, hfo, hat', as, hpairs, hkD⟩ :=
          pair_dispatch hok.spec hpos hci hz hfw hr01 hsf' hpcod
        have hd0 : od ≠ 0 := fun e ↦ by
          simp [dspNo, (siteAt_spec hsite).1, htg, e] at hdn
        have hds := dspSite_of hpcod hsite htg hd0
        have htgt := hok.tgt
        rw [tgtOk, Exec.listSeq_eq] at htgt
        obtain ⟨kk, hkk⟩ : ∃ kk, Cf.frame.tgt.get (0 + i) = some kk := by
          cases hk : Cf.frame.tgt.get (0 + i) with
          | none => rw [tgtGo_none htgt hci hk] at hds; cases hds
          | some kk => exact ⟨kk, rfl⟩
        obtain ⟨-, hdj⟩ : dspSite Cf.X od of = true ∧ dspJ Cf kk od of = true := by
          rcases tgtGo_at htgt hci hkk with h | ⟨h, -⟩
          · exact h
          · rw [hds] at h; cases h
        obtain ⟨pcs, -, -, -, -, hr30, -, hpcsD, hfs⟩ := dsp_at (dspB_of_callsBL hok.calls) hdj hmem hsite
        -- the callee a path's dispatch calls: entered at the entry its target cell holds
        have hpick : ∀ {σ : Val} {pre es : List Ev} {vs : List V} {f : FnId} {evs es' : List Ev},
            HonF img Cf s.fp σ → walk σ Cf.fn.body = .ret (pre ++ es) vs →
            es = evs ++ Ev.call f args rets :: es' → f ∈ fs → ∃ t ∈ pcs, Cf.X.entOk t f = true ∧
              Rd img s.fp od = some (ofK (g ^ t)) := by
          intro σ pre es vs f evs es' hσ hb' hes hf
          obtain ⟨t, ht, hte⟩ := hfs f hf
          refine ⟨t, ht, hte, ?_⟩
          rw [← htg]
          exact honF_dsp hσ (pre := pre ++ evs) (by rw [hb', hes, List.append_assoc]) hsite (by omega) hte
        obtain ⟨f0, hf0, evs0, cs0, es0, hes0, -⟩ := hkD hwp (hrwOf σ0 pre es vs rd hσ0 hb hh0)
        obtain ⟨t, ht, hte, hrdt⟩ := hpick hσ0 hb hes0 hf0
        have hpt := hpcsD t ht
        simp only [dspPc, Exec.natSeq_eq] at hpt
        split at hpt
        swap
        · cases hpt
        rename_i f1 hf1
        have hf10 : f1 = f0 := by
          have := entOk_spec hte
          rw [hf1, Option.some.injEq] at this
          exact this
        subst hf10
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpt
        obtain ⟨⟨hout, ht30⟩, hpt⟩ := hpt
        split at hpt
        swap
        · cases hpt
        rename_i G hG
        simp only [callOkC, hok.hcs, List.lookup_nil, Bool.and_eq_true] at hpt
        refine ⟨f1, args, rets, st, t, o, pos', Or.inr (Or.inr ⟨x, fs, hmem, hf0⟩), hsite,
          ⟨?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2] at hout, ht30, hpt.2, G, hG, hr30, Or.inr hpt.1⟩, hte, hfo, hat', as,
          hpairs, ?_⟩
        · have := rd_get hκ hm.fine sod (by rw [hm.fp]; exact hrdt) h0
          exact gpow_inj (by omega) (by omega) (pow_of_ofK this)
        · intro σ pre es vs rd hσ hb' hwp' hrw
          obtain ⟨f', hf', evs, cs, es', hes, hrest⟩ := hkD hwp' hrw
          obtain ⟨t', ht', hte', hrdt'⟩ := hpick hσ hb' hes hf'
          have htt : t' = t := by
            rw [hrdt, Option.some.injEq] at hrdt'
            have h30 : t' < 2 ^ 30 := by
              have hp' := hpcsD t' ht'
              simp only [dspPc, Exec.natSeq_eq] at hp'
              split at hp'
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
                exact hp'.1.2
              · cases hp'
            exact gpow_inj (by omega) (by omega) (pow_of_ofK hrdt'.symm)
          subst htt
          have hff : f' = f1 := by
            have := entOk_spec hte'
            rw [hf1, Option.some.injEq] at this
            exact this.symm
          subst hff
          exact ⟨evs, cs, es', hes, hrest⟩
    -- a conditional call: its target another function's entry
    obtain ⟨t0, ht0, hf0⟩ : ∃ t0, Cf.X.pcAt od = some t0 ∧ getF Cf.X.ents t0 ≠ some Cf.fn.id := by
      unfold callIfJ at hcj'
      split at hcj'
      · rename_i t0 ht0
        refine ⟨t0, ht0, fun he ↦ ?_⟩
        rw [he] at hcj'
        simp at hcj'
      · cases hcj'
    have hd : ∀ s, getF Cf.X.sites of = some s → s.tgt ≠ od := fun s hs he ↦ by
      simp [dspNo, hs, he, ht0] at hdn
    obtain ⟨f, args, rets, st, t, o, pos', hsite, hpt, hentF, hfo, hat', as, hpairs, hkA⟩ :=
      pair_callAny hok.spec hpos hci hz hfw hr01 hsf' (fun _ _ _ _ ↦ hnx) hd
    have hfn : f ≠ Cf.fn.id := fun h ↦ by
      rw [ht0, Option.some.injEq] at hpt
      subst hpt
      exact hf0 (h ▸ entOk_spec hentF)
    rcases hkA with ⟨hcS, hkA⟩ | ⟨c, hcS, hloc, rfl, hkA⟩
    · exact ⟨f, args, rets, st, t, o, pos', Or.inl hcS, hsite, hJof hpt hentF (siteAt_spec hsite).1, hentF, hfo,
        hat', as, hpairs, fun _ _ hwp' hrw ↦ hkA hwp' hrw⟩
    refine ⟨f, args, [], st, t, o, pos', Or.inr (Or.inl ⟨rfl, ⟨c, hcS⟩, hfn⟩), hsite,
      hJof hpt hentF (siteAt_spec hsite).1, hentF, hfo, hat', as, hpairs,
      fun {σ pre es vs rd} hσ hb' hwp' hrw ↦ ?_⟩
    obtain ⟨evs, cs, es', rfl, hwp2, hcs, hasin, hevM, hW', hTq⟩ := hkA hwp' hrw
    obtain ⟨v, hv, hv0⟩ := hcn
    have hcond := hσ.jc.cond _ _ hb' c (by simp)
    rw [hloc] at hcond
    have hσc : σ c ≠ 0 := fun h0 ↦ hv0 (by rw [rd_get hκ hm.fine soc (by rw [hm.fp]; exact hcond) hv, h0])
    refine ⟨evs ++ [Ev.inK c], cs, es', by simp [hσc], hwp2, hcs, fun a ha ↦ by simp [hasin a ha],
      quiet_app hevM (quiet_inK_cons quiet_nil), fun x hx ↦ ?_, fun sigOf' H' htok hrT hrw' x hx ↦ ?_⟩
    · rcases hW' x (writtenC_noAtom (e := Ev.inK c) (pre := pre ++ evs) (fun a h ↦ by cases h)
          (fun f a r h ↦ by cases h) (by simpa [List.append_assoc] using hx)) with h | ⟨a, ha, hfa, hma, hwa⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, hfa, by simp [hma], hwa⟩
    · exact hTq sigOf' H' htok hrT hrw' x (writtenC_noAtom (e := Ev.inK c) (pre := pre ++ evs)
        (fun a h ↦ by cases h) (fun f a r h ↦ by cases h) (by simpa [List.append_assoc] using hx))
  rw [hhd i] at hpairs
  obtain ⟨hpe, hout, ht30, htc, G, hG, hr30, hfitC⟩ := hJ
  obtain ⟨-, hna, hnr'⟩ := siteAt_spec hsite
  rw [hna, hnr'] at hfitC htc
  rw [← hpe] at htc
  -- the callee's mode signature holding of its heap signature: `fitBL`, or `fitB` at its pointer bases
  have hfitE : fitBL G (Cf.sigOf f) args.length rets.length = true ∨
      (fitB G (Cf.sigOf f) args.length rets.length = true ∧ hpArgOk Cf G f = true) := by
    rcases hfitC with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl h
      · simp only [Bool.and_eq_true] at h; exact Or.inr ⟨h.1.1, h.2⟩
    · exact Or.inr h
  -- its guarantees among its mode signature's: `fitBLpost`, or a dispatch callee's `fitB`
  have hpostE : fitBLpost G (Cf.sigOf f) args.length rets.length = true ∨
      FitB G (Cf.sigOf f) args.length rets.length := by
    rcases hfitC with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl (fitBLpost_of h)
      · simp only [Bool.and_eq_true] at h; exact Or.inl h.1.2
    · exact Or.inr (FitB.of_ok h.1)
  obtain ⟨hGself, hG0, hG1⟩ : (match G.self with
      | some o => decide (o < 2 ^ 28)
      | none => true) = true ∧ 0 ∈ G.entry ∧ 1 ∈ G.entry := by
    rcases hfitE with h | h
    · have h := FitBL.of_ok h
      exact ⟨h.self, List.contains_iff_mem.mp h.ent0, List.contains_iff_mem.mp h.ent1⟩
    · have h := FitB.of_ok h.1
      exact ⟨h.self, List.contains_iff_mem.mp h.ent0, List.contains_iff_mem.mp h.ent1⟩
  -- the walk's split at the call, the callee frame
  have hsplit {σ : Val} {pre es : List Ev} {vs : List V} {rd : Reader} (hσ : HonF img Cf s.fp σ)
      (hb : walk σ Cf.fn.body = .ret (pre ++ es) vs) (hwp : walk σ pos = .ret es vs)
      (hh0 : ∀ e ∈ pre ++ es, e.Holds rd σ) :=
    have hrw := hrwOf σ pre _ vs rd hσ hb hh0
    call_split hκ hm sof h1 hsite hσ hb hrw (hkC hσ hb hwp hrw)
  obtain ⟨evs, cs, es', heq, hwp', hcs, hasin, hevM, hW', hTq, hreq, kfp, hfpE, hwsE, hk0, hk1⟩ :=
    hsplit hσ0 hb hwp hh0
  obtain ⟨hpwR, hpwPR⟩ := callsBL_spec hok.calls hcS
  have hne : f ≠ Cf.fn.id := callChk_ne (callsBL_chk hok.calls hcS)
  have hexp : ∀ j, idxPowC Cf args j = true →
      IdxEx (slotW (args.map σ0)) j := fun j h ↦ by
    simpa using idxPowC_rep (ws := []) hok.pows hok.top hb hh0 hσ0.par hxw (hσ0.res hxw) h
  have hWs1 : ∀ x, WrittenC Cf.sigOf Cf.H rd σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → WrK s1.mem x := by
    intro x hx
    rcases hW' x hx with h | ⟨a, ha, hfa, hma, hwa⟩
    · exact (hW _ h).mono hm.le
    · subst heq
      exact flow_wrk hκ e1 hs hm hpairs ha hfa (fun q hq ↦ hσ0.ptr _ _ hb a q
        (List.mem_append_right _ (List.mem_append_left _ hma)) hq) hwa
  cases hjo with
  | ret _ _ hr =>
    obtain ⟨c', hc'⟩ := hr
    rw [hci, Option.some.injEq, OffsetInstruction.jump.injEq] at hc'
    exact absurd ⟨hc'.2.1, hc'.2.2⟩ hr01
  | «local» t' _ _ hpc'' hat'' =>
    exfalso
    have ht' : K.code.length ≤ t' := by
      by_contra hlt
      exact hout ⟨by rw [← hpe, hpc'']; omega, by rw [← hpe, hpc'', hlen]; omega⟩
    obtain ⟨cur, pend, h0', hh0'⟩ := hat''
    obtain ⟨rfl, rfl⟩ := preF_end hacc ht' h0'
    rcases hh0' with ⟨A, hA, -⟩ | ⟨g', hg', -⟩
    · cases hA
    · cases hg'
  | halt _ hfpo _ => exact absurd hfpo (by simp [hsh.fp1])
  | tail e _ hpc'' _ _ _ _ _ =>
    exfalso
    exact hout ⟨by rw [← hpe, hpc''], by rw [← hpe, hpc'', hlen]; omega⟩
  | call G' t' _ htl hsig hentry hrr hcont =>
    rw [hpe, hG, Option.some.injEq] at hsig
    subst hsig
    -- the return offset
    have ht'r : st.r = K.F.entry + t' := by
      have h2 := hrr
      unfold retRegs at h2
      rw [show img.read (g ^ s'.fp * addressOfIndex 0) = Rd img s'.fp 0 from rfl, hk0] at h2
      simp only [Option.bind_some] at h2
      obtain ⟨fw, -, hfw'⟩ := Option.map_eq_some_iff.mp h2
      simp only [Registers.mk.injEq, limb_ofK] at hfw'
      rw [← hok.fentry]
      exact gpow_inj (by omega) (by omega) hfw'.1
    obtain ⟨-, hoo⟩ := fwdOff_spec hfo
    rw [hok.xentry, ht'r, show K.F.entry + t' - K.F.entry = t' by omega] at hoo
    subst hoo
    have hsigK : K.E.sigs.get s'.pc = some G := by rw [← hok.fsigs, hpe]; exact hG
    have hCn : Ct s'.pc = semCt img K.E G (Cf.sm f) (Cf.frame.tsigAt s'.pc) none := by
      rw [ct_callee hCt hsigK (by rw [hpe]; exact entOk_spec hentF)]
      simp [hcAt, hok.hcs]
    -- the callee's semantic contract's entry set, written before the call
    have hSemCall : SemPre img (Cf.sm f) s'.mem s'.fp := fun S hS y hy ↦ by
      obtain ⟨hnp', -, hpre⟩ := hσ0.sem.call t f (entOk_spec hentF) hne (pre ++ evs) args rets (cs.map Ev.atom ++ es') vs S
        (by rw [List.append_assoc, ← heq]; exact hb) hS
      have hwsA : wsAt img s'.fp args.length = args.map σ0 := by
        rw [wsAt_take hwsE (by omega) (by simp), List.map_append, List.take_left' (by simp)]
      rw [hnp', hwsA] at hy
      have := hpre y hy
      rw [← hrd] at this
      rcases this with h | h
      · exact (hWs1 y h.writtenC).mono hle'
      · exact ((hSm y (semW_quiet hevM h)).mono hm.le).mono hle'
    -- the callee's tokens' heap cells, holding a token before the call
    have hHin : HTokIn img (Cf.frame.tsigAt s'.pc).h (Cf.frame.tsigAt s'.pc).np s'.mem s'.fp := by
      have hrwT := hrwOfT σ0 pre es vs rd hσ0 hb hh0
      have hwsA : wsAt img s'.fp args.length = args.map σ0 := by
        rw [wsAt_take hwsE (by omega) (by simp), List.map_append, List.take_left' (by simp)]
      refine htokIn_callee htc (htokIn_call hrd hwsA (hrwT evs (.call f args rets) (cs.map Ev.atom ++ es') heq
        (evM_of_quiet hevM)) fun y hy ↦ ?_)
      exact ((hTo y (hTq (sigK true Cf.sigOfF) (Cf.hF.atK true) rfl Cf.readT_atK hrwT y hy)).mono hm.le).mono hle'
    refine .call fun hTE ↦ ⟨G, o, hsigK, by omega, ?_, ?_, hentry.w, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := Mem.get_of_written (hentry.w 0 hG0)
      rw [hu, rd_get hκ hf' (by norm_num) hk0 hu, ht'r]
    · obtain ⟨u, hu⟩ := Mem.get_of_written (hentry.w 1 hG1)
      rw [hu, rd_get hκ hf' (by norm_num) hk1 hu, hm.fp]
    · -- the callee's entry facts
      refine (preAt_semN hCn).mpr ⟨?_, hSemCall, hentry.tk, hHin⟩
      refine holds_entryAbs ?_ fun o ho ↦ ?_
      swap
      · -- its self cell (a loop's)
        have ho28 : o < 2 ^ 28 := by rw [ho] at hGself; simpa using hGself
        obtain ⟨hwo, hro⟩ := hentry.self o ho
        obtain ⟨u, hu⟩ := Mem.get_of_written hwo
        exact ⟨hwo, by rw [hu, rd_get hκ hf' ho28 hro hu]⟩
      rcases hfitE with hfit | ⟨hfit, hpa⟩
      · have hf := FitBL.of_ok hfit
        have hGpreP := hf.preP
        have hGpre := hf.pre
        have hGpreR := hf.preR
        have hhgh := hf.ghosts
        simp only [Bool.and_eq_true, List.all_eq_true] at hGpreP hGpre hGpreR
        have hSG : ∀ {m : Mode.Mono}, monoS G args.length true m = true →
            SlotGet s' (args.map σ0) m.bs := fun hm' ↦
          slotGet_of hκ hf'.agree hf'.fp (fun b hb' ↦ by
            rw [hwsE b (by omega), List.map_append, slotW_lt (by simpa using hb')]) hentry.w hm'
        have hW1 : ∀ x, WrittenC Cf.sigOf Cf.H rd σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → WrK s'.mem x :=
          fun x hx ↦ (hWs1 x hx).mono hle'
        obtain ⟨hgl, ⟨hrpre, hrpreR⟩, hrptr⟩ := callReq_pre hok.ders hreq
        have hga : gargsW Cf.H σ0 f args = [] := by
          rw [← List.length_eq_zero_iff]
          simp only [gargsW, List.length_map, hgl]
          simpa using hhgh
        rw [hga, List.append_nil] at hrpre hrpreR hrptr
        refine ⟨fun o ho ↦ hentry.w o (foldlT_nil_get ho), fun o x hx ↦ (by rw [trieNil_get rfl] at hx; cases hx),
          fun o hx ↦ (by rw [trieNil_get rfl] at hx; cases hx), fun p hp ↦ (by cases hp), fun m hm' ↦ ?_,
          fun r hr ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ (by cases hp), fun c a b hx ↦ (by rw [trieNil_get rfl] at hx; cases hx),
          fun q hq ↦ ?_, fun q hq ↦ (by cases hq)⟩
        · rcases Bool.or_eq_true_iff.mp (hGpre m hm') with hc | hc
          · obtain ⟨hmS, hc⟩ := Bool.and_eq_true_iff.mp hc
            split at hc
            · rename_i c hmc
              obtain ⟨c', hc', hbeq⟩ := cellIn_mem hc
              rw [CCell.beq_eq hbeq] at hc'
              exact slot_hw hmc (hSG hmS) (hW1 _ (hrpre c hc'))
            · cases hc
          · unfold hpIn at hc
            split at hc
            · rename_i q d hqd
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨hsl, hcl⟩, hps⟩ := hc
              obtain ⟨p', hp', hpp⟩ := List.any_eq_true.mp hps
              simp only [Bool.and_eq_true, List.contains_iff_mem] at hpp
              obtain ⟨hpb, hko⟩ := hpp
              have h2 : 2 ≤ q := by
                simp only [hpSlot, Bool.and_eq_true, decide_eq_true_eq] at hsl; exact hsl.1.1.1
              have hu' : s'.mem.used ≤ 2 ^ κ :=
                hU s _ s1 s' hYs (by rw [hpc]; exact hK.ops i hi) he1 hm e'
              obtain ⟨c', hc', hbeq⟩ := cellIn_mem hcl
              rw [CCell.beq_eq hbeq] at hc'
              rw [hpOf_spec hqd]
              refine hp_hw (s := s') hκ hf'.agree hu' h2 (hSG (monoS_fr hsl)) (hW1 _ (hrpre _ hc')) fun w hw ↦ ?_
              refine hW1 _ (hrptr _ (Or.inl ⟨p', hp', w, ?_, m.k, hko, rfl⟩))
              rw [CCell.beq_eq hpb, hrd]
              exact hw
            · cases hc
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hjtR s' (Mem.le_trans hm.le hle')
          rcases Bool.or_eq_true_iff.mp (hGpreR r hr) with h0 | h0
          · obtain ⟨hmS, h⟩ := Bool.and_eq_true_iff.mp h0
            rcases Bool.or_eq_true_iff.mp h with h | h
            · obtain ⟨q, hq, hrq⟩ := List.any_eq_true.mp h
              unfold rngIs at hrq
              split at hrq
              · rename_i q' hq'
                obtain rfl := of_decide_eq_true hrq
                exact slot_rw hq' (hSG hmS) fun x hx ↦ hW1 x (hrpreR q' hq x hx)
              · cases hrq
            · split at h
              · rename_i c l hmc hl
                exact pts_slot hmc hl (hSG hmS) fun p hp ↦ by
                  obtain ⟨c', hc', hbeq⟩ := cellIn_mem (List.all_eq_true.mp h p hp)
                  rw [← CCell.beq_eq hbeq]
                  exact hW1 _ (hrpre c' hc')
              · cases h
          · obtain ⟨hmS, h⟩ := Bool.and_eq_true_iff.mp h0
            obtain ⟨q, hq, hrq⟩ := List.any_eq_true.mp h
            unfold rngXIs at hrq
            split at hrq
            · rename_i q' hq'
              have hqq : q' = q := of_decide_eq_true hrq
              subst hqq
              have hpw := Bool.and_eq_true_iff.mp (hpwR q' hq)
              exact slot_rwX hq' (hSG hmS) (hexp _ hpw.1) (hexp _ hpw.2) fun x hx ↦ hW1 x (hrpreR q' hq x hx)
            · cases hrq
        · exact Mode.LTF.mono (s := Mode.stOf s'.mem s'.fp) (s' := s') (Mem.le_refl _) rfl
            (hTE G hsigK hentry.w p hp)
        · obtain ⟨⟨hmS, hpr⟩, hrr⟩ := hGpreP q hq
          obtain ⟨p', hp', hpp⟩ := List.any_eq_true.mp hpr
          simp only [prunIs, rngXIs, Bool.and_eq_true, decide_eq_true_eq] at hpp
          obtain ⟨hrq, hos⟩ := hpp
          split at hrq
          · rename_i q' hq'
            have hpq : q' = p'.1 := of_decide_eq_true hrq
            obtain ⟨q2, hq2, hrr'⟩ := List.any_eq_true.mp hrr
            unfold rngXIs at hrr'
            rw [hq'] at hrr'
            have hq2e : q' = q2 := of_decide_eq_true hrr'
            subst hq2e
            have hpw := Bool.and_eq_true_iff.mp (hpwPR p' hp')
            rw [← hpq] at hpw
            have hu' : s'.mem.used ≤ 2 ^ κ :=
              hU s _ s1 s' hYs (by rw [hpc]; exact hK.ops i hi) he1 hm e'
            refine slot_pwX (s := s') hκ hf'.agree hu' hq' (hSG hmS) (hexp _ hpw.1) (hexp _ hpw.2)
              (fun x hx ↦ hW1 x (hrpreR q' hq2 x hx)) fun x hx ↦ ?_
            obtain ⟨a, ha, hpa⟩ := hx
            refine hW1 x (hrptr x (Or.inr ⟨p', hp', a, ?_⟩))
            rw [← hpq, ← hos, hrd]
            exact ⟨ha, hpa⟩
          · cases hrq
      -- a callee naming ghosts: the caller's cells at its pointer bases (`hpBs`), as the function route's
      exact entry_fitB hκ hf' (Mem.le_trans hm.le hle') (hU s _ s1 s' hYs (by rw [hpc]; exact hK.ops i hi) he1 hm e')
        hentry hwsE hk1 hG1 hentw hσ0 hok.pows hok.top hb hh0 (congrArg Reader.read hrd) (FitB.of_ok hfit) hpa (callReq_pre hok.ders hreq)
        (fun x hx ↦ (hWs1 x hx).mono hle')
        (fun q hq ↦ ⟨idxPowC_rep hok.pows hok.top hb hh0 hσ0.par hxw (hσ0.res hxw) (Bool.and_eq_true_iff.mp (hpwR q hq)).1,
          idxPowC_rep hok.pows hok.top hb hh0 hσ0.par hxw (hσ0.res hxw) (Bool.and_eq_true_iff.mp (hpwR q hq)).2⟩)
        (fun p hp ↦ ⟨idxPowC_rep hok.pows hok.top hb hh0 hσ0.par hxw (hσ0.res hxw) (Bool.and_eq_true_iff.mp (hpwPR p hp)).1,
          idxPowC_rep hok.pows hok.top hb hh0 hσ0.par hxw (hσ0.res hxw) (Bool.and_eq_true_iff.mp (hpwPR p hp)).2⟩)
        (hjtR s' (Mem.le_trans hm.le hle')) (fun p hp ↦ hTE G hsigK hentry.w p hp)
    · -- resumed once the callee guarantees its signature
      intro m hm0 hwf hu hfpE hfpC hP hT
      obtain ⟨⟨hR, hL, hLP⟩, hSemR, hTout, hHout⟩ := (postAt_semN (En := K.E) hCn).mp hP
      refine ⟨by rw [Mode.stOf, hm.fp]; exact hxw, fun m' hm' ham' ↦ ?_⟩
      have hle0 : s.mem ≤ m' := Mem.le_trans hm.le (Mem.le_trans hle' (Mem.le_trans hm0 hm'))
      refine ⟨?_, fun o' ho' ↦ ?_, fun σ hσ ↦ ?_⟩
      · have := hcont { Mode.stOf m' s1.fp with pc := Cf.frame.entry + o }
          ⟨ham', Prover.Exec.Dlog.ok_empty, Prover.Exec.Dlog.small_empty, hfpC⟩ rfl rfl
          (Mem.le_trans hle' (Mem.le_trans hm0 hm')) ⟨fun o' ho' ↦ written_mono hm' (hR.1 o' ho'),
            fun o' ho' ↦ tok_mono hm' (hTout o' ho')⟩
        exact atF_mono (s := { Mode.stOf m' s1.fp with pc := Cf.frame.entry + o }) (Mem.le_refl _) rfl this
      · show m'.written (s1.fp + o') = true
        rw [hm.fp]; exact written_mono hle0 (hentw o' ho')
      · change HonF img Cf s1.fp σ at hσ
        rw [hm.fp] at hσ
        obtain ⟨pos2, pre2, es2, vs2, rd2, hrd2, hpos2, hb2, hwp2, hh2, -, hW2, hSm2, hT2⟩ := hheap σ hσ
        rw [hpos, Option.some.injEq] at hpos2
        subst hpos2
        obtain ⟨evs2, cs2, es2', rfl, hwp2', hcs2, hasin2, hevM2, hW2', hTq2, -, kfp2, hfpE2, hwsE2, -, -⟩ :=
          hsplit hσ hb2 hwp2 hh2
        refine ⟨pos', pre2 ++ evs2 ++ Ev.call f args rets :: cs2.map Ev.atom, es2', vs2, rd2, hrd2, hat',
          by simpa using hb2, hwp2', by simpa using hh2, loopC_evM_pre hok _ (by simpa using hb2), fun y hy ↦ ?_,
          fun y hy ↦ ?_, fun y hy ↦ resume_tok hle0 hT2
            (hTq2 (sigK true Cf.sigOfF) (Cf.hF.atK true) rfl Cf.readT_atK (hrwOfT σ pre2 _ vs2 rd2 hσ hb2 hh2)) hcs2
            (fun hwe ↦ (htokOut_callee htc hHout y (by rw [wsAt_eq (by simp) hwsE2, ← hrd2]; exact hwe)).mono hm')
            hy⟩
        swap
        · -- the semantic contracts: what they gave before the call, and the callee's return set
          rcases semW_resume hevM2 hy with h | ⟨S, hS, hy'⟩
          · exact (hSm2 y h).mono hle0
          · obtain ⟨hnp', hnr', -⟩ := hσ.sem.call t f (entOk_spec hentF) hne (pre2 ++ evs2) args rets (cs2.map Ev.atom ++ es2') vs2 S
              (by rw [List.append_assoc]; exact hb2) hS
            refine (hSemR S hS y ?_).mono hm'
            rw [hnp', hnr', wsAt_eq (by simp) hwsE2, ← hrd2]
            exact hy'
        refine resume_wrk hκ hs hm hle0 (Mem.le_trans hle' (Mem.le_trans hm0 hm')) e1 hpairs hσ hb2
          hW2 hW2' hcs2 (fun hwe ↦ ?_) hy
        -- the callee's guarantees
        rcases hpostE with hpostC | hfb
        · simp only [fitBLpost, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hpostC
          obtain ⟨⟨⟨⟨hhpostP, hhpostPR⟩, ⟨-, hhpostQ⟩⟩, hhpost⟩, hhpostR⟩ := hpostC
          refine post_wrk hκ ham' hm' hf'.fp hwsE2 (congrArg Reader.read hrd2) hR hL hLP hhpost (fun q hq ↦ ?_)
            (fun p hp ↦ Bool.or_eq_true_iff.mpr (.inl (hhpostP p hp))) hhpostPR
            (fun p hp ↦ by rw [hhpostQ] at hp; cases hp) hwe
          rcases Bool.or_eq_true_iff.mp (hhpostR q hq) with h | h
          · obtain ⟨r, hr, hx⟩ := List.any_eq_true.mp h
            exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨r, hr, Bool.or_eq_true_iff.mpr (.inl hx)⟩))
          · exact Bool.or_eq_true_iff.mpr (.inr h)
        · -- a dispatch callee's, the function route's
          have hhpostP := hfb.postP
          have hhpostPR := hfb.postPR
          have hhpostQ := hfb.postQ
          have hhpost := hfb.post
          simp only [List.all_eq_true] at hhpostP hhpostPR hhpostQ hhpost
          exact post_wrk hκ ham' hm' hf'.fp hwsE2 (congrArg Reader.read hrd2) hR hL hLP hhpost
            (fun q hq ↦ Bool.or_eq_true_iff.mpr (.inl (allAnyPos_all hfb.postR q hq))) hhpostP hhpostPR hhpostQ hwe

/-! ## The frame interface -/

/-- **A loop helper with calls on the core route meets the frame interface**, for `CoreAt`. -/
theorem frameSpec_loopC {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) {adv : Prover.Exec.Advice} {C : Ctx}
    (hC : Prover.Exec.Ctx.of guestProgram adv = .ok C) (ha : adv.hints = Data.adviceHints) (hK : CodeOk C K)
    {img : MemoryImage κ} {Y : St → Prop} (hκ : κ ≤ 28) (hY : ∀ s, Y s → ∃ n, OnRef guestProgram img n s)
    (hH : CoreHon img Y K Cf) (hU : UsedNext C img Y) {Ct : Mode.Cts} (hCt : CtOk img Ct K Cf)
    (hTk : TokAt C img Y K Cf) :
    FrameSpec C (refMem img) Y Ct K (CoreAt img Cf K.code) := by
  obtain ⟨pre0, c0, args0, hbody, hargs, hpre0⟩ := loopBB_spec hok.body
  have hdspB := dspB_of_callsBL hok.calls
  obtain ⟨cpre, toc, tod, tof, roc, hcode, hcpre, hrz, hrnz, htz, htnz, htsf, htnx, htod,
    htpc, hentS⟩ := loopCodeC_spec hok.code
  have hsh := LoopShape0.of_ok ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok.shape).1).1
  have hend := hsh.len
  have hs := sigLP_of hok.sig
  -- a dispatch's `JUMP` goes through no table's target cell
  have hdsp : ∀ (j oc od of : ℕ) (s : B2C.Site), K.code[j]? = some (OffsetInstruction.jump oc od of) →
      Cf.X.zeroAt oc = false → Cf.X.nzAt oc = true → od ≠ 0 → getF Cf.X.sites of = some s → s.tgt = od →
      getF Cf.X.arms od = none := by
    intro j oc od of s hc hz hnz hd0 hs' he
    rcases loopCodeC_jump hcode hcpre hc with ⟨-, hcj⟩ | ⟨-, rfl, -, -⟩ | ⟨-, -, rfl, -⟩
    · by_cases hsf : Cf.X.selfAt of = true
      · exact absurd ((callJ_self hcj hz hsf).2 s hs' he) (by simp [hsf])
      · have hdn := (callJ_spec hcj hz (by simpa using hsf)).2.2.2.1
        simp only [dspNo, hs', he, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          Bool.not_eq_true', Option.isNone_iff_eq_none] at hdn
        exact hdn.1.2
    · rw [htnz] at hnz; cases hnz
    · exact absurd rfl hd0
  obtain ⟨henv, harm, hacc⟩ := hok.frame
  have hent' : ∀ x ∈ K.F.sig.entry, x + 1 < 2 ^ Exec.envDepth := hok.fsig ▸ hsh.ent
  have hso : ∀ o, K.F.sig.self = some o → o + 1 < 2 ^ Exec.envDepth ∧ o < 2 ^ 28 := fun o ho ↦
    hsh.self o (hok.fsig ▸ ho)
  have hpar := hok.heap.wordC.params
  set np := Cf.fn.params.length with hnp
  have hws0 : ∀ {fp : ℕ} {σ : Val}, HonF img Cf fp σ →
      ∀ b < np, Rd img fp (2 + b) = some (slotW (Cf.fn.params.map σ) b) := by
    intro fp σ hσ b hb
    rw [slotW_params' hpar hb]
    exact hσ.par b hb
  have hlen : Cf.frame.len = K.code.length := hok.flen
  have hcl : K.code.length = cpre.length + 2 := by rw [hcode]; simp
  refine ⟨fun hle hfp h ↦ h.mono hle hfp, ?_, ?_⟩
  · -- the entry
    intro s hH0 hs0
    obtain ⟨hH0, hSem0, hTin, hHin⟩ := (preAt_own hCt hok.hc).mp hH0
    obtain ⟨hw, hpre, hpreR, hself⟩ := entry_facts hent' (fun o ho ↦ (hso o ho).1) hH0
    refine coreAt_of (by rw [CFun.xc_of hok.hc, hok.fsig]; exact expW_entry hκ hs0.agree hH0)
      ⟨atF_mono (s := s) (Mem.le_refl _) rfl (atF_entry henv ⟨fun o ho ↦ hw o (hok.fsig ▸ ho), hTin,
      fun o hso' ↦ ?_⟩), fun o ho ↦ hw o (hok.fsig ▸ ho), fun σ hσ ↦ ?_⟩
    · rw [hok.fsig] at hso'
      obtain ⟨hwo, hgo⟩ := hself o hso'
      exact ⟨hwo, rdE_of_get hκ hs0.agree hgo (Mode.ofK_gpow_ne_zero _)⟩
    obtain ⟨es, vs, -, hwk, -⟩ := hσ.path
    have hSemE := semPre_own rfl hσ.sem (wsAt_eq (by simp) (hws0 hσ)) hSem0
    refine ⟨Cf.fn.body, [], es, vs, rdOf img, rfl, hok.spec.zero, by simpa using hwk, hwk,
      by simpa using hσ.holds _ _ hwk, by simp,
      fun y hy ↦ ?_, hSemE, tokC_entry rfl (wsAt_eq (by simp) (hws0 hσ)) (htokIn_own hok.tsigH hHin)⟩
    have hP := parAt_of (G := K.F.sig) hκ hs0.agree hs0.fp hw (hws0 hσ)
    rcases hy with hy | ⟨e, he, -⟩
    · have hw1 : s.mem.written (s.fp + 1) = true := hw 1 (hok.fsig ▸ hsh.ent1)
      exact preSet_of_entryP hs (parAt_app hP (by simp [hnp])) (linkM_of hκ hs0.agree hs0.fp hw1 hσ.gl) (fun m hm ↦ Mode.HW.mono (s := s) (s' := stOf s.mem s.fp) (Mem.le_refl _) rfl
        (hpre m hm)) (fun r hr ↦ Mode.RW.mono (s := s) (s' := stOf s.mem s.fp) (Mem.le_refl _) rfl (hpreR r hr))
        (fun q hq ↦ Mode.PW.mono (s := s) (s' := stOf s.mem s.fp) (Mem.le_refl _) rfl (entry_preP hH0 q hq))
        (rdW_img hκ rfl hs0.agree) (fun r hr x hx ↦ hSemE x (hσ.sem.xpre r hr x hx)) y hy
    · cases he
  · -- a step
    intro s i hi hpc hat hs0 hYs hsz _ henvK _ hjtR hT _ _ hh hres href Inv k
    have hat0 := hat.2 s.mem (Mem.le_refl _) hs0.agree
    have hxw := hat.1
    have hxwE : ExpW img (expCells Cf.frame.sig) s.fp := CFun.xc_of hok.hc ▸ hxw
    have hAtF0 := hat0.1
    have hentw := hat0.2.1
    have hheap := hat0.2.2
    have hAtF : AtF img Cf.frame K.code i s := atF_mono (s := Mode.stOf s.mem s.fp) (Mem.le_refl _) rfl hAtF0
    obtain ⟨σ0, hσ0⟩ := hH s i hYs hi hpc
    obtain ⟨n, hon⟩ := hY s hYs
    have hpcF : s.pc = Cf.frame.entry + i := by rw [hok.fentry]; exact hpc
    have hhintsF := hintsF_of hC ha hK hok.fentry hok.hints
    have hhd := hintsD_of hok.dhints hok.xentry hok.fentry
    have hwE : ∀ o ∈ K.F.sig.entry, s.mem.written (s.fp + o) = true := fun o ho ↦ hentw o (hok.fsig ▸ ho)
    have hPs : ∀ {σ : Val}, HonF img Cf s.fp σ → ParAt K.F.sig np (stOf s.mem s.fp) (Cf.fn.params.map σ) :=
      fun hσ ↦ parAt_of hκ hs0.agree hs0.fp hwE (hws0 hσ)
    have hrwOf : ∀ σ pre es vs rd, HonF img Cf s.fp σ → walk σ Cf.fn.body = .ret (pre ++ es) vs →
        (∀ e ∈ pre ++ es, e.Holds rd σ) → ReadsAt Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre es :=
      fun σ pre es vs rd hσ hb hh0 ↦ readsAt_of_C (loopC_heap hok hb hh0 (hσ.res hxw) (hPs hσ) hT).1
    have hrwOfT : ∀ σ pre es vs rd, HonF img Cf s.fp σ → walk σ Cf.fn.body = .ret (pre ++ es) vs →
        (∀ e ∈ pre ++ es, e.Holds rd σ) →
        ReadsAt (sigK true Cf.sigOfF) (Cf.hF.atK true) rd σ (Cf.fn.params.map σ) pre es :=
      fun σ pre es vs rd hσ hb hh0 ↦ readsAt_of_C (loopC_heapT hok hb hh0 (hσ.res hxw) (hPs hσ) hT).1
    have he1 : ∀ s1, (Mode.hintsAt Cf.frame.hints (Cf.frame.entry + i)).foldlM (Prover.Exec.runHint C) s = .ok s1 →
        ((C.hints[s.pc]?).getD []).foldlM (Prover.Exec.runHint C) s = .ok s1 := fun s1 e1 ↦ by
      rw [hpcF, hhintsF i hi]; exact e1
    have hsm : ∀ oc od of, K.code[i]? = some (.jump oc od of) → oc < 2 ^ 28 ∧ od < 2 ^ 28 ∧ of < 2 ^ 28 :=
      fun oc od of hci ↦ by
        have h := hok.small i hi
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hci
        rw [hci] at h
        exact h
    have hselfs : ∀ {σ : Val}, HonF img Cf s.fp σ → ∀ {pre es : List Ev} {vs : List V},
        walk σ Cf.fn.body = .ret (pre ++ es) vs →
        ∃ E, pre ++ es = E ++ [.inK c0, if σ c0 = 0 then .skip Cf.fn.id args0 else .call Cf.fn.id args0 []] ∧
          vs = [] := by
      intro σ _ pre es vs hb
      rw [hbody] at hb
      obtain ⟨E, -, h1, h2⟩ := walk_loopB σ hpre0 hb
      exact ⟨E, h1, h2⟩
    refine frame_step (prog := guestProgram) (k := n - s.steps) hκ harm hacc hok.fpows hsh.len hsz
      (fun j hj ↦ by rw [hok.fentry]; exact hK.ops j hj) hhintsF (hok.fentry ▸ hok.fetch) hok.small hi hpcF hAtF hs0
      hon.2 (fun h ↦ absurd h (by simp [hsh.fp1]))
      (fun pre h post hp s1 e hm hin ↦ hh pre h post (by rw [hpcF, hhintsF i hi]; exact hp) s1 e hm hin
        ((hTk s i hi hYs hpcF).1 pre h post (by rw [hpcF, hhintsF i hi]; exact hp) s1 e hm))
      (nzr_hnz hκ hok.nzrc harm hacc hi hAtF hs0 hres) ?_
      (fun hOT s1 e1 hm ↦ by
        -- a read of the token oracle: the token pass's cell, holding a token
        generalize hci : K.code[i] = ins
        cases ins with
        | deref a o c mode =>
          cases mode with
          | cell =>
            obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, hh0, -, -, -, hTo⟩ := hheap σ0 hσ0
            have hsm := hok.small i hi
            rw [hci] at hsm
            exact heapTk_pair hκ hok.specT hpos (by rw [List.getElem?_eq_getElem hi, hci])
              (by rw [← has_hasP]; exact hOT) hsm.1 hσ0 hb hwp (hrwOfT σ0 pre es vs rd hσ0 hb hh0) hTo hm
          | pc => trivial
          | fp => trivial
        | _ => trivial) ?_
      (fun s1 hm ↦ refOk_fp hm.fp href) (fun s1 e1 hm hr ↦ (hTk s i hi hYs hpcF).2 s1 (he1 s1 e1) hm hr) ?_ ?_
    · -- the oracle's heap cell, written
      intro hOi hOTi s1 e1 hm
      have main : ∀ a o c, K.code[i] = .deref a o c .cell → HeapRd s1 (.deref a o c .cell) := by
        intro a o c hci
        obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, hh0, -, hW, hSm⟩ := hheap σ0 hσ0
        by_cases hj : jtd Cf.X a o c = true
        · have hsm := hok.small i hi
          rw [hci] at hsm
          exact core_jtd hκ hok.spec hok.jtd hdsp (by rw [List.getElem?_eq_getElem hi, hci]) hj hsm.1
            henvK hm hσ0 hpos hb hwp
        replace hj := Bool.eq_false_iff.mpr hj
        have hsm := hok.small i hi
        rw [hci] at hsm
        exact heapRd_pair hκ hok.spec hpos (by rw [List.getElem?_eq_getElem hi, hci]) (by rw [← has_hasP]; exact hOi)
          hj hsm.1 hσ0 hb hwp (hrwOf σ0 pre es vs rd hσ0 hb hh0) hW (hhd i) hs0 hm e1
          (by rw [← has_hasP]; exact hOTi)
      generalize hci : K.code[i] = ins
      cases ins with
      | deref a o c mode =>
        cases mode with
        | cell => exact main a o c hci
        | pc => trivial
        | fp => trivial
      | _ => trivial
    · -- a table jump's target, one of its arms
      obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, -, -, -⟩ := hheap σ0 hσ0
      exact core_tgt hok.spec hok.tgt hdspB hσ0 hpos hb hwp
    · -- falling through
      intro s1 s' e1 hm hmo e' hpc' hfp' hf' hle' hat' hstw hc0
      have hle : s.mem ≤ s'.mem := Mem.le_trans hm.le hle'
      have hi1 : i + 1 < K.code.length := by
        by_contra hn
        obtain ⟨cur, pend, h0, hh0⟩ := hat'
        obtain ⟨rfl, rfl⟩ := preF_end hacc (by omega) h0
        rcases hh0 with ⟨A, hA, -⟩ | ⟨g', hg', -⟩
        · cases hA
        · cases hg'
      refine k s1 s' (he1 s1 e1) hm hmo e' hf' hle' (.move (i + 1) (hfp'.trans hm.fp.symm) hi1
        (by rw [hpc', hpc]; omega) (coreAt_of (by rw [hfp']; exact hxw) ⟨atF_mono (s := s') (Mem.le_refl _) rfl hat',
          fun o ho ↦ by rw [hfp']; exact written_mono hle (hentw o ho), fun σ hσ ↦ ?_⟩))
      rw [hfp'] at hσ
      obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, hh0, -, hW, hSm, hTo⟩ := hheap σ hσ
      by_cases hj : ∃ oc od of, K.code[i]? = some (.jump oc od of)
      · obtain ⟨oc, od, of, hci⟩ := hj
        have e1' : ((Cf.d.2.2.lookup (Cf.X.entry + i)).getD []).foldlM (Prover.Exec.runHint C) s = .ok s1 := by
          rw [hhd i]; exact e1
        obtain ⟨pos', hpos', evs, es', rfl, hwp', hevs, hWr, hWrT⟩ := core_jfall hκ hok.spec hci (hsm oc od of hci).1 e1'
          hs0 hm (hc0 oc od of hci) hσ hpos hb hwp (hrwOf σ pre _ vs rd hσ hb hh0) hW
          (hrwOfT σ pre _ vs rd hσ hb hh0) hTo
        exact ⟨pos', pre ++ evs, es', vs, rd, hrd, hpos', by rw [List.append_assoc]; exact hb, hwp',
          by rw [List.append_assoc]; exact hh0, loopC_evM_pre hok _ (by rw [List.append_assoc]; exact hb),
          fun y hy ↦ (hWr y hy).mono hle', fun y hy ↦ (hSm y (semW_quiet hevs hy)).mono hle,
          fun y hy ↦ (hWrT y hy).mono hle'⟩
      have hnj : ∀ oc od of, K.code[i]? ≠ some (.jump oc od of) := fun oc od of h ↦ hj ⟨oc, od, of, h⟩
      obtain ⟨pos', hpos', as, hpairs, hfallP⟩ := pair_fallC (sigOf := Cf.sigOf) (rd := rd)
        (ws0 := Cf.fn.params.map σ) hok.spec hpos hnj
      obtain ⟨evs, es', rfl, hwp', hevs, hWr⟩ := hfallP hwp (hrwOf σ pre _ vs rd hσ hb hh0)
      -- the token pass's events, the same
      obtain ⟨posT, hposT, asT, -, hfallT⟩ := pair_fallC (sigOf := sigK true Cf.sigOfF) (rd := rd)
        (ws0 := Cf.fn.params.map σ) hok.specT hpos hnj
      have hpp : pos' = posT := Option.some.inj (hpos'.symm.trans hposT)
      subst hpp
      obtain ⟨evsT, esT, heqT, hwpT, -, hWrT⟩ := hfallT hwp (hrwOfT σ pre _ vs rd hσ hb hh0)
      have hee : es' = esT := by
        have h := hwp'.symm.trans hwpT
        injection h with h1
      subst hee
      have hvv : evs = evsT := List.append_cancel_right heqT
      subst hvv
      refine ⟨pos', pre ++ evs, es', vs, rd, hrd, hpos', by rw [List.append_assoc]; exact hb, hwp',
        by rw [List.append_assoc]; exact hh0, loopC_evM_pre hok _ (by rw [List.append_assoc]; exact hb),
        fun y hy ↦ ?_, fun y hy ↦ (hSm y (semW_quiet hevs hy)).mono hle,
        fun y hy ↦ fall_tok hκ hi (hok.small i hi) hσ hb hTo hm hle' hfp' hf' hstw (hWrT y hy)⟩
      exact fall_wrk hκ hi (hok.small i hi) hσ hb hW hpairs (hhd i) hs0 hm hle' hfp' hf' e1 hstw (hWr y hy)
    · -- a jump taken
      intro s1 s' e1 hm hmo e' hf' hle' hjo hjt hcn
      obtain ⟨oc, od, of, hci, h0, h1, hpcs⟩ := hjt
      obtain ⟨soc, sod, sof⟩ := hsm _ _ _ hci
      have hle : s.mem ≤ s'.mem := Mem.le_trans hm.le hle'
      have hT1 : ∀ p ∈ K.F.sig.term, LTF (stOf s1.mem s1.fp) p.1 p.2 := fun p hp ↦ by
        rw [hm.fp]; exact Mode.LTF.mem hm.le (hT p hp)
      have hP1 : ∀ {σ : Val}, HonF img Cf s.fp σ → ParAt K.F.sig np (stOf s1.mem s1.fp) (Cf.fn.params.map σ) :=
        fun hσ ↦ (hPs hσ).mono (s := stOf s.mem s.fp) (s' := stOf s1.mem s1.fp) hm.le hm.fp
      rcases loopCodeC_jump hcode hcpre hci with ⟨-, hcj⟩ | ⟨hi', rfl, rfl, rfl⟩ | ⟨hi', rfl, rfl, rfl⟩
      · -- a call (a jump on a constant `0` is never taken)
        have hzc : Cf.X.zeroAt oc = false := by
          cases hzz : Cf.X.zeroAt oc
          · rfl
          · obtain ⟨v, hv, hv0⟩ := hcn _ _ _ hci
            exact absurd (rd_get hκ hm.fine soc (by rw [hm.fp]; exact hσ0.jc.zero _ hzz) hv) hv0
        by_cases hsfc : Cf.X.selfAt of = true
        swap
        · exact k s1 s' (he1 s1 e1) hm hmo e' hf' hle' (call_stepC hok hK hκ hU hi hpc hYs hs0 hat0 hxw hσ0 hT hjtR e1
            (he1 s1 e1) hm e' hf' hle' hjo hci h0 h1 hpcs hsz hcj hzc (by simpa using hsfc) (hcn _ _ _ hci) hCt)
        -- a jump in the frame: a branch's side, a `match`'s arm
        obtain ⟨hcj', hdn⟩ := callJ_self hcj hzc hsfc
        have hof1 : of ≠ 1 := fun h ↦ by rw [h, hsh.self1] at hsfc; cases hsfc
        have hlenX : ∀ o < K.code.length, Cf.X.entry + o < 2 ^ 30 := fun o ho ↦ by
          rw [hok.xentry, ← hok.fentry]; rw [hlen] at hend; omega
        have hpcs' : s'.pc < 2 ^ 30 := by omega
        have e1' : ((Cf.d.2.2.lookup (Cf.X.entry + i)).getD []).foldlM (Prover.Exec.runHint C) s = .ok s1 := by
          rw [hhd i]; exact e1
        obtain ⟨v, hv, hv0⟩ := hcn _ _ _ hci
        have hnoret : ∀ {σ : Val}, ¬ (if Cf.X.main then Cf.X.selfAt of = true ∧ Cf.X.pcAt od = some Cf.X.halt
            else od = 0 ∧ of = 1) := fun h ↦ by
          simp only [hsh.main, Bool.false_eq_true, ↓reduceIte] at h
          exact hof1 h.2
        obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, hh0, -, hW, hSm, hTo⟩ := hheap σ0 hσ0
        rcases core_jtaken hκ hok.spec hlenX hci hcj' hsfc hdn soc sod e1' hs0 hm hv hv0 h0 hpcs' hσ0 hpos hb hwp
          (hrwOf σ0 pre es vs rd hσ0 hb hh0) hW (hrwOfT σ0 pre es vs rd hσ0 hb hh0) hTo with ⟨hif, -⟩ | ⟨-, o, pos0, hpco, hio, hpos0, -⟩
        · exact absurd hif (hnoret (σ := σ0))
        have hol := hok.spec.lt hpos0
        cases hjo with
        | «local» t hnr hfp' hpc' hat' =>
          have hto : t = o := by rw [hok.fentry, ← hok.xentry] at hpc'; omega
          subst hto
          refine k s1 s' (he1 s1 e1) hm hmo e' hf' hle' (.move t hfp' hol (by rw [hpc', hok.fentry])
            (coreAt_of (by rw [hfp', hm.fp]; exact hxw) ⟨atF_mono (s := s') (Mem.le_refl _) rfl hat',
              fun o ho ↦ by rw [hfp', hm.fp]; exact written_mono hle (hentw o ho), fun σ hσ ↦ ?_⟩))
          rw [hfp', hm.fp] at hσ
          obtain ⟨pos, pre, es, vs, rd, hrd, hpos, hb, hwp, hh0, -, hW, hSm, hTo⟩ := hheap σ hσ
          rcases core_jtaken hκ hok.spec hlenX hci hcj' hsfc hdn soc sod e1' hs0 hm hv hv0 h0 hpcs' hσ hpos hb
            hwp (hrwOf σ pre es vs rd hσ hb hh0) hW (hrwOfT σ pre es vs rd hσ hb hh0) hTo with ⟨hif, -⟩ |
              ⟨-, o', pos', hpco', -, hpos', evs, es', rfl, hwp', hevs, hWr, hWrT⟩
          · exact absurd hif (hnoret (σ := σ))
          have ho' : o' = t := by omega
          subst ho'
          exact ⟨pos', pre ++ evs, es', vs, rd, hrd, hpos', by rw [List.append_assoc]; exact hb, hwp',
            by rw [List.append_assoc]; exact hh0, loopC_evM_pre hok _ (by rw [List.append_assoc]; exact hb),
            fun y hy ↦ (hWr y hy).mono hle', fun y hy ↦ (hSm y (semW_quiet hevs hy)).mono hle,
            fun y hy ↦ (hWrT y hy).mono hle'⟩
        | ret _ _ hr =>
          obtain ⟨c, hc⟩ := hr
          rw [hci, Option.some.injEq, OffsetInstruction.jump.injEq] at hc
          exact absurd hc.2.2 hof1
        | halt _ hfpo _ _ => exact absurd hfpo (by simp [hsh.fp1])
        | tail e _ hpc' => rw [hpc', hok.fentry, ← hok.xentry] at hpco; omega
        | call G t _ _ hG _ _ _ =>
          have h := sigsOut_get hsh.sigsOut (by rw [hlen]; exact hol)
          simp only [Bool.or_eq_true, Nat.beq_eq] at h
          rcases h with h | h
          · omega
          rw [hpco, hok.xentry, ← hok.fentry] at hG
          rw [hG] at h
          cases h
      swap
      · -- the return
        have hrj : ∃ c, K.code[i]? = some (.jump c 0 1) := ⟨_, hci⟩
        cases hjo with
        | «local» t hnr => exact absurd hrj hnr
        | halt hnr => exact absurd hrj hnr
        | tail e hnr => exact absurd hrj hnr
        | call G' t hnr => exact absurd hrj hnr
        | ret hregs hrf _ =>
          obtain ⟨hretw, hrtk⟩ := hrf
          refine k s1 s' (he1 s1 e1) hm hmo e' hf' hle' (.ret _ hci (by omega) h0 h1 ?_)
          obtain ⟨pos, pre, es, vs, rd, rfl, hpos, hb, hwp, hh0, -, hW, hSm, hTo⟩ := hheap σ0 hσ0
          obtain ⟨hreads, hposts⟩ := loopC_heap hok hb hh0 (hσ0.res hxw) (hPs hσ0) hT
          obtain ⟨as, hpairs, hevR, hpr⟩ := pair_retL hok.spec hpos hci hrz hsh.self1 hsh.pc0 hwp (readsAt_of_C hreads)
          rw [hhd i] at hpairs
          have W1 : ∀ x, WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ es) x → WrK s1.mem x := by
            intro x hx
            rcases hpr x hx with h | ⟨a, ha, hfa, hma, hwa⟩
            · exact (hW _ h).mono hm.le
            · exact flow_wrk hκ e1 hs0 hm hpairs ha hfa
                (fun q hq ↦ hσ0.ptr _ _ hb a q (List.mem_append_right _ hma) hq) hwa
          obtain ⟨-, -, hvs⟩ := hselfs hσ0 hb
          subst hvs
          -- the own tokens' heap cells, by the token pass's guarantees
          have hHout : HTokOut img Cf.frame.tsig.h Cf.frame.tsig.np Cf.frame.tsig.nr s1.mem s1.fp := by
            obtain ⟨hreadsT, hpostsT⟩ := loopC_heapT hok hb hh0 (hσ0.res hxw) (hPs hσ0) hT
            have hprT := pair_retLT (sigOf := sigK true Cf.sigOfF) hok.specT rfl hpos hci hrz hsh.self1 hsh.pc0 hwp
              (readsAt_of_C hreadsT)
            have hwsV : wsAt img s1.fp (Cf.fn.params.length + ([] : List V).length) =
                Cf.fn.params.map σ0 ++ ([] : List V).map σ0 := by
              simpa using wsAt_eq (List.length_map _) (fun b hb' ↦ by rw [hm.fp]; exact hws0 hσ0 b hb')
            have h := htokOut_of rfl hwsV hpostsT fun y hy ↦ (hTo y (hprT y hy)).mono hm.le
            have h0 : ([] : List V).length = retN Cf.fn.body := (retN_loopBB hok.body).symm
            rw [h0] at h
            exact htokOut_own hok.tsigH h
          refine (postAt_own hCt hok.hc).mpr ⟨?_, fun S hS y hy ↦ ?_, hrtk, hHout⟩
          swap
          · -- the semantic contract's return set, by this last iteration
            rw [(hσ0.sem.own S hS).1, (hσ0.sem.own S hS).2 _ _ hb, List.length_nil, Nat.add_zero,
              wsAt_eq (List.length_map _) (fun b hb' ↦ by rw [hm.fp]; exact hws0 hσ0 b hb')] at hy
            rcases hσ0.sem.ret (pre ++ es) [] S hb hS y (by simpa using hy) with h | h | ⟨hn, -⟩
            · exact W1 y h.writtenC
            · exact (hSm y (semW_quiet hevR h)).mono hm.le
            · exact absurd hn (loopC_noFaNeed hok)
          simp only [PostOkW, List.map_nil, List.append_nil] at hposts
          have hu1 : s1.mem.used ≤ 2 ^ κ := le_trans hle'.used
            (hU s _ s1 s' hYs (by rw [hpc]; exact hK.ops i hi) (he1 s1 e1) hm e')
          have hX1 : ExpM K.F.sig (expCells K.F.sig) (stOf s1.mem s1.fp) := by
            rw [hm.fp]
            exact expM_of hκ hm.fine.agree hs0.fp (hok.fsig ▸ hxwE)
              (fun o ho ↦ written_mono hm.le (hwE o ho)) _
          exact retAll_of_wrkP hs (hP1 hσ0) hT1 hX1 (fun c hc ↦ W1 _ (hposts.1.1 c hc))
            (fun r hr x hx ↦ W1 x (hposts.1.2 r hr x hx)) (rdM_img hκ rfl hm.fine.agree hu1)
            fun x hx ↦ W1 x (hposts.2.1 x hx)
      · -- the tail call
        obtain ⟨pos, pre, es, vs, rd, rfl, hpos, hb, hwp, hh0, -, hW, hSm, hTo⟩ := hheap σ0 hσ0
        obtain ⟨c, f, args, pos', hcm, hloc, ⟨t0, ht0, hentT⟩, -, hrn, as, hpairs, hsplit⟩ :=
          pair_tailL hok.spec hpos hci htz htnz htsf htnx htod
        have hrw0 := hrwOf σ0 pre es vs (rdOf img) hσ0 hb hh0
        have hrw0C := (loopC_heap hok hb hh0 (hσ0.res hxw) (hPs hσ0) hT).1
        have hrw0T := hrwOfT σ0 pre es vs (rdOf img) hσ0 hb hh0
        obtain ⟨evs, cs, es', heq, hwp', hcs, -, hevQ, hW', hTq⟩ := hsplit hwp hrw0
        -- the tail `JUMP` enters the loop's own entry, which names it
        have hfn : f = Cf.fn.id := by
          rw [htpc, Option.some.injEq] at ht0
          subst ht0
          have := entOk_spec hentT
          rw [entOk_spec hentS, Option.some.injEq] at this
          exact this.symm
        subst hfn
        rw [hbody] at hcm
        obtain ⟨rfl, rfl⟩ := loopB_callIf hpre0 hcm
        -- its condition nonzero: the call entered
        obtain ⟨v, hv, hv0⟩ := hcn _ _ _ hci
        have hcond := hσ0.jc.cond _ _ hb c (by rw [heq]; simp)
        rw [hloc] at hcond
        have hσc : σ0 c ≠ 0 := by
          have := rd_get hκ hm.fine soc (by rw [hm.fp]; exact hcond) hv
          rw [← this]; exact hv0
        simp only [hσc, ↓reduceIte] at heq
        obtain ⟨E0, hpe, hvs⟩ := hselfs hσ0 hb
        simp only [hσc, ↓reduceIte] at hpe
        subst hvs
        have hes' : es' = [] := by
          rw [Bridge.retNil_eq hrn, walk_ret_cons, Out.ret.injEq] at hwp'
          exact hwp'.1.symm
        subst hes'
        -- the next frame, of the honest tree
        have hcl0 : (calls (pre ++ es))[(calls E0).length]? = some ⟨Cf.fn.id, args, [], true⟩ ∧
            (calls E0).length + 1 = (calls (pre ++ es)).length := by
          rw [hpe]
          simp [calls, List.filterMap_append, List.filterMap_cons, Ev.call?]
        have hfetch := (hok.fetch i _ hci).1
        rw [← hok.xentry] at hfetch
        obtain ⟨S, hS0, hS30, hq, hn0, hn1, hnargs⟩ := hσ0.tail _ _ hb _ _ hcl0.1 hcl0.2 i _ _ _
          (by rw [hok.xlen]; exact hi) soc sod sof hfetch htnx
        have hfpS : s'.fp = s.fp + S := by
          have := rd_get hκ hm.fine sof (by rw [hm.fp]; exact hq) h1
          have h2 := hf'.fp
          have h3 := hs0.fp
          unfold maxCells at h2 h3
          exact gpow_inj (by omega) (by omega) (pow_of_ofK this)
        have hpe' : s'.pc = K.F.entry := by
          have := rd_get hκ hm.fine sod (by rw [hm.fp]; exact hσ0.jc.pcw _ _ htpc) h0
          have hb' := hok.xentry ▸ hok.fentry ▸ hsh.len
          rw [← hok.xentry]
          exact gpow_inj (by omega) (by rw [hok.xentry, ← hok.fentry]; omega) (pow_of_ofK this)
        have hWc : ∀ x, WrittenC Cf.sigOf Cf.H (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ evs) x → WrK s'.mem x := by
          intro x hx
          rcases hW' x hx with h | ⟨a, ha, hfa, hma, hwa⟩
          · exact (hW _ h).mono hle
          · rw [hhd i] at hpairs
            exact (flow_wrk hκ e1 hs0 hm hpairs ha hfa (fun q hq ↦ hσ0.ptr _ _ hb a q
              (by rw [heq]; simp [hma]) hq) hwa).mono hle'
        -- the semantic contract across the tail call: the next iteration's entry set, written at the call, and
        -- this iteration's return set, once the next one's is
        have heq' : es = evs ++ Ev.inK c :: Ev.call Cf.fn.id args [] :: cs.map Ev.atom := by simpa using heq
        have hbT : walk σ0 Cf.fn.body =
            .ret ((pre ++ (evs ++ [Ev.inK c])) ++ Ev.call Cf.fn.id args [] :: (cs.map Ev.atom ++ [])) [] := by
          rw [hb, heq']; simp
        have hwsN : ∀ b < args.length, Rd img s'.fp (2 + b) = some (slotW (args.map σ0) b) := fun b hb' ↦ by
          rw [hfpS, hnargs b hb', slotW_get (by simpa using hb')]; simp
        have hSemT : SemPre img (Cf.sm Cf.fn.id) s'.mem s'.fp := fun S hS y hy ↦ by
          obtain ⟨hnp', -, hpre⟩ := hσ0.sem.tail _ _ _ _ S hbT hS
          rw [hnp', wsAt_eq (by simp) hwsN] at hy
          rcases hpre y hy with h | h | h
          · exact hWc y (writtenC_noAtom (e := Ev.inK c) (pre := pre ++ evs) (fun a h ↦ by cases h)
              (fun f a r h ↦ by cases h) (by simpa [List.append_assoc] using h.writtenC (rd := rdOf img)))
          · exact (hSm y (semW_quiet (quiet_app hevQ (quiet_inK_cons quiet_nil)) h)).mono hle
          · -- a cell of the frame's runs, written in the walk's state at the tail call
            exact fas_wrk hok.fat harm hacc hi (by rw [hi', hcode]; simp) hAtF hle hf' hσ0.toHonB hb hS
              (fun e he ↦ by
                rw [heq']
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
                rcases he with h | h | h
                · exact .inl h
                · exact .inr (.inl h)
                · exact .inr (.inr (.inl h))) h
        -- the token pass before the tail call, and the next iteration's tokens' heap cells
        have hTq' : ∀ x, TokC Cf.sigOfF Cf.hF (rdOf img) σ0 (Cf.fn.params.map σ0) (pre ++ (evs ++ [Ev.inK c])) x →
            TokC Cf.sigOfF Cf.hF (rdOf img) σ0 (Cf.fn.params.map σ0) pre x := fun x hx ↦
          hTq (sigK true Cf.sigOfF) (Cf.hF.atK true) rfl Cf.readT_atK hrw0T x
            (writtenC_noAtom (e := Ev.inK c) (pre := pre ++ evs) (fun a h ↦ by cases h) (fun f a r h ↦ by cases h)
              (by simpa [List.append_assoc] using hx))
        have hwsA : wsAt img s'.fp args.length = args.map σ0 := wsAt_eq (by simp) hwsN
        have hHinN : HTokIn img Cf.frame.tsig.h Cf.frame.tsig.np s'.mem s'.fp := by
          have h := htokIn_call rfl hwsA (hrw0T (evs ++ [Ev.inK c]) (.call Cf.fn.id args []) (cs.map Ev.atom)
            (by rw [heq']; simp) (evM_of_quiet (quiet_app hevQ (quiet_inK_cons quiet_nil))))
            fun y hy ↦ (hTo y (hTq' y hy)).mono hle
          rw [CFun.sigOfF_self, hargs] at h
          exact htokIn_ownR hok.tsigH h
        have tailS : EntryFr img Cf.frame.sig Cf.frame.tsig s' → ∀ {A B D : Prop},
            A ∧ B ∧ D ∧ Mode.BackM s'.mem K.F.sig s1.fp s'.fp ∧ Mode.Holds s' (entryAbs K.E K.F.sig) →
            A ∧ B ∧ D ∧ Mode.Back Ct K.F.entry K.F.sig s'.mem s1.fp s'.fp ∧
              Mode.PreAt Ct K.E K.F.entry K.F.sig s' := fun hentry _ _ _ h ↦ by
          refine ⟨h.1, h.2.1, h.2.2.1, fun m' h1' h2' h3' h4' hP ↦ ?_,
            (preAt_own hCt hok.hc).mpr ⟨h.2.2.2.2, hSemT, hentry.tk, hHinN⟩⟩
          obtain ⟨hR, hSN, -, hHoutN⟩ := (postAt_own hCt hok.hc).mp hP
          -- this iteration's tokens' heap cells: the token pass's guarantees, the next iteration's among them
          have hHoutB : HTokOut img Cf.frame.tsig.h Cf.frame.tsig.np Cf.frame.tsig.nr m' s1.fp := by
            obtain ⟨-, hpostsT⟩ := loopC_heapT hok hb hh0 (hσ0.res hxw) (hPs hσ0) hT
            have hwsV : wsAt img s1.fp (Cf.fn.params.length + ([] : List V).length) =
                Cf.fn.params.map σ0 ++ ([] : List V).map σ0 := by
              simpa using wsAt_eq (List.length_map _) (fun b hb' ↦ by rw [hm.fp]; exact hws0 hσ0 b hb')
            have hN := htokOut_ownR hok.tsigH hHoutN
            have h := htokOut_of rfl hwsV hpostsT fun y hy ↦ by
              have hy' : TokC Cf.sigOfF Cf.hF (rdOf img) σ0 (Cf.fn.params.map σ0)
                  (pre ++ (evs ++ [Ev.inK c]) ++ Ev.call Cf.fn.id args [] :: cs.map Ev.atom) y := by
                rw [heq'] at hy; simpa using hy
              refine resume_tok (Mem.le_trans hle h1') hTo hTq' hcs (fun hwe ↦ hN y ?_) hy'
              rw [retN_loopBB hok.body, Nat.add_zero, show Cf.fn.params.length = args.length from hargs.symm, hwsA]
              simpa [EvW, sigK, CFun.sigOfF_self] using hwe
            have h0 : ([] : List V).length = retN Cf.fn.body := (retN_loopBB hok.body).symm
            rw [h0] at h
            exact htokOut_own hok.tsigH h
          refine (postAt_own hCt hok.hc).mpr ⟨h.2.2.2.1 m' h1' h2' h3' h4' hR, fun S hS y hy ↦ ?_,
            fun o ho ↦ (by rw [hok.tout0] at ho; cases ho), hHoutB⟩
          obtain ⟨hnp', hnr', -⟩ := hσ0.sem.tail _ _ _ _ S hbT hS
          rw [(hσ0.sem.own S hS).1, (hσ0.sem.own S hS).2 _ _ hb, List.length_nil, Nat.add_zero,
            wsAt_eq (List.length_map _) (fun b hb' ↦ by rw [hm.fp]; exact hws0 hσ0 b hb')] at hy
          have hPN : ParAt K.F.sig np (stOf m' s'.fp) (args.map σ0) :=
            (parAt_of (G := K.F.sig) hκ hf'.agree hf'.fp (fun o ho ↦ hentry.w o (hok.fsig ▸ ho))
              (by rw [← hargs]; exact hwsN)).mono (s := stOf s'.mem s'.fp) (s' := stOf m' s'.fp) h1' rfl
          rcases hσ0.sem.ret (pre ++ es) [] S hb hS y (by simpa using hy) with h | h | ⟨hn, -⟩
          rotate_left 2
          · exact absurd hn (loopC_noFaNeed hok)
          · -- written by the path: before the tail call, or the next iteration's guaranteed cells and runs
            rw [heq', ← List.append_assoc] at h
            rcases h with h | ⟨e, he, hw⟩
            · exact (hWc y (.inl (.inl h))).mono h1'
            rcases List.mem_append.mp he with he | he
            · exact (hWc y (WrittenS.writtenC (.inr ⟨e, he, hw⟩))).mono h1'
            rcases List.mem_cons.mp he with rfl | he
            · cases hw
            rcases List.mem_cons.mp he with rfl | he
            · have hsigf : Cf.sigOf Cf.fn.id = Cf.H.sig := CFun.sigOf_self _
              simp only [EvWS, List.append_nil] at hw
              rw [hsigf] at hw
              exact postSet_of_retAllP hs hPN hR (rdM_memRd m' (rdOf img)).rdW y (.inl hw)
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
              exact absurd hw.2 (no_writes_of_stopL (hcs a ha))
          · -- given by a contract: before the tail call, or the next iteration's return set
            rw [heq', show pre ++ (evs ++ Ev.inK c :: Ev.call Cf.fn.id args [] :: cs.map Ev.atom) =
              pre ++ (evs ++ [Ev.inK c]) ++ Ev.call Cf.fn.id args [] :: cs.map Ev.atom by simp] at h
            rcases semW_resume (quiet_app hevQ (quiet_inK_cons quiet_nil)) h with h | ⟨S', hS', hy'⟩
            · exact ((hSm y h).mono hle).mono h1'
            · rw [hS, Option.some.injEq] at hS'
              subst hS'
              refine hSN S hS y ?_
              rw [hnp', hnr', Nat.add_zero, wsAt_eq (by simp) hwsN]
              simpa using hy'
        have hout : EntryFr img Cf.frame.sig Cf.frame.tsig s' → Out Ct K (CoreAt img Cf K.code) i s1 s' := fun hentry ↦
          .tail hok.sigE fun hTE ↦ tailS hentry <| tail_nextC (c := c) (args := args) hok hκ hs0.fp hm.fp hm.le hf' hle'
            (hU s _ s1 s' hYs (by rw [hpc]; exact hK.ops i hi) (he1 s1 e1) hm e') hfpS hS30
            hpe' hentry (by rw [hfpS, hm.fp]; exact hn0) (by rw [hfpS, hm.fp]; exact hn1) hTE (hjtR s' hle) hwE
            (fun o ho ↦ (hso o ho).2) hsh.ent0 hsh.ent1 hb hh0 (hσ0.res hxw) hσ0.gl (by simpa using heq) hrw0C hWc
            (fun x hx ↦ (hTo x (hTq' x (TokC.mono_es (fun e he ↦
              List.mem_append.mpr ((List.mem_append.mp he).imp_right (List.mem_append_left _))) hx))).mono hle)
            (fun k hk ↦ hnargs k hk)
            hargs (hPs hσ0) hT
            (expM_of hκ hf'.agree hs0.fp (hok.fsig ▸ hxwE) (fun o ho ↦ written_mono hle (hwE o ho)) _)
            (expM_next hκ hf'.agree hf'.fp (hok.fsig ▸ hxwE) (fun o ho ↦ hentry.w o (hok.fsig ▸ ho))
              fun o ho ↦ by
                obtain ⟨k, rfl, hk⟩ := tailPass_spec hbody ho
                have hkl : k < args.length := (List.getElem?_eq_some_iff.mp hk).1
                rw [hfpS, hnargs k hkl, show args[k] = V.n k from (List.getElem?_eq_some_iff.mp hk).2,
                  ← hσ0.par k (by omega)]) hcs
            fun b hb ↦ by
              obtain ⟨k, hk, hka⟩ := tailPass_spec hbody hb
              obtain rfl : k = b := by omega
              exact hka
        cases hjo with
        | ret _ _ hr =>
          obtain ⟨c', hc'⟩ := hr
          rw [hci, Option.some.injEq, OffsetInstruction.jump.injEq] at hc'
          exact absurd hc'.2.1 htod
        | «local» t _ hfp' _ _ =>
          exfalso
          rw [hfpS, hm.fp] at hfp'
          omega
        | halt _ h1' _ => simp [hsh.fp1] at h1'
        | call G' t _ _ hsig hentry _ _ =>
          have hT : Cf.frame.tsigAt s'.pc = Cf.frame.tsig := by rw [hpe']; exact hok.tsigE
          rw [hpe', hok.fsigs, hok.sigE, Option.some.injEq] at hsig
          subst hsig
          rw [hT] at hentry
          exact k s1 s' (he1 s1 e1) hm hmo e' hf' hle' (hout (hok.fsig ▸ hentry))
        | tail e _ _ _ hentry _ _ _ =>
          exact k s1 s' (he1 s1 e1) hm hmo e' hf' hle' (hout hentry)

/-- **A loop helper with calls on the core route meets its frame interface**, from the kernel's checks. -/
theorem fnSpecC_of_loopC {K : Mode.Cert} {Cf : CFun} (hok : LoopOkC K Cf) : Mode.FnSpecC K Cf :=
  fun _ _ hC ha hK _ _ _ _ hκ hY hH hU hCt hTk ↦ frameSpec_loopC hok hC ha hK hκ hY hH hU hCt hTk

end

end LeanVM.Guest.CoreMode
