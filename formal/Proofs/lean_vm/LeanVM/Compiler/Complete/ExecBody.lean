/-
  LeanVM.Compiler.Complete.ExecBody

  The block induction of one instance's tracked walk: every placed block runs tracked, given each
  control statement's tracked run from its blocks'.
-/

module

public import LeanVM.Compiler.Complete.ExecIte

/-!
# The block induction

`Run.lean`'s structural induction, tracked: a block is a statement then a block (`tl_cons`) or
empty (`tl_nil`); an instruction (`ts_op`) and a return (`ts_ret`) are tracked by A1's statements;
a branch runs tracked given its two blocks, a chain given its arms' blocks, and the calls, a loop
helper's closing call, a fused dispatch and `main`'s end as given.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section


/-! ## The call sites and dispatches of a block -/

theorem callSites_cons (s : PStmt) (ss : List PStmt) : callSites (s :: ss) = callSites [s] ++ callSites ss := by
  cases s <;> simp [callSites]

theorem dispatchSites_cons (s : PStmt) (ss : List PStmt) :
    dispatchSites (s :: ss) = dispatchSites [s] ++ dispatchSites ss := by
  cases s <;> simp [dispatchSites]

theorem loopNexts_cons (s : PStmt) (ss : List PStmt) : loopNexts (s :: ss) = loopNexts [s] ++ loopNexts ss := by
  cases s <;> simp [loopNexts]

theorem loopNextsArms_sub : ∀ {pas : List (List PStmt)} {pa : List PStmt}, pa ∈ pas →
    ∀ g ∈ loopNexts pa, g ∈ loopNextsArms pas
  | _ :: _, _, h, g, hg => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [loopNextsArms, hg]
      · simp [loopNextsArms, loopNextsArms_sub h g hg]

theorem loopNextsStages_sub : ∀ {sts : List (List (List PStmt))} {st : List (List PStmt)}, st ∈ sts →
    ∀ g ∈ loopNextsArms st, g ∈ loopNextsStages sts
  | _ :: _, _, h, g, hg => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [loopNextsStages, hg]
      · simp [loopNextsStages, loopNextsStages_sub h g hg]

theorem callSitesArms_sub : ∀ {pas : List (List PStmt)} {pa : List PStmt}, pa ∈ pas →
    ∀ c ∈ callSites pa, c ∈ callSitesArms pas
  | _ :: _, _, h, c, hc => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [callSitesArms, hc]
      · simp [callSitesArms, callSitesArms_sub h c hc]

theorem callSitesStages_sub : ∀ {sts : List (List (List PStmt))} {st : List (List PStmt)}, st ∈ sts →
    ∀ c ∈ callSitesArms st, c ∈ callSitesStages sts
  | _ :: _, _, h, c, hc => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [callSitesStages, hc]
      · simp [callSitesStages, callSitesStages_sub h c hc]

theorem dispatchSitesArms_sub : ∀ {pas : List (List PStmt)} {pa : List PStmt}, pa ∈ pas →
    ∀ d ∈ dispatchSites pa, d ∈ dispatchSitesArms pas
  | _ :: _, _, h, d, hd => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [dispatchSitesArms, hd]
      · simp [dispatchSitesArms, dispatchSitesArms_sub h d hd]

theorem dispatchSitesStages_sub : ∀ {sts : List (List (List PStmt))} {st : List (List PStmt)}, st ∈ sts →
    ∀ d ∈ dispatchSitesArms st, d ∈ dispatchSitesStages sts
  | _ :: _, _, h, d, hd => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [dispatchSitesStages, hd]
      · simp [dispatchSitesStages, dispatchSitesStages_sub h d hd]

theorem tablesOf_cons (s : PStmt) (ss : List PStmt) : tablesOf (s :: ss) = tablesOf [s] ++ tablesOf ss := by
  cases s <;> simp [tablesOf]

theorem tablesArms_sub : ∀ {pas : List (List PStmt)} {pa : List PStmt}, pa ∈ pas →
    ∀ t ∈ tablesOf pa, t ∈ tablesArms pas
  | _ :: _, _, h, t, ht => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [tablesArms, ht]
      · simp [tablesArms, tablesArms_sub h t ht]

theorem tablesStages_sub : ∀ (fs : List ℕ) {sts : List (List (List PStmt))} {st : List (List PStmt)}, st ∈ sts →
    ∀ t ∈ tablesArms st, t ∈ tablesStages fs sts
  | _, _ :: _, _, h, t, ht => by
      rcases List.mem_cons.mp h with rfl | h
      · simp [tablesStages, ht]
      · simp [tablesStages, tablesStages_sub _ h t ht]

namespace IW

variable (X : IW)

/-- The call sites, dispatches, loop helper closing calls and jump tables of a block are the
function's. -/
def InB (ps : List PStmt) : Prop :=
  (∀ c ∈ callSites ps, c ∈ callSites X.pf.fn.body) ∧ (∀ d ∈ dispatchSites ps, d ∈ dispatchSites X.pf.fn.body) ∧
    (∀ g ∈ loopNexts ps, g ∈ loopNexts X.pf.fn.body) ∧ ∀ t ∈ tablesOf ps, t ∈ tablesOf X.pf.fn.body

variable {X}

theorem InB.cons {s : PStmt} {ss : List PStmt} (h : X.InB (s :: ss)) : X.InB [s] ∧ X.InB ss :=
  ⟨⟨fun c hc => h.1 c (by rw [callSites_cons]; exact List.mem_append_left _ hc),
      fun d hd => h.2.1 d (by rw [dispatchSites_cons]; exact List.mem_append_left _ hd),
      fun g hg => h.2.2.1 g (by rw [loopNexts_cons]; exact List.mem_append_left _ hg),
      fun t ht => h.2.2.2 t (by rw [tablesOf_cons]; exact List.mem_append_left _ ht)⟩,
    ⟨fun c hc => h.1 c (by rw [callSites_cons]; exact List.mem_append_right _ hc),
      fun d hd => h.2.1 d (by rw [dispatchSites_cons]; exact List.mem_append_right _ hd),
      fun g hg => h.2.2.1 g (by rw [loopNexts_cons]; exact List.mem_append_right _ hg),
      fun t ht => h.2.2.2 t (by rw [tablesOf_cons]; exact List.mem_append_right _ ht)⟩⟩

theorem InB.ite {h : List LHint} {c bdest sfp : Cell} {zero : List PStmt} {hasElse : Bool} {edest one : Cell}
    {nonzero : List PStmt} (hb : X.InB [.ite h c bdest sfp zero hasElse edest one nonzero]) :
    X.InB zero ∧ X.InB nonzero :=
  ⟨⟨fun c hc => hb.1 c (by simp [callSites, hc]), fun d hd => hb.2.1 d (by simp [dispatchSites, hd]),
      fun g hg => hb.2.2.1 g (by simp [loopNexts, hg]), fun t ht => hb.2.2.2 t (by simp [tablesOf, ht])⟩,
    ⟨fun c hc => hb.1 c (by simp [callSites, hc]), fun d hd => hb.2.1 d (by simp [dispatchSites, hd]),
      fun g hg => hb.2.2.1 g (by simp [loopNexts, hg]), fun t ht => hb.2.2.2 t (by simp [tablesOf, ht])⟩⟩

theorem InB.chain {h : List LHint} {join x entry one sfp : Cell} {firsts : List ℕ}
    {stages : List (List (List PStmt))} (hb : X.InB [.chain h join x entry one sfp firsts stages]) :
    ∀ st ∈ stages, ∀ pa ∈ st, X.InB pa := fun _ hst _ hpa =>
  ⟨fun c hc => hb.1 c (by simp [callSites, callSitesStages_sub hst c (callSitesArms_sub hpa c hc)]),
    fun d hd => hb.2.1 d (by
      simp [dispatchSites, dispatchSitesStages_sub hst d (dispatchSitesArms_sub hpa d hd)]),
    fun g hg => hb.2.2.1 g (by simp [loopNexts, loopNextsStages_sub hst g (loopNextsArms_sub hpa g hg)]),
    fun t ht => hb.2.2.2 t (by simp [tablesOf, tablesStages_sub firsts hst t (tablesArms_sub hpa t ht)])⟩

variable (X)

open Classical in
/-- The calls after which the callee finds its slots written (`CallTab`), for `callsL`. -/
noncomputable def okT (oc : Option Cell) (g : FnId) : Bool := decide (X.CallTab oc g)

variable {X} in
theorem okT_iff {oc : Option Cell} {g : FnId} : X.okT oc g = true ↔ X.CallTab oc g := by simp [okT]

variable (ck : List (Opcode → ℕ)) (kret khalt : Prop)

/-- **What the block induction rests on**, at one instance. -/
structure BodyHyps : Prop where
  ok : X.Ok
  drain : DrainStmt
  op : OpTrackedStmt
  head : HeadTrackedStmt
  jump : JumpTrackedStmt
  ret : kret → ∃ rpc rfp, retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ rpc, g ^ rfp⟩ ∧
    rpc < X.C.ops.size ∧ rfp < maxCells
  /-- The bump pointer once every callee ran is the instance's end (a loop helper's closing call
  untaken). -/
  fnx : (X.W.core.loop X.f = true → ∀ c ∈ (calls X.es).getLast?, c.taken = false) →
    X.nxtOf X.bufs.length (calls X.es).length =
      X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop)
  /-- The returned values' cells. -/
  frets : ∀ k (hk : k < X.vs.length), cellP X.pf.locs X.vs[k] = some (2 + X.tf.core.params.length + k)
  ite : ∀ (h : List LHint) (c bdest sfp : Cell) (zero : List PStmt) (hasElse : Bool) (edest one : Cell)
    (nonzero : List PStmt), X.TL ck X.Fin kret khalt zero → X.TL ck X.Fin kret khalt nonzero →
    X.TS ck X.Fin kret khalt (.ite h c bdest sfp zero hasElse edest one nonzero)
  chain : ∀ (h : List LHint) (join x entry one sfp : Cell) (firsts : List ℕ)
    (stages : List (List (List PStmt))),
    (∀ t ∈ tablesOf [.chain h join x entry one sfp firsts stages], t ∈ tablesOf X.pf.fn.body) →
    (∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa) →
    X.TS ck X.Fin kret khalt (.chain h join x entry one sfp firsts stages)
  call : ∀ (h : List LHint) (c : CallSite), c ∈ callSites X.pf.fn.body → X.CallTab (some c.oc) c.callee →
    X.TS ck X.Fin kret khalt (.call h c)
  loop : ∀ (h : List LHint) (callee : FnId) (nfp entry oc one : Cell) (args : List Cell)
    (consts : List (ℕ × ℕ × ℕ × ℕ)), callee ∈ loopNexts X.pf.fn.body →
    X.TS ck X.Fin kret khalt (.loopNext h callee nfp entry oc one args consts)
  disp : ∀ (h : List LHint) (callees : List FnId) (nfp joinCell x entry one sfp : Cell) (first : ℕ)
    (args rets : List Cell), (callees, nfp, x) ∈ dispatchSites X.pf.fn.body →
    (first, callees.map some) ∈ tablesOf X.pf.fn.body → (∀ g ∈ callees, X.CallTab none g) →
    X.TS ck X.Fin kret khalt (.dispatch h callees nfp joinCell x entry one sfp first args rets)
  halt : ∀ (h : List LHint) (one dest : Cell), X.TS ck X.Fin kret khalt (.halt h one dest)

variable {X ck kret khalt}

mutual
/-- **A placed statement of the function runs tracked.** -/
theorem stmt_tracked (H : X.BodyHyps ck kret khalt) : ∀ s : PStmt, X.InB [s] → s.callsB X.okT = true →
    X.TS ck X.Fin kret khalt s
  | .op h o, _, _ => ts_op X H.ok H.op ck X.Fin kret khalt h o
  | .ite h c bdest sfp zero hasElse edest one nonzero, hb, hc => by
      simp only [PStmt.callsB, Bool.and_eq_true] at hc
      exact H.ite h c bdest sfp zero hasElse edest one nonzero (block_tracked H zero hb.ite.1 hc.1)
        (block_tracked H nonzero hb.ite.2 hc.2)
  | .chain h join x entry one sfp firsts stages, hb, hc =>
      H.chain h join x entry one sfp firsts stages hb.2.2.2 (stages_tracked H stages hb.chain hc)
  | .call h c, hb, hc => H.call h c (hb.1 c (by simp [callSites])) (okT_iff.mp hc)
  | .loopNext h callee nfp entry oc one args consts, hb, _ =>
      H.loop h callee nfp entry oc one args consts (hb.2.2.1 _ (by simp [loopNexts]))
  | .dispatch h callees nfp joinCell x entry one sfp first args rets, hb, hc =>
      H.disp h callees nfp joinCell x entry one sfp first args rets (hb.2.1 _ (by simp [dispatchSites]))
        (hb.2.2.2 _ (by simp [tablesOf])) fun g hg => okT_iff.mp (List.all_eq_true.mp hc g hg)
  | .ret h one, _, _ => ts_ret X H.ok H.head H.jump ck kret khalt H.ret H.fnx H.frets h one
  | .halt h one dest, _, _ => H.halt h one dest

/-- **A placed block of the function runs tracked.** -/
theorem block_tracked (H : X.BodyHyps ck kret khalt) : ∀ ps : List PStmt, X.InB ps → callsL X.okT ps = true →
    X.TL ck X.Fin kret khalt ps
  | [], _, _ => tl_nil X H.ok H.drain ck X.Fin kret khalt
  | s :: ss, hb, hc => by
      simp only [callsL, Bool.and_eq_true] at hc
      exact tl_cons X H.ok H.drain (stmt_tracked H s hb.cons.1 hc.1) (block_tracked H ss hb.cons.2 hc.2)

/-- The arms' blocks of a chain's stages run tracked. -/
theorem stages_tracked (H : X.BodyHyps ck kret khalt) :
    ∀ sts : List (List (List PStmt)), (∀ st ∈ sts, ∀ pa ∈ st, X.InB pa) → callsSg X.okT sts = true →
      ∀ st ∈ sts, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa
  | [], _, _ => fun _ h => nomatch h
  | st :: sts, hb, hc => fun st' hst => by
      simp only [callsSg, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hst with h | h
      · rw [h]; exact arms_tracked H st (hb st List.mem_cons_self) hc.1
      · exact stages_tracked H sts (fun st'' h'' => hb st'' (List.mem_cons_of_mem _ h'')) hc.2 st' h

/-- A stage's arms' blocks run tracked. -/
theorem arms_tracked (H : X.BodyHyps ck kret khalt) :
    ∀ pas : List (List PStmt), (∀ pa ∈ pas, X.InB pa) → callsA X.okT pas = true →
      ∀ pa ∈ pas, X.TL ck X.Fin kret khalt pa
  | [], _, _ => fun _ h => nomatch h
  | pa :: pas, hb, hc => fun pa' hpa => by
      simp only [callsA, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hpa with h | h
      · rw [h]; exact block_tracked H pa (hb pa List.mem_cons_self) hc.1
      · exact arms_tracked H pas (fun p hp => hb p (List.mem_cons_of_mem _ hp)) hc.2 pa' h
end

theorem InB.body : X.InB X.pf.fn.body := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **The function's body runs tracked**, each call's callee finding its slots written. -/
theorem body_tracked (H : X.BodyHyps ck kret khalt) (hc : callsL X.okT X.pf.fn.body = true) :
    X.TL ck X.Fin kret khalt X.pf.fn.body :=
  block_tracked H _ .body hc

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.body_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.body_tracked
