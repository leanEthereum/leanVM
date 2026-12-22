/-
  LeanVM.Compiler.Check.Complete.Fast.WalkF

  The fast walk against the walk of `checkC`.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.Steps
public import LeanVM.Compiler.Check.Complete.Frame.Slices

/-!
# What the fast walk accepts, the walk of `checkC` accepts

From related states (`Rel`): what the walk tries first and may refuse (`closeS`, `openAt`) gives related results in both
directions, what it must accept (`ckS`, `ckL`, ...) in one: where the fast one gives a result, the other gives a related
one.
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler

@[expose] public section

variable {e : FEnv} {f : FSt} {s : CSt}

/-! ## The relation, its lemmas as fields -/

theorem Rel.known (h : Rel f s) (v : V) : f.known v = s.known v := known_eq h v
theorem Rel.fr (h : Rel f s) (e : FEnv) (n : Nat) : Fast.fr e f n = CheckC.fr e.env s n := fr_eq h n
theorem Rel.isOne (h : Rel f s) (n : Nat) : Fast.isOne f n = CheckC.isOne s n := isOne_eq h n
theorem Rel.isFp (h : Rel f s) (e : FEnv) (n : Nat) : Fast.isFp e f n = CheckC.isFp e.env s n := isFp_eq h n
theorem Rel.atCell (h : Rel f s) (e : FEnv) (v : V) (x : Nat) : Fast.atCell e f v x = CheckC.atCell e.env s v x :=
  atCell_eq h v x
theorem Rel.inCell (h : Rel f s) (e : FEnv) (v : V) (x : Nat) : Fast.inCell e f v x = CheckC.inCell e.env s v x :=
  inCell_eq h v x
theorem Rel.drain (h : Rel f s) (e : FEnv) (ps : List PStmt) :
    Rel (Fast.drain e f ps).1 (CheckC.drain e.env s ps).1 ∧ (Fast.drain e f ps).2 = (CheckC.drain e.env s ps).2 :=
  drain_rel ps h

theorem RRel.cases {r : FRes} {q : Res} (h : RRel r q) :
    (r = .ret ∧ q = .ret) ∨ ∃ f s ps, r = .fall f ps ∧ q = .fall s ps ∧ Rel f s := by
  cases r <;> cases q
  · exact .inl ⟨rfl, rfl⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨h, rfl⟩ := h; exact .inr ⟨_, _, _, rfl, rfl, h⟩

theorem RRel.fall {ps : List PStmt} (h : Rel f s) : RRel (.fall f ps) (.fall s ps) := ⟨h, rfl⟩

theorem SmRel.cases {m n : Sm} (h : SmRel m n) : (m = .ret ∧ n = .ret) ∨ ∃ W L K W1 L1 K1, m = .fall W L K ∧
    n = .fall W1 L1 K1 ∧ W >>> 64 = W1 ∧ L >>> 64 = L1 ∧ K >>> 64 = K1 := by
  cases m <;> cases n
  · exact .inl ⟨rfl, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact .inr ⟨_, _, _, _, _, _, rfl, rfl, h⟩

/-- Both none, or both some and related. -/
inductive ORel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | nil : ORel R none none
  | both {a : α} {b : β} (h : R a b) : ORel R (some a) (some b)

/-- Related where the first gives something. -/
def Imp {α β : Type} (R : α → β → Prop) (x : Option α) (y : Option β) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ R a b

theorem ORel.imp {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} (h : ORel R x y) : Imp R x y := by
  intro a ha
  cases h with
  | nil => cases ha
  | both h => cases ha; exact ⟨_, rfl, h⟩

theorem Imp.nil {α β : Type} {R : α → β → Prop} {y : Option β} : Imp R none y := fun _ h => nomatch h
theorem Imp.both {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Imp R (some a) (some b) :=
  (ORel.both h).imp

theorem ORel.cond {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} {c d : Bool} (hc : c = d)
    (h : c = true → ORel R x y) : ORel R (ife c x none) (bif d then y else none) := by
  subst hc
  cases c
  · exact .nil
  · exact h rfl

theorem Imp.cond {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} {c d : Bool} (hc : c = d)
    (h : c = true → Imp R x y) : Imp R (ife c x none) (bif d then y else none) := by
  subst hc
  cases c
  · exact .nil
  · exact h rfl

/-- Both refuse. -/
macro "refuse" : tactic => `(tactic| (split <;> first | exact ORel.nil | (exfalso; rename_i hx; apply hx <;> rfl) |
  (exfalso; rename_i hx _; apply hx <;> rfl)))

/-! ## Values and cells -/

theorem Rel.atRun (h : Rel f s) (e : FEnv) : ∀ (vs : List V) (c : Nat), Fast.atRun e f vs c = CheckC.atRun e.env s vs c
  | [], _ => rfl
  | v :: vs, c => by rw [Fast.atRun, CheckC.atRun, band_eq, h.inCell, h.atRun e vs]

/-- Both refuse, or both give related states. -/
theorem Rel.needV_iff (h : Rel f s) (e : FEnv) (v : V) : ORel Rel (Fast.needV e f v) (CheckC.needV e.env s v) := by
  have hk : Fast.kc e f v = CheckC.kc e.env s v := by rw [Fast.kc, CheckC.kc, ife_eq, h.known, cellV_eq]
  unfold Fast.needV CheckC.needV
  rw [hk, ife_eq]
  cases (CheckC.kc e.env s v).isSome with
  | true => exact .both h
  | false =>
    simp only [Bool.cond_false, Fast.defV, CheckC.defV, cellV_eq]
    cases CheckC.cellV e.env v with
    | none => exact .nil
    | some c => exact .cond (by rw [band_eq, canon_eq, h.fr]) fun _ => .both ((h.wr c).know v)

theorem Rel.needVs_iff (e : FEnv) : ∀ {f : FSt} {s : CSt}, Rel f s → ∀ vs : List V,
    ORel Rel (Fast.needVs e vs f) (CheckC.needVs e.env vs s)
  | _, _, h, [] => .both h
  | f, s, h, v :: vs => by
    rw [Fast.needVs, CheckC.needVs]
    cases hx : Fast.needV e f v <;> cases hy : CheckC.needV e.env s v <;> have h1 := h.needV_iff e v <;>
      rw [hx, hy] at h1 <;>
      cases h1
    · exact .nil
    · next h1 => exact Rel.needVs_iff e h1 vs

/-! ## Joined values -/

theorem Rel.joinV (h : Rel f s) (e : FEnv) (ss : List Stmt) (d : V) :
    Rel (Fast.joinV e f ss d) (CheckC.joinV e.env s ss d) := by
  unfold Fast.joinV CheckC.joinV
  have ha : (fun c y => Fast.atCell e f y c) = fun c y => CheckC.atCell e.env s y c := by
    funext c y; exact h.atCell e y c
  have ha1 : ∀ c, (fun y => Fast.atCell e f y c) = fun y => CheckC.atCell e.env s y c := fun c => congrFun ha c
  simp only [ife_eq, band_eq, bnot_eq, canon_eq, bit_eq, h.K, h.L, cellV_eq, ha1]
  cases (CheckC.canon d && !s.K.testBit d.idx) with
  | false => exact h
  | true =>
    simp only [Bool.cond_true]
    cases CheckC.cellV e.env d with
    | none => exact h
    | some c =>
      dsimp only
      cases s.L.testBit c with
      | false => exact h
      | true =>
        simp only [Bool.cond_true]
        cases eqP d (fun y => CheckC.atCell e.env s y c) ss with
        | none => exact h
        | some _ => exact h.know d

theorem Rel.joinVs (e : FEnv) (ss : List Stmt) : ∀ {f : FSt} {s : CSt}, Rel f s → ∀ ds : List V,
    Rel (Fast.joinVs e ss ds f) (CheckC.joinVs e.env ss ds s)
  | _, _, h, [] => h
  | _, _, h, d :: ds => Rel.joinVs e ss (h.joinV e ss d) ds

/-! ## Conditional and closing calls -/

theorem Rel.siteC (h : Rel f s) (e : FEnv) (c : V) (g : FnId) (args : List V) (k : CallSite) :
    Fast.siteC e f c g args k = CheckC.siteC e.env s c g args k := by
  unfold Fast.siteC CheckC.siteC
  simp only [band_eq, bor_eq, bnot_eq, h.fr, (h.wr _).fr, h.atCell, h.atCells]
  rfl

theorem Rel.callIfC (h : Rel f s) (e : FEnv) (c : V) (g : FnId) (args : List V) (ps : List PStmt) :
    ORel RRel (Fast.callIfC c g args e f ps) (CheckC.callIfC c g args e.env s ps) := by
  unfold Fast.callIfC CheckC.callIfC
  split
  · exact .cond (by simp only [band_eq, bnot_eq, h.siteC]; rfl) fun _ => .both (.fall ((h.wr _).wr _))
  · refuse

theorem Rel.endC (h : Rel f s) (e : FEnv) (ps : List PStmt) :
    ORel RRel (Fast.endC e f ps) (CheckC.endC e.env s ps) := by
  unfold Fast.endC CheckC.endC
  obtain ⟨h1, h2⟩ := h.drain e ps
  rw [h2]
  generalize (CheckC.drain e.env s ps).2 = qs
  split
  · exact .cond (by simp only [band_eq, bnot_eq, h1.isOne]; rfl) fun _ => .both trivial
  · refuse

theorem Rel.nextC (h : Rel f s) (e : FEnv) (c : V) (g : FnId) (args : List V) (n : Nat) (ps : List PStmt) :
    ORel RRel (Fast.nextC c g args e f n ps) (CheckC.nextC c g args e.env s n ps) := by
  unfold Fast.nextC CheckC.nextC
  split
  · exact .cond (by simp only [band_eq, h.fr, h.isOne, h.atCell, h.atCells]; rfl) fun _ => (h.wr _).endC e _
  · refuse

theorem Rel.closingC (h : Rel f s) (e : FEnv) (c : V) (g : FnId) (args : List V) (ps : List PStmt) :
    ORel RRel (Fast.closingC c g args e f ps) (CheckC.closingC c g args e.env s ps) := by
  unfold Fast.closingC CheckC.closingC
  split
  · exact .cond (by rw [band_eq, h.siteC]) fun _ => ((h.wr _).wr _).endC e _
  · next k _ a b n ps =>
    refine .cond (by simp only [band_eq, bor_eq, h.fr, (h.wr _).fr, h.isFp]; rfl) fun _ => ?_
    obtain ⟨h1, h2⟩ := ((h.wr k).wr n).drain e ps
    rw [h2]
    exact h1.nextC e c g args n _
  · refuse

theorem Rel.closeS (h : Rel f s) (e : FEnv) (t : Stmt) (ss : List Stmt) (ps : List PStmt) :
    ORel RRel (Fast.closeS e t ss f ps) (CheckC.closeS e.env t ss s ps) := by
  unfold Fast.closeS CheckC.closeS
  split
  · exact h.closingC e _ _ _ ps
  · refuse

theorem Rel.ckDisp (h : Rel f s) (e : FEnv) (x : V) (fs : List FnId) (args rets : List V) (ps : List PStmt) :
    ORel RRel (Fast.ckDisp x fs args rets e f ps) (CheckC.ckDisp x fs args rets e.env s ps) := by
  unfold Fast.ckDisp CheckC.ckDisp
  split
  · next cs nfp join lx entry one first las lrs ps1 =>
    dsimp only
    rw [show e.env.shared = e.shared from rfl]
    cases tableAt first e.shared with
    | none => exact .nil
    | some ts =>
      dsimp only
      refine .cond (by simp only [band_eq, h.fr, (h.wr _).fr, ((h.wr _).wr _).fr, h.atCell, h.isOne, h.atCells]; rfl)
        fun _ => ?_
      have h1 := Rel.needVs_iff e (((h.wr nfp).wr join).wr entry) rets
      revert h1
      generalize Fast.needVs e rets _ = x
      generalize CheckC.needVs e.env rets _ = y
      intro h1
      cases h1 with
      | nil => exact .nil
      | both h1 => exact .cond (h1.atCells _ _) fun _ => .both (.fall h1)
  · refuse

/-! ## Branches and arms -/

theorem RRel.done {r : FRes} {q : Res} (h : RRel r q) : r.done = q.done := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨_, _, ps, rfl, rfl, _⟩
  · rfl
  · cases ps <;> rfl

theorem RRel.wrF {r : FRes} {q : Res} (h : RRel r q) (e : FEnv) (n : Nat) : ORel RRel (r.wrF e n) (q.wrF e.env n) := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, h1⟩
  · exact .both trivial
  · exact .cond (h1.fr e n) fun _ => .both (.fall (h1.wr n))

theorem RRel.armDone {r : FRes} {q : Res} (h : RRel r q) (last : Bool) (jn one sfp : Nat) :
    r.armDone last jn one sfp = q.armDone last jn one sfp := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, _⟩
  · rfl
  · unfold FRes.armDone Res.armDone
    split <;> simp_all

theorem Rel.joinR (h : Rel f s) (ps : List PStmt) {r r1 : FRes} {q q1 : Res} (hr : RRel r q) (hr1 : RRel r1 q1) :
    RRel (Fast.joinR f ps r r1) (CheckC.joinR s ps q q1) := by
  rcases hr.cases with ⟨rfl, rfl⟩ | ⟨f0, s0, _, rfl, rfl, h0⟩ <;>
    rcases hr1.cases with ⟨rfl, rfl⟩ | ⟨f1, s1, _, rfl, rfl, h1⟩
  · trivial
  · exact .fall (h.sets h1.W h1.L h1.K)
  · exact .fall (h.sets h0.W h0.L h0.K)
  · simp only [Fast.joinR, natSeqK_eq]
    exact .fall (h.joinS h0 h1)

theorem SmRel.join {a b a1 b1 : Sm} (h : SmRel a a1) (h1 : SmRel b b1) : SmRel (smJoin a b) (a1.join b1) := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, hw, hl, hk⟩
  · exact h1
  · rcases h1.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, hw1, hl1, hk1⟩
    · exact h
    · simp only [smJoin, natSeqK_eq]
      exact ⟨by rw [sh_un, hw, hw1], by rw [sh_it, hl, hl1], by rw [sh_it, hk, hk1]⟩

theorem Rel.sm (h : Rel f s) : SmRel f.sm s.sm := ⟨h.W, h.L, h.K⟩

theorem RRel.out {r : FRes} {q : Res} (h : RRel r q) (e : FEnv) (X : Leave) :
    ORel SmRel (Fast.leaveOut e X r) (X.out e.env q) := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨_, _, ps, rfl, rfl, h1⟩
  · exact .both trivial
  · unfold Fast.leaveOut Leave.out
    cases X with
    | fall => cases ps with
      | nil => exact .both h1.sm
      | cons => exact .nil
    | join =>
      dsimp only
      split
      · exact .cond (by simp only [band_eq]) fun _ => .both h1.sm
      · refuse
    | next =>
      dsimp only
      split
      · exact .cond (by simp only [band_eq, h1.atCell, h1.fr]) fun _ => .both (h1.wr _).sm
      · refuse

/-! ## Open chains -/

theorem Rel.openAt (h : Rel f s) (e : FEnv) (t : Stmt) (ss : List Stmt) (ps : List PStmt) :
    ORel (fun a b => a.1 = b.1 ∧ Rel a.2.1 b.2.1 ∧ a.2.2 = b.2.2) (Fast.openAt e t ss f ps)
      (CheckC.openAt e.env t ss s ps) := by
  unfold Fast.openAt CheckC.openAt
  cases t with
  | match_ x arms =>
    dsimp only
    split
    · exact .cond (by simp only [band_eq, h.atCell, h.isOne, h.isFp, h.fr, (h.wr _).fr]) fun _ =>
        .both ⟨rfl, (h.wr _).wr _, rfl⟩
    · refuse
  | _ => exact .nil

theorem Rel.go (h : Rel f s) {kF : FSt → Option FRes} {kS : CSt → Option Res} {m : Option Sm} {m1 : Option Sm}
    (hm : Imp SmRel m m1) (hk : ∀ {f s}, Rel f s → Imp RRel (kF f) (kS s)) :
    Imp RRel (smGo f kF m) (Sm.go s kS m1) := by
  rcases m with _ | a
  · exact .nil
  · obtain ⟨b, rfl, hab⟩ := hm a rfl
    rcases hab.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, hw, hl, hk1⟩
    · exact .both trivial
    · simp only [smGo, natSeqK_eq]
      exact hk (h.sets hw hl hk1)

theorem Rel.stageC (h : Rel f s) (o : Och) (nx : Option V) {runF runS : Leave → Leave → List (List PStmt) → Option Sm}
    {kL : FSt → Option FRes} {kL1 : CSt → Option Res} {kO : Och → FSt → Option FRes} {kO1 : Och → CSt → Option Res}
    (hr : ∀ ex exl bs, Imp SmRel (runF ex exl bs) (runS ex exl bs)) (hL : ∀ {f s}, Rel f s → Imp RRel (kL f) (kL1 s))
    (hO : ∀ o {f s}, Rel f s → Imp RRel (kO o f) (kO1 o s)) :
    Imp RRel (Fast.stageC o nx runF f kL kO) (CheckC.stageC o nx runS s kL1 kO1) := by
  obtain ⟨jn, one, sfp, firsts, stages⟩ := o
  unfold Fast.stageC CheckC.stageC
  dsimp only
  split
  · exact .nil
  · exact h.go (hr _ _ _) hL
  · split
    · exact h.go (hr _ _ _) (hO _)
    · exact .nil

/-! ## The walk -/

/-- What `stepN` gives, by what it goes on with. -/
theorem Rel.stepN_imp {α β : Type} {R : α → β → Prop} (h : Rel f s) {e : FEnv} {t : Stmt} {ps : List PStmt}
    {k : FSt → List PStmt → Option α} {z : Option α} {y : Option β} (hz : Imp R z y)
    (hk : ∀ a f' ps', t = .atom a → (∀ ss, ∃ s2 ps2 s3, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf t)
      (CheckC.drain e.env s ps).1) (CheckC.drain e.env s ps).2 a = some (s2, ps2) ∧ Rel f' s3 ∧
      CheckC.drain e.env s3 ps' = CheckC.drain e.env s2 ps2) → Imp R (k f' ps') y) :
    Imp R (Fast.stepN e k z t f ps) y := by
  rcases h.stepN e t ps k z with h1 | ⟨a, f', ps', ha, h1, hs⟩ <;> rw [h1]
  · exact hz
  · exact hk a f' ps' ha hs

/-- What `stepD` gives, by what it goes on with. -/
theorem Rel.stepD_imp {α β : Type} {R : α → β → Prop} (h : Rel f s) {e : FEnv} {t : Stmt} {ps : List PStmt}
    {k : FSt → List PStmt → Option α} {z : Option α} {y : Option β} (hz : Imp R z y)
    (hk : ∀ a f' ps', t = .atom a → (∀ ss, ∃ s2, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf t) s) ps a =
      some (s2, ps') ∧ Rel f' s2) → Imp R (k f' ps') y) : Imp R (Fast.stepD e k z t f ps) y := by
  rcases h.stepD e t ps k z with h1 | ⟨a, f', ps', ha, h1, hs⟩ <;> rw [h1]
  · exact hz
  · exact hk a f' ps' ha hs

theorem ckL_atom {e : Env} {a : Atom} {ss : List Stmt} {st s2 : CSt} {ps ps2 : List PStmt}
    (h : CheckC.atomC e (CheckC.joinVs e ss (defsOf (.atom a)) (CheckC.drain e st ps).1) (CheckC.drain e st ps).2 a =
      some (s2, ps2)) : CheckC.ckL e (.atom a :: ss) st ps = CheckC.ckL e ss s2 ps2 := by
  rw [CheckC.ckL]
  simp only [CheckC.closeS, CheckC.openAt, CheckC.ckS, h]

mutual
theorem ckS_rel (e : FEnv) : ∀ (t : Stmt) {f : FSt} {s : CSt}, Rel f s → ∀ ps : List PStmt,
    Imp RRel (Fast.ckS e t f ps) (CheckC.ckS e.env t s ps)
  | .atom a, f, s, h, ps => by
    intro r hr
    rw [Fast.ckS] at hr
    split at hr
    · next f1 ps1 ha =>
      cases hr
      obtain ⟨s1, h1, h2⟩ := h.atomC _ _ _ _ ha
      exact ⟨_, by rw [CheckC.ckS, h1], .fall h2⟩
    · cases hr
  | .ite c z n, f, s, h, ps => by
    rw [Fast.ckS.eq_def, CheckC.ckS.eq_def]
    dsimp only
    split
    · next lc bd sfp zb he ed one nb ps1 =>
      refine .cond (by simp only [band_eq, h.atCell, h.fr, h.isFp]) fun _ => ?_
      intro r hr
      split at hr
      · next rz hz =>
        obtain ⟨qz, h1, hqz⟩ := ckL_rel e z (h.wr bd) zb _ hz
        rw [h1]
        dsimp only
        revert r
        refine Imp.cond hqz.done fun _ => ?_
        cases he with
        | true =>
          dsimp only
          refine .cond (h.isOne one) fun _ => ?_
          intro r hr
          split at hr
          · next rz1 rn hw hn =>
            obtain ⟨qz1, h2, hqz1⟩ := (hqz.wrF e ed).imp _ hw
            obtain ⟨qn, h3, hqn⟩ := ckL_rel e n (h.wr bd) nb _ hn
            rw [h2, h3]
            dsimp only
            revert r
            exact Imp.cond hqn.done fun _ => .both (h.joinR ps1 hqz1 hqn)
          · cases hr
        | false =>
          dsimp only
          exact .cond rfl fun _ => .both (h.joinR ps1 hqz (.fall (h.wr bd)))
      · cases hr
    · exact .nil
  | .match_ x arms, f, s, h, ps => by
    rw [Fast.ckS.eq_def, CheckC.ckS.eq_def]
    dsimp only
    split
    · next join lx entry one sfp _ blocks ps1 =>
      exact .cond (by simp only [band_eq, h.atCell, h.isOne, h.isFp, h.fr, (h.wr _).fr]) fun _ =>
        ckArms_rel e arms ((h.wr _).wr _) blocks _ _ _ _
    · exact .nil
  | .call g args rets, f, s, h, ps => by
    rw [Fast.ckS.eq_def, CheckC.ckS.eq_def]
    dsimp only
    split
    · next c ps1 =>
      refine .cond (by simp only [band_eq, bor_eq, bnot_eq, h.fr, (h.wr _).fr, h.isOne, h.atCells]; rfl) fun _ => ?_
      have h1 := Rel.needVs_iff e ((h.wr c.nfp).wr c.entry) rets
      revert h1
      generalize Fast.needVs e rets _ = x
      generalize CheckC.needVs e.env rets _ = y
      intro h1
      cases h1 with
      | nil => exact .nil
      | both h1 => exact .cond (h1.atCells _ _) fun _ => .both (.fall h1)
    · exact .nil
  | .ret vs, f, s, h, ps => by
    rw [Fast.ckS.eq_def, CheckC.ckS.eq_def]
    dsimp only
    split
    · exact .cond (by simp only [band_eq, bnot_eq, h.isOne, h.atRun]; rfl) fun _ => .both trivial
    · exact .cond (by simp only [band_eq, h.isOne, h.fr, h.allKnown]; rfl) fun _ => .both trivial
    · exact .nil
  | .callIf c g args, f, s, h, ps => by
    rw [Fast.ckS, CheckC.ckS]; exact (h.callIfC e c g args ps).imp
  | .dispatch x fs args rets, f, s, h, ps => by
    rw [Fast.ckS, CheckC.ckS]; exact (h.ckDisp e x fs args rets ps).imp

theorem ckL_rel (e : FEnv) : ∀ (ss : List Stmt) {f : FSt} {s : CSt}, Rel f s → ∀ ps : List PStmt,
    Imp RRel (Fast.ckL e ss f ps) (CheckC.ckL e.env ss s ps)
  | [], f, s, h, ps => by
    rw [Fast.ckL, CheckC.ckL, drainK_eq]
    obtain ⟨h1, h2⟩ := h.drain e ps
    rw [h2]
    exact .both (.fall h1)
  | t :: ss, f, s, h, ps => by
    rw [Fast.ckL]
    refine h.stepN_imp ?_ ?_
    · rw [drainK_eq]
      obtain ⟨h1, h2⟩ := h.drain e ps
      rw [h2]
      refine h1.stepD_imp ?_ ?_
      · rw [CheckC.ckL]
        have hc := h1.closeS e t ss (CheckC.drain e.env s ps).2
        generalize Fast.closeS e t ss (Fast.drain e f ps).1 (CheckC.drain e.env s ps).2 = x at hc ⊢
        generalize CheckC.closeS e.env t ss (CheckC.drain e.env s ps).1 (CheckC.drain e.env s ps).2 = y at hc ⊢
        cases hc with
        | both hc => exact .both hc
        | nil =>
          dsimp only
          have ho := h1.openAt e t ss (CheckC.drain e.env s ps).2
          generalize Fast.openAt e t ss (Fast.drain e f ps).1 (CheckC.drain e.env s ps).2 = x at ho ⊢
          generalize CheckC.openAt e.env t ss (CheckC.drain e.env s ps).1 (CheckC.drain e.env s ps).2 = y at ho ⊢
          cases ho with
          | @both a b ho =>
            obtain ⟨o, f1, ps1⟩ := a
            obtain ⟨o', s1, ps1'⟩ := b
            obtain ⟨rfl, h3, rfl⟩ := ho
            exact h3.stageC o (nextSel ss) (fun ex exl bs => ckM_rel e t ex exl bs h3) (fun h => ckL_rel e ss h ps1)
              fun o1 _ _ h => ckO_rel e ss o1 h ps1
          | nil =>
            dsimp only
            have hck := ckS_rel e t (Rel.joinVs e ss h1 (defsOf t)) (CheckC.drain e.env s ps).2
            intro r hr
            split at hr
            · next f1 ps1 hf =>
              obtain ⟨q, h4, hq⟩ := hck _ hf
              rcases hq.cases with ⟨h5, -⟩ | ⟨_, _, _, h5, rfl, hq1⟩
              · cases h5
              · cases h5; rw [h4]; exact ckL_rel e ss hq1 ps1 _ hr
            · next hf =>
              obtain ⟨q, h4, hq⟩ := hck _ hr
              rcases hq.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, -⟩
              · rw [h4]; exact ⟨_, rfl, trivial⟩
              · exact absurd hr (hf _ _)
      · rintro a f' ps' rfl hs
        obtain ⟨s2, h3, h4⟩ := hs ss
        rw [ckL_atom h3]
        exact ckL_rel e ss h4 ps'
    · rintro a f' ps' rfl hs
      obtain ⟨s2, ps2, s3, h3, h4, h5⟩ := hs ss
      rw [ckL_atom h3, ← ckL_drain ss s2 ps2, ← h5, ckL_drain]
      exact ckL_rel e ss h4 ps'

theorem ckO_rel (e : FEnv) : ∀ (ss : List Stmt) (o : Och) {f : FSt} {s : CSt}, Rel f s → ∀ ps : List PStmt,
    Imp RRel (Fast.ckO e ss o f ps) (CheckC.ckO e.env ss o s ps)
  | [], _, _, _, _, _ => by rw [Fast.ckO]; exact .nil
  | t :: ss, o, f, s, h, ps => by
    rw [Fast.ckO, CheckC.ckO]
    exact h.stageC o (nextSel ss) (fun ex exl bs => ckM_rel e t ex exl bs h) (fun h => ckL_rel e ss h ps)
      fun o1 _ _ h => ckO_rel e ss o1 h ps

theorem ckM_rel (e : FEnv) : ∀ (t : Stmt) (ex exl : Leave) (bs : List (List PStmt)) {f : FSt} {s : CSt}, Rel f s →
    Imp SmRel (Fast.ckM e t ex exl bs f) (CheckC.ckM e.env t ex exl bs s)
  | .match_ _ arms, ex, exl, bs, _, _, h => by rw [Fast.ckM, CheckC.ckM]; exact ckRun_rel e ex exl arms h bs
  | .atom _, _, _, _, _, _, _ | .ite _ _ _, _, _, _, _, _, _ | .call _ _ _, _, _, _, _, _, _ | .ret _, _, _, _, _, _, _
  | .callIf _ _ _, _, _, _, _, _, _ | .dispatch _ _ _ _, _, _, _, _, _, _ => by
    rw [Fast.ckM.eq_def]; exact .nil

theorem ckRun_rel (e : FEnv) (ex exl : Leave) : ∀ (as : List (List Stmt)) {f : FSt} {s : CSt}, Rel f s →
    ∀ bs : List (List PStmt), Imp SmRel (Fast.ckRun e ex exl as bs f) (CheckC.ckRun e.env ex exl as bs s)
  | [], _, _, _, [] => by rw [Fast.ckRun, CheckC.ckRun]; exact .both trivial
  | [], _, _, _, _ :: _ => by rw [Fast.ckRun.eq_def]; exact .nil
  | _ :: _, _, _, _, [] => by rw [Fast.ckRun.eq_def]; exact .nil
  | a :: as, f, s, h, b :: bs => by
    rw [Fast.ckRun, CheckC.ckRun]
    intro m hm
    split at hm
    · next r hr =>
      obtain ⟨q, h1, hq⟩ := ckL_rel e a h b _ hr
      split at hm
      · next m1 h2 =>
        rw [ife_eq] at h2
        obtain ⟨n1, h3, hn1⟩ := (hq.out e _).imp _ h2
        split at hm
        · next m2 h4 =>
          obtain ⟨n2, h5, hn2⟩ := ckRun_rel e ex exl as h bs _ h4
          cases hm
          exact ⟨_, by simp only [h1, h3, h5], hn1.join hn2⟩
        · cases hm
      · cases hm
    · cases hm

theorem ckArms_rel (e : FEnv) : ∀ (as : List (List Stmt)) {f : FSt} {s : CSt}, Rel f s → ∀ (bs : List (List PStmt))
    (jn one sfp : Nat) (ps : List PStmt),
    Imp RRel (Fast.ckArms e as bs f jn one sfp ps) (CheckC.ckArms e.env as bs s jn one sfp ps)
  | [], _, _, _, [], _, _, _, _ => by rw [Fast.ckArms, CheckC.ckArms]; exact .both trivial
  | [], _, _, _, _ :: _, _, _, _, _ => by rw [Fast.ckArms.eq_def]; exact .nil
  | _ :: _, _, _, _, [], _, _, _, _ => by rw [Fast.ckArms.eq_def]; exact .nil
  | a :: as, f, s, h, b :: bs, jn, one, sfp, ps => by
    rw [Fast.ckArms, CheckC.ckArms]
    intro r hr
    split at hr
    · next r1 h1 =>
      obtain ⟨q1, h2, hq1⟩ := ckL_rel e a h b _ h1
      rw [h2]
      dsimp only
      revert r
      refine Imp.cond (hq1.armDone _ _ _ _) fun _ => ?_
      intro r hr
      split at hr
      · next r2 h3 =>
        obtain ⟨q2, h4, hq2⟩ := ckArms_rel e as h bs jn one sfp ps _ h3
        cases hr
        exact ⟨_, by rw [h4], h.joinR ps hq1 hq2⟩
      · cases hr
    · cases hr
end

end
end LeanVM.Compiler.CheckC.Fast
