/-
  LeanVM.Compiler.Check.Complete.Fast.Pieces

  The fast check of a large function in pieces.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.PassF
public import LeanVM.KernelRfl

/-!
# The fast check in pieces

One evaluation of `checkF` on a large function takes too much memory. Here its walk is cut: the kernel evaluates the
fast walk on each piece, from a literal state to a literal state, and the pieces are glued as facts on the walk of
`checkC` (`Ends`, `EndsO`, `RunOK`): from any state related to the literal. `check_of` ends.

A block is cut between any two statements by `segL`: the walk `ckL` on a run of statements, which gives the state and
the placed statements after it. A statement can read the ones after it (`joinV`); `segL` refuses where the answer
depends on what follows the run. A chain is cut into its stages, a stage into runs of arms (`ckRun`).
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

/-! ## A run of statements -/

/-- The block is empty or starts with a branch or a return: `eqP` finds nothing in it. -/
noncomputable def stopB : List Stmt → Bool
  | .atom _ :: _ => false
  | .call _ _ _ :: _ => false
  | _ => true

/-- What `eqP` gives on the run does not depend on what follows; `z`: a block that `stopB` accepts. -/
noncomputable def eqPD (z : Bool) (d : V) (p : V → Bool) : List Stmt → Bool
  | .atom a :: ss =>
    match a with
    | .assertEq x y | .copy x y =>
      bif decide (x = d) && p y then true else bif decide (y = d) && p x then true else eqPD z d p ss
    | _ => eqPD z d p ss
  | .call _ _ _ :: ss => eqPD z d p ss
  | [] => z
  | _ => true

/-- `joinV` on the run does not depend on what follows. -/
noncomputable def joinOk (z : Bool) (e : FEnv) (st : FSt) (ss : List Stmt) (d : V) : Bool :=
  ife (band (canon d) (bnot (bit st.K d.idx))) (match cellV e d with
    | some c => ife (bit st.L c) (eqPD z d (fun y => atCell e st y c) ss) true
    | none => true) true

noncomputable def joinOks (z : Bool) (e : FEnv) (ss : List Stmt) : List V → FSt → Bool
  | [], _ => true
  | d :: ds, st => band (joinOk z e st ss d) (joinOks z e ss ds (joinV e st ss d))

/-- `closeS` on the run does not depend on what follows. -/
noncomputable def closeOk : Stmt → List Stmt → Bool
  | .callIf _ _ _, [] => false
  | .callIf _ _ _, [.ret _] => false
  | _, _ => true

mutual
/-- `ckL` on a run of statements, other statements after it. -/
noncomputable def segL (z : Bool) (e : FEnv) : List Stmt → FSt → List PStmt → Option FRes
  | [], st, ps => drainK e (fun st ps => some (.fall st ps)) ps false st
  | s :: ss, st, ps =>
    stepN e (fun st ps => segL z e ss st ps) (drainK e (fun st ps =>
      stepD e (fun st ps => segL z e ss st ps) (
        ife (closeOk s ss) (match openAt e s ss st ps with
          | some (o, st1, ps1) =>
            stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st1) st1 (fun st2 => segL z e ss st2 ps1)
              (fun o1 st2 => segO z e ss o1 st2 ps1)
          | none =>
            ife (joinOks z e ss (defsOf s) st) (match ckS e s (joinVs e ss (defsOf s) st) ps with
              | some (.fall st1 ps1) => segL z e ss st1 ps1
              | _ => none) none) none) s st ps) ps false st) s st ps

/-- `ckO` on a run of statements, other statements after it. -/
noncomputable def segO (z : Bool) (e : FEnv) : List Stmt → Och → FSt → List PStmt → Option FRes
  | [], _, _, _ => none
  | s :: ss, o, st, ps =>
    stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st) st (fun st2 => segL z e ss st2 ps)
      (fun o1 st2 => segO z e ss o1 st2 ps)
end

variable {z : Bool} {e : FEnv} {f f1 : FSt} {s : CSt} {ss : List Stmt} {ps ps1 : List PStmt}

theorem eqP_seg {d : V} {p : V → Bool} {T : List Stmt} (hT : z = true → stopB T = true) :
    ∀ {ss : List Stmt}, eqPD z d p ss = true → eqP d p (ss ++ T) = eqP d p ss
  | [], h => by
    have h1 := hT h
    rcases T with _ | ⟨t, T⟩
    · rfl
    · cases t <;> first | rfl | cases h1
  | t :: ss, h => by
    cases t with
    | atom a =>
      cases a with
      | assertEq x y | copy x y =>
        simp only [List.cons_append, eqP]
        simp only [eqPD] at h
        cases h1 : (decide (x = d) && p y) with
        | true => rfl
        | false =>
          cases h2 : (decide (y = d) && p x) with
          | true => rfl
          | false => rw [h1, h2] at h; exact eqP_seg hT h
      | _ => exact eqP_seg hT (ss := ss) h
    | call => exact eqP_seg hT (ss := ss) h
    | _ => rfl

theorem Rel.joinV_seg (h : Rel f s) {d : V} {T : List Stmt} (hT : z = true → stopB T = true)
    (hj : joinOk z e f ss d = true) :
    CheckC.joinV e.env s (ss ++ T) d = CheckC.joinV e.env s ss d := by
  have ha : ∀ c, (fun y => Fast.atCell e f y c) = fun y => CheckC.atCell e.env s y c :=
    fun c => funext fun y => h.atCell e y c
  unfold joinOk at hj
  unfold CheckC.joinV
  simp only [ife_eq, band_eq, bnot_eq, canon_eq, bit_eq, h.K, h.L, cellV_eq, ha] at hj
  cases h1 : (CheckC.canon d && !s.K.testBit d.idx) with
  | false => rfl
  | true =>
    rw [h1] at hj
    simp only [Bool.cond_true] at hj ⊢
    cases h2 : CheckC.cellV e.env d with
    | none => rfl
    | some c =>
      rw [h2] at hj
      dsimp only at hj ⊢
      cases h3 : s.L.testBit c with
      | false => rfl
      | true => rw [h3] at hj; simp only [Bool.cond_true] at hj ⊢; rw [eqP_seg hT hj]

theorem Rel.joinVs_seg {T : List Stmt} (hT : z = true → stopB T = true) : ∀ {ds : List V} {f : FSt} {s : CSt},
    Rel f s → joinOks z e ss ds f = true →
    CheckC.joinVs e.env (ss ++ T) ds s = CheckC.joinVs e.env ss ds s
  | [], _, _, _, _ => rfl
  | d :: _, f, s, h, hj => by
    rw [joinOks, band_eq, Bool.and_eq_true] at hj
    rw [CheckC.joinVs, CheckC.joinVs, h.joinV_seg hT hj.1]
    exact Rel.joinVs_seg hT (h.joinV e ss d) hj.2

theorem closeS_seg {t : Stmt} {e : Env} {st : CSt} (T : List Stmt) (h : closeOk t ss = true) :
    CheckC.closeS e t (ss ++ T) st ps = none := by
  cases t with
  | callIf c g args =>
    rcases ss with _ | ⟨a, _ | ⟨b, ss⟩⟩
    · cases h
    · cases a <;> first | rfl | cases h
    · cases a <;> first | rfl | simp [CheckC.closeS]
  | _ => rfl

/-- The walk `y`, on the run and the statements `T` after it, returns, or goes on with `T` from a state related to the
run's. -/
def Goes (e : FEnv) (T : List Stmt) (y : Option Res) : FRes → Prop
  | .ret => y = some .ret
  | .fall f1 ps1 => ∃ s1, Rel f1 s1 ∧ y = CheckC.ckL e.env T s1 ps1

theorem nextSel_append {x : V} (h : nextSel ss = some x) (T : List Stmt) : nextSel (ss ++ T) = some x := by
  cases ss with
  | nil => cases h
  | cons t ss => cases t <;> exact h

theorem Rel.stage_goes {T : List Stmt} (h : Rel f s) (o : Och)
    {runF runS : Leave → Leave → List (List PStmt) → Option Sm} {kL : FSt → Option FRes} {kL1 : CSt → Option Res}
    {kO : Och → FSt → Option FRes} {kO1 : Och → CSt → Option Res}
    (hr : ∀ ex exl bs, Imp SmRel (runF ex exl bs) (runS ex exl bs))
    (hL : ∀ {f s}, Rel f s → ∀ r, kL f = some r → Goes e T (kL1 s) r)
    (hO : ∀ o {f s}, Rel f s → ∀ r, kO o f = some r → Goes e T (kO1 o s) r) {r : FRes}
    (hs : Fast.stageC o (nextSel ss) runF f kL kO = some r) :
    Goes e T (CheckC.stageC o (nextSel (ss ++ T)) runS s kL1 kO1) r := by
  have go : ∀ {kF : FSt → Option FRes} {kS : CSt → Option Res} {m m1 : Option Sm}, Imp SmRel m m1 →
      (∀ {f s}, Rel f s → ∀ r, kF f = some r → Goes e T (kS s) r) →
      smGo f kF m = some r → Goes e T (Sm.go s kS m1) r := by
    intro kF kS m m1 hm hk hg
    rcases m with _ | a
    · cases hg
    · obtain ⟨b, rfl, hab⟩ := hm a rfl
      rcases hab.cases with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, hw, hl, hk1⟩
      · cases hg; exact rfl
      · simp only [smGo, natSeqK_eq] at hg
        exact hk (h.sets hw hl hk1) _ hg
  obtain ⟨jn, one, sfp, firsts, stages⟩ := o
  unfold Fast.stageC at hs
  unfold CheckC.stageC
  dsimp only at hs ⊢
  split at hs
  · cases hs
  · exact go (hr _ _ _) hL hs
  · split at hs
    · next hn =>
      simp only [nextSel_append hn]
      exact go (hr _ _ _) (hO _) hs
    · cases hs

mutual
theorem segL_goes (e : FEnv) {T : List Stmt} (hT : z = true → stopB T = true) :
    ∀ (ss : List Stmt) {f : FSt} {s : CSt}, Rel f s → ∀ (ps : List PStmt)
    (r : FRes), segL z e ss f ps = some r → Goes e T (CheckC.ckL e.env (ss ++ T) s ps) r
  | [], f, s, h, ps, r, hr => by
    rw [segL, drainK_eq] at hr
    obtain ⟨h1, h2⟩ := h.drain e ps
    cases hr
    exact ⟨_, h1, by rw [h2]; exact (ckL_drain T s ps).symm⟩
  | t :: ss, f, s, h, ps, r, hr => by
    rw [segL] at hr
    rcases h.stepN e t ps (fun st ps => segL z e ss st ps) _ with h1 | ⟨a, f', ps', rfl, h1, hs⟩ <;> rw [h1] at hr
    · rw [drainK_eq] at hr
      obtain ⟨h1, h2⟩ := h.drain e ps
      rw [h2] at hr
      rcases h1.stepD e t (CheckC.drain e.env s ps).2 (fun st ps => segL z e ss st ps) _ with
        h3 | ⟨a, f', ps', rfl, h3, hs⟩ <;> rw [h3] at hr
      · rw [ife_eq, Bool.cond_eq_ite] at hr
        split at hr
        · next hc =>
          rw [List.cons_append, CheckC.ckL, closeS_seg T hc]
          dsimp only
          have ho := h1.openAt e t ss (CheckC.drain e.env s ps).2
          generalize Fast.openAt e t ss (Fast.drain e f ps).1 (CheckC.drain e.env s ps).2 = x at ho hr
          generalize hy : CheckC.openAt e.env t ss (CheckC.drain e.env s ps).1 (CheckC.drain e.env s ps).2 = y at ho
          cases ho with
          | @both a b ho =>
            obtain ⟨o, f1, ps1⟩ := a
            obtain ⟨o', s1, ps1'⟩ := b
            obtain ⟨rfl, h4, rfl⟩ := ho
            rw [openAt_append hy]
            exact h4.stage_goes (ss := ss) o (fun ex exl bs => ckM_rel e t ex exl bs h4)
              (fun h => segL_goes e hT ss h ps1) (fun o1 _ _ h => segO_goes e hT ss o1 h ps1) hr
          | nil =>
            dsimp only at hr
            rw [ife_eq, Bool.cond_eq_ite] at hr
            split at hr
            · next hj =>
              have hckS := ckS_rel e t (Rel.joinVs e ss h1 (defsOf t)) (CheckC.drain e.env s ps).2
              split at hr
              · next f1 ps1 hf =>
                obtain ⟨q, h4, hq⟩ := hckS _ hf
                rcases hq.cases with ⟨h5, -⟩ | ⟨_, _, _, h5, rfl, hq1⟩
                · cases h5
                · cases h5
                  have hop :
                      CheckC.openAt e.env t (ss ++ T) (CheckC.drain e.env s ps).1 (CheckC.drain e.env s ps).2 =
                        none := by
                    cases hop : CheckC.openAt e.env t (ss ++ T) (CheckC.drain e.env s ps).1
                        (CheckC.drain e.env s ps).2 with
                    | none => rfl
                    | some v => rw [ckS_of_open hop _] at h4; cases h4
                  rw [hop, h1.joinVs_seg hT hj, h4]
                  exact segL_goes e hT ss hq1 ps1 r hr
              · cases hr
            · cases hr
        · cases hr
      · obtain ⟨s2, h4, h5⟩ := hs (ss ++ T)
        rw [List.cons_append, ckL_atom h4]
        exact segL_goes e hT ss h5 ps' r hr
    · obtain ⟨s2, ps2, s3, h3, h4, h5⟩ := hs (ss ++ T)
      rw [List.cons_append, ckL_atom h3, ← ckL_drain (ss ++ T) s2 ps2, ← h5, ckL_drain]
      exact segL_goes e hT ss h4 ps' r hr

theorem segO_goes (e : FEnv) {T : List Stmt} (hT : z = true → stopB T = true) :
    ∀ (ss : List Stmt) (o : Och) {f : FSt} {s : CSt}, Rel f s →
    ∀ (ps : List PStmt) (r : FRes), segO z e ss o f ps = some r → Goes e T (CheckC.ckO e.env (ss ++ T) o s ps) r
  | [], _, _, _, _, _, _, hr => by rw [segO] at hr; cases hr
  | t :: ss, o, f, s, h, ps, r, hr => by
    rw [segO] at hr
    rw [List.cons_append, CheckC.ckO]
    exact h.stage_goes (ss := ss) o (fun ex exl bs => ckM_rel e t ex exl bs h) (fun h => segL_goes e hT ss h ps)
      (fun o1 _ _ h => segO_goes e hT ss o1 h ps) hr
end

/-! ## States and summaries compared by evaluation -/

noncomputable def trieB {α : Type} (f : α → α → Bool) : Trie α → Trie α → Bool
  | .nil, .nil => true
  | .node none l r, .node none l1 r1 => trieB f l l1 && trieB f r r1
  | .node (some a) l r, .node (some b) l1 r1 => f a b && (trieB f l l1 && trieB f r r1)
  | _, _ => false

theorem trieB_ok {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ s t : Trie α, trieB f s t = true → s = t
  | .nil, .nil, _ => rfl
  | .node none l r, .node none l1 r1, h => by
    simp only [trieB, Bool.and_eq_true] at h
    rw [trieB_ok hf l l1 h.1, trieB_ok hf r r1 h.2]
  | .node (some a) l r, .node (some b) l1 r1, h => by
    simp only [trieB, Bool.and_eq_true] at h
    rw [hf a b h.1, trieB_ok hf l l1 h.2.1, trieB_ok hf r r1 h.2.2]
  | .nil, .node _ _ _, h => by simp [trieB] at h
  | .node _ _ _, .nil, h => by simp [trieB] at h
  | .node none _ _, .node (some _) _ _, h => by simp [trieB] at h
  | .node (some _) _ _, .node none _ _, h => by simp [trieB] at h

noncomputable def defB : Def → Def → Bool
  | .const a b c, .const a1 b1 c1 => Nat.beq a a1 && (Nat.beq b b1 && Nat.beq c c1)
  | .xor a b, .xor a1 b1 | .mul a b, .mul a1 b1 => Nat.beq a a1 && Nat.beq b b1
  | .fpw, .fpw => true
  | _, _ => false

theorem defB_ok (a b : Def) (h : defB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [defB]

noncomputable def pairsB : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => (Nat.beq a.1 b.1 && Nat.beq a.2 b.2) && pairsB as bs
  | _, _ => false

theorem pairsB_ok : ∀ a b : List (Nat × Nat), pairsB a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [pairsB, Bool.and_eq_true, Nat.beq_eq] at h
    rw [Prod.ext h.1.1 h.1.2, pairsB_ok as bs h.2]
  | [], _ :: _, h => by simp [pairsB] at h
  | _ :: _, [], h => by simp [pairsB] at h

/-- The states agree, but for their tables and the bits below 64 of their sets. -/
noncomputable def sameB (a b : FSt) : Bool :=
  Nat.beq (a.W >>> 64) (b.W >>> 64) && (Nat.beq (a.L >>> 64) (b.L >>> 64) && (Nat.beq (a.K >>> 64) (b.K >>> 64) &&
    (Nat.beq (a.F >>> 64) (b.F >>> 64) && (trieB defB a.D.t b.D.t && trieB pairsB a.R.t b.R.t))))

theorem Rel.same {a b : FSt} (h : sameB a b = true) (ht : a.tb = b.tb) (hs : Rel a s) : Rel b s := by
  obtain ⟨W, L, K, F, ⟨D⟩, ⟨R⟩, tb⟩ := a
  obtain ⟨W1, L1, K1, F1, ⟨D1⟩, ⟨R1⟩, tb1⟩ := b
  simp only [sameB, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hW, hL, hK, hF, hD, hR⟩ := h
  cases ht
  cases trieB_ok defB_ok _ _ hD
  cases trieB_ok pairsB_ok _ _ hR
  have hb : ∀ n, bit F1 n = bit F n := fun n => by rw [bit_eq, bit_eq, hF]
  exact ⟨hW.symm.trans hs.W, hL.symm.trans hs.L, hK.symm.trans hs.K,
    fun n => by rw [← hs.D n]; simp only [FSt.dget, FSt.at, hb],
    fun n p o => by rw [← hs.R n p o]; simp only [loaded, FSt.at, hb]⟩

/-- What a walk that falls through in the state `u` leaves of the placed code; the table with it, for the kernel to
compare by name. -/
noncomputable def leftAt (u : FSt) : Option FRes → Option (Tabs × List PStmt)
  | some (.fall st ps) => bif sameB st u then some (st.tb, ps) else none
  | _ => none

theorem fall_of {u : FSt} {ps : List PStmt} : ∀ {r : Option FRes}, leftAt u r = some (u.tb, ps) →
    ∃ st, r = some (.fall st ps) ∧ ∀ s, Rel st s → Rel u s
  | some (.fall st ps1), h => by
    simp only [leftAt, Bool.cond_eq_ite] at h
    split at h
    · next hb =>
      injection h with h
      injection h with h1 h2
      exact ⟨st, by rw [h2], fun _ => Rel.same hb h1⟩
    · cases h
  | some .ret, h => by cases h
  | none, h => by cases h

noncomputable def retB : Option FRes → Bool
  | some .ret => true
  | _ => false

theorem ret_of : ∀ {r : Option FRes}, retB r = true → r = some .ret
  | some .ret, _ => rfl
  | some (.fall _ _), h => by cases h
  | none, h => by cases h

/-- The table of a state, if it agrees with `u` on the rest. -/
noncomputable def tabAt (u : FSt) : Option FSt → Option Tabs
  | some st => bif sameB st u then some st.tb else none
  | none => none

theorem st_of {u : FSt} : ∀ {r : Option FSt}, tabAt u r = some u.tb → ∃ st, r = some st ∧ ∀ s, Rel st s → Rel u s
  | some st, h => by
    simp only [tabAt, Bool.cond_eq_ite] at h
    split at h
    · next hb => exact ⟨st, rfl, fun _ => Rel.same hb (Option.some.inj h)⟩
    · cases h
  | none, h => by cases h

/-- The set of the temporaries' cells is `W`. -/
noncomputable def setB (W : Nat) : Option Nat → Bool
  | some W1 => Nat.beq (W1 >>> 64) (W >>> 64)
  | none => false

/-- The sets hold the same, the bits below 64 aside. -/
noncomputable def smEqB : Sm → Sm → Bool
  | .ret, .ret => true
  | .fall W L K, .fall W1 L1 K1 => Nat.beq (W >>> 64) (W1 >>> 64) && (Nat.beq (L >>> 64) (L1 >>> 64) &&
      Nat.beq (K >>> 64) (K1 >>> 64))
  | _, _ => false

theorem SmRel.cast : ∀ {m m1 m2 : Sm}, smEqB m m1 = true → SmRel m m2 → SmRel m1 m2
  | .ret, .ret, _, _, h => h
  | .fall _ _ _, .fall _ _ _, .fall _ _ _, hb, h => by
    simp only [smEqB, Bool.and_eq_true, Nat.beq_eq] at hb
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hb.1.symm.trans h1, hb.2.1.symm.trans h2, hb.2.2.symm.trans h3⟩
  | .fall _ _ _, .fall _ _ _, .ret, _, h => h.elim
  | .ret, .fall _ _ _, _, hb, _ => by cases hb
  | .fall _ _ _, .ret, _, hb, _ => by cases hb

/-- A run of arms gives the summary `m`: the kernel's test. -/
noncomputable def runB (e : FEnv) (ex exl : Leave) (arms : List (List Stmt)) (blocks : List (List PStmt)) (f : FSt)
    (m : Sm) : Bool :=
  match ckRun e ex exl arms blocks f with
  | some m1 => smEqB m1 m
  | none => false

/-! ## The pieces, glued -/

/-- The block `ss` placed as `ps` returns, from any state related to `f`. -/
def Ends (e : FEnv) (ss : List Stmt) (f : FSt) (ps : List PStmt) : Prop :=
  ∀ s, Rel f s → CheckC.ckL e.env ss s ps = some .ret

/-- The same, entered by the open chain `o`. -/
def EndsO (e : FEnv) (ss : List Stmt) (o : Och) (f : FSt) (ps : List PStmt) : Prop :=
  ∀ s, Rel f s → CheckC.ckO e.env ss o s ps = some .ret

/-- The arms `as` placed as `bs`, all but the last leaving by `ex`, the last by `exl`, have the summary `m`. -/
def RunOK (e : FEnv) (ex exl : Leave) (as : List (List Stmt)) (bs : List (List PStmt)) (f : FSt) (m : Sm) : Prop :=
  ∀ s, Rel f s → ∃ m1, CheckC.ckRun e.env ex exl as bs s = some m1 ∧ SmRel m m1

/-- **The end of a block**, by one evaluation. -/
theorem Ends.last (h : retB (ckL e ss f ps) = true) : Ends e ss f ps := fun s hs => by
  obtain ⟨r, h1, h2⟩ := ckL_rel e ss hs ps _ (ret_of h)
  cases r with
  | ret => exact h1
  | fall => exact h2.elim

/-- **`n` statements from the `a`th on**, by one evaluation, then the rest. -/
theorem Ends.seg {body : List Stmt} {a : Nat} (z : Bool) (n : Nat) (hz : (!z || stopB (body.drop (a + n))) = true)
    (h : leftAt f1 (segL z e ((body.drop a).take n) f ps) = some (f1.tb, ps1))
    (h1 : Ends e (body.drop (a + n)) f1 ps1) :
    Ends e (body.drop a) f ps := fun s hs => by
  obtain ⟨f2, hf, hr⟩ := fall_of h
  obtain ⟨s1, h2, h3⟩ := segL_goes e (T := body.drop (a + n)) (fun h => by rwa [h] at hz) _ hs ps _ hf
  rw [← List.drop_drop, List.take_append_drop, List.drop_drop] at h3
  rw [h3]
  exact h1 s1 (hr _ h2)

variable {ex exl : Leave} {m m1 m2 : Sm}

/-- **A run of arms**, by one evaluation. -/
theorem RunOK.of_check {as : List (List Stmt)} {bs : List (List PStmt)} (h : runB e ex exl as bs f m = true) :
    RunOK e ex exl as bs f m := fun s hs => by
  unfold runB at h
  split at h
  · next m1 hm =>
    obtain ⟨m2, h2, h3⟩ := ckRun_rel e ex exl as hs bs _ hm
    exact ⟨m2, h2, h3.cast h⟩
  · cases h

theorem flatR_cons {α : Type} (b : List α) (bs : List (List α)) : flatR (b :: bs) = b ++ flatR bs := appR_eq _ _

theorem RunOK.one {as : List (List Stmt)} {b : List (List PStmt)} (h : RunOK e ex exl as b f m) :
    RunOK e ex exl as (flatR [b]) f m := by
  rw [flatR_cons, show flatR ([] : List (List (List PStmt))) = [] from rfl, List.append_nil]; exact h

/-- **`n` arms from the `a`th on**, then the others. -/
theorem RunOK.cons {as : List (List Stmt)} {b : List (List PStmt)} {bs : List (List (List PStmt))} {a : Nat} (n : Nat)
    (h1 : RunOK e ex ex ((as.drop a).take n) b f m1) (hne : isNil (flatR bs) = false)
    (h2 : RunOK e ex exl (as.drop (a + n)) (flatR bs) f m2) :
    RunOK e ex exl (as.drop a) (flatR (b :: bs)) f (smJoin m1 m2) := fun s hs => by
  obtain ⟨n1, h3, h4⟩ := h1 s hs
  obtain ⟨n2, h5, h6⟩ := h2 s hs
  have h := ckRun_append h5 hne h3
  rw [← List.drop_drop, List.take_append_drop] at h
  rw [flatR_cons]
  exact ⟨_, h, h4.join h6⟩

/-- A run cut after `n` arms. -/
theorem RunOK.cut {as : List (List Stmt)} {b : List (List PStmt)} (n : Nat)
    (h1 : RunOK e ex ex (as.take n) (b.take n) f m1) (hne : isNil (b.drop n) = false)
    (h2 : RunOK e ex exl (as.drop n) (b.drop n) f m2) : RunOK e ex exl as b f (smJoin m1 m2) := fun s hs => by
  obtain ⟨n1, h3, h4⟩ := h1 s hs
  obtain ⟨n2, h5, h6⟩ := h2 s hs
  have h := ckRun_append h5 hne h3
  rw [List.take_append_drop, List.take_append_drop] at h
  exact ⟨_, h, h4.join h6⟩

theorem RunOK.cast {as : List (List Stmt)} {bs : List (List PStmt)} (h : RunOK e ex exl as bs f m1)
    (hm : smEqB m1 m = true) : RunOK e ex exl as bs f m := fun s hs =>
  let ⟨m2, h1, h2⟩ := h s hs
  ⟨m2, h1, h2.cast hm⟩

variable {x x1 : V} {arms : List (List Stmt)} {ss1 : List Stmt} {jn one sfp c0 nf : Nat} {fs : List Nat}
  {b b1 : List (List PStmt)} {Sg : List (List (List PStmt))} {W L K : Nat}

/-- **A stage, then the rest of its chain.** -/
theorem EndsO.next (hd : ss = .match_ x arms :: ss1) (hn : nextSel ss1 = some x1)
    (h : RunOK e (.next x1 nf one sfp) (.next x1 nf one sfp) arms b f (.fall W L K))
    (h1 : EndsO e ss1 ⟨jn, one, sfp, nf :: fs, b1 :: Sg⟩ ⟨W, L, K, f.F, f.D, f.R, f.tb⟩ ps) :
    EndsO e ss ⟨jn, one, sfp, c0 :: nf :: fs, b :: b1 :: Sg⟩ f ps := fun s hs => by
  obtain ⟨m, h2, h3⟩ := h s hs
  rcases h3.cases with ⟨h4, -⟩ | ⟨_, _, _, _, _, _, h4, rfl, hw, hl, hk⟩ <;> cases h4
  rw [hd, CheckC.ckO]
  simp only [CheckC.stageC, hn, CheckC.ckM, h2, Sm.go]
  exact h1 _ (hs.sets hw hl hk)

/-- **The last stage, then the block after the chain.** -/
theorem EndsO.last (hd : ss = .match_ x arms :: ss1) (h : RunOK e (.join jn one sfp) .fall arms b f (.fall W L K))
    (h1 : Ends e ss1 ⟨W, L, K, f.F, f.D, f.R, f.tb⟩ ps) : EndsO e ss ⟨jn, one, sfp, fs, [b]⟩ f ps := fun s hs => by
  obtain ⟨m, h2, h3⟩ := h s hs
  rcases h3.cases with ⟨h4, -⟩ | ⟨_, _, _, _, _, _, h4, rfl, hw, hl, hk⟩ <;> cases h4
  rw [hd, CheckC.ckO]
  simp only [CheckC.stageC, CheckC.ckM, h2, Sm.go]
  exact h1 _ (hs.sets hw hl hk)

/-- What the head of a chain is checked for: the state in its first stage's arms. -/
noncomputable def headF (e : FEnv) (x : V) (f : FSt) (jn lx entry one sfp : Nat) : Option FSt :=
  bif atCell e f x lx && (isOne f one && (isFp e f sfp && (fr e f jn && fr e (f.wr jn) entry))) then
    some ((f.wr jn).wr entry) else none

theorem headF_rel {lx entry : Nat} (h : tabAt f1 (headF e x f jn lx entry one sfp) = some f1.tb)
    (hs : Rel f s) :
    Rel f1 ((s.wr jn).wr entry) ∧ (CheckC.atCell e.env s x lx = true ∧ CheckC.isOne s one = true ∧
      CheckC.isFp e.env s sfp = true ∧ CheckC.fr e.env s jn = true ∧ CheckC.fr e.env (s.wr jn) entry = true) := by
  obtain ⟨f2, h, hr⟩ := st_of h
  unfold headF at h
  rw [Bool.cond_eq_ite] at h
  split at h
  · next hb =>
    cases h
    simp only [Bool.and_eq_true, hs.atCell, hs.isOne, hs.isFp, hs.fr, (hs.wr jn).fr] at hb
    exact ⟨hr _ ((hs.wr jn).wr entry), hb⟩
  · cases h

/-- **Into a chain** of two stages or more. -/
theorem Ends.chain {hh : List LHint} {lx entry : Nat} (hd : ss = .match_ x arms :: ss1)
    (hb : tabAt f1 (headF e x f jn lx entry one sfp) = some f1.tb) (hl : leLen (b1 :: Sg) ss1 = true)
    (h : EndsO e ss ⟨jn, one, sfp, fs, b :: b1 :: Sg⟩ f1 ps) :
    Ends e ss f (.chain hh jn lx entry one sfp fs (b :: b1 :: Sg) :: ps) := fun s hs => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := headF_rel hb hs
  rw [← h _ h1, hd]
  exact ckL_open rfl (by simp only [CheckC.openAt, h2, h3, h4, h5, h6, hl, Bool.and_self, Bool.cond_true])

/-- **A chain of one stage**, its arms' summary known. -/
theorem Ends.chain1 {hh : List LHint} {lx entry : Nat} (hd : ss = .match_ x arms :: ss1)
    (hb : tabAt f1 (headF e x f jn lx entry one sfp) = some f1.tb)
    (hr : RunOK e (.join jn one sfp) .fall arms b f1 (.fall W L K))
    (h : Ends e ss1 ⟨W, L, K, f1.F, f1.D, f1.R, f1.tb⟩ ps) :
    Ends e ss f (.chain hh jn lx entry one sfp [c0] [b] :: ps) := fun s hs => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := headF_rel hb hs
  obtain ⟨m, h7, h8⟩ := hr _ h1
  rcases h8.cases with ⟨h9, -⟩ | ⟨_, _, _, _, _, _, h9, rfl, hw, hl, hk⟩ <;> cases h9
  have h10 : CheckC.ckS e.env (.match_ x arms) (CheckC.joinVs e.env ss1 (defsOf (.match_ x arms)) s)
      (.chain hh jn lx entry one sfp [c0] [b] :: ps) =
        CheckC.ckArms e.env arms b ((s.wr jn).wr entry) jn one sfp ps := by
    rw [CheckC.ckS]
    simp only [defsOf, CheckC.joinVs, h2, h3, h4, h5, h6, Bool.and_self, Bool.cond_true]
  rw [hd, CheckC.ckL]
  simp only [CheckC.drain, CheckC.closeS, CheckC.openAt, h10, ckArms_run h7, Sm.go]
  exact h _ (h1.sets hw hl hk)

/-- The arms of the `match_` at a place of a block. -/
def armsAt (body : List Stmt) (i : Nat) : List (List Stmt) :=
  match body.drop i with
  | .match_ _ a :: _ => a
  | _ => []

/-! ## The other passes -/

theorem blB_append (n : Nat) : ∀ a b : List PStmt, blB n (a ++ b) = (blB n a && blB n b)
  | [], _ => rfl
  | s :: a, b => by simp only [List.cons_append, blB, ife_eq, blB_append n a b, Bool.cond_false_right, Bool.and_assoc]

theorem arB_append (n : Nat) : ∀ a b : List (List PStmt), arB n (a ++ b) = (arB n a && arB n b)
  | [], _ => rfl
  | s :: a, b => by simp only [List.cons_append, arB, ife_eq, arB_append n a b, Bool.cond_false_right, Bool.and_assoc]

theorem blB_nil (n : Nat) : blB n (flatR []) = true := rfl
theorem arB_nil (n : Nat) : arB n (flatR []) = true := rfl

theorem blB_flat (n : Nat) (b : List PStmt) (bs : List (List PStmt)) :
    blB n (flatR (b :: bs)) = (blB n b && blB n (flatR bs)) := by rw [flatR_cons, blB_append]

theorem arB_flat (n : Nat) (b : List (List PStmt)) (bs : List (List (List PStmt))) :
    arB n (flatR (b :: bs)) = (arB n b && arB n (flatR bs)) := by rw [flatR_cons, arB_append]

theorem blB_cons (n : Nat) {b : List PStmt} {bs : List (List PStmt)} (h : blB n b = true)
    (h1 : blB n (flatR bs) = true) : blB n (flatR (b :: bs)) = true := by rw [blB_flat, h, h1]; rfl

theorem arB_cons (n : Nat) {b : List (List PStmt)} {bs : List (List (List PStmt))} (h : arB n b = true)
    (h1 : arB n (flatR bs) = true) : arB n (flatR (b :: bs)) = true := by rw [arB_flat, h, h1]; rfl

theorem blB_chain (n : Nat) {hs : List LHint} {lx entry : Nat} (h : (lt3 n jn lx entry && lt3 n one sfp sfp) = true)
    (h1 : sgB n Sg = true) : blB n [.chain hs jn lx entry one sfp fs Sg] = true := by
  rw [Bool.and_eq_true] at h
  simp only [blB, stB, ife_eq, band_eq, h.1, h.2, h1]
  rfl

theorem sgB_nil (n : Nat) : sgB n [] = true := rfl
theorem sgB_cons (n : Nat) (h : arB n b = true) (h1 : sgB n Sg = true) : sgB n (b :: Sg) = true := by
  simp only [sgB, ife_eq, h, h1, Bool.cond_true]

theorem addrL_append (e : FEnv) : ∀ a b : List Stmt, addrL e (a ++ b) = (addrL e a && addrL e b)
  | [], _ => rfl
  | s :: a, b => by simp only [List.cons_append, addrL, band_eq, addrL_append e a b, Bool.and_assoc]

/-- `n` statements from the `a`th on, then the others. -/
theorem addrL_at {body : List Stmt} {a : Nat} (n : Nat) (h : addrL e ((body.drop a).take n) = true)
    (h1 : addrL e (body.drop (a + n)) = true) : addrL e (body.drop a) = true := by
  rw [← List.take_append_drop n (body.drop a), List.drop_drop, addrL_append, h, h1]; rfl

/-- The cells of the temporaries of `ss` added to the set `W` give `W1`. -/
def Tmps (e : FEnv) (ss : List Stmt) (W W1 : Nat) : Prop :=
  CheckC.tmpSet e.env (Stmt.tmpsList ss) (W >>> 64) = some (W1 >>> 64)

theorem tmpSet_append (e : Env) : ∀ (a b : List V) (W : Nat),
    CheckC.tmpSet e (a ++ b) W = (CheckC.tmpSet e a W).bind (CheckC.tmpSet e b)
  | [], _, _ => rfl
  | v :: a, b, W => by
    rw [List.cons_append, CheckC.tmpSet, CheckC.tmpSet]
    cases CheckC.cellV e v with
    | none => rfl
    | some c =>
      dsimp only
      simp only [Bool.cond_eq_ite]
      split
      · exact tmpSet_append e a b _
      · rfl

theorem tmpsList_append : ∀ a b : List Stmt, Stmt.tmpsList (a ++ b) = Stmt.tmpsList a ++ Stmt.tmpsList b
  | [], _ => rfl
  | s :: a, b => by rw [List.cons_append, Stmt.tmpsList, Stmt.tmpsList, tmpsList_append a b, List.append_assoc]

theorem Tmps.last {W W1 : Nat} (h : setB W1 (tmpSet e (Stmt.tmpsList ss) W) = true) : Tmps e ss W W1 := by
  unfold setB at h
  split at h
  · next W2 h2 => rw [Nat.beq_eq] at h; unfold Tmps; rw [← h]; exact tmpSet_rel _ h2
  · cases h

/-- `n` statements from the `a`th on, then the others. -/
theorem Tmps.seg {body : List Stmt} {a W W1 W2 : Nat} (n : Nat)
    (h : setB W1 (tmpSet e (Stmt.tmpsList ((body.drop a).take n)) W) = true) (h1 : Tmps e (body.drop (a + n)) W1 W2) :
    Tmps e (body.drop a) W W2 := by
  have h := Tmps.last h
  unfold Tmps at h h1 ⊢
  rw [← List.take_append_drop n (body.drop a), List.drop_drop, tmpsList_append, tmpSet_append, h]
  exact h1

/-- **The check of a function, from its pieces.** -/
theorem check_of {G : FGiven} {fn : Core.Fn} {pf : PFn} {f0 : FSt} (he : envOf G fn pf = e)
    (h2 : Nat.ble 2 e.size = true) (hb : blB e.size pf.body = true) (ha : addrL e fn.body = true)
    (hW : Tmps e fn.body 55340232221128654848 W)
    (hi : tabAt f0 (initP e fn.params 2 ⟨W, 0, 0, 0, {}, {}, G.tb⟩) = some f0.tb)
    (hs : tabAt f1 (initSelf e f0) = some f1.tb) (h : Ends e fn.body f1 pf.body) :
    checkC G.slow fn pf = true := by
  subst he
  obtain ⟨g0, hi, r0⟩ := st_of hi
  obtain ⟨g1, hs, r1⟩ := st_of hs
  obtain ⟨s, hs0, hr⟩ := initP_rel _ (Rel.init W G.tb) hi
  obtain ⟨s1, hs1, hr1⟩ := initSelf_rel _ (r0 _ hr) hs
  rw [addrL_eq] at ha
  exact checkC_of h2 (belowB_iff.2 (blB_below hb 0)) ha hW hs0 hs1 (h _ (r1 _ hr1))

end
end LeanVM.Compiler.CheckC.Fast

/-- info: 'LeanVM.Compiler.CheckC.Fast.check_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.CheckC.Fast.check_of
