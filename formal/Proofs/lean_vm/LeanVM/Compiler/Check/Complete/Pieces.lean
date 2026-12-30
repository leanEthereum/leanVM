/-
  LeanVM.Compiler.Check.Complete.Pieces

  The completeness check of a large function in pieces.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Parts
public import LeanVM.KernelRfl

/-!
# The check in pieces

One evaluation of `checkC` on a large function takes too much memory. Here its walk is cut: the kernel evaluates the
walk on each piece, from a literal state to a literal state, and the pieces are glued as facts on accepted statements
(`Walks`, `WalksO`, `Runs`). `check_of` ends.

A block is cut between any two statements: a piece is the walk `ckL` on a run of statements, which gives the state and
the placed statements after it. A value that a statement of the piece defines and a later one is equated with needs both
in the piece. A chain is cut into its stages, a stage into runs of arms (`ckRun`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

local infixr:35 " &. " => band

/-! ## States and summaries compared by evaluation -/

/-- The definitions `D` are among those of `D1`. -/
def subD (D1 : List (Nat × Def)) : List (Nat × Def) → Bool
  | [] => true
  | (n, d) :: D => anyD n d.eqB D1 &. subD D1 D

/-- The states have the same sets, and `b` no definition that `a` has not. -/
def sameB (a b : CSt) : Bool :=
  sameSet a.W b.W &. (sameSet a.L b.L &. (sameSet a.K b.K &. (sameSet a.F b.F &. subD a.D b.D)))

/-- What a walk that falls through in the state `u` leaves of the placed code. -/
def leftAt (u : CSt) : Option Res → Option (List PStmt)
  | some (.fall st ps) => ife (sameB st u) (some ps) none
  | _ => none

/-- The state is `u`. -/
def isSt (u : CSt) : Option CSt → Bool
  | some st => sameB st u
  | none => false

/-- The set of the temporaries' cells is `W`. -/
def setB (W : Nat) : Option Nat → Bool
  | some W1 => sameSet W1 W
  | none => false

/-- The summaries have the same sets. -/
def smEqB : Sm → Sm → Bool
  | .ret, .ret => true
  | .fall W L K, .fall W1 L1 K1 => sameSet W W1 &. (sameSet L L1 &. sameSet K K1)
  | _, _ => false

/-- A run of arms gives the summary `m`: the kernel's test. -/
def runB (e : Env) (ex exl : Leave) (arms : List (List Stmt)) (blocks : List (List PStmt)) (st : CSt) (m : Sm) : Bool :=
  match ckRun e ex exl arms blocks st with
  | some m1 => smEqB m1 m
  | none => false

variable {e : Env} {ss ss1 : List Stmt} {st st1 : CSt} {ps ps1 : List PStmt} {ex exl : Leave} {m m1 m2 : Sm}

theorem subD_ok {D1 : List (Nat × Def)} : ∀ {D : List (Nat × Def)}, subD D1 D = true → ∀ p ∈ D, p ∈ D1
  | (n, d) :: D, h => by
    obtain ⟨h1, h2⟩ := band_iff.mp h
    obtain ⟨x, h3, h4⟩ := anyD_ok h1
    rw [← Def.eqB_eq h4] at h3
    exact List.forall_mem_cons.mpr ⟨h3, subD_ok h2⟩
  | [], _ => fun _ h => nomatch h

/-- **A state is true of the words another with the same sets is true of.** -/
theorem Inv.same (h : sameB st st1 = true) (I : Complete.Inst) (Φ : PF) (hi : Inv e I st Φ) : Inv e I st1 Φ := by
  simp only [sameB, band_iff] at h
  obtain ⟨hW, hL, hK, hF, hD⟩ := h
  exact ⟨fun n w hn => by rw [bit_of_same hW]; exact hi.dom n w hn,
    fun n hn => by rw [bit_of_same hW]; exact hi.occ n hn,
    fun n hn => hi.lv n (by rwa [bit_of_same hL] at hn), fun n hn => hi.k n (by rwa [bit_of_same hK] at hn),
    fun n x hn hx => hi.f n x (by rwa [bit_of_same hF] at hn) hx, fun p hp => hi.d p (subD_ok hD p hp)⟩

theorem SmOK.same : ∀ {m m1 : Sm}, smEqB m m1 = true → ∀ I s Φ, SmOK e I s m Φ → SmOK e I s m1 Φ
  | .ret, .ret, _, _, _, _, h => h
  | .fall _ _ _, .fall W1 L1 K1, hb, I, s, Φ, ⟨_, _, _, he, h⟩ => by
    cases he
    simp only [smEqB, band_iff] at hb
    exact ⟨W1, L1, K1, rfl, h.less (Le.refl _) h (fun n hn => by rwa [bit_of_same hb.1])
      (fun n hn => by rwa [bit_of_same hb.2.1] at hn) (fun n hn => by rwa [bit_of_same hb.2.2] at hn) rfl rfl⟩
  | .fall _ _ _, .ret, hb, _, _, _, _ | .ret, .fall _ _ _, hb, _, _, _, _ => by cases hb

/-! ## The pieces, glued -/

/-- **The end of a block**, by one evaluation. -/
theorem Walks.last (h : retB (ckL e ss st ps) = true) : Walks e ss st ps .ret := ckL_ok _ _ _ _ (ret_of h)

/-- **`n` statements from the `a`th on**, by one evaluation, then the rest. -/
theorem Walks.seg {body : List Stmt} {a : Nat} (n : Nat)
    (h : leftAt st1 (ckL e ((body.drop a).take n) st ps) = some ps1) (h1 : Walks e (body.drop (a + n)) st1 ps1 .ret) :
    Walks e (body.drop a) st ps .ret := by
  unfold leftAt at h
  split at h
  · next st2 ps2 hc =>
    obtain ⟨hs, h⟩ := ife_some h
    cases h
    rw [← List.take_append_drop n (body.drop a), List.drop_drop]
    exact Walks.append (ckL_ok _ _ _ _ hc).weaken (h1.from (Inv.same hs))
  · cases h

/-- **A run of arms**, by one evaluation. -/
theorem Runs.of_check {as : List (List Stmt)} {bs : List (List PStmt)} (h : runB e ex exl as bs st m = true) :
    Runs e ex exl as bs st m := by
  unfold runB at h
  split at h
  · next hm => exact (ckRun_ok _ _ _ _ _ _ hm).imp (SmOK.same h)
  · cases h

theorem flatR_cons {α : Type} (b : List α) (bs : List (List α)) : flatR (b :: bs) = b ++ flatR bs := appR_eq _ _

theorem Runs.flat {as : List (List Stmt)} {b : List (List PStmt)} (h : Runs e ex exl as b st m) :
    Runs e ex exl as (flatR [b]) st m := by
  rw [flatR_cons, show flatR ([] : List (List (List PStmt))) = [] from rfl, List.append_nil]; exact h

theorem ne_nil {α : Type} {l : List α} (h : isNil l = false) : l ≠ [] := by rintro rfl; cases h

/-- **`n` arms from the `a`th on**, then the others. -/
theorem Runs.seg {as : List (List Stmt)} {b : List (List PStmt)} {bs : List (List (List PStmt))} {a : Nat} (n : Nat)
    (h1 : Runs e ex ex ((as.drop a).take n) b st m1) (hne : isNil (flatR bs) = false)
    (h2 : Runs e ex exl (as.drop (a + n)) (flatR bs) st m2) :
    Runs e ex exl (as.drop a) (flatR (b :: bs)) st (m1.join m2) := by
  have h := h1.append (ne_nil hne) h2
  rwa [← List.drop_drop, List.take_append_drop, ← flatR_cons] at h

theorem Runs.cast {as : List (List Stmt)} {bs : List (List PStmt)} (h : Runs e ex exl as bs st m1)
    (hm : smEqB m1 m = true) : Runs e ex exl as bs st m := h.imp (SmOK.same hm)

variable {x x1 : V} {arms : List (List Stmt)} {jn one sfp c0 nf : Nat} {fs : List Nat}
  {b b1 : List (List PStmt)} {Sg : List (List (List PStmt))} {W L K : Nat} {r : Res}

/-- **A stage, then the rest of its chain.** -/
theorem WalksO.next (hd : ss = .match_ x arms :: ss1) (hn : nextSel ss1 = some x1)
    (h : Runs e (.next x1 nf one sfp) (.next x1 nf one sfp) arms b st (.fall W L K))
    (h1 : WalksO e ss1 ⟨jn, one, sfp, nf :: fs, b1 :: Sg⟩ ⟨W, L, K, st.F, st.D⟩ ps r) :
    WalksO e ss ⟨jn, one, sfp, c0 :: nf :: fs, b :: b1 :: Sg⟩ st ps r := by
  rw [hd]
  exact WalksO.stage (Sg := b1 :: Sg) h ⟨x1, c0, nf, fs, hn, rfl, rfl, rfl, fun _ _ _ he => by cases he; exact h1⟩

/-- **The last stage, then the block after the chain.** -/
theorem WalksO.last (hd : ss = .match_ x arms :: ss1) (h : Runs e (.join jn one sfp) .fall arms b st (.fall W L K))
    (h1 : Walks e ss1 ⟨W, L, K, st.F, st.D⟩ ps r) : WalksO e ss ⟨jn, one, sfp, fs, [b]⟩ st ps r := by
  rw [hd]
  exact WalksO.stage (Sg := []) h ⟨rfl, rfl, fun _ _ _ he => by cases he; exact h1⟩

/-- **Into a chain.** -/
theorem Walks.into {hh : List LHint} {lx entry : Nat} (hd : ss = .match_ x arms :: ss1)
    (hb : isSt st1 (headC e x st jn lx entry one sfp) = true) (hl : leLen Sg ss1 = true)
    (h : WalksO e ss ⟨jn, one, sfp, fs, b :: Sg⟩ st1 ps r) :
    Walks e ss st (.chain hh jn lx entry one sfp fs (b :: Sg) :: ps) r := by
  unfold isSt at hb
  split at hb
  · next st2 hc =>
    subst hd
    exact Walks.chain hc hl fun _ _ _ _ _ _ hS _ tl i₀ q _ _ _ _ he hi => h hS tl i₀ q he (Inv.same hb _ _ hi)
  · cases hb

/-- The arms of the `match_` at a place of a block. -/
def armsAt (body : List Stmt) (i : Nat) : List (List Stmt) :=
  match body.drop i with
  | .match_ _ a :: _ => a
  | _ => []

/-! ## The other passes -/

theorem blB_append {n : Nat} : ∀ {a b : List PStmt}, blB n a = true → blB n b = true → blB n (a ++ b) = true
  | [], _, _, h => h
  | _ :: _, _, h1, h => band_iff.mpr ⟨(band_iff.mp h1).1, blB_append (band_iff.mp h1).2 h⟩

theorem arB_append {n : Nat} : ∀ {a b : List (List PStmt)}, arB n a = true → arB n b = true → arB n (a ++ b) = true
  | [], _, _, h => h
  | _ :: _, _, h1, h => band_iff.mpr ⟨(band_iff.mp h1).1, arB_append (band_iff.mp h1).2 h⟩

theorem addrL_append : ∀ {a b : List Stmt}, addrL e a = true → addrL e b = true → addrL e (a ++ b) = true
  | [], _, _, h => h
  | _ :: _, _, h1, h => by
    rw [addrL] at h1
    rw [List.cons_append, addrL]
    exact band_iff.mpr ⟨(band_iff.mp h1).1, addrL_append (band_iff.mp h1).2 h⟩

theorem blB_nil (n : Nat) : blB n (flatR []) = true := rfl
theorem arB_nil (n : Nat) : arB n (flatR []) = true := rfl
theorem sgB_nil (n : Nat) : sgB n [] = true := rfl

theorem blB_cons (n : Nat) {b : List PStmt} {bs : List (List PStmt)} (h : blB n b = true)
    (h1 : blB n (flatR bs) = true) : blB n (flatR (b :: bs)) = true := by rw [flatR_cons]; exact blB_append h h1

theorem arB_cons (n : Nat) {b : List (List PStmt)} {bs : List (List (List PStmt))} (h : arB n b = true)
    (h1 : arB n (flatR bs) = true) : arB n (flatR (b :: bs)) = true := by rw [flatR_cons]; exact arB_append h h1

theorem sgB_cons (n : Nat) (h : arB n b = true) (h1 : sgB n Sg = true) : sgB n (b :: Sg) = true := band_iff.mpr ⟨h, h1⟩

theorem blB_chain (n : Nat) {hs : List LHint} {lx entry : Nat} (h : (lt3 n jn lx entry && lt3 n one sfp sfp) = true)
    (h1 : sgB n Sg = true) : blB n [.chain hs jn lx entry one sfp fs Sg] = true := by
  rw [Bool.and_eq_true] at h
  simp only [blB, stB, band_iff, h.1, h.2, h1, true_and]

/-- `n` statements from the `a`th on, then the others. -/
theorem addrL_at {body : List Stmt} {a : Nat} (n : Nat) (h : addrL e ((body.drop a).take n) = true)
    (h1 : addrL e (body.drop (a + n)) = true) : addrL e (body.drop a) = true := by
  have := addrL_append h h1
  rwa [← List.drop_drop, List.take_append_drop] at this

/-- The temporaries of the statements `ss` (`Tmps`). -/
def TmpsL (e : Env) (ss : List Stmt) (W W1 : Nat) : Prop := Tmps e (Stmt.tmpsList ss) W W1

theorem TmpsL.last {W W1 : Nat} (h : setB W1 (tmpSet e (Stmt.tmpsList ss) W) = true) : TmpsL e ss W W1 := by
  unfold setB at h
  split at h
  · next W2 h2 =>
    obtain ⟨h3, h4⟩ := tmpSet_ok h2
    simp only [← bit_of_same h] at h3 h4
    exact ⟨h3, h4⟩
  · cases h

/-- `n` statements from the `a`th on, then the others. -/
theorem TmpsL.seg {body : List Stmt} {a W W1 W2 : Nat} (n : Nat)
    (h : setB W1 (tmpSet e (Stmt.tmpsList ((body.drop a).take n)) W) = true)
    (h1 : TmpsL e (body.drop (a + n)) W1 W2) : TmpsL e (body.drop a) W W2 := by
  have := Tmps.append (TmpsL.last h) h1
  rwa [← tmpsList_append, ← List.drop_drop, List.take_append_drop] at this

/-- **The check of a function, from its pieces.** -/
theorem check_of {G : Given} {fn : Core.Fn} {rets : Nat} {pf : PFn} {W : Nat} (he : envOf G fn rets pf = e)
    (h2 : Nat.ble 2 e.size = true) (hb : blB e.size pf.body = true) (ha : addrL e fn.body = true)
    (hW : TmpsL e fn.body header W) (hs : isSt st (initC e fn.params W) = true) (h : Walks e fn.body st pf.body .ret) :
    Checked G fn rets pf := by
  subst he
  unfold isSt at hs
  split at hs
  · next st1 h1 => exact ⟨Nat.le_of_ble_eq_true h2, blB_below hb 0, ha, W, st1, hW, h1, h.from (Inv.same hs)⟩
  · cases hs

end
end LeanVM.Compiler.CheckC

/-- info: 'LeanVM.Compiler.CheckC.check_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.CheckC.check_of
