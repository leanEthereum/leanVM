/-
  LeanVM.Guest.Emit.WinC

  Completeness's companion in windows: the walk on pairs with the completeness hooks split at
  top-level statements, each piece an equation the kernel checks, the companion carried across.
-/

module

public import LeanVM.Guest.Emit.Win
public import LeanVM.Guest.Emit.Cpl.Hook
public import LeanVM.Guest.Emit.HooksMap

/-!
# Completeness in windows

A long function's `emitOkK2CL` (`CplK.lean`) is one evaluation of the walk with the completeness hooks.
`emitOkK2CL_of_winsRC` gives it from windows, as `finalOk_of_winsR` (`Win.lean`) gives the emitter's final check.

* **The companion never reads the output before its base** (`CS.ap`): the hooks read the output only to
  count what was emitted from the companion's base on (`spanAdd`), and a walk's state grows from it
  (`Grows`). So a walk on pairs from a state with output `o` and obligations `t` added, its companion's
  base with them too, is the walk without them, then `o`, `t` added to the state and to the companion's
  base (`walkLH_ap`, `walkSH_ap`, `walkAH_ap`).
* **The hooks read the companion's base by its offset alone** (`spanAdd`): they respect `CS.norm`, which keeps
  only the base's offset (`hooks_resp`), so two companions alike but for their bases at one offset walk to
  companions alike but for their bases (`walkPH_norm`, by `Hooks.hom_post` and `walkPH_map`). A window is an
  equation under `CS.norm` (`WinEqC`), and it starts from the companion of its counts, its named values and its
  `pend` based at its state: past a `match`, whose companion is based at its last arm's join, as anywhere else.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

/-! ## A prefix of the walk on pairs -/

/-- **A prefix of a block's walk on pairs**: its statements walked as `walkLH` does, without the block's end. -/
noncomputable def walkPH {C : Type} (H : Hooks C) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (ss : List Core.Stmt) :
    St × C → St × C :=
  List.rec (motive := fun _ ↦ St × C → St × C) (fun p ↦ p)
    (fun s _ r p ↦ r (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2))) ss

section Prefix

variable {C : Type} (H : Hooks C) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ)

theorem walkPH_append : ∀ (xs ys : List Core.Stmt) (p : St × C),
    walkPH H X cl fs np (xs ++ ys) p = walkPH H X cl fs np ys (walkPH H X cl fs np xs p)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => walkPH_append xs ys _

/-- A block's walk on pairs is its prefix walk, then the block's end. -/
theorem walkLH_walkPH : ∀ (ss : List Core.Stmt) (p : St × C),
    walkLH H X cl fs np ss p = (lNil (walkPH H X cl fs np ss p).1, H.nil (walkPH H X cl fs np ss p).1 (walkPH H X cl fs np ss p).2)
  | [], _ => rfl
  | s :: ss, p => by
    rw [show walkLH H X cl fs np (s :: ss) p =
      walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2)) from rfl,
      walkLH_walkPH ss]
    rfl

/-- The prefix walk's state is `walkP`'s. -/
theorem walkPH_fst : ∀ (ss : List Core.Stmt) (p : St × C), (walkPH H X cl fs np ss p).1 = walkP X cl fs np ss p.1
  | [], _ => rfl
  | s :: ss, p => by
    show (walkPH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2))).1 =
      walkP X cl fs np ss (walkS X cl fs np s (chainOk s (forceS p.1)))
    rw [walkPH_fst ss, walkSH_fst]

/-- With no cuts, the body's walk on pairs with the cuts' tests is its walk, passing. -/
theorem walkCutsH_noCuts : ∀ (ss : List Core.Stmt) (i : ℕ) (p : St × C),
    walkCutsH H X cl fs np ss i [] true p = (walkLH H X cl fs np ss p, true)
  | [], _, _ => rfl
  | s :: ss, i, p => by
    show walkCutsH H X cl fs np ss (Nat.succ i) [] true (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2)) = _
    rw [walkCutsH_noCuts ss]
    rfl

end Prefix

/-- **A prefix walk on `C₂`, projected, is the prefix walk on `C₁`.** -/
theorem walkPH_map {C₁ C₂ : Type} {H₁ : Hooks C₁} {H₂ : Hooks C₂} {π : C₂ → C₁} (hm : Hooks.Hom H₁ H₂ π)
    (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (p : St × C₂), mapP π (walkPH H₂ X cl fs np ss p) = walkPH H₁ X cl fs np ss (mapP π p)
  | [], _ => rfl
  | s :: ss, p => by
    show mapP π (walkPH H₂ X cl fs np ss (walkSH H₂ X cl fs np s (chainOk s (forceS p.1), H₂.force p.2))) =
      walkPH H₁ X cl fs np ss (walkSH H₁ X cl fs np s (chainOk s (forceS p.1), H₁.force (π p.2)))
    rw [walkPH_map hm X cl fs np ss, walkSH_map hm X cl fs np s]
    simp only [mapP, hm.force]

namespace CplK

/-- A state with `st`'s offset and nothing else: all the hooks read of a companion's base. -/
def pcOnly (st : St) : St :=
  { pc := st.pc, out := [], sites := [], sc := {}, tbl := [], may := 0, must := 0, bad := 0 }

/-- **The companion as the hooks read it**: its base by its offset alone. -/
def CS.norm (c : CS) : CS := ⟨c.cnt, pcOnly c.base, c.nm, c.ok, c.ac, c.pend⟩

/-- The companion under output `o` and obligations `t` added before: its base's. -/
def CS.ap (o : List EInstr) (t : List (ℕ × Imm)) (c : CS) : CS := ⟨c.cnt, c.base.app o t, c.nm, c.ok, c.ac, c.pend⟩

/-- A pair under output `o` and obligations `t` added before. -/
def pap (o : List EInstr) (t : List (ℕ × Imm)) (p : St × CS) : St × CS := (p.1.app o t, p.2.ap o t)

theorem pap_mk (o : List EInstr) (t : List (ℕ × Imm)) (st : St) (c : CS) : pap o t (st, c) = (st.app o t, c.ap o t) :=
  rfl

theorem CS.ap_nil (c : CS) : c.ap [] [] = c := by
  obtain ⟨k, b, nm, ok, ac, pend⟩ := c; simp [CS.ap, St.app_nil]

theorem CS.ap_ap (o o' : List EInstr) (t t' : List (ℕ × Imm)) (c : CS) : (c.ap o t).ap o' t' = c.ap (o ++ o') (t ++ t') := by
  simp [CS.ap, St.app_app]

/-- The counts of a list's first instructions never read past them. -/
theorem outCnt_take : ∀ (l m m' : List EInstr) (c : C6), outCnt (l ++ m) l.length c = outCnt (l ++ m') l.length c
  | [], m, m', c => by rw [List.nil_append, List.nil_append, List.length_nil, outCnt_zero, outCnt_zero]
  | i :: l, m, m', c => by
    rw [List.cons_append, List.cons_append, List.length_cons, outCnt_cons, outCnt_cons]
    exact outCnt_take l m m' _

/-- **A span never reads the output before it.** -/
theorem spanAdd_app {b s : St} (h : Grows b s) (o : List EInstr) (t : List (ℕ × Imm)) (c : C6) :
    spanAdd (b.app o t) (s.app o t) c = spanAdd b s c := by
  obtain ⟨l, hl, hp⟩ := h
  show outCnt (s.out ++ o) (Nat.sub s.pc b.pc) c = outCnt s.out (Nat.sub s.pc b.pc) c
  rw [hl, hp, show Nat.sub (b.pc + l.length) b.pc = l.length by simp, List.append_assoc]
  exact outCnt_take l (b.out ++ o) b.out c

theorem stmtStep_app (X : Ctx) (cl : Core.V → ℕ) (np : ℕ) (q : Q) (s : Site) (nm : ℕ) (st' : St) (o : List EInstr)
    (t : List (ℕ × Imm)) (u : Core.Stmt) : stmtStep X cl np q s nm (st'.app o t) u = stmtStep X cl np q s nm st' u := by
  cases u <;> rfl

/-! ## The hooks under added output -/

section Hooks

variable (X : Ctx) (cl : Core.V → ℕ) (np : ℕ) (q : Q) (o : List EInstr) (tb : List (ℕ × Imm))

local notation "H" => hooks X cl np q

theorem stmt_ap (u : Core.Stmt) {st st' : St} (c : CS) (hb : Grows c.base st') :
    (H).stmt u (st.app o tb) (st'.app o tb) (c.ap o tb) = ((H).stmt u st st' c).ap o tb := by
  rw [hooks_stmt, hooks_stmt, pop_app, stmtStep_app]
  simp only [CS.ap, spanAdd_app hb]

theorem iteIn_ap (cv : Core.V) {st st2 : St} (c : CS) (hb : Grows c.base st2) :
    (H).iteIn cv (st.app o tb) (st2.app o tb) (c.ap o tb) = ((H).iteIn cv st st2 c).ap o tb := by
  show (⟨spanAdd (c.base.app o tb) (st2.app o tb) c.cnt, st2.app o tb, addN q c.nm [cv],
    c.ok && iteOk X cl q (pop (st.app o tb)).1 cv, c.ac, 0⟩ : CS) = ⟨spanAdd c.base st2 c.cnt, st2.app o tb,
    addN q c.nm [cv], c.ok && iteOk X cl q (pop st).1 cv, c.ac, 0⟩
  rw [pop_app, spanAdd_app hb]

theorem iteElse_ap (sA sA' : St) (c2 cA : CS) (o' : List EInstr) (t' : List (ℕ × Imm)) :
    (H).iteElse (sA.app o' t') (sA'.app o tb) (c2.ap o tb) (cA.ap o tb) = ((H).iteElse sA sA' c2 cA).ap o tb := rfl

theorem iteEnd1_ap (sA : St) (c2 cA : CS) (o' : List EInstr) (t' : List (ℕ × Imm)) :
    (H).iteEnd1 (sA.app o' t') (c2.ap o tb) (cA.ap o tb) = ((H).iteEnd1 sA c2 cA).ap o tb := rfl

theorem iteEnd_ap {sA sA' : St} (c2 cA cB : CS) (h : Grows sA sA') :
    (H).iteEnd (sA.app o tb) (sA'.app o tb) (c2.ap o tb) (cA.ap o tb) (cB.ap o tb) =
      ((H).iteEnd sA sA' c2 cA cB).ap o tb := by
  show (⟨C6.max (spanAdd (sA.app o tb) (sA'.app o tb) cA.cnt) cB.cnt, cB.base.app o tb, c2.nm, cB.ok, c2.ac, 0⟩ : CS) =
    ⟨C6.max (spanAdd sA sA' cA.cnt) cB.cnt, cB.base.app o tb, c2.nm, cB.ok, c2.ac, 0⟩
  rw [spanAdd_app h]

theorem matchIn_ap (x : Core.V) {st st2 : St} (c : CS) (hb : Grows c.base st2) :
    (H).matchIn x (st.app o tb) (st2.app o tb) (c.ap o tb) = ((H).matchIn x st st2 c).ap o tb := by
  show (⟨spanAdd (c.base.app o tb) (st2.app o tb) c.cnt, st2.app o tb, c.nm,
    c.ok && matchOk X cl q (pop (st.app o tb)).1 c.pend c.nm x && (chainStep X cl q (pop (st.app o tb)).1 c.nm x).1,
    armList q x, (chainStep X cl q (pop (st.app o tb)).1 c.nm x).2⟩ : CS) = ⟨spanAdd c.base st2 c.cnt, st2.app o tb, c.nm,
    c.ok && matchOk X cl q (pop st).1 c.pend c.nm x && (chainStep X cl q (pop st).1 c.nm x).1, armList q x,
    (chainStep X cl q (pop st).1 c.nm x).2⟩
  rw [pop_app, spanAdd_app hb]

theorem armIn_ap (c0 r : CS) : (H).armIn (c0.ap o tb) (r.ap o tb) = ((H).armIn c0 r).ap o tb := rfl

theorem armOut_ap {sA sJ : St} (c0 r a : CS) (h : Grows sA sJ) :
    (H).armOut (sA.app o tb) (sJ.app o tb) (c0.ap o tb) (r.ap o tb) (a.ap o tb) =
      ((H).armOut sA sJ c0 r a).ap o tb := by
  simp only [hooks, CS.ap]
  rcases r.ac with _ | ⟨b, bs⟩ <;> simp only [spanAdd_app h]

theorem matchOut_ap (c r : CS) : (H).matchOut (c.ap o tb) (r.ap o tb) = ((H).matchOut c r).ap o tb := rfl

theorem nil_ap {st : St} (c : CS) (hb : Grows c.base st) : (H).nil (st.app o tb) (c.ap o tb) = ((H).nil st c).ap o tb := by
  show (⟨spanAdd (c.base.app o tb) (st.app o tb) c.cnt, st.app o tb, c.nm, c.ok, c.ac, 0⟩ : CS) =
    ⟨spanAdd c.base st c.cnt, st.app o tb, c.nm, c.ok, c.ac, 0⟩
  rw [spanAdd_app hb]

theorem force_ap (c : CS) : (H).force (c.ap o tb) = ((H).force c).ap o tb := by
  show forceC (c.ap o tb) = (forceC c).ap o tb
  rw [forceC_eq, forceC_eq]

/-- **The hooks read the companion's base by its offset alone.** -/
theorem hooks_resp : (H).Resp CS.norm :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun c ↦ by show CS.norm (forceC (CS.norm c)) = CS.norm (forceC c); rw [forceC_eq, forceC_eq]; rfl⟩

end Hooks

/-! ## The walk on pairs under added output -/

section Walk

variable (X : Ctx) (loc : Trie ℕ) (np : ℕ) (q : Q) (fs : ℕ) (o : List EInstr) (tb : List (ℕ × Imm))

local notation "H" => hooks X (cellOf loc) np q
local notation "cl" => cellOf loc

/-- What a block's walk on pairs does under added output: the same, then the output added. -/
def ApW (r : St × CS → St × CS) : Prop := ∀ st c, Grows c.base st → r ((st.app o tb), c.ap o tb) = pap o tb (r (st, c))

/-- What a `match`'s arms' walk on pairs does under added output. -/
def ApA (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → CS → ℕ → St × CS → St × CS) : Prop :=
  ∀ first jn one fpc nx sc0 ent c0 j st c, Grows c.base st →
    ra first jn one fpc nx sc0 (ent.app o tb) (c0.ap o tb) j ((st.app o tb), c.ap o tb) =
      pap o tb (ra first jn one fpc nx sc0 ent c0 j (st, c))

theorem liftH_ap (u : Core.Stmt) (f : St → St) (hf : ∀ st, f (st.app o tb) = (f st).app o tb)
    (hg : ∀ st, Grows st (f st)) : ApW o tb (liftH H u f) := by
  intro st c hb
  show (f (st.app o tb), (H).stmt u (st.app o tb) (f (st.app o tb)) (c.ap o tb)) = pap o tb (f st, (H).stmt u st (f st) c)
  rw [hf, stmt_ap X cl np q o tb u c (hb.trans (hg st))]
  rfl

theorem sIteH_ap (cv : Core.V) (z n : List Core.Stmt) (rz rn : St × CS → St × CS) (hz : ApW o tb rz)
    (hz' : MonoW rz) (hn : ApW o tb rn) : ApW o tb (sIteH H X cl fs np cv z n rz rn) := by
  intro st c hb
  unfold sIteH
  dsimp only
  rw [pop_app]
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  rw [plumbsS_app]
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only <;> try rfl
  simp only [St.app_sc, need_app, put_app]
  have h2 := ((h1.trans (adv_need (fpOk X st1.sc fp) 30 _)).trans (adv_put (.set bd (.pc tB)) _)).trans
    (adv_put (.jump (cl cv) bd fp) _)
  generalize put (.jump (cl cv) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) = st2 at h2 ⊢
  rw [iteIn_ap X cl np q o tb cv c (hb.trans h2.gr), open1_app, hz _ _ (adv_open1 st2).gr]
  obtain ⟨hA, aA⟩ := hz' (open1 st2) ((H).iteIn cv st st2 c) (adv_open1 st2).gr
  generalize rz (open1 st2, (H).iteIn cv st st2 c) = qA at hA aA ⊢
  simp only [pap, nest_app]
  rcases n with _ | ⟨n0, n⟩
  · dsimp only [List.isEmpty, Bool.cond_true]
    simp only [St.app_pc, need_app, join2_app, iteEnd1_ap]
  · dsimp only [List.isEmpty, Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only <;> try rfl
    simp only [need_app, put_app]
    have gA : Grows (nest st2 qA.1) (put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35
        (nest st2 qA.1)))) :=
      ((adv_need _ _ _).trans ((adv_put _ _).trans (adv_put _ _))).gr
    generalize put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 (nest st2 qA.1))) = sA'
      at gA ⊢
    have gF : Grows sA' (open1 (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA'))) :=
      ((adv_need _ _ _).gr.trans (Keeps.grows ⟨rfl, rfl⟩)).trans (adv_open1 _).gr
    simp only [St.app_pc, fork_app, fork_ent, open1_app]
    rw [iteElse_ap, hn _ _ gF]
    generalize rn (open1 (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA')),
      (H).iteElse (nest st2 qA.1) sA' ((H).iteIn cv st st2 c) qA.2) = qB
    simp only [pap, nest_app, St.app_pc, need_app, join2_app, iteEnd_ap X cl np q o tb _ _ _ gA]

theorem sMatchH_ap (x : Core.V) (arms : List (List Core.Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → CS → ℕ → St × CS → St × CS) (ha : ApA o tb ra) :
    ApW o tb (sMatchH H X cl fs np x arms ra) := by
  intro st c hb
  unfold sMatchH
  dsimp only
  rw [pop_app]
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  rw [plumbsS_app]
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  rw [matchHead_app]
  rcases hm : matchHead X cl x arms s st1 with _ | ⟨jn, fp, one, tJ, st2⟩
  · rfl
  · dsimp only [Option.map_some]
    have h2 := h1.trans (adv_matchHead X cl hm)
    rw [matchIn_ap X cl np q o tb x c (hb.trans h2.gr)]
    cases Nat.beq (Nat.land s.form 1) 1
    · simp only [St.app_sc]
      rw [ha s.tbl jn one fp [] st1.sc st2 ((H).matchIn x st st2 c) 0 st2 ((H).matchIn x st st2 c) (Grows.refl st2)]
      generalize ra s.tbl jn one fp [] st1.sc st2 ((H).matchIn x st st2 c) 0 (st2, (H).matchIn x st st2 c) = qE
      simp only [pap]
      rw [matchOut_ap]
      simp only [Prod.mk.injEq, and_true]
      exact need_app o tb { qE.1 with sc := st1.sc } _ _
    · rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only <;> try rfl
      simp only [St.app_sc]
      rw [ha s.tbl jn one fp (a0 :: xn :: nf :: nx) st1.sc st2 ((H).matchIn x st st2 c) 0 st2 ((H).matchIn x st st2 c)
        (Grows.refl st2)]
      simp only [pap]
      rw [matchOut_ap]
      rfl

theorem aConsH_ap (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (c0 : CS) (j : ℕ)
    (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra : St × CS → St × CS) (ras ras' : ℕ → St × CS → St × CS)
    (hr : ApW o tb ra) (hr' : MonoW ra)
    (hs : ∀ st c, Grows c.base st → ras (j + 1) ((st.app o tb), c.ap o tb) = pap o tb (ras' (j + 1) (st, c)))
    (st : St) (c : CS) (hb : Grows c.base st) :
    aConsH H X cl fs np first jn one fpc nx sc0 (ent.app o tb) (c0.ap o tb) j a as ra ras ((st.app o tb), c.ap o tb) =
      pap o tb (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras' (st, c)) := by
  unfold aConsH
  dsimp only
  have hF : ({ fork sc0 (ent.app o tb) (st.app o tb) with
      tbl := (Nat.add first j, Imm.pc (st.app o tb).pc) :: (st.app o tb).tbl } : St) =
      ({ fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } : St).app o tb := rfl
  rw [hF]
  generalize hF' : ({ fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } : St) = sF
  have gF : Grows c.base (open1 sF) := hF' ▸ hb.trans (Keeps.grows ⟨rfl, rfl⟩)
  rw [open1_app, armIn_ap, hr (open1 sF) ((H).armIn c0 c) gF]
  obtain ⟨hA, -⟩ := hr' (open1 sF) ((H).armIn c0 c) gF
  generalize ra (open1 sF, (H).armIn c0 c) = qA at hA ⊢
  simp only [pap, nest_app]
  cases as.isEmpty <;> rcases nx with _ | ⟨en2, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;>
    dsimp only [Bool.cond_true, Bool.cond_false] <;> (try simp only [put_app]) <;> rw [armOut_ap] <;> (try rw [hs]) <;>
    first
    | (rw [(armOut_spec X cl np q _ _ _ _ _).1]; exact Grows.refl _)
    | rfl
    | exact Grows.refl _
    | exact (adv_put _ _).gr
    | exact ((adv_put _ _).trans (adv_put _ _)).gr

mutual
theorem walkLH_ap : ∀ (ss : List Core.Stmt), ApW o tb (walkLH H X cl fs np ss)
  | [], st, c, hb => by
    show (lNil (st.app o tb), (H).nil (st.app o tb) (c.ap o tb)) = pap o tb (lNil st, (H).nil st c)
    rw [lNil_app, nil_ap X cl np q o tb c hb]
    rfl
  | s :: ss, st, c, hb => by
    show walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS (st.app o tb)), (H).force (c.ap o tb))) =
      pap o tb (walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c)))
    rw [forceS_eq, forceS_eq, force_ap, show (H).force c = c from forceC_eq c, chainOk_app]
    have g0 : Grows c.base (chainOk s st) := hb.trans (adv_chainOk s st).gr
    rw [walkSH_ap s _ _ g0]
    exact walkLH_ap ss _ _ (mono_walkSH X cl np q fs s (chainOk s st) c g0).1.base

theorem walkSH_ap : ∀ (s : Core.Stmt), ApW o tb (walkSH H X cl fs np s)
  | .atom a => liftH_ap X loc np q o tb (.atom a) _ (fun st ↦ sAtom_app o tb X cl fs np a st loc rfl)
      (fun st ↦ (adv_sAtom X cl fs np a st).gr)
  | .ite cv z n => sIteH_ap X loc np q fs o tb cv z n _ _ (walkLH_ap z) (mono_walkLH X cl np q fs z) (walkLH_ap n)
  | .match_ x arms => sMatchH_ap X loc np q fs o tb x arms _ (walkAH_ap arms)
  | .call f args rets => liftH_ap X loc np q o tb _ _ (sCall_app o tb X cl fs np f args rets)
      (fun st ↦ (adv_sCall X cl fs np f args rets st).gr)
  | .callIf cv f args => liftH_ap X loc np q o tb _ _ (sCallIf_app o tb X cl fs np cv f args)
      (fun st ↦ (adv_sCallIf X cl fs np cv f args st).gr)
  | .dispatch x fs' args rets => liftH_ap X loc np q o tb _ _ (sDispatch_app o tb X cl fs np x fs' args rets)
      (fun st ↦ (adv_sDispatch X cl fs np x fs' args rets st).gr)
  | .ret vs => liftH_ap X loc np q o tb _ _ (sRet_app o tb X cl fs np vs) (fun st ↦ (adv_sRet X cl fs np vs st).gr)

theorem walkAH_ap : ∀ (as : List (List Core.Stmt)), ApA o tb (walkAH H X cl fs np as)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j, st, c, hb =>
      aConsH_ap X loc np q fs o tb first jn one fpc nx sc0 ent c0 j a as _ _ _ (walkLH_ap a) (mono_walkLH X cl np q fs a)
        (fun st c hb ↦ walkAH_ap as first jn one fpc nx sc0 ent c0 (j + 1) st c hb) st c hb
end

theorem walkPH_ap : ∀ (ss : List Core.Stmt), ApW o tb (walkPH H X cl fs np ss)
  | [], _, _, _ => rfl
  | s :: ss, st, c, hb => by
    show walkPH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS (st.app o tb)), (H).force (c.ap o tb))) =
      pap o tb (walkPH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c)))
    rw [forceS_eq, forceS_eq, force_ap, show (H).force c = c from forceC_eq c, chainOk_app]
    have g0 : Grows c.base (chainOk s st) := hb.trans (adv_chainOk s st).gr
    rw [walkSH_ap X loc np q fs o tb s _ _ g0]
    exact walkPH_ap ss _ _ (mono_walkSH X cl np q fs s (chainOk s st) c g0).1.base

/-- `walkPH_ap` from a companion based at the state. -/
theorem walkPH_ap₀ (ss : List Core.Stmt) (st : St) (k : C6) (nm : ℕ) (ok : Bool) (p : ℕ) :
    walkPH H X cl fs np ss ((st.app o tb), (⟨k, st, nm, ok, [], p⟩ : CS).ap o tb) =
      pap o tb (walkPH H X cl fs np ss (st, ⟨k, st, nm, ok, [], p⟩)) :=
  walkPH_ap X loc np q fs o tb ss st ⟨k, st, nm, ok, [], p⟩ (Grows.refl st)

end Walk

/-- **Walks from pairs alike under `CS.norm` end alike under it.** -/
theorem walkPH_norm (X : Ctx) (cl : Core.V → ℕ) (np : ℕ) (q : Q) (fs : ℕ) (ss : List Core.Stmt) {p p' : St × CS}
    (h : mapP CS.norm p = mapP CS.norm p') :
    mapP CS.norm (walkPH (hooks X cl np q) X cl fs np ss p) = mapP CS.norm (walkPH (hooks X cl np q) X cl fs np ss p') := by
  rw [walkPH_map (Hooks.hom_post (hooks_resp X cl np q)), walkPH_map (Hooks.hom_post (hooks_resp X cl np q)), h]

/-- Pairs alike under `CS.norm` stay so under added output: it keeps a base's offset. -/
theorem pap_norm (o : List EInstr) (t : List (ℕ × Imm)) {p p' : St × CS} (h : mapP CS.norm p = mapP CS.norm p') :
    mapP CS.norm (pap o t p) = mapP CS.norm (pap o t p') := by
  obtain ⟨st, c⟩ := p
  obtain ⟨st', c'⟩ := p'
  simp only [mapP, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact congrArg (fun d ↦ ((st.app o t), d)) h

/-- The verdict at a block's end reads the companion under `CS.norm`. -/
theorem finalC_nil (X : Ctx) (cl : Core.V → ℕ) (np : ℕ) (q : Q) (P : B2C.Plumb) (st : St) {c c' : CS}
    (h : CS.norm c = CS.norm c') : finalC P ((hooks X cl np q).nil st c) = finalC P ((hooks X cl np q).nil st c') := by
  have e := congrArg (fun d ↦ finalC P ((hooks X cl np q).nil st d)) h
  exact e

theorem pap_nil (p : St × CS) : pap [] [] p = p := by
  obtain ⟨st, c⟩ := p; simp only [pap, St.app_nil, CS.ap_nil]

theorem pap_pap (o o' : List EInstr) (t t' : List (ℕ × Imm)) (p : St × CS) :
    pap o' t' (pap o t p) = pap (o ++ o') (t ++ t') p := by
  simp only [pap, St.app_app, CS.ap_ap]

/-- The counts from a state to itself: none. -/
theorem spanAdd_self (st : St) (c : C6) : spanAdd st st c = c := by
  show outCnt st.out (Nat.sub st.pc st.pc) c = c
  rw [show Nat.sub st.pc st.pc = 0 from Nat.sub_self _, outCnt_zero]

/-- A top-level statement's named values from `nm`, as the hooks name them on a path without failures (`stmtStep`'s,
an `ite`'s selector). -/
def nmStmt (q : Q) : Core.Stmt → ℕ → ℕ
  | .atom a, nm => addN q nm (atomUses a)
  | .ite cv _ _, nm => addN q nm [cv]
  | .call _ args rets, nm => addN q (addN q nm args) rets
  | .callIf cv _ args, nm => addN q nm (cv :: args)
  | .dispatch _ _ args rets, nm => addN q (addN q nm args) rets
  | _, nm => nm

/-- The named values past top-level statements `ss` from `nm`: the windows' named values, which the kernel compares
with the walk's. -/
def nmTop (q : Q) (ss : List Core.Stmt) (nm : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun nm ↦ nm) (fun s _ r nm ↦ r (nmStmt q s nm)) ss nm

end CplK

/-! ## Windows on pairs -/

/-- A window entry with its companion: the counts, the named values and the running `pend` at its state. -/
abbrev WinEC := WinE × C6 × ℕ × ℕ

/-- The sites of the windows from an entry on. -/
def sitesOfC (ws : List WinEC) : List Site := sitesOf (ws.map (·.1))

/-- The companion of counts `k`, named values `nm` and `pend` `p` based at `L`, the checks passing so far. -/
abbrev cAt (L : St) (k : CplK.C6) (nm p : ℕ) : CplK.CS := ⟨k, L, nm, true, [], p⟩

/-- **One window on pairs**: the walk of `b` with the completeness hooks, from `L` with its own sites `ch` before the
rest `R` and the companion of counts `k`, named values `nm` and `pend` `p` based there, ends in `L'` with the rest
`R`, its output `W` and its table obligations `T`, and, under `CS.norm`, the companion of counts `k'`, named values
`nm'` and `pend` `p'` based there, the checks passing. -/
def WinEqC (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (q : CplK.Q) (b : List Core.Stmt) (L : St) (k : CplK.C6)
    (nm p : ℕ) (ch R : List Site) (L' : St) (k' : CplK.C6) (nm' p' : ℕ) (W : List EInstr) (T : List (ℕ × Imm)) :
    Prop :=
  mapP CplK.CS.norm (walkPH (CplK.hooks X cl np q) X cl fs np b (L.setSites (ch ++ R), cAt (L.setSites (ch ++ R)) k nm p)) =
    mapP CplK.CS.norm ((L'.setSites R).app W T, cAt ((L'.setSites R).app W T) k' nm' p')

/-- **Windows on pairs**: `WinsR`'s, each window's equation on pairs (`WinEqC`). -/
def WinsRC (X : Ctx) (jt : Trie ℕ) (cl : Core.V → ℕ) (fs np : ℕ) (q : CplK.Q) (body : List Core.Stmt)
    (C : List (List OffsetInstruction)) : List WinEC → Prop
  | [] => True
  | [_] => True
  | ((a, c, L, ch, W, T), k, nm, p) :: ((a', c', L', ch', W', T'), k', nm', p') :: rest =>
      (WinEqC X cl fs np q (seg body a a') L k nm p ch (sitesOfC (((a', c', L', ch', W', T'), k', nm', p') :: rest))
          L' k' nm' p' W T ∧
        (lockstepK X (Bridge.slice C c c') (revK W []) && tblOkK X jt T && Bridge.sliceOk C c c') = true ∧
          L'.out = [] ∧ L'.tbl = [] ∧ a ≤ a') ∧
        WinsRC X jt cl fs np q body C (((a', c', L', ch', W', T'), k', nm', p') :: rest)

/-- Windows on pairs are windows. -/
theorem winsR_of_winsRC (X : Ctx) (jt : Trie ℕ) (cl : Core.V → ℕ) (fs np : ℕ) (q : CplK.Q) (body : List Core.Stmt)
    (C : List (List OffsetInstruction)) : ∀ (ws : List WinEC), WinsRC X jt cl fs np q body C ws →
      WinsR X jt cl fs np body C (ws.map (·.1))
  | [], _ => trivial
  | [_], _ => trivial
  | ((a, c, L, ch, W, T), k, nm, p) :: ((a', c', L', ch', W', T'), k', nm', p') :: rest, ⟨⟨hw, hk, ho, ht, ha⟩, hr⟩ => by
    refine ⟨⟨?_, hk, ho, ht, ha⟩, winsR_of_winsRC X jt cl fs np q body C _ hr⟩
    have h := congrArg Prod.fst hw
    simp only [mapP] at h
    rw [walkPH_fst] at h
    exact h

open CplK in
/-- **The windows on pairs from an entry to the last**: from the entry's state with the sites of the windows from it on
and its companion based there, under any earlier output and obligations, the walk on pairs of the body between their
statement offsets ends, under `CS.norm`, in the last entry's state with its sites and its companion based there, the
windows' outputs and obligations added. -/
theorem winsRC_spec (X : Ctx) (jt : Trie ℕ) (loc : Trie ℕ) (fs np : ℕ) (q : Q) (body : List Core.Stmt)
    (C : List (List OffsetInstruction)) :
    ∀ (ws : List WinEC) (a : ℕ) (c : Bridge.PCut) (L : St) (ch : List Site) (W0 : List EInstr) (T0 : List (ℕ × Imm))
      (k : C6) (nm p : ℕ) (aE : ℕ) (cE : Bridge.PCut) (LE : St) (chE : List Site) (WE : List EInstr)
      (TE : List (ℕ × Imm)) (kE : C6) (nmE pE : ℕ),
      WinsRC X jt (cellOf loc) fs np q body C (((a, c, L, ch, W0, T0), k, nm, p) :: ws) →
      (((a, c, L, ch, W0, T0), k, nm, p) :: ws).getLast? = some ((aE, cE, LE, chE, WE, TE), kE, nmE, pE) → ∀ o t, ∃ W T,
        mapP CS.norm (walkPH (hooks X (cellOf loc) np q) X (cellOf loc) fs np (seg body a aE)
            (pap o t (L.setSites (sitesOfC (((a, c, L, ch, W0, T0), k, nm, p) :: ws)),
              cAt (L.setSites (sitesOfC (((a, c, L, ch, W0, T0), k, nm, p) :: ws))) k nm p))) =
          mapP CS.norm (pap (W ++ o) (T ++ t) (LE.setSites chE, cAt (LE.setSites chE) kE nmE pE)) ∧ a ≤ aE
  | [], a, c, L, ch, W0, T0, k, nm, p, aE, cE, LE, chE, WE, TE, kE, nmE, pE, _, hl, o, t => by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hl
    refine ⟨[], [], ?_, le_refl _⟩
    simp [seg, walkPH, sitesOfC, sitesOf]
  | ((a', c', L', ch', W', T'), k', nm', p') :: ws, a, c, L, ch, W0, T0, k, nm, p, aE, cE, LE, chE, WE, TE, kE, nmE, pE,
      h, hl, o, t => by
    obtain ⟨⟨hw, -, -, -, ha⟩, hrest⟩ := h
    have hl' : (((a', c', L', ch', W', T'), k', nm', p') :: ws).getLast? = some ((aE, cE, LE, chE, WE, TE), kE, nmE, pE) := by
      rw [List.getLast?_cons_cons] at hl; exact hl
    obtain ⟨W2, T2, h1, ha'⟩ :=
      winsRC_spec X jt loc fs np q body C ws a' c' L' ch' W' T' k' nm' p' aE cE LE chE WE TE kE nmE pE hrest hl'
        (W0 ++ o) (T0 ++ t)
    have hs : sitesOfC (((a, c, L, ch, W0, T0), k, nm, p) :: ((a', c', L', ch', W', T'), k', nm', p') :: ws) =
        ch ++ sitesOfC (((a', c', L', ch', W', T'), k', nm', p') :: ws) := rfl
    -- the window's end, under `CS.norm`, is the next window's start with its output added
    have hw' : mapP CS.norm (walkPH (hooks X (cellOf loc) np q) X (cellOf loc) fs np (seg body a a')
        (L.setSites (sitesOfC (((a, c, L, ch, W0, T0), k, nm, p) :: ((a', c', L', ch', W', T'), k', nm', p') :: ws)),
          cAt (L.setSites (sitesOfC (((a, c, L, ch, W0, T0), k, nm, p) :: ((a', c', L', ch', W', T'), k', nm', p') :: ws)))
            k nm p)) =
        mapP CS.norm (pap W0 T0 (L'.setSites (sitesOfC (((a', c', L', ch', W', T'), k', nm', p') :: ws)),
          cAt (L'.setSites (sitesOfC (((a', c', L', ch', W', T'), k', nm', p') :: ws))) k' nm' p')) := by
      rw [hs]; exact hw
    refine ⟨W2 ++ W0, T2 ++ T0, ?_, le_trans ha ha'⟩
    rw [← seg_append body ha ha', walkPH_append, pap_mk, walkPH_ap₀,
      walkPH_norm X (cellOf loc) np q fs _ (pap_norm o t hw'), pap_pap, h1, List.append_assoc, List.append_assoc]

open CplK in
/-- **A pack's emitter and completeness check by windows on pairs** (`emitOkK2CL`, a function without cuts):
`finalOk_of_winsR`'s windows, on pairs from the companion at the entry (`c0Of`), no freshness violation at the end,
the counts at the last within the function's most (`finalC`), and the function's static checks. -/
theorem emitOkK2CL_of_winsRC {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {C : List (List OffsetInstruction)} {cl : Core.V → ℕ} {ck : Bool} {Cs : Cert} {ss : List Sig} {P : B2C.Plumb}
    {acs : List (ℕ × List (List ℕ))} {selfs : List (FnId × List ℕ)} {ch0 : List Site}
    {W0 : List EInstr} {T0 : List (ℕ × Imm)} {ws : List WinEC} {aE : ℕ} {LE : St} {chE : List Site}
    {WE : List EInstr} {TE : List (ℕ × Imm)} {kE : C6} {nmE pE : ℕ}
    (hcode : code = C.flatten) (hT : ck = true) (hcl : CellsOk cl A.locs) (hX : X.cuts = [])
    (hs : A.sites = sitesOfC (((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {},
      addN (qOf cf A P selfs acs) 0 cf.params, 0) :: ws))
    (hw : WinsRC X jt cl A.fs cf.params.length (qOf cf A P selfs acs) cf.body C
      (((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {}, addN (qOf cf A P selfs acs) 0 cf.params, 0) ::
        ws))
    (hl : (((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {}, addN (qOf cf A P selfs acs) 0 cf.params,
      0) :: ws).getLast? = some ((aE, (C.length, 0), LE, chE, WE, TE), kE, nmE, pE))
    (ha : aE = cf.body.length)
    (hE : ((lNil LE).out.isEmpty && (lNil LE).tbl.isEmpty) = true)
    (hr : (B2C.lastOkC cf.body && (bif has A.fp0 then statFpg (qOf cf A P selfs acs) A.fp0 0 else true) &&
      retOkK cf Cs && arityOkK cf ss && entryOkR cf Cs A cl && C6.le kE P.pmax) = true)
    (hB : Nat.beq (lNil LE).bad 0 = true) :
    emitOkK2CL X jt cf A code true Cs ss P acs selfs cl ck = true := by
  obtain ⟨-, -, rfl⟩ := hcl
  set T := mkT indexDepth A.locs
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨hlast, hfp⟩, hret⟩, har⟩, hent⟩, hpm⟩ := hr
  have hl0 : ((((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {},
      addN (qOf cf A P selfs acs) 0 cf.params, 0) :: ws).map (·.1)).getLast? = some (aE, (C.length, 0), LE, chE, WE, TE) := by
    rw [List.getLast?_map, hl]; rfl
  have hfin := finalOk_of_winsR (fresh := true) hcode hs (winsR_of_winsRC _ _ _ _ _ _ _ _ _ hw) hl0 ha hE
    (by rw [hB]; rfl)
  obtain ⟨W, T', h1, -⟩ := winsRC_spec X jt T A.fs cf.params.length (qOf cf A P selfs acs) cf.body C ws 0 (0, 0) _ ch0 W0 T0
    {} (addN (qOf cf A P selfs acs) 0 cf.params) 0 aE _ LE chE WE TE kE nmE pE hw hl [] []
  have hb : seg cf.body 0 aE = cf.body := by subst ha; simp [seg]
  rw [hb, pap_nil, List.append_nil, List.append_nil, ← hs, ← init_setSites] at h1
  have hc0 : c0Of cf A X (qOf cf A P selfs acs) =
      cAt (init cf.params.length X.main A.fp0 A.sites) {} (addN (qOf cf A P selfs acs) 0 cf.params) 0 := rfl
  show (B2C.lastOkC cf.body &&
    (bif has A.fp0 then statFpg (qOf cf A P selfs acs) A.fp0 0 else true) && ck &&
    ((fun q : (St × CplK.CS) × Bool ↦ finalOk X jt code true q.1.1 && finalC P q.1.2 && q.2)
        (walkCutsH (hooks X (cellOf T) cf.params.length (qOf cf A P selfs acs)) X (cellOf T) A.fs cf.params.length cf.body 0
          X.cuts true (init cf.params.length X.main A.fp0 A.sites, c0Of cf A X (qOf cf A P selfs acs))) &&
      retOkK cf Cs && arityOkK cf ss && entryOkR cf Cs A (cellOf T))) = true
  rw [hX, walkCutsH_noCuts]
  dsimp only
  rw [walkLH_fst, hc0, walkLH_walkPH]
  generalize walkPH (hooks X (cellOf T) cf.params.length (qOf cf A P selfs acs)) X (cellOf T) A.fs cf.params.length
    cf.body (init cf.params.length X.main A.fp0 A.sites,
      cAt (init cf.params.length X.main A.fp0 A.sites) {} (addN (qOf cf A P selfs acs) 0 cf.params) 0) = y at h1 ⊢
  obtain ⟨st, c⟩ := y
  simp only [mapP, pap, Prod.mk.injEq] at h1
  obtain ⟨rfl, h2⟩ := h1
  dsimp only
  rw [finalC_nil X (cellOf T) cf.params.length (qOf cf A P selfs acs) P _ h2]
  simp only [hlast, hfp, hT, hfin, hret, har, hent, Bool.and_true, Bool.true_and]
  show (true && C6.le (spanAdd ((LE.setSites chE).app W T') ((LE.setSites chE).app W T') kE) P.pmax) = true
  rw [spanAdd_self, hpm]
  rfl

end
end LeanVM.Guest.Emit
