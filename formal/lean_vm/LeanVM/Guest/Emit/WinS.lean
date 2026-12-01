/-
  LeanVM.Guest.Emit.WinS

  Sharing's companion in windows: the walk with completeness's and sharing's hooks split at top-level
  statements, each piece an equation the kernel checks, both companions carried across.
-/

module

public import LeanVM.Guest.Emit.WinC
public import LeanVM.Guest.Emit.ShareK

/-!
# Sharing in windows

A long function's `emitOkK2CLS` (`ShareK.lean`) is one evaluation of the walk with completeness's and sharing's
hooks. `emitOkK2CLS_of_winsRCS` gives it from windows, as `emitOkK2CL_of_winsRC` (`WinC.lean`) gives `emitOkK2CL`.

* **The sharing hooks never read the output**: they read a state's sites and scope alone. So the walk with them
  from a state with output `o` and obligations `t` added is the walk without them, then `o`, `t` added to the state
  (`walkLH_apS`).
* **A window's equation is on triples** (`WinEqCS`): the kernel walks the emitter once for both companions. Its
  projections are completeness's window (`WinEqC`) and sharing's (`walkPH_map`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Emit.CplK

@[expose] public section

/-! ## The prefix walk projected -/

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

/-! ## The sharing hooks under added output -/

/-- A pair's state with output `o` and obligations `t` added. -/
def papS {C : Type} (o : List EInstr) (t : List (ℕ × Imm)) (p : St × C) : St × C := (p.1.app o t, p.2)

theorem papS_nil {C : Type} (p : St × C) : papS [] [] p = p := by
  rcases p with ⟨st, c⟩; simp [papS, St.app_nil]

theorem papS_papS {C : Type} (o o' : List EInstr) (t t' : List (ℕ × Imm)) (p : St × C) :
    papS o t (papS o' t' p) = papS (o' ++ o) (t' ++ t) p := by
  simp [papS, St.app_app]

section Hooks

variable (q : ShareK.SQ) (cl : Core.V → ℕ) (o : List EInstr) (tb : List (ℕ × Imm))

local notation "H" => ShareK.hooks q cl

theorem stmtS_app (s : Site) (st' : St) (u : Core.Stmt) (c : ShareK.SC) :
    ShareK.stmtS q cl s (st'.app o tb) u c = ShareK.stmtS q cl s st' u c := by
  cases u with
  | atom a => cases a <;> rfl
  | _ => rfl

theorem stmt_apS (u : Core.Stmt) (st st' : St) (c : ShareK.SC) :
    (H).stmt u (st.app o tb) (st'.app o tb) c = (H).stmt u st st' c := by
  show ShareK.stmtS q cl (pop (st.app o tb)).1 (st'.app o tb) u (ShareK.chk q (pop (st.app o tb)).1 c) =
    ShareK.stmtS q cl (pop st).1 st' u (ShareK.chk q (pop st).1 c)
  rw [pop_app, stmtS_app]

theorem iteIn_apS (cv : Core.V) (st st2 st2' : St) (c : ShareK.SC) :
    (H).iteIn cv (st.app o tb) st2' c = (H).iteIn cv st st2 c := by
  show ShareK.nm q cl cv ShareK.no (ShareK.chk q (pop (st.app o tb)).1 c) =
    ShareK.nm q cl cv ShareK.no (ShareK.chk q (pop st).1 c)
  rw [pop_app]

theorem matchIn_apS (x : Core.V) (st st2 st2' : St) (c : ShareK.SC) :
    (H).matchIn x (st.app o tb) st2' c = (H).matchIn x st st2 c := by
  show (match ShareK.nm q cl x ShareK.no (ShareK.chk q (pop (st.app o tb)).1 c) with
    | c' => (⟨c'.vn, c'.pend, c'.lk, c'.ok, true⟩ : ShareK.SC)) =
      (match ShareK.nm q cl x ShareK.no (ShareK.chk q (pop st).1 c) with
    | c' => (⟨c'.vn, c'.pend, c'.lk, c'.ok, true⟩ : ShareK.SC))
  rw [pop_app]

theorem iteElse_apS (sA sA' sB sB' : St) (c2 cA : ShareK.SC) : (H).iteElse sA sA' c2 cA = (H).iteElse sB sB' c2 cA :=
  rfl

theorem iteEnd1_apS (sA sB : St) (c2 cA : ShareK.SC) : (H).iteEnd1 sA c2 cA = (H).iteEnd1 sB c2 cA := rfl

theorem iteEnd_apS (sA sA' sB sB' : St) (c2 cA cB : ShareK.SC) :
    (H).iteEnd sA sA' c2 cA cB = (H).iteEnd sB sB' c2 cA cB := rfl

theorem armOut_apS (sA sJ sB sK : St) (c0 r a : ShareK.SC) : (H).armOut sA sJ c0 r a = (H).armOut sB sK c0 r a := rfl

theorem nil_apS (st st' : St) (c : ShareK.SC) : (H).nil st c = (H).nil st' c := rfl

end Hooks

/-! ## The walk with the sharing hooks under added output -/

section Walk

variable (X : Ctx) (loc : Trie ℕ) (q : ShareK.SQ) (fs np : ℕ) (o : List EInstr) (tb : List (ℕ × Imm))

local notation "cl" => cellOf loc
local notation "H" => ShareK.hooks q cl

/-- What a block's walk with the sharing hooks does under added output: the same, then the output added. -/
def ApS (r : St × ShareK.SC → St × ShareK.SC) : Prop := ∀ st c, r (st.app o tb, c) = papS o tb (r (st, c))

/-- What a `match`'s arms' walk with the sharing hooks does under added output. -/
def ApSA (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ShareK.SC → ℕ → St × ShareK.SC → St × ShareK.SC) : Prop :=
  ∀ first jn one fpc nx sc0 ent c0 j st c,
    ra first jn one fpc nx sc0 (ent.app o tb) c0 j (st.app o tb, c) = papS o tb (ra first jn one fpc nx sc0 ent c0 j (st, c))

theorem liftH_apS (u : Core.Stmt) (f : St → St) (hf : ∀ st, f (st.app o tb) = (f st).app o tb) :
    ApS o tb (liftH H u f) := by
  intro st c
  show (f (st.app o tb), (H).stmt u (st.app o tb) (f (st.app o tb)) c) = papS o tb (f st, (H).stmt u st (f st) c)
  rw [hf, stmt_apS]
  rfl

theorem sIteH_apS (cv : Core.V) (z n : List Core.Stmt) (rz rn : St × ShareK.SC → St × ShareK.SC) (hz : ApS o tb rz)
    (hn : ApS o tb rn) : ApS o tb (sIteH H X cl fs np cv z n rz rn) := by
  intro st c
  unfold sIteH
  dsimp only
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only <;> try rfl
  simp only [St.app_sc, need_app, put_app]
  generalize put (.jump (cl cv) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) = st2
  rw [iteIn_apS q cl o tb cv st st2 (st2.app o tb), open1_app, hz]
  generalize rz (open1 st2, (H).iteIn cv st st2 c) = qA
  simp only [papS, nest_app]
  rcases n with _ | ⟨n0, n⟩
  · dsimp only [List.isEmpty, Bool.cond_true]
    simp only [St.app_pc, need_app, join2_app]
    rfl
  · dsimp only [List.isEmpty, Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only <;> try rfl
    simp only [need_app, put_app]
    generalize put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 (nest st2 qA.1))) = sA'
    simp only [St.app_pc, fork_app, fork_ent, open1_app]
    rw [iteElse_apS q cl (nest st2 qA.1 |>.app o tb) (sA'.app o tb) (nest st2 qA.1) sA', hn]
    generalize rn (open1 (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA')),
      (H).iteElse (nest st2 qA.1) sA' ((H).iteIn cv st st2 c) qA.2) = qB
    simp only [papS, nest_app, St.app_pc, need_app, join2_app]
    rfl

theorem sMatchH_apS (x : Core.V) (arms : List (List Core.Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ShareK.SC → ℕ → St × ShareK.SC → St × ShareK.SC)
    (ha : ApSA o tb ra) : ApS o tb (sMatchH H X cl fs np x arms ra) := by
  intro st c
  unfold sMatchH
  dsimp only
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  rw [matchHead_app]
  rcases matchHead X cl x arms s st1 with _ | ⟨jn, fp, one, tJ, st2⟩
  · rfl
  · dsimp only [Option.map_some]
    rw [matchIn_apS q cl o tb x st st2 (st2.app o tb)]
    cases Nat.beq (Nat.land s.form 1) 1
    · simp only [St.app_sc]
      rw [ha s.tbl jn one fp [] st1.sc st2 ((H).matchIn x st st2 c) 0 st2 ((H).matchIn x st st2 c)]
      generalize ra s.tbl jn one fp [] st1.sc st2 ((H).matchIn x st st2 c) 0 (st2, (H).matchIn x st st2 c) = qE
      simp only [papS, Prod.mk.injEq, and_true]
      exact need_app o tb { qE.1 with sc := st1.sc } _ _
    · rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only <;> try rfl
      simp only [St.app_sc]
      rw [ha s.tbl jn one fp (a0 :: xn :: nf :: nx) st1.sc st2 ((H).matchIn x st st2 c) 0 st2 ((H).matchIn x st st2 c)]
      rfl

theorem aConsH_apS (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (c0 : ShareK.SC) (j : ℕ)
    (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra : St × ShareK.SC → St × ShareK.SC)
    (ras ras' : ℕ → St × ShareK.SC → St × ShareK.SC) (hr : ApS o tb ra)
    (hs : ∀ st c, ras (j + 1) (st.app o tb, c) = papS o tb (ras' (j + 1) (st, c))) (st : St) (c : ShareK.SC) :
    aConsH H X cl fs np first jn one fpc nx sc0 (ent.app o tb) c0 j a as ra ras (st.app o tb, c) =
      papS o tb (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras' (st, c)) := by
  unfold aConsH
  dsimp only
  have hF : ({ fork sc0 (ent.app o tb) (st.app o tb) with
      tbl := (Nat.add first j, Imm.pc (st.app o tb).pc) :: (st.app o tb).tbl } : St) =
      ({ fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } : St).app o tb := rfl
  rw [hF]
  generalize ({ fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } : St) = sF
  rw [open1_app, hr]
  generalize ra (open1 sF, (H).armIn c0 c) = qA
  simp only [papS, nest_app]
  cases as.isEmpty <;> rcases nx with _ | ⟨en2, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;>
    dsimp only [Bool.cond_true, Bool.cond_false] <;> (try simp only [put_app]) <;> (try rw [hs]) <;> rfl

mutual
theorem walkLH_apS : ∀ (ss : List Core.Stmt), ApS o tb (walkLH H X cl fs np ss)
  | [], st, c => by
    show (lNil (st.app o tb), (H).nil (st.app o tb) c) = papS o tb (lNil st, (H).nil st c)
    rw [lNil_app]
    rfl
  | s :: ss, st, c => by
    show walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS (st.app o tb)), (H).force c)) =
      papS o tb (walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c)))
    rw [forceS_eq, forceS_eq, chainOk_app, walkSH_apS s]
    exact walkLH_apS ss _ _

theorem walkSH_apS : ∀ (s : Core.Stmt), ApS o tb (walkSH H X cl fs np s)
  | .atom a => liftH_apS loc q o tb (.atom a) _ (fun st ↦ sAtom_app o tb X cl fs np a st loc rfl)
  | .ite cv z n => sIteH_apS X loc q fs np o tb cv z n _ _ (walkLH_apS z) (walkLH_apS n)
  | .match_ x arms => sMatchH_apS X loc q fs np o tb x arms _ (walkAH_apS arms)
  | .call f args rets => liftH_apS loc q o tb _ _ (sCall_app o tb X cl fs np f args rets)
  | .callIf cv f args => liftH_apS loc q o tb _ _ (sCallIf_app o tb X cl fs np cv f args)
  | .dispatch x fs' args rets => liftH_apS loc q o tb _ _ (sDispatch_app o tb X cl fs np x fs' args rets)
  | .ret vs => liftH_apS loc q o tb _ _ (sRet_app o tb X cl fs np vs)

theorem walkAH_apS : ∀ (as : List (List Core.Stmt)), ApSA o tb (walkAH H X cl fs np as)
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j, st, c =>
      aConsH_apS X loc q fs np o tb first jn one fpc nx sc0 ent c0 j a as _ _ _ (walkLH_apS a)
        (fun st c ↦ walkAH_apS as first jn one fpc nx sc0 ent c0 (j + 1) st c) st c
end

theorem walkPH_apS : ∀ (ss : List Core.Stmt), ApS o tb (walkPH H X cl fs np ss)
  | [], _, _ => rfl
  | s :: ss, st, c => by
    show walkPH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS (st.app o tb)), (H).force c)) =
      papS o tb (walkPH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c)))
    rw [forceS_eq, forceS_eq, chainOk_app, walkSH_apS X loc q fs np o tb s]
    exact walkPH_apS ss _ _

end Walk

/-! ## Windows on triples -/

/-- A window entry with both companions: completeness's counts and named values, sharing's companion. -/
abbrev WinECS := WinEC × ShareK.SC

/-- The sites of the windows from an entry on. -/
def sitesOfCS (ws : List WinECS) : List Site := sitesOfC (ws.map (·.1))

/-- **One window on triples**: `WinEqC`'s walk with the sharing hooks beside completeness's, from sharing's companion
`s` to `s'`. -/
def WinEqCS (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (q : CplK.Q) (sq : ShareK.SQ) (b : List Core.Stmt) (L : St)
    (k : CplK.C6) (nm : ℕ) (s : ShareK.SC) (ch R : List Site) (L' : St) (k' : CplK.C6) (nm' : ℕ) (s' : ShareK.SC)
    (W : List EInstr) (T : List (ℕ × Imm)) : Prop :=
  walkPH ((CplK.hooks X cl np q).prod (ShareK.hooks sq cl)) X cl fs np b
      (L.setSites (ch ++ R), (⟨k, L.setSites (ch ++ R), nm, true, [], 0⟩, s)) =
    ((L'.setSites R).app W T, (⟨k', (L'.setSites R).app W T, nm', true, [], 0⟩, s'))

theorem winEqC_of_CS {X : Ctx} {cl : Core.V → ℕ} {fs np : ℕ} {q : CplK.Q} {sq : ShareK.SQ} {b : List Core.Stmt}
    {L : St} {k : CplK.C6} {nm : ℕ} {s : ShareK.SC} {ch R : List Site} {L' : St} {k' : CplK.C6} {nm' : ℕ}
    {s' : ShareK.SC} {W : List EInstr} {T : List (ℕ × Imm)} (h : WinEqCS X cl fs np q sq b L k nm s ch R L' k' nm' s' W T) :
    WinEqC X cl fs np q b L k nm ch R L' k' nm' W T := by
  have e := congrArg (mapP Prod.fst) h
  rw [walkPH_map (Hooks.hom_fst _ _)] at e
  exact e

theorem winEqS_of_CS {X : Ctx} {cl : Core.V → ℕ} {fs np : ℕ} {q : CplK.Q} {sq : ShareK.SQ} {b : List Core.Stmt}
    {L : St} {k : CplK.C6} {nm : ℕ} {s : ShareK.SC} {ch R : List Site} {L' : St} {k' : CplK.C6} {nm' : ℕ}
    {s' : ShareK.SC} {W : List EInstr} {T : List (ℕ × Imm)} (h : WinEqCS X cl fs np q sq b L k nm s ch R L' k' nm' s' W T) :
    walkPH (ShareK.hooks sq cl) X cl fs np b (L.setSites (ch ++ R), s) = ((L'.setSites R).app W T, s') := by
  have e := congrArg (mapP Prod.snd) h
  rw [walkPH_map (Hooks.hom_snd _ _)] at e
  exact e

/-- **Windows on triples**: `WinsRC`'s, each window's equation on triples (`WinEqCS`). -/
def WinsRCS (X : Ctx) (jt : Trie ℕ) (cl : Core.V → ℕ) (fs np : ℕ) (q : CplK.Q) (sq : ShareK.SQ) (body : List Core.Stmt)
    (C : List (List OffsetInstruction)) : List WinECS → Prop
  | [] => True
  | [_] => True
  | (((a, c, L, ch, W, T), k, nm), s) :: (((a', c', L', ch', W', T'), k', nm'), s') :: rest =>
      (WinEqCS X cl fs np q sq (seg body a a') L k nm s ch (sitesOfCS ((((a', c', L', ch', W', T'), k', nm'), s') :: rest))
          L' k' nm' s' W T ∧
        (lockstepK X (Bridge.slice C c c') (revK W []) && tblOkK X jt T && Bridge.sliceOk C c c') = true ∧
          L'.out = [] ∧ L'.tbl = [] ∧ a ≤ a') ∧
        WinsRCS X jt cl fs np q sq body C ((((a', c', L', ch', W', T'), k', nm'), s') :: rest)

/-- Windows on triples are windows on pairs. -/
theorem winsRC_of_winsRCS (X : Ctx) (jt : Trie ℕ) (cl : Core.V → ℕ) (fs np : ℕ) (q : CplK.Q) (sq : ShareK.SQ)
    (body : List Core.Stmt) (C : List (List OffsetInstruction)) : ∀ (ws : List WinECS),
      WinsRCS X jt cl fs np q sq body C ws → WinsRC X jt cl fs np q body C (ws.map (·.1))
  | [], _ => trivial
  | [_], _ => trivial
  | (((_, _, _, _, _, _), _, _), _) :: (((_, _, _, _, _, _), _, _), _) :: _, ⟨⟨hw, hk, ho, ht, ha⟩, hr⟩ =>
    ⟨⟨winEqC_of_CS hw, hk, ho, ht, ha⟩, winsRC_of_winsRCS X jt cl fs np q sq body C _ hr⟩

/-- **Sharing's windows from an entry to the last**: from the entry's state with the sites of the windows from it on
and its sharing companion, under any earlier output and obligations, the walk with the sharing hooks of the body
between their statement offsets ends in the last entry's state with its sites and its sharing companion, the
windows' outputs and obligations added. -/
theorem winsS_spec (X : Ctx) (jt : Trie ℕ) (loc : Trie ℕ) (fs np : ℕ) (q : CplK.Q) (sq : ShareK.SQ)
    (body : List Core.Stmt) (C : List (List OffsetInstruction)) :
    ∀ (ws : List WinECS) (a : ℕ) (c : Bridge.PCut) (L : St) (ch : List Site) (W0 : List EInstr) (T0 : List (ℕ × Imm))
      (k : C6) (nm : ℕ) (s : ShareK.SC) (aE : ℕ) (cE : Bridge.PCut) (LE : St) (chE : List Site) (WE : List EInstr)
      (TE : List (ℕ × Imm)) (kE : C6) (nmE : ℕ) (sE : ShareK.SC),
      WinsRCS X jt (cellOf loc) fs np q sq body C ((((a, c, L, ch, W0, T0), k, nm), s) :: ws) →
      ((((a, c, L, ch, W0, T0), k, nm), s) :: ws).getLast? = some (((aE, cE, LE, chE, WE, TE), kE, nmE), sE) →
      ∀ o t, ∃ W T,
        walkPH (ShareK.hooks sq (cellOf loc)) X (cellOf loc) fs np (seg body a aE)
            (papS o t (L.setSites (sitesOfCS ((((a, c, L, ch, W0, T0), k, nm), s) :: ws)), s)) =
          papS (W ++ o) (T ++ t) (LE.setSites chE, sE) ∧ a ≤ aE
  | [], a, c, L, ch, W0, T0, k, nm, s, aE, cE, LE, chE, WE, TE, kE, nmE, sE, _, hl, o, t => by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := hl
    refine ⟨[], [], ?_, le_refl _⟩
    simp [seg, walkPH, sitesOfCS, sitesOfC, sitesOf]
  | (((a', c', L', ch', W', T'), k', nm'), s') :: ws, a, c, L, ch, W0, T0, k, nm, s, aE, cE, LE, chE, WE, TE, kE, nmE,
      sE, h, hl, o, t => by
    obtain ⟨⟨hw, -, -, -, ha⟩, hrest⟩ := h
    have hl' : ((((a', c', L', ch', W', T'), k', nm'), s') :: ws).getLast? = some (((aE, cE, LE, chE, WE, TE), kE, nmE), sE) := by
      rw [List.getLast?_cons_cons] at hl; exact hl
    obtain ⟨W2, T2, h1, ha'⟩ :=
      winsS_spec X jt loc fs np q sq body C ws a' c' L' ch' W' T' k' nm' s' aE cE LE chE WE TE kE nmE sE hrest hl' [] []
    rw [papS_nil, List.append_nil, List.append_nil] at h1
    have hs : sitesOfCS ((((a, c, L, ch, W0, T0), k, nm), s) :: (((a', c', L', ch', W', T'), k', nm'), s') :: ws) =
        ch ++ sitesOfCS ((((a', c', L', ch', W', T'), k', nm'), s') :: ws) := rfl
    refine ⟨W2 ++ W0, T2 ++ T0, ?_, le_trans ha ha'⟩
    rw [← seg_append body ha ha', walkPH_append, hs]
    show walkPH _ X _ fs np _ (walkPH _ X _ fs np _ ((L.setSites _).app o t, s)) = _
    rw [walkPH_apS X loc sq fs np o t, winEqS_of_CS hw]
    show walkPH _ X _ fs np _ ((((L'.setSites _).app W0 T0).app o t, s')) = _
    rw [St.app_app, walkPH_apS X loc sq fs np (W0 ++ o) (T0 ++ t), h1, papS_papS, List.append_assoc,
      List.append_assoc]

open CplK in
/-- **A pack's emitter, completeness and sharing check by windows on triples** (`emitOkK2CLS`, a function without
cuts): `emitOkK2CL_of_winsRC`'s windows, on triples from sharing's companion at the entry (`ShareK.c0Of`), its
verdict passing at the last, and the function's static lists and parameters' cells (`ShareK.staticsK`). The windows
take the completeness data as `q`, given as data (a pack's `emitQ`) equal to `qOf`'s, which each window would
compute again. -/
theorem emitOkK2CLS_of_winsRCS {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {C : List (List OffsetInstruction)} {T : Trie ℕ} {Cs : Cert} {ss : List Sig} {P : B2C.Plumb}
    {acs : List (ℕ × List (List ℕ))} {selfs : List (FnId × List ℕ)} {main : Bool} {mc lkc : ℕ} {ch0 : List Site}
    {W0 : List EInstr} {T0 : List (ℕ × Imm)} {ws : List WinECS} {aE : ℕ} {LE : St} {chE : List Site}
    {WE : List EInstr} {TE : List (ℕ × Imm)} {kE : C6} {nmE : ℕ} {sE : ShareK.SC} {q : Q}
    (hq : q = qOf cf A P selfs acs) (hcode : code = C.flatten) (hT : locOk T A.locs = true) (hX : X.cuts = [])
    (hs : A.sites = sitesOfCS ((((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {},
      addN q 0 cf.params),
      ShareK.c0Of (ShareK.sqOf cf A P (fun i ↦ cellOf T ⟨[], 0, i⟩) lkc) (cellOf T) cf) :: ws))
    (hw : WinsRCS X jt (cellOf T) A.fs cf.params.length q
      (ShareK.sqOf cf A P (fun i ↦ cellOf T ⟨[], 0, i⟩) lkc) cf.body C
      ((((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {}, addN q 0 cf.params),
        ShareK.c0Of (ShareK.sqOf cf A P (fun i ↦ cellOf T ⟨[], 0, i⟩) lkc) (cellOf T) cf) :: ws))
    (hl : ((((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0), {}, addN q 0 cf.params),
        ShareK.c0Of (ShareK.sqOf cf A P (fun i ↦ cellOf T ⟨[], 0, i⟩) lkc) (cellOf T) cf) :: ws).getLast? =
      some (((aE, (C.length, 0), LE, chE, WE, TE), kE, nmE), sE))
    (ha : aE = cf.body.length)
    (hE : ((lNil LE).out.isEmpty && (lNil LE).tbl.isEmpty) = true)
    (hr : (B2C.lastOkC cf.body && (bif has A.fp0 then statFpg q A.fp0 0 else true) &&
      retOkK cf Cs && arityOkK cf ss && entryOkR cf Cs A (cellOf T) && C6.le kE P.pmax) = true)
    (hB : Nat.beq (lNil LE).bad 0 = true)
    (hS : (ShareK.staticsK Cs P A.fs main mc A.locs && cf.params.all (fun v ↦ Nat.blt (cellOf T v) A.fs)) = true)
    (hok : sE.ok = true) :
    emitOkK2CLS X jt cf A code true Cs ss P acs selfs T main mc lkc = true := by
  subst hq
  set sq := ShareK.sqOf cf A P (fun i ↦ cellOf T ⟨[], 0, i⟩) lkc
  set np := cf.params.length
  have hl1 : (List.map (fun e : WinECS ↦ e.1) ((((0, (0, 0), init np X.main A.fp0 [], ch0, W0, T0), ({} : C6),
      addN (qOf cf A P selfs acs) 0 cf.params), ShareK.c0Of sq (cellOf T) cf) :: ws)).getLast? =
      some ((aE, (C.length, 0), LE, chE, WE, TE), kE, nmE) := by
    rw [List.getLast?_map, hl]; rfl
  have hCL := emitOkK2CL_of_winsRC (ws := ws.map fun e : WinECS ↦ e.1) hcode hT hX hs
    (winsRC_of_winsRCS X jt (cellOf T) A.fs np (qOf cf A P selfs acs) sq cf.body C _ hw) hl1 ha hE hr hB
  obtain ⟨W, T', h1, -⟩ := winsS_spec X jt T A.fs np (qOf cf A P selfs acs) sq cf.body C ws 0 (0, 0) _ ch0 W0 T0 {}
    (addN (qOf cf A P selfs acs) 0 cf.params) _ aE _ LE chE WE TE kE nmE sE hw hl [] []
  have hb : seg cf.body 0 aE = cf.body := by subst ha; simp [seg]
  rw [hb, papS_nil, ← hs, ← init_setSites] at h1
  set H1 := CplK.hooks X (cellOf T) np (qOf cf A P selfs acs)
  set H2 := ShareK.hooks sq (cellOf T)
  set p : St × CplK.CS × ShareK.SC := (init np X.main A.fp0 A.sites, c0Of cf A X (qOf cf A P selfs acs),
    ShareK.c0Of sq (cellOf T) cf)
  have e1 : (walkCutsH H1 X (cellOf T) A.fs np cf.body 0 X.cuts true (p.1, p.2.1)).1 =
      ((walkCutsH (H1.prod H2) X (cellOf T) A.fs np cf.body 0 X.cuts true p).1.1,
        (walkCutsH (H1.prod H2) X (cellOf T) A.fs np cf.body 0 X.cuts true p).1.2.1) := by
    rw [walkCutsH_fst, walkCutsH_fst]
    exact (walkLH_map (Hooks.hom_fst H1 H2) X (cellOf T) A.fs np cf.body p).symm
  have e2 : (walkCutsH H1 X (cellOf T) A.fs np cf.body 0 X.cuts true (p.1, p.2.1)).2 =
      (walkCutsH (H1.prod H2) X (cellOf T) A.fs np cf.body 0 X.cuts true p).2 := by
    rw [walkCutsH_snd, walkCutsH_snd]
  have e3 : (walkCutsH (H1.prod H2) X (cellOf T) A.fs np cf.body 0 X.cuts true p).1.2.2.ok = true := by
    rw [walkCutsH_fst]
    have := congrArg Prod.snd (walkLH_map (Hooks.hom_snd H1 H2) X (cellOf T) A.fs np cf.body p)
    simp only [mapP] at this
    rw [this, walkLH_walkPH]
    show (walkPH H2 X (cellOf T) A.fs np cf.body (p.1, p.2.2)).2.ok = true
    rw [show (p.1, p.2.2) = (init np X.main A.fp0 A.sites, ShareK.c0Of sq (cellOf T) cf) from rfl, h1]
    exact hok
  unfold emitOkK2CL at hCL
  simp only [Bool.and_eq_true] at hCL
  obtain ⟨⟨⟨hlast, hfp⟩, hT'⟩, ⟨⟨⟨⟨hfo, hfc⟩, hcut⟩, hret⟩, har⟩, hen⟩ := hCL
  simp only [Bool.and_eq_true] at hS
  unfold emitOkK2CLS
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨hlast, hfp⟩, hT'⟩, hS.1⟩, ⟨⟨⟨⟨hS.2, ⟨⟨⟨?_, ?_⟩, e3⟩, ?_⟩⟩, hret⟩, har⟩, hen⟩⟩
  · rw [← (Prod.mk.inj e1).1]; exact hfo
  · rw [← (Prod.mk.inj e1).2]; exact hfc
  · rw [← e2]; exact hcut

end
end LeanVM.Guest.Emit
