module

public import LeanVM.Compiler.Check.Moded.Sound

/-! # What the packed walk accepts, `chkL` accepts: calls, branches, blocks -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

variable {E : Env} {cx : MCx} {B s : MSt} {f f' : St} {cs cs' : List Stmt} {n' pos : ℕ} {z : R}

theorem not_true_of {b : Bool} (h : b = true) : ¬ (!b) = true := by rw [h]; simp

theorem callK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs c ex}
    (hk : drainK E (fun cs st => callK E pos c cs st) cs f = .ok f' cs' n') :
    Out B (chkS cx (.call hs c) pos ex cs s) (pos + stmtSize (.call hs c)) f' cs' n' := by
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons st cs1 =>
      obtain ⟨b1, h3⟩ := chk_ok ok_ne h3
      rw [bnot_eq, Bool.not_eq_true'] at b1
      obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
      obtain ⟨b2, h6⟩ := chk_ok ok_ne h6
      have b2 := calleeB_ok hE h5 b2
      rw [setC_eq] at h6
      have r1 := h5.ins c.entry
      simp only [natSeqK_eq, len_eq] at h6
      obtain ⟨b3, h6⟩ := chk_ok ok_ne h6
      obtain ⟨b4, h6⟩ := chk_ok ok_ne h6
      have b5 : ModedWalk.hk E (pos + 1) = hintsOf E.HT (Nat.succ pos) := by
        unfold ModedWalk.hk; rw [ife_eq, ite_eq_left b3]
      have b6 := stHints_ok b4
      have key : ∀ (k : St → R), (match hintsOf E.HT (Nat.succ pos) with
            | [_] => pr E { f2 with S := ins f2.S c.entry } fun st => chk (isNil st.q.hq) (k st)
            | hs => fireHs E hs.dropLast { f2 with S := ins f2.S c.entry } k) = .ok f' cs' n' →
          ∃ s' f1, fireH cx (s2.add c.entry) (hintsOf E.HT (Nat.succ pos)).dropLast = some s' ∧ Rel B f1 s' ∧
            k f1 = .ok f' cs' n' := by
        intro k hk
        split at hk
        · next h0 => rw [h0]; exact fire0_ok hE ok_ne r1 hk
        · exact fireHs_ok hE ok_ne r1 hk
      obtain ⟨s3, f3, h7, h8, h9⟩ := key _ h6
      obtain ⟨b7, h9⟩ := chk_ok ok_ne h9
      rw [putRes_eq, setC_eq] at h9
      have r2 := (h8.setRes true).ins c.nfp
      obtain ⟨b8, h9⟩ := chk_ok ok_ne h9
      obtain ⟨b9, h9⟩ := chk_ok ok_ne h9
      rw [putH_eq, putS_eq] at h9
      obtain ⟨b10, h9⟩ := chk_ok ok_ne h9
      cases h9
      let S0 := (({ s3 with res := true } : MSt).add c.nfp)
      rw [allS r2] at b8
      have b9 : S0.has c.oc = true := (r2.S _).symm.trans b9
      have hl : (match c.loop with | some _ => 1 | none => 0) = (if c.loop.isSome then 1 else 0) := by
        cases c.loop <;> rfl
      have hn : noHints cx (pos + 2)
        (c.args.length + (if c.loop.isSome then 1 else 0) + 3 + c.rets.length - 1) = true := by
        have := noH_ok hE b10
        change noHints cx (pos + 2)
          (pos + (2 + (c.args.length + ((match c.loop with | some _ => 1 | none => 0) +
          (2 + c.rets.length)))) - (pos + 2)) = true at this
        rw [hl] at this
        have e : ∀ l, pos + (2 + (c.args.length + (l + (2 + c.rets.length)))) - (pos + 2) =
          c.args.length + l + 3 + c.rets.length - 1 := by omega
        rw [e] at this
        exact this
      let S1 := (List.range c.args.length).foldl (fun st k => st.addH c.nfp (2 + k)) S0
      let S2 := if c.loop.isSome then S1.addH c.nfp (2 + c.args.length) else S1
      have x1 : Ext S0 S1 (fun _ => False) _ := (Ext.refl S0).foldAddH c.nfp 2 (List.range c.args.length)
      have x2 : Ext S0 S2 (fun _ => False)
        (fun o j => o = c.nfp ∧ 2 ≤ j ∧ j < 2 + c.args.length + (if c.loop.isSome then 1 else 0)) := by
        by_cases hs : c.loop.isSome = true
        · have e : S2 = S1.addH c.nfp (2 + c.args.length) := ite_eq_left hs
          rw [e]
          refine (x1.addH c.nfp (2 + c.args.length)).congr (fun _ => Iff.rfl) fun o j => ?_
          rw [ite_eq_left hs]
          simp only [List.mem_range, false_or]
          constructor
          · rintro (⟨rfl, k, h1, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨rfl, by omega, by omega⟩
            · exact ⟨rfl, by omega, by omega⟩
          · rintro ⟨rfl, h1, h2⟩
            by_cases h3 : j = 2 + c.args.length
            · exact Or.inr ⟨rfl, h3⟩
            · exact Or.inl ⟨rfl, j - 2, by omega, by omega⟩
        · have e : S2 = S1 := ite_eq_right hs
          rw [e]
          refine x1.congr (fun _ => Iff.rfl) fun o j => ?_
          rw [ite_eq_right hs]
          simp only [List.mem_range, false_or]
          constructor
          · rintro ⟨rfl, k, h1, rfl⟩; exact ⟨rfl, by omega, by omega⟩
          · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, j - 2, by omega, by omega⟩
      have x3 := ((x2.addH c.nfp 1).addH c.nfp 0).readRets c.nfp c.args.length c.rets 0
      have hD : ∀ o k, (o = c.nfp ∧
        k < 2 + (c.args.length + (if c.rets.length = 0 then (if c.loop.isSome then 1 else 0) else c.rets.length))) ↔
          ((((o = c.nfp ∧ 2 ≤ k ∧ k < 2 + c.args.length + (if c.loop.isSome then 1 else 0)) ∨ (o = c.nfp ∧ k = 1)) ∨
            (o = c.nfp ∧ k = 0)) ∨
              (o = c.nfp ∧ 2 + c.args.length + 0 ≤ k ∧ k < 2 + c.args.length + 0 + c.rets.length)) := by
        intro o k
        by_cases ho : o = c.nfp
        · simp only [ho, true_and]
          split <;> split <;> omega
        · simp [ho]
      have hm : (ife (Nat.beq c.rets.length 0) (match c.loop with | some _ => 1 | none => 0) c.rets.length) =
          (if c.rets.length = 0 then (if c.loop.isSome then 1 else 0) else c.rets.length) := by
        rw [ife_eq, hl]; simp only [Nat.beq_eq]
      refine ⟨_, ?_, r2.ext x3 ?_ rfl ?_ ?_ rfl rfl rfl, ?_⟩
      · have q1 : (((S2.addH c.nfp 1).addH c.nfp 0).has c.oc) = true := (x2.S _).mpr (Or.inl b9)
        simp only [hn, b5, b6, b1, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine Eq.trans (ite_eq_right (not_true_of b2)) ?_
        simp only [h7]
        generalize hX : Option.bind (_ : Option MSt) _ = X
        have hX' : X = some S1 := by
          rw [← hX]
          rcases hL : c.loop with _ | ⟨_⟩ | ⟨cell, _⟩
          · exact storeArgs_ok (s := S0) b8
          · exact storeArgs_ok (s := S0) b8
          · rw [hL] at b7
            have b7 : s3.has cell = true := (h8.S cell).symm.trans b7
            dsimp only
            rw [need_of b7]
            exact storeArgs_ok (s := S0) b8
        rw [hX']
        dsimp only
        rw [ite_eq_right (by rw [Bool.false_and]; exact Bool.false_ne_true)]
        rw [ite_eq_right (not_true_of q1)]
        rfl
      · intro d
        change bit (insL (ins f3.S c.nfp) c.rets) d = true ↔ bit (ins f3.S c.nfp) d = true ∨ (False ∨ _)
        rw [bit_insL, false_or]
      · intro o k
        change bit (getH (Rel.setH _ c.nfp (runB 0 _)).H o) k = true ↔ _
        rw [setH_H, bit_run0]
        refine or_congr Iff.rfl (Iff.trans ?_ (hD o k))
        rw [← hm]; exact Iff.rfl
      · intro o k
        change (Rel.setH _ c.nfp (runB 0 _)).G.mem o k ↔ _
        rw [setH_G, bit_run0]
        refine or_congr Iff.rfl (Iff.trans ?_ (hD o k))
        rw [← hm]; exact Iff.rfl
      · change pos + (2 + (c.args.length + ((match c.loop with | some _ => 1 | none => 0) + (2 + c.rets.length)))) = _
        rw [hl, stmtSize]
        omega

theorem onR_ok (hz : z ≠ .no) {r : R} {k : St → ℕ → R} (h : onR r k = z) : ∃ f1 cs1 p, r = .ok f1 cs1 p ∧
    k f1 p = z := by
  cases r with
  | no => exact absurd h.symm hz
  | ok f1 cs1 p => exact ⟨f1, cs1, p, rfl, h⟩

/-- What a block's walk gives. -/
def WOk (cx : MCx) (w : WL) (ps : List PStmt) (ex : ℕ) : Prop :=
  ∀ {B : MSt} {f : St} {s : MSt} {p : ℕ} {cs : List Stmt} {f' : St} {cs' : List Stmt} {n' : ℕ}, Rel B f s →
    w p cs f = .ok f' cs' n' → ∃ s', chkL cx ps p ex cs s = some s' ∧ Rel B f' s' ∧ n' = p + blockSize ps

theorem iteK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs c b sfp zero hasElse ed one nonzero ex} {wz wn : WL}
    (hwz : WOk cx wz zero 0) (hwn : WOk cx wn nonzero 0)
    (hk : chk (noH E (Nat.succ pos) 1) (drainK E (fun cs st => iteK E pos c b sfp hasElse ed one wz wn cs st) cs f) =
    .ok f' cs' n') :
    Out B (chkS cx (.ite hs c b sfp zero hasElse ed one nonzero) pos ex cs s)
      (pos + stmtSize (.ite hs c b sfp zero hasElse ed one nonzero)) f' cs' n' := by
  obtain ⟨b0, hk⟩ := chk_ok ok_ne hk
  have b0 : noHints cx (pos + 1) 1 = true := noH_ok hE b0
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c1 rest =>
      cases c1 with
      | ite cv zs ns =>
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
          obtain ⟨b1, h6⟩ := chk_ok ok_ne h6
          simp only [band_eq, h5.S, nm_eq hE h5] at b1
          rw [setC_eq, fresh_eq] at h6
          have r0 := h5.ins b
          have rf := r0.fresh
          obtain ⟨fz, _, p, h7, h8⟩ := onR_ok ok_ne h6
          obtain ⟨sz, g1, g2, g3⟩ := hwz rf h7
          have g3 : p = pos + 2 + blockSize zero := g3
          obtain ⟨b2, h8⟩ := chk_ok ok_ne h8
          have b1' : (s2.has c && s2.has sfp && cellsIn cx s2 [cv]) = true := by rw [Bool.and_assoc]; exact b1
          rw [ife_eq] at h8
          cases hasElse with
          | true =>
              rw [ite_eq_left rfl] at h8
              obtain ⟨b3, h8⟩ := chk_ok ok_ne h8
              simp only [band_eq, g2.S, Bool.and_eq_true] at b3
              have b4 := noH_ok hE b3.2.2
              rw [g3] at b4
              rw [setC_eq] at h8
              obtain ⟨fn, _, p1, h9, h10⟩ := onR_ok ok_ne h8
              obtain ⟨sn, g4, g5, g6⟩ := hwn rf h9
              rw [g3] at g4 g6
              have g4 : chkL cx nonzero (pos + 2 + blockSize zero + 2) 0 ns (s2.add b).fresh = some sn := g4
              have g6 : p1 = pos + 2 + blockSize zero + 2 + blockSize nonzero := g6
              obtain ⟨b5, h10⟩ := chk_ok ok_ne h10
              have b5 := sameQ_ok hE r0.bq r0.cq g5.bq g5.cq b5
              obtain ⟨j, j1', j2'⟩ := j2_ok (j1_ok (g2.ins ed)) g5 h10
              obtain ⟨f3, r1, h11⟩ := joinK_ok r0 j1' j2'
              obtain ⟨s4, e1, e2, e3⟩ := res_nxt (o := some (_, rest)) rfl r1 h11
              refine ⟨s4, ?_, e2, by rw [e3, g6, stmtSize]; simp only [↓reduceIte]; omega⟩
              rw [← e1]
              have b2' : sameBufs cx (s2.add b) (sz.add ed) = true :=
                sameQ_ok (w := sz.add ed) hE r0.bq r0.cq g2.bq g2.cq b2
              simp only [b0, b4, h4, b1', g1, b3.1, b3.2.1, g4, b2', b5, Bool.and_self, Bool.not_true,
                Bool.false_eq_true, Bool.or_true,
                ↓reduceIte]
              rfl
          | false =>
              rw [ite_eq_right Bool.false_ne_true] at h8
              obtain ⟨b3, h8⟩ := chk_ok ok_ne h8
              rw [isNil_eq] at b3
              have b2 := sameQ_ok (w := sz) hE r0.bq r0.cq g2.bq g2.cq b2
              obtain ⟨j, j1', j2'⟩ := j2_ok (j1_ok g2) rf h8
              obtain ⟨f3, r1, h11⟩ := joinK_ok r0 j1' j2'
              obtain ⟨s4, e1, e2, e3⟩ := res_nxt (o := some (_, rest)) rfl r1 h11
              refine ⟨s4, ?_, e2, by rw [e3, g3, stmtSize]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
              rw [← e1]
              simp only [b0, h4, b1', g1, b3, b2, Bool.and_self, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                Bool.true_or,
                ↓reduceIte]
              rfl
      | _ => exact absurd h3.symm ok_ne

theorem exitT_eq (hE : EnvOk E cx) (xv : V) (first : ℕ) (pa : List PStmt) :
    exitT E xv first pa = exitTied cx xv first pa := by
  unfold exitT exitTied
  split
  · next h => rw [band_eq, cell_eq hE, beq_eq', h]
  · next h =>
      split
      · next h' => exact absurd h' (h _ _ _ _ _ _ _ _ _)
      · rfl

theorem chainT_ok (hE : EnvOk E cx) : ∀ {sts : List (List (List PStmt))} {fs : List ℕ} {cs : List Stmt},
    chainT E sts fs cs = true →
    chainTied cx fs sts cs = true
  | [], _, _, h => by cases h
  | [pas], fs, cs, h => by
      match fs, h with
      | [_], h =>
          change allL exitLast pas = true at h
          rw [allL_eq] at h
          simpa [chainTied] using h
  | pas :: st :: sts, fs, cs, h => by
      match fs, cs, h with
      | _ :: f :: fs, _ :: .match_ xv a :: cs, h =>
          change band (allL (exitT E xv f) pas) (chainT E (st :: sts) (f :: fs) (.match_ xv a :: cs)) = true at h
          rw [band_eq, allL_eq, Bool.and_eq_true] at h
          rw [chainTied, Bool.and_eq_true]
          refine ⟨?_, chainT_ok hE h.2⟩
          rw [← h.1]; congr 1; funext pa; exact (exitT_eq hE _ _ _).symm

theorem chainK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs join x entry one sfp firsts stages ex} {w : WL}
    (hw : ∀ {f s p cs f' cs' n'}, Rel B f s → w p cs f = .ok f' cs' n' →
      Out B (chkStages cx stages p cs s) (p + stagesSize stages) f' cs' n')
    (hk : chk (noH E (Nat.succ pos) 2)
    (drainK E (fun cs st => chainK E pos join x entry one sfp firsts stages w cs st) cs f) =
      .ok f' cs' n') :
    Out B (chkS cx (.chain hs join x entry one sfp firsts stages) pos ex cs s)
      (pos + stmtSize (.chain hs join x entry one sfp firsts stages)) f' cs' n' := by
  obtain ⟨b0, hk⟩ := chk_ok ok_ne hk
  have b0 : noHints cx (pos + 1) 2 = true := noH_ok hE b0
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1, b0]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c1 rest =>
      cases c1 with
      | match_ xv arms =>
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
          obtain ⟨b1, h6⟩ := chk_ok ok_ne h6
          simp only [band_eq, h5.S, cell_eq hE, Bool.and_eq_true] at b1
          have b2 := chainT_ok hE b1.2.2.2.2
          rw [putS_eq] at h6
          obtain ⟨s3, g1, g2, g3⟩ := hw ((h5.ins join).ins entry) h6
          have g1 : chkStages cx stages (pos + 3) (.match_ xv arms :: rest) ((s2.add join).add entry) =
            some (s3, cs') := g1
          refine ⟨s3, ?_, g2, by rw [g3, stmtSize]; change pos + 3 + _ = _; omega⟩
          simp only [h4, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1, b2, g1, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
      | _ => exact absurd h3.symm ok_ne

theorem Out.mono {o : Option (MSt × List Stmt)} {n m : ℕ} (h : Out B o n f' cs' n') (e : n = m) :
    Out B o m f' cs' n' := e ▸ h

/-- `j` is the meet of the ways so far. -/
def JO (b : MSt) (ws : List MSt) : Option J → Prop
  | none => ws = []
  | some j => JRel b j ws

mutual
theorem wS_ok (hE : EnvOk E cx) : ∀ (st : PStmt) {B f s pos ex cs f' cs' n'}, Rel B f s → wS E st pos ex cs f =
    .ok f' cs' n' →
    Out B (chkS cx st pos ex cs s) (pos + stmtSize st) f' cs' n'
  | .op _ o, _, _, _, _, _, _, _, _, _, h, hk => Out.mono (sOp_ok hE h (by rw [wS] at hk; exact hk)) (by rw [stmtSize])
  | .ite _ c b sfp zero hasElse ed one nonzero, _, _, _, _, _, _, _, _, _, h, hk =>
      iteK_ok hE h (wz := fun p cs st => wL E zero 0 p cs st) (wn := fun p cs st => wL E nonzero 0 p cs st)
        (fun h hk => wL_ok hE zero h hk) (fun h hk => wL_ok hE nonzero h hk) (by rw [wS] at hk; exact hk)
  | .chain _ join x entry one sfp firsts stages, _, _, _, _, _, _, _, _, _, h, hk =>
      chainK_ok hE h (w := fun p cs st => wSts E stages p cs st) (fun h hk => wSts_ok hE stages h hk)
        (by rw [wS] at hk; exact hk)
  | .call _ c, _, _, _, _, _, _, _, _, _, h, hk => callK_ok hE h (by rw [wS] at hk; exact hk)
  | .loopNext _ g nfp entry oc one args consts, _, _, _, _, _, _, _, _, _, h, hk =>
      Out.mono (loopK_ok hE h (by rw [wS] at hk; exact hk)) (by rw [stmtSize])
  | .dispatch _ gs nfp jc x entry one _ args rets, _, _, _, _, _, _, _, _, _, h, hk =>
      Out.mono (dispK_ok hE h (by rw [wS] at hk; exact hk)) (by rw [stmtSize])
  | .ret _ one, _, _, _, _, _, _, _, _, _, h, hk => Out.mono (retK_ok hE h (by rw [wS] at hk; exact hk))
      (by rw [stmtSize])
  | .halt _ one dest, _, _, _, _, _, _, _, _, _, h, hk => Out.mono (haltK_ok hE h (by rw [wS] at hk; exact hk))
      (by rw [stmtSize])

theorem wL_ok (hE : EnvOk E cx) : ∀ (ps : List PStmt) {B f s pos ex cs f' cs' n'}, Rel B f s → wL E ps ex pos cs f =
    .ok f' cs' n' →
    ∃ s', chkL cx ps pos ex cs s = some s' ∧ Rel B f' s' ∧ n' = pos + blockSize ps
  | [], _, _, _, _, _, _, _, _, _, h, hk => by
      rw [wL] at hk
      obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
      obtain ⟨h4, h6⟩ := chk_ok ok_ne h3
      obtain ⟨h5, h7⟩ := chk_ok ok_ne h6
      rw [isNil_eq] at h4 h5
      rw [List.isEmpty_iff] at h4
      subst h4
      rw [h2.hq] at h5
      cases h7
      exact ⟨s1, by rw [chkL, h1]; simp only [h5, ↓reduceIte], h2, rfl⟩
  | st :: ps, _, _, _, pos, ex, cs, f', cs', n', h, hk => by
      rw [wL] at hk
      have e : (Nat.casesOn (motive := fun _ => Bool) ex false fun _ => shorter ps ex) = shorter ps ex := by
        cases ex with
        | zero => cases ps <;> rfl
        | succ _ => rfl
      rw [e] at hk
      cases hr : wS E st pos (shorter ps ex) cs _ with
      | no => rw [hr] at hk; cases hk
      | ok f1 cs1 p1 =>
          rw [hr] at hk
          obtain ⟨s1, h1, h2, h3⟩ := wS_ok hE st h hr
          obtain ⟨s2, h4, h5, h6⟩ := wL_ok hE ps h2 hk
          subst h3
          exact ⟨s2, by rw [chkL, h1]; exact h4, h5, by rw [h6, blockSize]; omega⟩

theorem wArms_ok (hE : EnvOk E cx) : ∀ (pas : List (List PStmt)) {B f b as pos j more ex exl} {n : ℕ} {ws0 : List MSt}
    {jo : Option J}
    {k : ℕ → J → R} {z : R}, z ≠ .no → Rel B f b → JO b ws0 jo → n = j + as.length →
    ex = (if more then 2 else 1) → exl = (if more then 2 else 0) →
      wArms E pas as pos ex exl f { f with G := .nil } jo k = z →
    ∃ ws jr, chkArms cx pas as pos j n more b = some ws ∧ ws.all (sameBufs cx b) = true ∧
    pas.length = as.length ∧
      JRel b jr (ws0 ++ ws) ∧ k (pos + armsSize pas) jr = z
  | [], _, _, _, [], pos, _, _, _, _, _, _, jo, _, _, hz, h, hj, _, _, _, hk => by
      cases jo with
      | none => exact absurd (by simpa [wArms] using hk.symm) hz
      | some jr => exact ⟨[], jr, by rw [chkArms], rfl, rfl, by rw [List.append_nil]; exact hj, by
          simpa [wArms, armsSize] using hk⟩
  | [], _, _, _, _ :: _, _, _, _, _, _, _, _, _, _, _, hz, _, _, _, _, _, hk =>
      absurd (by simpa [wArms] using hk.symm) hz
  | _ :: _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, hz, _, _, _, _, _, hk =>
      absurd (by simpa [wArms] using hk.symm) hz
  | pa :: pas, B, f, b, a :: as, pos, j, more, ex, exl, n, ws0, jo, k, z, hz, h, hj, hn, hex1, hex2, hk => by
      rw [wArms] at hk
      obtain ⟨fw, _, p, h1, h2⟩ := onR_ok hz hk
      obtain ⟨sw, g1, g2, g3⟩ := wL_ok hE pa h.fresh h1
      obtain ⟨b1, h2⟩ := chk_ok hz h2
      have b1 := sameQ_ok hE h.bq h.cq g2.bq g2.cq b1
      have hm : ∃ jr, JRel b jr (ws0 ++ [sw]) ∧ wArms E pas as p ex exl f { f with G := .nil } (some jr) k = z := by
        cases jo with
        | none =>
            have : ws0 = [] := hj
            subst this
            exact ⟨_, j1_ok g2, h2⟩
        | some j0 => exact j2_ok hj g2 h2
      obtain ⟨jr, h3, h4⟩ := hm
      obtain ⟨ws, jr', g4, g5, g6, g7, g8⟩ := wArms_ok hE pas (j := j + 1) (n := n) hz h (ws0 := ws0 ++ [sw])
        (jo := some jr) h3
        (by rw [hn, List.length_cons]; omega) hex1 hex2 h4
      have hex : (ife (isNil pas) exl ex) = (if more then 2 else if j + 1 != n then 1 else 0) := by
        rw [ife_eq, isNil_eq, hex1, hex2]
        cases more with
        | true => simp
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have e : pas.isEmpty = true ↔ j + 1 = n := by
              rw [hn, List.length_cons, ← g6, List.isEmpty_iff, ← List.length_eq_zero_iff]; omega
            by_cases hp : j + 1 = n
            · rw [ite_eq_left (e.mpr hp), ite_eq_right (by simp [hp])]
            · rw [ite_eq_right (fun h => hp (e.mp h)), ite_eq_left (by simp [hp])]
      rw [hex] at g1
      refine ⟨sw :: ws, jr', ?_, ?_, by rw [List.length_cons, List.length_cons, g6], ?_, ?_⟩
      · rw [chkArms]
        rw [g1]
        dsimp only
        rw [← g3, g4]
      · rw [List.all_cons, b1, g5]; rfl
      · rw [List.append_assoc] at g7; exact g7
      · rw [armsSize, ← Nat.add_assoc, ← g3]; exact g8

theorem wSts_ok (hE : EnvOk E cx) : ∀ (sts : List (List (List PStmt))) {B f s pos cs f' cs' n'}, Rel B f s →
    wSts E sts pos cs f = .ok f' cs' n' → Out B (chkStages cx sts pos cs s) (pos + stagesSize sts) f' cs' n'
  | [], _, _, s, _, _, _, _, _, h, hk => by
      rw [wSts] at hk; cases hk
      exact ⟨s, by rw [chkStages], h, rfl⟩
  | pas :: sts, B, f, s, pos, [], f', cs', n', h, hk => by simp [wSts] at hk
  | pas :: sts, B, f, s, pos, c :: cs, f', cs', n', h, hk => by
      cases c with
      | match_ xv arms =>
          rw [wSts] at hk
          rw [fresh_eq] at hk
          obtain ⟨ws, jr, h1, h2, h3, h4, h5⟩ := wArms_ok hE pas (j := 0) (n := arms.length) (ws0 := [])
            (jo := none) ok_ne h rfl
            (more := !sts.isEmpty) (by omega) (by rw [ife_eq, isNil_eq]; cases sts <;> rfl)
              (by rw [ife_eq, isNil_eq]; cases sts <;> rfl) hk
          obtain ⟨f1, h6, h7⟩ := joinK_ok h h4 h5
          obtain ⟨s2, g1, g2, g3⟩ := wSts_ok hE sts h6 h7
          refine ⟨s2, ?_, g2, by rw [g3, stagesSize]; omega⟩
          rw [chkStages, ite_eq_right (by simp [h3]), h1]
          dsimp only
          rw [ite_eq_right (not_true_of h2)]
          exact g1
      | _ => simp [wSts] at hk
end

end
end LeanVM.Compiler.ModedWalk
