module

public import LeanVM.Compiler.Check.Moded.OfWalk

/-!
# The packed walk in parts

A large function is checked in parts, each a kernel check of its own from a state written out (`runT`, `chainT0`,
`armsJ`, `joinT`; `cellsR` for what is read of the core body), its result written out too. `GoodL E n ps pos
cs f` says that the walk of the statements `ps` left, from the state `f`, succeeds and ends at `n`; `GoodS` the same of
the stages left of a chain and the statements after it. They are proved from the end of the function to its start:
`good_end`, then `good_run`, `good_chain`, `good_stage`, `good_after` for one part each. `modedB_of_good` gives the
function's check.
-/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

variable {E : Env} {cx : MCx} {z : R} {n : ℕ}

/-! ## The state between two parts -/

theorem Rel.base {B s : MSt} {f : St} (h : Rel B f s) : Rel s { f with G := .nil } s where
  S := h.S
  O := h.O
  H := h.H
  cur := h.cur
  hq := h.hq
  bq := h.bq
  cq := h.cq
  res := h.res
  gS c := ⟨Or.inl, fun hc => hc.elim id fun hc => (h.gS c).mpr (Or.inr hc)⟩
  gO c := ⟨Or.inl, fun hc => hc.elim id fun hc => (h.gO c).mpr (Or.inr hc)⟩
  gH o k := ⟨Or.inl, fun hc => hc.elim id fun hc => (h.gH o k).mpr (Or.inr hc)⟩
  G _ _ := ⟨Or.inl, fun hc => hc.elim id fun hc => hc.elim⟩

theorem cut_ok {r : R} {f' : St} {cs' : List Stmt} {p' : ℕ} (h : cut r = .ok f' cs' p') :
    ∃ f1, r = .ok f1 cs' p' ∧ f' = { f1 with G := .nil } := by
  cases r with
  | no => cases h
  | ok f1 cs1 p1 => cases f1; cases h; exact ⟨_, rfl, rfl⟩

theorem shorter_zero {α : Type} (l : List α) : shorter l 0 = false := by
  cases l <;> rfl

/-- What a chain's head checks, before its stages: the state its stages start from and the core
statements from its first `match` on. -/
def chainHead (cx : MCx) (join x entry one sfp : Cell) (firsts : List ℕ)
    (stages : List (List (List PStmt))) (pos : ℕ) (cs : List Stmt) (st : MSt) :
    Option (MSt × List Stmt) :=
  if !noHints cx (pos + 1) 2 then none else
  match drain cx st cs with
  | some (st, cs@(.match_ xv _ :: _)) =>
      match fireH cx st (hintsAt cx pos) with
      | some st =>
          if !(st.has x && st.has one && st.has sfp && isCell cx xv x &&
              chainTied cx firsts stages cs) then none else
          some ((st.add join).add entry, cs)
      | none => none
  | _ => none

/-- A placed chain's stages. -/
def stagesOfP : PStmt → List (List (List PStmt))
  | .chain _ _ _ _ _ _ _ stages => stages
  | _ => []

theorem chkS_chain_eq (cx : MCx) (hs : List LHint) (join x entry one sfp : Cell)
    (firsts : List ℕ) (stages : List (List (List PStmt))) (pos : ℕ) (ex : Bool) (cs : List Stmt)
    (st : MSt) :
    chkS cx (.chain hs join x entry one sfp firsts stages) pos ex cs st =
      (chainHead cx join x entry one sfp firsts stages pos cs st).bind
        (fun q => chkStages cx stages (pos + 3) q.2 q.1) := by
  simp only [chkS, chainHead]
  by_cases hn : (!noHints cx (pos + 1) 2) = true
  · simp only [hn, ↓reduceIte]
    rfl
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rcases drain cx st cs with _ | ⟨st1, _ | ⟨s, rest⟩⟩
    · rfl
    · rfl
    · cases s
      case match_ xv as =>
        dsimp only
        rcases fireH cx st1 (hintsAt cx pos) with _ | st2
        · rfl
        · dsimp only
          split <;> rfl
      all_goals rfl

/-- The walk of the statements `ps` left, from the state `f`, succeeds and ends at `n`. -/
def GoodL (E : Env) (n : ℕ) (ps : List PStmt) (pos : ℕ) (cs : List Stmt) (f : St) : Prop :=
  ∀ cx, EnvOk E cx → ∀ B s, Rel B f s → ∃ s', chkL cx ps pos 0 cs s = some s' ∧ pos + blockSize ps = n

/-- The walk of the stages `sts` left of a chain, then of the statements `ps`, succeeds and ends at `n`. -/
def GoodS (E : Env) (n : ℕ) (sts : List (List (List PStmt))) (ps : List PStmt) (pos : ℕ) (cs : List Stmt)
    (f : St) : Prop :=
  ∀ cx, EnvOk E cx → ∀ B s, Rel B f s → ∃ s1 cs1 s', chkStages cx sts pos cs s = some (s1, cs1) ∧
    chkL cx ps (pos + stagesSize sts) 0 cs1 s1 = some s' ∧ pos + stagesSize sts + blockSize ps = n

/-- The last part. -/
theorem good_end {ps : List PStmt} {pos : ℕ} {cs : List Stmt} {f : St} (h : isOk (wL E ps 0 pos cs f) n = true) :
    GoodL E n ps pos cs f := by
  intro cx hE B s hr
  generalize hw : wL E ps 0 pos cs f = r at h
  cases r with
  | no => cases h
  | ok f' cs' p =>
      have h : p = n := Nat.eq_of_beq_eq_true h
      obtain ⟨s', h1, -, h3⟩ := wL_ok hE ps hr hw
      exact ⟨s', h1, by rw [← h3, h]⟩

theorem runT_ok (hE : EnvOk E cx) (rest : List PStmt) : ∀ (ps : List PStmt) {B f s pos cs f' cs' p'}, Rel B f s →
    runT E ps pos cs f = .ok f' cs' p' → ∃ s', chkL cx (ps ++ rest) pos 0 cs s =
      chkL cx rest p' 0 cs' s' ∧
      Rel B f' s' ∧ p' = pos + blockSize ps
  | [], _, _, s, _, _, _, _, _, h, hk => by cases hk; exact ⟨s, rfl, h, rfl⟩
  | st :: ps, _, f, s, pos, cs, f', cs', p', h, hk => by
      cases hr : wS E st pos false cs f with
      | no => rw [runT, hr] at hk; cases hk
      | ok f1 cs1 p1 =>
          rw [runT, hr] at hk
          obtain ⟨s1, h1, h2, h3⟩ := wS_ok hE st h hr
          subst h3
          obtain ⟨s2, h4, h5, h6⟩ := runT_ok hE rest ps h2 hk
          refine ⟨s2, ?_, h5, by rw [h6, blockSize]; omega⟩
          rw [List.cons_append, chkL, shorter_zero, h1]
          exact h4

/-- **A run of statements.** -/
theorem good_run {ps rest : List PStmt} {pos p' : ℕ} {cs cs' : List Stmt} {f f' : St}
    (h : cut (runT E ps pos cs f) = .ok f' cs' p') (hr : GoodL E n rest p' cs' f') :
    GoodL E n (ps ++ rest) pos cs f := by
  intro cx hE B s hs
  obtain ⟨f1, h1, rfl⟩ := cut_ok h
  obtain ⟨s1, h2, h3, h4⟩ := runT_ok hE rest ps hs h1
  obtain ⟨s2, h5, h6⟩ := hr cx hE _ _ h3.base
  refine ⟨s2, h2.trans h5, ?_⟩
  have e : ∀ a : List PStmt, blockSize (a ++ rest) = blockSize a + blockSize rest := by
    intro a
    induction a with
    | nil => simp [blockSize]
    | cons x a ih => rw [List.cons_append, blockSize, blockSize, ih, Nat.add_assoc]
  rw [e, ← h6, h4]; omega

/-! ## Chains -/

theorem chainT0_ok (hE : EnvOk E cx) {hs join x entry one sfp firsts stages} {B f s} {pos p' : ℕ}
    {cs cs' : List Stmt} {f' : St}
    (h : Rel B f s) (hk : chainT0 E (.chain hs join x entry one sfp firsts stages) pos cs f = .ok f' cs' p') :
    ∃ s', chainHead cx join x entry one sfp firsts stages pos cs s = some (s', cs') ∧ Rel B f' s' ∧
    p' = pos + 3 := by
  obtain ⟨b0, hk⟩ := chk_ok ok_ne hk
  have b0 : noHints cx (pos + 1) 2 = true := noH_ok hE b0
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chainHead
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
          cases h6
          refine ⟨_, ?_, (h5.ins join).ins entry, rfl⟩
          simp only [h4, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1, b2, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
      | _ => exact absurd h3.symm ok_ne

theorem good_chain' {hs join x entry one sfp firsts stages} {rest : List PStmt} {pos p' : ℕ}
    {cs cs' : List Stmt} {f f' : St}
    (h : cut (chainT0 E (.chain hs join x entry one sfp firsts stages) pos cs f) = .ok f' cs' p')
    (hr : GoodS E n stages rest p' cs' f') :
    GoodL E n (.chain hs join x entry one sfp firsts stages :: rest) pos cs f := by
  intro cx hE B s hs'
  obtain ⟨f1, h1, rfl⟩ := cut_ok h
  obtain ⟨s1, h2, h3, rfl⟩ := chainT0_ok hE hs' h1
  obtain ⟨s2, cs2, s3, h4, h5, h6⟩ := hr cx hE _ _ h3.base
  have e : pos + stmtSize (.chain hs join x entry one sfp firsts stages) = pos + 3 + stagesSize stages := by
    rw [stmtSize]; omega
  refine ⟨s3, ?_, by rw [blockSize, ← Nat.add_assoc, e, h6]⟩
  rw [chkL, shorter_zero, chkS_chain_eq, h2]
  simp only [Option.bind_some, h4]
  rw [e]
  exact h5

/-- **Into a chain** `s`. -/
theorem good_chain {s : PStmt} {rest : List PStmt} {pos p' : ℕ} {cs cs' : List Stmt} {f f' : St}
    (h : cut (chainT0 E s pos cs f) = .ok f' cs' p') (hr : GoodS E n (stagesOfP s) rest p' cs' f') :
    GoodL E n (s :: rest) pos cs f := by
  cases s with
  | chain => exact good_chain' h hr
  | _ => cases h

/-- **Past a chain.** -/
theorem good_after {rest : List PStmt} {pos : ℕ} {cs : List Stmt} {f : St} (h : GoodL E n rest pos cs f) :
    GoodS E n [] rest pos cs f := by
  intro cx hE B s hs
  obtain ⟨s', h1, h2⟩ := h cx hE B s hs
  exact ⟨s, cs, s', by rw [chkStages], h1, h2⟩

/-! ## Stages -/

theorem j1_stJ {j : J} {p : ℕ} {f : St} {cs : List Stmt} {p' : ℕ} (h : stJ j p = .ok f cs p') : j = j1 f ∧ p' = p := by
  cases j; cases h; exact ⟨rfl, rfl⟩

theorem meetG_nat {β : Type} (H : Trie ℕ) : ∀ (G acc : GL), ∃ G', ∀ k : GL → β, meetG H G acc k = k G'
  | .nil, acc => ⟨acc, fun _ => rfl⟩
  | .c o m G, acc => by
      have e : ∀ k : GL → β, meetG H (.c o m G) acc k = natSeqK (Nat.land m (getH H o)) fun m => ife (Nat.beq m 0)
        (meetG H G acc k) (meetG H G (.c o m acc) k) := fun k => rfl
      simp only [e, natSeqK_eq, ife_eq]
      split
      · exact meetG_nat H G acc
      · exact meetG_nat H G _

theorem addG_nat : ∀ (G : GL) (f : St), ∃ f', ∀ k : St → R, addG G f k = k f'
  | .nil, f => ⟨f, fun _ => rfl⟩
  | .c o m G, f => by
      obtain ⟨f', h⟩ := addG_nat G (Rel.setH f o m)
      refine ⟨f', fun k => ?_⟩
      change putH f o m (fun st => addG G st k) = _
      rw [putH_eq, h]

theorem joinK_nat (f : St) (j : J) : ∃ f', ∀ k : St → R, joinK f j k = k f' := by
  obtain ⟨S, O, H, G, c, q, r⟩ := f
  obtain ⟨S', O', G', r'⟩ := j
  obtain ⟨f', h⟩ := addG_nat G' ⟨S', O', H, G, c, q, bor r' r⟩
  refine ⟨f', fun k => ?_⟩
  unfold joinK
  simp only [seqB_eq]
  exact h k

theorem j2_nat (j : J) (w : St) : ∃ j', ∀ k : J → R, j2 j w k = k j' := by
  obtain ⟨S, O, H, G, c, q, r⟩ := w
  obtain ⟨S', O', G', r'⟩ := j
  obtain ⟨G1, h⟩ := meetG_nat (β := R) H G' .nil
  refine ⟨⟨Nat.land S' S, Nat.land O' O, G1, bor r' r⟩, fun k => ?_⟩
  unfold j2
  simp only [natSeqK_eq, seqB_eq]
  exact h _

/-- The walk of a run of arms does not depend on what follows it. -/
theorem wArms_nat {b bf : St} {ex exl : ℕ} : ∀ (pas : List (List PStmt)) (as : List (List Stmt)) (pos : ℕ)
    (jo : Option J),
    (∀ k, wArms E pas as pos ex exl b bf jo k = .no) ∨ ∃ p j, ∀ k, wArms E pas as pos ex exl b bf jo k = k p j
  | [], [], pos, none => Or.inl fun k => by rw [wArms]
  | [], [], pos, some j => Or.inr ⟨pos, j, fun k => by rw [wArms]⟩
  | [], _ :: _, pos, jo => Or.inl fun k => by rw [wArms]
  | _ :: _, [], pos, jo => Or.inl fun k => by rw [wArms]
  | pa :: pas, a :: as, pos, jo => by
      cases hw : wL E pa (ife (isNil pas) exl ex) pos a bf with
      | no => exact Or.inl fun k => by rw [wArms, hw]; rfl
      | ok w cs p =>
          cases hq : sameQ E b.q w.q with
          | false => exact Or.inl fun k => by rw [wArms, hw]; simp only [onR, hq, chk]
          | true =>
              have hm : ∃ j, ∀ k, meetO jo w k = k j := by
                cases jo with
                | none => exact ⟨j1 w, fun k => rfl⟩
                | some j => exact j2_nat j w
              obtain ⟨j, hm⟩ := hm
              rcases wArms_nat (b := b) (bf := bf) (ex := ex) (exl := exl) pas as p (some j) with h | ⟨p', j', h⟩
              · exact Or.inl fun k => by rw [wArms, hw]; simp only [onR, hq, chk, hm, h]
              · exact Or.inr ⟨p', j', fun k => by rw [wArms, hw]; simp only [onR, hq, chk, hm, h]⟩

theorem armsJ_ok {pas : List (List PStmt)} {as : List (List Stmt)} {pos ex exl p' : ℕ} {b f' : St} {jo : Option J}
    {cs' : List Stmt} (h : armsJ E pas as pos ex exl b jo = .ok f' cs' p') (k : ℕ → J → R) :
    wArms E pas as pos ex exl b b jo k = k p' (j1 f') := by
  rcases wArms_nat (E := E) (b := b) (bf := b) (ex := ex) (exl := exl) pas as pos jo with hn | ⟨p, j, hn⟩
  · rw [armsJ, hn] at h; cases h
  · rw [armsJ, hn] at h
    obtain ⟨h1, h2⟩ := j1_stJ h
    rw [hn, h1, h2]

/-- The arms of a stage from the state `b`, the ways before them met in `jo`: they succeed, their meet `f'`. -/
def Arms (E : Env) (pas : List (List PStmt)) (as : List (List Stmt)) (pos ex exl : ℕ) (b : St) (jo : Option J)
    (f' : St) (p' : ℕ) :
    Prop := armsJ E pas as pos ex exl b jo = .ok f' [] p'

/-- **Past a stage.** -/
theorem good_stage {pas : List (List PStmt)} {sts : List (List (List PStmt))} {rest : List PStmt} {pos p' : ℕ} {xv : V}
    {arms : List (List Stmt)} {cs cs1 : List Stmt} {f fj f' : St} {p1 : ℕ} (hG : f.G = .nil)
    (h : Arms E pas arms pos (ife (isNil sts) 1 2) (ife (isNil sts) 0 2) f none fj p')
    (hj : cut (joinT f (j1 fj)) = .ok f' cs1 p1) (hr : GoodS E n sts rest p' cs f') :
    GoodS E n (pas :: sts) rest pos (.match_ xv arms :: cs) f := by
  intro cx hE B s hs
  obtain ⟨f1, hj1, rfl⟩ := cut_ok hj
  obtain ⟨f2, hj2⟩ := joinK_nat f (j1 fj)
  have e2 : f2 = f1 := by
    have := (hj2 _).symm.trans hj1
    cases this; rfl
  subst e2
  have h0 := (armsJ_ok h fun p j => joinK f j fun st => .ok st [] p).trans (hj2 _)
  have ef : f = { f with G := .nil } := by cases f; cases hG; rfl
  rw [show wArms E pas arms pos (ife (isNil sts) 1 2) (ife (isNil sts) 0 2) f f none =
    wArms E pas arms pos (ife (isNil sts) 1 2)
    (ife (isNil sts) 0 2) f { f with G := .nil } none by rw [← ef]] at h0
  obtain ⟨ws, jr, h1, h2, h3, h4, h5⟩ := wArms_ok hE pas (j := 0) (n := arms.length) (ws0 := [])
    (jo := none) ok_ne hs rfl
    (more := !sts.isEmpty) (by omega) (by rw [ife_eq, isNil_eq]; cases sts <;> rfl)
    (by rw [ife_eq, isNil_eq]; cases sts <;> rfl) h0
  obtain ⟨f3, h6, h7⟩ := joinK_ok hs h4 h5
  cases h7
  obtain ⟨s1, cs2, s2, h8, h9, h10⟩ := hr cx hE _ _ h6.base
  have e : pos + stagesSize (pas :: sts) = pos + armsSize pas + stagesSize sts := by rw [stagesSize]; omega
  refine ⟨s1, cs2, s2, ?_, by rw [e]; exact h9, by rw [e]; exact h10⟩
  rw [chkStages, ite_eq_right (by simp [h3]), h1]
  dsimp only
  rw [ite_eq_right (not_true_of h2)]
  exact h8

theorem stage_split {pas : List (List PStmt)} {as : List (List Stmt)} {pos ex exl p' : ℕ} {f f' : St} {cs' : List Stmt}
    (h : cut (stageT E pas as pos ex exl f) = .ok f' cs' p') :
    ∃ fj, Arms E pas as pos ex exl f none fj p' ∧ cut (joinT f (j1 fj)) = .ok f' [] 0 := by
  obtain ⟨f1, h1, rfl⟩ := cut_ok h
  rcases wArms_nat (E := E) (b := f) (bf := f) (ex := ex) (exl := exl) pas as pos none with hn | ⟨p, j, hn⟩
  · rw [stageT, hn] at h1; cases h1
  · rw [stageT, hn] at h1
    obtain ⟨f2, h2⟩ := joinK_nat f j
    rw [h2] at h1
    cases h1
    obtain ⟨S, O, G, r⟩ := j
    refine ⟨⟨S, O, .nil, G, none, .e, r⟩, ?_, ?_⟩
    · unfold Arms armsJ; rw [hn]; rfl
    · unfold joinT
      rw [show j1 ⟨S, O, .nil, G, none, .e, r⟩ = ⟨S, O, G, r⟩ from rfl, h2]; rfl

/-- **A stage in one part**, its `match` the core statement `k` of `cr`. -/
theorem good_stage1 {pas : List (List PStmt)} {sts : List (List (List PStmt))} {rest : List PStmt} {pos p' k : ℕ}
    {cr cs' : List Stmt} {f f' : St} (hG : f.G = .nil) (hm : isNil (armsHd (cr.drop k)) = false)
    (h : cut (stageT E pas (armsHd (cr.drop k)) pos (ife (isNil sts) 1 2) (ife (isNil sts) 0 2) f) = .ok f' cs' p')
    (hr : GoodS E n sts rest p' (cr.drop (k + 1)) f') : GoodS E n (pas :: sts) rest pos (cr.drop k) f := by
  obtain ⟨fj, h1, h2⟩ := stage_split h
  rw [← List.tail_drop] at hr
  generalize cr.drop k = cs at *
  match cs, hm, h1, hr with
  | .match_ _ _ :: _, _, h1, hr => exact good_stage hG h1 h2 hr

/-! ## What is read of the core body -/

theorem insC_nat (L x : ℕ) : ∃ L', ∀ k : ℕ → R, insC L x k = k L' := by
  unfold insC
  simp only [ife_eq, natSeqK_eq]
  split <;> exact ⟨_, fun _ => rfl⟩

/-- A reading that fails, or gives the masks whatever is done with them. -/
def Nat3 (g : (ℕ → ℕ → ℕ → R) → R) : Prop := (∀ k, g k = .no) ∨ ∃ L M F, ∀ k, g k = k L M F

theorem cellsA_nat (a : Atom) (L M F : ℕ) : Nat3 (cellsA E a L M F) := by
  cases a with
  | load d p i =>
      obtain ⟨L', h⟩ := insC_nat L (cod E d)
      cases hc : faN E F p with
      | false => exact Or.inl fun k => by simp only [cellsA, hc, chk]
      | true => exact Or.inr ⟨L', M, F, fun k => by simp only [cellsA, hc, chk, h]⟩
  | mul d x y =>
      obtain ⟨L', h⟩ := insC_nat M (cod E d)
      exact Or.inr ⟨L, L', F, fun k => by simp only [cellsA, h]⟩
  | rangeCheck _ _ _ _ d =>
      obtain ⟨L', h⟩ := insC_nat M (cod E d)
      exact Or.inr ⟨L, L', F, fun k => by simp only [cellsA, h]⟩
  | frameAddr p r =>
      refine Or.inr ?_
      simp only [cellsA, ife_eq, natSeqK_eq]
      split <;> exact ⟨_, _, _, fun _ => rfl⟩
  | hint x =>
      change Nat3 fun k => chk (Option.casesOn (motive := fun _ => Bool) (hintDest x) true fun p => faN E F p) (k L M F)
      generalize (Option.casesOn (motive := fun _ => Bool) (hintDest x) true fun p => faN E F p) = c
      cases c with
      | false => exact Or.inl fun k => rfl
      | true => exact Or.inr ⟨_, _, _, fun k => rfl⟩
  | _ => exact Or.inr ⟨_, _, _, fun k => rfl⟩

mutual
theorem cellsL_nat : ∀ (ss : List Stmt) (L M F : ℕ), Nat3 (cellsL E ss L M F)
  | [], _, _, _ => Or.inr ⟨_, _, _, fun k => by rw [cellsL]⟩
  | s :: ss, L, M, F => by
      rcases cellsS_nat s L M F with h | ⟨L1, M1, F1, h⟩
      · exact Or.inl fun k => by rw [cellsL, h]
      · rcases cellsL_nat ss L1 M1 F1 with h' | ⟨L2, M2, F2, h'⟩
        · exact Or.inl fun k => by rw [cellsL, h, h']
        · exact Or.inr ⟨L2, M2, F2, fun k => by rw [cellsL, h, h']⟩

theorem cellsS_nat : ∀ (s : Stmt) (L M F : ℕ), Nat3 (cellsS E s L M F)
  | .atom a, L, M, F => by
      have e : cellsS E (.atom a) L M F = cellsA E a L M F := by funext k; rw [cellsS]
      rw [e]; exact cellsA_nat a L M F
  | .ite _ z n, L, M, F => by
      rcases cellsL_nat z L M F with h | ⟨L1, M1, F1, h⟩
      · exact Or.inl fun k => by rw [cellsS, h]
      · rcases cellsL_nat n L1 M1 F with h' | ⟨L2, M2, F2, h'⟩
        · exact Or.inl fun k => by rw [cellsS, h, h']
        · exact Or.inr ⟨L2, M2, F, fun k => by rw [cellsS, h, h']⟩
  | .match_ _ arms, L, M, F => by
      rcases cellsAs_nat arms L M F with h | ⟨L1, M1, h⟩
      · exact Or.inl fun k => by rw [cellsS, h]
      · exact Or.inr ⟨L1, M1, F, fun k => by rw [cellsS, h]⟩
  | .call .., L, M, F | .callIf .., L, M, F | .dispatch .., L, M, F | .ret .., L, M, F =>
      Or.inr ⟨L, M, F, fun k => by simp only [cellsS]⟩

theorem cellsAs_nat : ∀ (as : List (List Stmt)) (L M F : ℕ), (∀ k, cellsAs E as L M F k = .no) ∨
    ∃ L' M', ∀ k, cellsAs E as L M F k = k L' M'
  | [], _, _, _ => Or.inr ⟨_, _, fun k => by rw [cellsAs]⟩
  | a :: as, L, M, F => by
      rcases cellsL_nat a L M F with h | ⟨L1, M1, F1, h⟩
      · exact Or.inl fun k => by rw [cellsAs, h]
      · rcases cellsAs_nat as L1 M1 F with h' | ⟨L2, M2, h'⟩
        · exact Or.inl fun k => by rw [cellsAs, h, h']
        · exact Or.inr ⟨L2, M2, fun k => by rw [cellsAs, h, h']⟩
end

/-- The core statements `ss` are read, from the masks `L`, `M`, `F` to `L'`, `M'`, `F'`. -/
def Cells (E : Env) (ss : List Stmt) (L M F L' M' F' : ℕ) : Prop := cellsR E ss L M F = retC L' M' F'
theorem retC_inj {L M F L' M' F' : ℕ} (h : retC L M F = retC L' M' F') : L = L' ∧ M = M' ∧ F = F' := by
  cases h; exact ⟨rfl, rfl, rfl⟩

variable {L M F L1 M1 F1 L2 M2 F2 m : ℕ}

theorem Cells.all {ss : List Stmt} (h : Cells E ss L M F L1 M1 F1) (k : ℕ → ℕ → ℕ → R) :
    cellsL E ss L M F k = k L1 M1 F1 := by
  unfold Cells cellsR at h
  rcases cellsL_nat (E := E) ss L M F with hn | ⟨_, _, _, hn⟩
  · rw [hn] at h; cases h
  · rw [hn] at h
    obtain ⟨rfl, rfl, rfl⟩ := retC_inj h
    exact hn k

theorem cellsL_append (b : List Stmt) (k : ℕ → ℕ → ℕ → R) : ∀ (a : List Stmt) (L M F : ℕ), cellsL E (a ++ b) L M F k =
    cellsL E a L M F fun L M F => cellsL E b L M F k
  | [], L, M, F => by rw [List.nil_append, cellsL]
  | s :: a, L, M, F => by
      rw [List.cons_append, cellsL, cellsL]
      congr 1; funext L M F; exact cellsL_append b k a L M F

/-- **A run of core statements**, the first `m`. -/
theorem cells_run {ss : List Stmt} (h : Cells E (ss.take m) L M F L1 M1 F1)
    (h2 : Cells E (ss.drop m) L1 M1 F1 L2 M2 F2) :
    Cells E ss L M F L2 M2 F2 := by
  unfold Cells cellsR at h2 ⊢
  rw [← List.take_append_drop m ss, cellsL_append, h.all]
  exact h2

/-- The same in a body `cr` from its statement `a`, up to its statement `b`. -/
theorem cells_at {cr : List Stmt} {a b : ℕ} (h : Cells E ((cr.drop a).take m) L M F L1 M1 F1) (hb : a + m = b)
    (h2 : Cells E (cr.drop b) L1 M1 F1 L2 M2 F2) : Cells E (cr.drop a) L M F L2 M2 F2 := by
  subst hb
  exact cells_run h (by rw [List.drop_drop]; exact h2)

/-! ## The parts as the data give them

A body is `flatR` of its parts, a chain that is a part a list of its own. The hypotheses by `rfl` are apart, so that no
check unfolds the data to match two terms. -/

theorem flatR_cons (c : List PStmt) (rest : List (List PStmt)) : flatR (c :: rest) = c ++ flatR rest := by
  change appR c (flatR rest) = _
  rw [appR_eq]

theorem flat_run {c : List PStmt} {rest : List (List PStmt)} {pos p' : ℕ} {cs cs' : List Stmt} {f f' : St}
    (h : cut (runT E c pos cs f) = .ok f' cs' p') (hr : GoodL E n (flatR rest) p' cs' f') :
    GoodL E n (flatR (c :: rest)) pos cs f := by
  rw [flatR_cons]; exact good_run h hr

theorem flat_chain {c : List PStmt} {rest : List (List PStmt)} {sts : List (List (List PStmt))} {pos p' : ℕ}
    {cs cs' : List Stmt}
    {f f' : St} (hc : isNil c.tail = true) (hs : stagesOfP (c.headD default) = sts)
    (h : cut (chainT0 E (c.headD default) pos cs f) = .ok f' cs' p') (hr : GoodS E n sts (flatR rest) p' cs' f') :
    GoodL E n (flatR (c :: rest)) pos cs f := by
  subst hs
  rw [flatR_cons]
  match c, hc with
  | [], _ => cases h
  | [_], _ => exact good_chain h hr

theorem flat_stage {pas : List (List PStmt)} {sts : List (List (List PStmt))} {rest : List PStmt}
    {pos p' k k' ex exl : ℕ}
    {cr cs' : List Stmt} {f f' : St} (hG : f.G = .nil) (hk : k + 1 = k') (h1 : ife (isNil sts) 1 2 = ex)
    (h2 : ife (isNil sts) 0 2 = exl) (hm : isNil (armsHd (cr.drop k)) = false)
    (h : cut (stageT E pas (armsHd (cr.drop k)) pos ex exl f) = .ok f' cs' p')
    (hr : GoodS E n sts rest p' (cr.drop k') f') :
    GoodS E n (pas :: sts) rest pos (cr.drop k) f := by
  subst hk h1 h2; exact good_stage1 hG hm h hr

/-! ## The function -/

/-- **The modedness check from its parts**, on the hints `hs` by position. -/
theorem modedB_of_good {tf : TracedFn} {pf : Placed} {t : PlaceTable} {hs : List (ℕ × List LHint)} {HM : ℕ}
    {HT : NMap (List LHint)} (hT : hintsTrieS hs = HT) (hl : pf.locs = t.locs)
    (hM : hintMask hs 0 (fun HM => .ok ⟨HM, 0, .nil, .nil, none, .e, false⟩ [] 0) =
      .ok ⟨HM, 0, .nil, .nil, none, .e, false⟩ [] 0)
    (hE : E = ⟨t, L, M, HM, HT, constPow tf.core.body⟩) (hc : Cells E tf.core.body 0 0 0 L M F)
    (h : GoodL E n pf.fn.body 0 tf.core.body ⟨entryN tf, 0, .nil, .nil, none, .e, false⟩) :
    modedB tf pf (hintsOf (hintsTrieS hs)) = true := by
  subst hT
  have hp : ∀ v, pf.locs[v]? = unpackLoc (cod E v) := by
    intro v; rw [hl, hE]; exact unpack_code v
  obtain ⟨HM', h1, h2⟩ := hintMask_ok hs 0 (fun HM => .ok ⟨HM, 0, .nil, .nil, none, .e, false⟩ [] 0)
  rw [h1] at hM
  have e : HM' = HM := by cases hM; rfl
  subst e
  have h2 : ∀ c, bit HM' c = true ↔ ∃ x ∈ hs, x.1 = c := fun c => by rw [h2, bit_zero]; simp
  obtain ⟨L', M', F', h3, h4, h5⟩ := cellsL_ok hp ok_ne tf.core.body (acc := ({}, {}))
    (⟨fun c => bit_zero c, fun c => bit_zero c⟩) (hc.all retC)
  obtain ⟨rfl, rfl, rfl⟩ := retC_inj h3
  have hE' : EnvOk E ⟨pf.locs, (blockCells pf.locs ({}, {}) tf.core.body).1,
      (blockCells pf.locs ({}, {}) tf.core.body).2, hintsOf (hintsTrieS hs), constPow tf.core.body⟩ :=
    ⟨hp, by rw [hE]; exact h4.1, by rw [hE]; exact h4.2, by rw [hE],
      fun p => by rw [hE]; exact (congrFun (hk_eq h2) p).symm⟩
  obtain ⟨s', h6, -⟩ := h _ hE' _ _ (rel_entry tf)
  rw [modedB, h6, Option.isSome_some, Bool.and_true]
  refine ptrsB_of hp fun q hq => h5 q false hq fun _ h => ?_
  rw [bit_zero] at h; cases h

end
end LeanVM.Compiler.ModedWalk
