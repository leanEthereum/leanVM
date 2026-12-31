/-
  LeanVM.Guest.CoreMode.HeapLocRow

  What a row of the lean heap check's tables means: its fact on its scope, and where a definition, a fact or a join
  establishes it.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocDec
public import LeanVM.Guest.CoreMode.HeapFactPos
public import LeanVM.Guest.CoreMode.HeapCStmt

/-!
# Rows on their scopes

A row of `HLoc`'s tables `W`, `R`, `F`, `E` names a fact (`HFact`) and a scope lane `lo + hi·2^20 + b·2^40`. Its
meaning (`Sem.RowOk`), on a path of the body `ss` whose calls have their callees' returned words (`Sem.HM`): the fact
holds at each position of `[lo, hi)` the path runs, against what is written there (`Sem.W`: by the events before it,
`WAt`, or, once the path has run a return, the frame run cells guaranteed at return, `FAX`); and, if the block
`[b, hi)` runs to its end (`Sem.ArmF`: each of its top-level statements runs and falls through), at its end. Here:

* `runsL_stop`: no position past a statement that does not fall through runs, so the frame run cells are written
  only at a return (`Sem.W_wAt`);

* `rowOk_def`, `rowOk_fact`, `rowOk_join`: a row defined by a statement (scope `defSc`), a fact at a position
  (`factSc`), a join after a branch (`fe + pe·2^20 + pa·2^40`), each from what holds where it is established;
  `rowOk_all`: a fact holding everywhere, whatever its scope;
* `armF_zero`, `armF_nonzero`, `armF_arm`: the arm a branch takes and falls through runs to its end;
  `joinD_ite`, `joinD_match`: a fact each falling arm has at its end holds after the branch.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local

@[expose] public noncomputable section

section

variable {σ : Val}

mutual
/-- **A statement that does not fall through ends the path**: the positions the path runs are before its subtree's
end, and its block does not fall through. -/
theorem runsL_stop : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {t : ℕ} {s : Stmt} {c' : Ctx},
    AtL c p ss t s c' → RunsL σ p ss t → ¬ Falls (walk1 σ s) →
      (∀ q, RunsL σ p ss q → q < t + size s) ∧ ¬ Falls (Memory.walk σ ss)
  | _, p, s :: ss, _, _, _, .head .., _, hs =>
      ⟨fun q hq ↦ by
        simp only [RunsL] at hq
        rcases hq with hq | ⟨hf, -⟩
        · exact (runsS_range hq).2
        · exact absurd hf hs, fun hf ↦ hs (falls_seq hf).1⟩
  | _, p, s :: ss, t, s', c', .inside h, hr, hs => by
      have := atS_range h
      simp only [RunsL] at hr
      rcases hr with hr | ⟨-, hr⟩
      · obtain ⟨hq, hf⟩ := runsS_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, fun h' ↦ hf (falls_seq h').1⟩
        simp only [RunsL] at hq'
        rcases hq' with hq' | ⟨hf', -⟩
        exacts [hq q hq', absurd hf' hf]
      · have := runsL_range hr; omega
  | _, p, s :: ss, t, s', c', .tail h, hr, hs => by
      have := atL_range h
      simp only [RunsL] at hr
      rcases hr with hr | ⟨-, hr⟩
      · have := runsS_range hr; omega
      · obtain ⟨hq, hf⟩ := runsL_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, fun h' ↦ hf (falls_seq h').2⟩
        simp only [RunsL] at hq'
        rcases hq' with hq' | ⟨-, hq'⟩
        · have := runsS_range hq'; omega
        · exact hq q hq'

theorem runsS_stop : ∀ {p : ℕ} {s0 : Stmt} {t : ℕ} {s : Stmt} {c' : Ctx},
    AtS p s0 t s c' → RunsS σ p s0 t → ¬ Falls (walk1 σ s) →
      (∀ q, RunsS σ p s0 q → q < t + size s) ∧ ¬ Falls (walk1 σ s0)
  | p, _, t, s, c', @AtS.zero _ x z n _ _ _ h, hr, hs => by
      have := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨h0, hr⟩ | ⟨-, hr⟩
      · omega
      · obtain ⟨hq, hf⟩ := runsL_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, fun h' ↦ hf ((falls_ite h').1 h0)⟩
        simp only [RunsS] at hq'
        rcases hq' with rfl | ⟨-, hq'⟩ | ⟨h1, -⟩
        · omega
        · exact hq q hq'
        · exact absurd h0 h1
      · have := runsL_range hr; omega
  | p, _, t, s, c', @AtS.nonzero _ x z n _ _ _ h, hr, hs => by
      have := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨-, hr⟩ | ⟨h0, hr⟩
      · omega
      · have := runsL_range hr; omega
      · obtain ⟨hq, hf⟩ := runsL_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, fun h' ↦ hf ((falls_ite h').2 h0)⟩
        simp only [RunsS] at hq'
        rcases hq' with rfl | ⟨h1, -⟩ | ⟨-, hq'⟩
        · omega
        · exact absurd h1 h0
        · exact hq q hq'
  | p, _, t, s, c', @AtS.arm _ x arms _ _ _ h, hr, hs => by
      have := atA_range h
      simp only [RunsS] at hr
      rcases hr with rfl | hr
      · omega
      · obtain ⟨hq, hf⟩ := runsA_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, hf⟩
        simp only [RunsS] at hq'
        rcases hq' with rfl | hq'
        · omega
        · exact hq q hq'

theorem runsA_stop : ∀ {t0 a : ℕ} {bs : List (List Stmt)} {t : ℕ} {s : Stmt} {c' : Ctx} {x : V} {j : ℕ},
    AtA t0 a bs t s c' → RunsA σ x j a bs t → ¬ Falls (walk1 σ s) →
      (∀ q, RunsA σ x j a bs q → q < t + size s) ∧ ¬ Falls (walkArms σ x j bs)
  | _, a, b :: bs, t, s, c', x, j, .here h, hr, hs => by
      have := atL_range h
      simp only [RunsA] at hr
      rcases hr with ⟨h0, hr⟩ | ⟨-, hr⟩
      · obtain ⟨hq, hf⟩ := runsL_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, fun h' ↦ hf (by rwa [walkArms, ite_eq_left h0] at h')⟩
        simp only [RunsA] at hq'
        rcases hq' with ⟨-, hq'⟩ | ⟨h1, -⟩
        exacts [hq q hq', absurd h0 h1]
      · have := runsA_range hr; omega
  | _, a, b :: bs, t, s, c', x, j, .next h, hr, hs => by
      have := atA_range h
      simp only [RunsA] at hr
      rcases hr with ⟨-, hr⟩ | ⟨h0, hr⟩
      · have := runsL_range hr; omega
      · obtain ⟨hq, hf⟩ := runsA_stop h hr hs
        refine ⟨fun q hq' ↦ ?_, fun h' ↦ hf (by rwa [walkArms, ite_eq_right h0] at h')⟩
        simp only [RunsA] at hq'
        rcases hq' with ⟨h1, -⟩ | ⟨-, hq'⟩
        exacts [absurd h1 h0, hq q hq']
end

end

/-- **A path of a body**: the callees' signatures, the certificate, the memory, the valuation, the parameters' words
and the body. -/
structure Sem where
  sigOf : FnId → HSig
  H : HCert
  rd : Reader
  σ : Val
  ws0 : List E
  ss : List Stmt

namespace Sem

variable (S : Sem)

/-- The path runs position `q`. -/
def Runs (q : ℕ) : Prop := RunsL S.σ 0 S.ss q

/-- Position `q` holds `s`, top-level in a block of context `c`. -/
def At (q : ℕ) (s : Stmt) (c : Ctx) : Prop := AtL (root (sizeL S.ss)) 0 S.ss q s c

/-- The path has run a return by `q`. -/
def RetBy (q : ℕ) : Prop := ∃ p ≤ q, ∃ vs c, S.At p (.ret vs) c ∧ S.Runs p

/-- **Written when the path reaches `q`**: by the events before `q`, or, once the path has run a return, a frame run
cell guaranteed at return. -/
def W (q : ℕ) (x : K) : Prop := WAt S.sigOf S.H S.rd S.σ S.ws0 0 S.ss q x ∨ (S.RetBy q ∧ FAX S.H S.σ x)

/-- The calls before `q` have their callees' returned words. -/
def HM (q : ℕ) : Prop := ∀ e ∈ Before S.σ 0 S.ss q, EvM S.sigOf S.rd S.σ e

/-- **The block `[b, e)` runs to its end**: each of its top-level statements runs and falls through. -/
def ArmF (b e : ℕ) : Prop := ∀ q s c, S.At q s c → c.a = b → c.e = e → S.Runs q ∧ Falls (walk1 S.σ s)

/-- A fact at `q`. -/
def Hd (φ : HFact) (q : ℕ) : Prop := φ.Holds S.rd (S.W q) S.σ

/-- **A row's meaning**: its fact at each position of its scope the path runs, and at the end of its block if the
block runs to its end. -/
def RowOk (φ : HFact) (sc : ℕ) : Prop :=
  (∀ q, sLo sc ≤ q → q < sHi sc → S.Runs q → S.HM q → S.Hd φ q) ∧
  (S.ArmF (sBlk sc) (sHi sc) → S.HM (sHi sc) → S.Hd φ (sHi sc))

variable {S}

theorem HM.mono {q q' : ℕ} (h : q ≤ q') (hm : S.HM q') : S.HM q := fun e he ↦ hm e (before_mono h he)

theorem W.mono {q q' : ℕ} (h : q ≤ q') {x : K} (hx : S.W q x) : S.W q' x :=
  hx.imp (wAt_mono h) fun ⟨⟨p, hp, hr⟩, hf⟩ ↦ ⟨⟨p, hp.trans h, hr⟩, hf⟩

theorem Hd.mono {φ : HFact} {q q' : ℕ} (h : q ≤ q') (hf : S.Hd φ q) : S.Hd φ q' :=
  HFact.Holds.mono (fun _ hx ↦ W.mono h hx) hf

/-- **Before a run position other than a return, what is written is by the events.** -/
theorem W_wAt {q : ℕ} {s : Stmt} {c : Ctx} (hat : S.At q s c) (hr : S.Runs q) (hs : ∀ vs, s ≠ .ret vs) {x : K}
    (hx : S.W q x) : WAt S.sigOf S.H S.rd S.σ S.ws0 0 S.ss q x := by
  refine hx.resolve_right fun h ↦ ?_
  obtain ⟨⟨p, hp, vs, c', hat', hr'⟩, -⟩ := h
  rcases Nat.lt_or_ge p q with hlt | hge
  · have := (runsL_stop hat' hr' fun ⟨_, h⟩ ↦ by cases h).1 q hr
    simp only [size] at this
    omega
  · obtain rfl : p = q := le_antisymm hp hge
    exact hs vs (atL_unique hat hat').1

theorem root_e : (root (sizeL S.ss)).e = 0 + sizeL S.ss := by simp [root]

theorem At.e {q : ℕ} {s : Stmt} {c : Ctx} (h : S.At q s c) : q < c.e ∧ c.e ≤ sizeL S.ss := by
  have := atL_e root_e h; omega

theorem At.sub {q : ℕ} {s : Stmt} {c : Ctx} (h : S.At q s c) : q + size s ≤ c.e := atL_sub_e h root_e

/-! ## Where rows are established -/

/-- **A row defined by a statement**: its fact from the next position, where the statement runs. -/
theorem rowOk_def (hn : sizeL S.ss < 1048576) {q : ℕ} {s : Stmt} {c : Ctx} (hat : S.At q s c) {φ : HFact}
    (hd : S.Runs q → S.HM (q + 1) → S.Hd φ (q + 1)) : S.RowOk φ (defSc q c) := by
  have he := hat.e
  obtain ⟨h1, h2, h3⟩ := scope_lanes (lo := q + 1) (hi := c.e) (b := c.a) (by omega) (by omega)
  have hsc : defSc q c = (q + 1) + c.e * 1048576 + c.a * 1099511627776 := rfl
  unfold Sem.RowOk; rw [hsc, h1, h2, h3]
  refine ⟨fun q' hl hh hr hm ↦ ?_, fun ha hm ↦ ?_⟩
  · exact Hd.mono hl (hd (runs_dom root_e hat (by omega) hh hr) (hm.mono hl))
  · exact Hd.mono (by omega) (hd (ha q s c hat rfl rfl).1 (hm.mono (by omega)))

/-- **A fact at a position**: from the position itself, where it runs. -/
theorem rowOk_fact (hn : sizeL S.ss < 1048576) {q : ℕ} {s : Stmt} {c : Ctx} (hat : S.At q s c) {φ : HFact}
    (hd : S.Runs q → S.HM q → S.Hd φ q) : S.RowOk φ (factSc q c) := by
  have he := hat.e
  obtain ⟨h1, h2, h3⟩ := scope_lanes (lo := q) (hi := c.e) (b := c.a) (by omega) (by omega)
  have hsc : factSc q c = q + c.e * 1048576 + c.a * 1099511627776 := rfl
  unfold Sem.RowOk; rw [hsc, h1, h2, h3]
  refine ⟨fun q' hl hh hr hm ↦ ?_, fun ha hm ↦ ?_⟩
  · exact Hd.mono hl (hd (runs_dom root_e hat hl hh hr) (hm.mono hl))
  · exact Hd.mono (by omega) (hd (ha q s c hat rfl rfl).1 (hm.mono (by omega)))

/-- **A join after the branch at `t`**: from the branch's end, where it runs and falls through. -/
theorem rowOk_join (hn : sizeL S.ss < 1048576) {t : ℕ} {br : Stmt} {c : Ctx} (hat : S.At t br c) {φ : HFact}
    (hd : S.Runs t → Falls (walk1 S.σ br) → S.HM (t + size br) → S.Hd φ (t + size br)) :
    S.RowOk φ ((t + size br) + c.e * 1048576 + c.a * 1099511627776) := by
  have he := hat.e
  have hs := hat.sub
  obtain ⟨h1, h2, h3⟩ := scope_lanes (lo := t + size br) (hi := c.e) (b := c.a) (by omega) (by omega)
  unfold Sem.RowOk; rw [h1, h2, h3]
  refine ⟨fun q' hl hh hr hm ↦ ?_, fun ha hm ↦ ?_⟩
  · exact Hd.mono hl (hd (runs_dom root_e hat (by omega) hh hr) (runsL_after hat hl hh hr) (hm.mono hl))
  · obtain ⟨hrt, hft⟩ := ha t br c hat rfl rfl
    exact Hd.mono hs (hd hrt hft (hm.mono hs))

/-- **A fact holding everywhere**, whatever its scope. -/
theorem rowOk_all {φ : HFact} (h : ∀ q, S.Hd φ q) (sc : ℕ) : S.RowOk φ sc :=
  ⟨fun q _ _ _ _ ↦ h q, fun _ _ ↦ h _⟩

/-! ## Arms run to their end -/

/-- **An `ite`'s zero branch, taken and falling through, runs to its end.** -/
theorem armF_zero {t : ℕ} {x : V} {z n : List Stmt} {c : Ctx} (hat : S.At t (.ite x z n) c) (hr : S.Runs t)
    (h0 : S.σ x = 0) (hf : Falls (Memory.walk S.σ z)) : S.ArmF (t + 1) (t + 1 + sizeL z) := by
  intro q s c' hq ha he
  have hs := hat.sub
  simp only [size] at hs
  rcases atL_ctx hq with rfl | hq'
  · have : (root (sizeL S.ss)).a = 0 := rfl
    omega
  · have hin := atL_inside hat hq (by omega) (by simp only [size]; omega)
    cases hin with
    | zero h =>
      have hc : c' = ⟨t + 1 + sizeL z, t, t + 1⟩ := by
        rcases atL_ctx h with rfl | h'
        · rfl
        · omega
      subst hc
      refine ⟨runsL_lift hat hr ?_, falls_top hf h (by dsimp only; omega)⟩
      simp only [RunsS]
      exact .inr (.inl ⟨h0, runsL_of_falls hf h (by dsimp only; omega)⟩)
    | nonzero h => have := atL_range h; omega

/-- **An `ite`'s nonzero branch, taken and falling through, runs to its end.** -/
theorem armF_nonzero {t : ℕ} {x : V} {z n : List Stmt} {c : Ctx} (hat : S.At t (.ite x z n) c) (hr : S.Runs t)
    (h0 : S.σ x ≠ 0) (hf : Falls (Memory.walk S.σ n)) : S.ArmF (t + 1 + sizeL z) (t + 1 + sizeL z + sizeL n) := by
  intro q s c' hq ha he
  have hs := hat.sub
  simp only [size] at hs
  rcases atL_ctx hq with rfl | hq'
  · have : (root (sizeL S.ss)).a = 0 := rfl
    omega
  · have hin := atL_inside hat hq (by omega) (by simp only [size]; omega)
    cases hin with
    | zero h => have := atL_range h; omega
    | nonzero h =>
      have hc : c' = ⟨t + 1 + sizeL z + sizeL n, t, t + 1 + sizeL z⟩ := by
        rcases atL_ctx h with rfl | h'
        · rfl
        · omega
      subst hc
      refine ⟨runsL_lift hat hr ?_, falls_top hf h (by dsimp only; omega)⟩
      simp only [RunsS]
      exact .inr (.inr ⟨h0, runsL_of_falls hf h (by dsimp only; omega)⟩)

/-- **A `match`'s arm, taken and falling through, runs to its end.** -/
theorem armF_arm {t : ℕ} {x : V} {arms : List (List Stmt)} {c : Ctx} (hat : S.At t (.match_ x arms) c)
    (hr : S.Runs t) {i : ℕ} {b : List Stmt} (hb : arms[i]? = some b) (hb0 : 0 < sizeL b)
    (hrun : ∀ q, RunsL S.σ (t + 1 + sizeA (arms.take i)) b q → RunsA S.σ x 0 (t + 1) arms q)
    (hf : Falls (Memory.walk S.σ b)) :
    S.ArmF (t + 1 + sizeA (arms.take i)) (t + 1 + sizeA (arms.take i) + sizeL b) := by
  intro q s c' hq ha he
  have hs := hat.sub
  have hle := sizeA_take_le arms (i + 1)
  rw [sizeA_take_succ hb] at hle
  simp only [size] at hs
  rcases atL_ctx hq with rfl | hq'
  · have : (root (sizeL S.ss)).a = 0 := rfl
    omega
  · have hin := atL_inside hat hq (by omega) (by simp only [size]; omega)
    cases hin with
    | arm h =>
      obtain ⟨rfl, h⟩ := atA_arm h hb hb0 ha
      refine ⟨runsL_lift hat hr ?_, falls_top hf h (by dsimp only; omega)⟩
      simp only [RunsS]
      exact .inr (hrun q (runsL_of_falls hf h (by dsimp only; omega)))

/-- A block that falls through has no top-level `ret`. -/
theorem endsRetR_of_falls {σ : Val} : ∀ {ss : List Stmt}, Falls (Memory.walk σ ss) → endsRetR ss = false
  | [], _ => rfl
  | s :: ss, hf => by
    have h := falls_seq hf
    have ih := endsRetR_of_falls h.2
    cases s with
    | ret vs => obtain ⟨_, h1⟩ := h.1; cases h1
    | atom _ => exact ih
    | ite _ _ _ => exact ih
    | match_ _ _ => exact ih
    | call _ _ _ => exact ih
    | callIf _ _ _ => exact ih
    | dispatch _ _ _ _ => exact ih

/-- **A join after an `ite`**: a fact each falling branch has at its end, where it runs to its end. -/
theorem joinD_ite {t : ℕ} {x : V} {z n : List Stmt} {c : Ctx} (hat : S.At t (.ite x z n) c) (hz0 : z ≠ [])
    (hn0 : n ≠ []) {φ : HFact}
    (hz : endsRetR z = false → S.Runs (t + 1) → S.ArmF (t + 1) (t + 1 + sizeL z) → S.HM (t + 1 + sizeL z) →
      S.Hd φ (t + 1 + sizeL z))
    (hn : endsRetR n = false → S.Runs (t + 1 + sizeL z) → S.ArmF (t + 1 + sizeL z) (t + 1 + sizeL z + sizeL n) →
      S.HM (t + 1 + sizeL z + sizeL n) → S.Hd φ (t + 1 + sizeL z + sizeL n)) :
    S.Runs t → Falls (walk1 S.σ (.ite x z n)) → S.HM (t + size (.ite x z n)) →
      S.Hd φ (t + size (.ite x z n)) := by
  intro hr hf hm
  have hsz : size (.ite x z n) = sizeL z + sizeL n + 1 := rfl
  have hf := falls_ite hf
  by_cases h0 : S.σ x = 0
  · have hfz := hf.1 h0
    have hra : S.Runs (t + 1) := by
      obtain ⟨s, ss, rfl⟩ := List.exists_cons_of_ne_nil hz0
      refine runsL_lift hat hr ?_
      simp only [RunsS]
      exact .inr (.inl ⟨h0, .inl (runsS_self _ _ s)⟩)
    exact Hd.mono (by omega)
      (hz (endsRetR_of_falls hfz) hra (armF_zero hat hr h0 hfz) (hm.mono (by omega)))
  · have hfn := hf.2 h0
    have hra : S.Runs (t + 1 + sizeL z) := by
      obtain ⟨s, ss, rfl⟩ := List.exists_cons_of_ne_nil hn0
      refine runsL_lift hat hr ?_
      simp only [RunsS]
      exact .inr (.inr ⟨h0, .inl (runsS_self _ _ s)⟩)
    exact Hd.mono (by omega)
      (hn (endsRetR_of_falls hfn) hra (armF_nonzero hat hr h0 hfn) (hm.mono (by omega)))

/-- **A join after a `match` of nonempty arms**: a fact each falling arm has at its end, where it runs to its end. -/
theorem joinD_match {t : ℕ} {x : V} {arms : List (List Stmt)} {c : Ctx} (hat : S.At t (.match_ x arms) c)
    (hne : ∀ (i : ℕ) (b : List Stmt), arms[i]? = some b → 0 < sizeL b) {φ : HFact}
    (ha : ∀ (i : ℕ) (b : List Stmt), arms[i]? = some b → endsRetR b = false → S.Runs (t + 1 + sizeA (arms.take i)) →
      S.ArmF (t + 1 + sizeA (arms.take i)) (t + 1 + sizeA (arms.take i) + sizeL b) →
      S.HM (t + 1 + sizeA (arms.take i) + sizeL b) → S.Hd φ (t + 1 + sizeA (arms.take i) + sizeL b)) :
    S.Runs t → Falls (walk1 S.σ (.match_ x arms)) → S.HM (t + size (.match_ x arms)) →
      S.Hd φ (t + size (.match_ x arms)) := by
  intro hr hf hm
  have hsz : size (.match_ x arms) = sizeA arms + 1 := rfl
  simp only [walk1] at hf
  obtain ⟨i, b, hb, -, hfb, hrun⟩ := walkArms_falls_runs (a := t + 1) hf
  have hle := sizeA_take_le arms (i + 1)
  rw [sizeA_take_succ hb] at hle
  have hra : S.Runs (t + 1 + sizeA (arms.take i)) := by
    cases b with
    | nil => exact absurd (hne i [] hb) (by simp [sizeL])
    | cons s ss =>
      refine runsL_lift hat hr ?_
      simp only [RunsS]
      exact .inr (hrun _ (.inl (runsS_self _ _ s)))
  exact Hd.mono (by omega)
    (ha i b hb (endsRetR_of_falls hfb) hra (armF_arm hat hr hb (hne i b hb) hrun hfb) (hm.mono (by omega)))

end Sem

end

end LeanVM.Guest.CoreMode.HLoc
