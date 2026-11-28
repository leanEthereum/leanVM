/-
  LeanVM.Guest.CoreMode.HeapLocRow

  What a row of the lean heap check's tables means: its fact on its scope, and where a definition, a fact or a join
  establishes it.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocDec
public import LeanVM.Guest.CoreMode.HeapFactPos

/-!
# Rows on their scopes

A row of `HLoc`'s tables `W`, `R`, `F`, `E` names a fact (`HFact`) and a scope lane `lo + hi·2^20 + b·2^40`. Its
meaning (`Sem.RowOk`), on a path of the body `ss` whose calls have their callees' returned words (`Sem.HM`): the fact
holds at each position of `[lo, hi)` the path runs, against what is written there (`WAt`); and, if the block `[b, hi)`
runs to its end (`Sem.ArmF`: each of its top-level statements runs and falls through), at its end. Here:

* `rowOk_def`, `rowOk_fact`, `rowOk_join`: a row defined by a statement (scope `defSc`), a fact at a position
  (`factSc`), a join after a branch (`fe + pe·2^20 + pa·2^40`), each from what holds where it is established;
  `rowOk_all`: a fact holding everywhere, whatever its scope;
* `armF_zero`, `armF_nonzero`, `armF_arm`: the arm a branch takes and falls through runs to its end;
  `joinD_ite`, `joinD_match`: a fact each falling arm has at its end holds after the branch.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local

@[expose] public noncomputable section

/-- The root context of a body of `n` positions. -/
def root (n : ℕ) : Ctx := ⟨n, 1048575, 0⟩

/-- **A path of a body**: the callees' signatures, the certificate, the memory, the valuation, the parameters' words
and the body. -/
structure Sem where
  sigOf : String → HSig
  H : HCert
  rd : Reader
  σ : Val
  ws0 : List E
  ss : List Stmt

namespace Sem

variable (S : Sem)

/-- Written when the path reaches `q`. -/
def W (q : ℕ) : K → Prop := WAt S.sigOf S.H S.rd S.σ S.ws0 0 S.ss q

/-- The path runs position `q`. -/
def Runs (q : ℕ) : Prop := RunsL S.σ 0 S.ss q

/-- Position `q` holds `s`, top-level in a block of context `c`. -/
def At (q : ℕ) (s : Stmt) (c : Ctx) : Prop := AtL (root (sizeL S.ss)) 0 S.ss q s c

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

theorem Hd.mono {φ : HFact} {q q' : ℕ} (h : q ≤ q') (hf : S.Hd φ q) : S.Hd φ q' :=
  HFact.Holds.mono (fun _ hx ↦ wAt_mono h hx) hf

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
theorem joinD_ite {t : ℕ} {x : V} {z n : List Stmt} {c : Ctx} (hat : S.At t (.ite x z n) c) {φ : HFact}
    (hz : endsRetR z = false → S.ArmF (t + 1) (t + 1 + sizeL z) → S.HM (t + 1 + sizeL z) →
      S.Hd φ (t + 1 + sizeL z))
    (hn : endsRetR n = false → S.ArmF (t + 1 + sizeL z) (t + 1 + sizeL z + sizeL n) →
      S.HM (t + 1 + sizeL z + sizeL n) → S.Hd φ (t + 1 + sizeL z + sizeL n)) :
    S.Runs t → Falls (walk1 S.σ (.ite x z n)) → S.HM (t + size (.ite x z n)) →
      S.Hd φ (t + size (.ite x z n)) := by
  intro hr hf hm
  have hsz : size (.ite x z n) = sizeL z + sizeL n + 1 := rfl
  have hf := falls_ite hf
  by_cases h0 : S.σ x = 0
  · have hfz := hf.1 h0
    exact Hd.mono (by omega)
      (hz (endsRetR_of_falls hfz) (armF_zero hat hr h0 hfz) (hm.mono (by omega)))
  · have hfn := hf.2 h0
    exact Hd.mono (by omega)
      (hn (endsRetR_of_falls hfn) (armF_nonzero hat hr h0 hfn) (hm.mono (by omega)))

/-- **A join after a `match` of nonempty arms**: a fact each falling arm has at its end, where it runs to its end. -/
theorem joinD_match {t : ℕ} {x : V} {arms : List (List Stmt)} {c : Ctx} (hat : S.At t (.match_ x arms) c)
    (hne : ∀ (i : ℕ) (b : List Stmt), arms[i]? = some b → 0 < sizeL b) {φ : HFact}
    (ha : ∀ (i : ℕ) (b : List Stmt), arms[i]? = some b → endsRetR b = false →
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
  exact Hd.mono (by omega)
    (ha i b hb (endsRetR_of_falls hfb) (armF_arm hat hr hb (hne i b hb) hrun hfb) (hm.mono (by omega)))

end Sem

end

end LeanVM.Guest.CoreMode.HLoc
