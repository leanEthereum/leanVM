/-
  LeanVM.Compiler.Check.Sound.Walk

  The check is sound: what a walk of the check means.
-/

module

public import LeanVM.Compiler.Check.Sound.Atoms
public import LeanVM.Compiler.Sound.Branches
public import LeanVM.Compiler.Check.Sound.Parts
import all LeanVM.Compiler.Check.Sound.Parts

/-!
# The check is sound: what a walk of the check means

`StepF f f' qs Q`: the instructions `qs` take the facts `f` to `f'` and give `Q`. `MeansF` is `BlockSem` with the facts
before and after.
-/

namespace LeanVM.Compiler.CheckS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler

@[expose] public section

variable {κ : ℕ} (Γ : Site κ) (fp : K) (G : VMap Loc) (ctx : Ctx) (C : CallRel)
  (U : FnId → List E → Prop) (slots : Array KVal) (B : ℕ)

def StepF (f f' : Facts) (qs : List PStmt) (Q : Prop) : Prop :=
  OpsOnly qs ∧ ∀ (pos : ℕ) (N : Prop) (kj : E → E → Prop) (kretP : Prop) (khalt : E → E → Prop),
    Ok Γ fp f → PStmt.SemList Γ fp qs pos N kj kretP khalt → Ok Γ fp f' ∧ Q ∧ N

def MeansF (f f' : Facts) (ps : List PStmt) (O : Prop → Prop) (S : Prop → (List E → Prop) → Prop) :
    Prop :=
  ∀ (pos : ℕ) (N : Prop) (kj : E → E → Prop) (kretP : Prop) (khalt : E → E → Prop)
    (g next : Prop) (kret : List E → Prop),
    Ok Γ fp f → pos + blockSize ps ≤ B → FillsIn slots (blockFills ctx.id ps pos) →
    PStmt.SemList Γ fp ps pos N kj kretP khalt → O g → (Ok Γ fp f' → N → g → next) →
    (ctx.isMain = true ∨ kretP → kret (retWords Γ fp ctx)) → S next kret

/-- The check of `ss` went from `ps` and `f` to a success of `k`, passing statements that mean `ss`. -/
def RunP (ss : List Stmt) (ps : List PStmt) (f : Facts) (k : Cont) : Prop :=
  ∃ ps' f', k ps' f' = true ∧ ∃ qs, ps = qs ++ ps' ∧
    MeansF Γ fp ctx slots B f f' qs (OB Γ fp G C U ss) (HB Γ fp G C ss)

variable {Γ fp G ctx C U slots B}

theorem StepF.nil {f : Facts} : StepF Γ fp f f [] True :=
  ⟨opsOnly_nil, fun _ _ _ _ _ h hs => ⟨h, trivial, hs⟩⟩

theorem opsOnly_app {a b : List PStmt} (ha : OpsOnly a) (hb : OpsOnly b) : OpsOnly (a ++ b) :=
  fun s hs => (List.mem_append.mp hs).elim (ha s) (hb s)

theorem StepF.trans {f f' f'' : Facts} {a b : List PStmt} {Q R : Prop} (h : StepF Γ fp f f' a Q)
    (h' : StepF Γ fp f' f'' b R) : StepF Γ fp f f'' (a ++ b) (Q ∧ R) := by
  refine ⟨opsOnly_app h.1 h'.1, fun pos N kj kretP khalt hf hs => ?_⟩
  rw [semList_append] at hs
  obtain ⟨h1, hQ, hs⟩ := h.2 _ _ _ _ _ hf hs
  obtain ⟨h2, hR, hs⟩ := h'.2 _ _ _ _ _ h1 hs
  exact ⟨h2, ⟨hQ, hR⟩, hs⟩

theorem StepF.imp {f f' : Facts} {a : List PStmt} {Q R : Prop} (h : StepF Γ fp f f' a Q)
    (hq : Q → R) : StepF Γ fp f f' a R :=
  ⟨h.1, fun _ _ _ _ _ hf hs => let ⟨a, b, c⟩ := h.2 _ _ _ _ _ hf hs; ⟨a, hq b, c⟩⟩

/-- Instructions, then statements that may use what they give. -/
theorem StepF.means {f f' f'' : Facts} {a b : List PStmt} {Q : Prop} {O : Prop → Prop}
    {S : Prop → (List E → Prop) → Prop} (h : StepF Γ fp f f' a Q)
    (h' : Q → MeansF Γ fp ctx slots B f' f'' b O S) : MeansF Γ fp ctx slots B f f'' (a ++ b) O S := by
  intro pos N kj kretP khalt g next kret hf hB hfill hsem hG hnext hret
  rw [semList_append] at hsem
  rw [blockFills_append] at hfill
  rw [blockSize_append] at hB
  obtain ⟨h1, hQ, hs⟩ := h.2 _ _ _ _ _ hf hsem
  exact h' hQ _ N kj kretP khalt g next kret h1 (by omega) hfill.right hs hG hnext hret

/-- A statement of the core, then the rest of its block. -/
theorem MeansF.cons {f f' f'' : Facts} {a b : List PStmt} {s : Stmt} {ss : List Stmt}
    (h : MeansF Γ fp ctx slots B f f' a (Obl C U Γ.L.read (valP Γ.L fp G) s)
      (StmtS C Γ.L.read (valP Γ.L fp G) s ss))
    (h' : MeansF Γ fp ctx slots B f' f'' b (OB Γ fp G C U ss) (HB Γ fp G C ss)) :
    MeansF Γ fp ctx slots B f f'' (a ++ b) (OB Γ fp G C U (s :: ss)) (HB Γ fp G C (s :: ss)) := by
  intro pos N kj kretP khalt g next kret hf hB hfill hsem hG hnext hret
  rw [semList_append] at hsem
  rw [blockFills_append] at hfill
  rw [blockSize_append] at hB
  refine h pos _ kj kretP khalt _ _ kret hf (by omega) hfill.left hsem hG
    (fun h1 hs hg => h' _ N kj kretP khalt g next kret h1 (by omega) hfill.right hs hg hnext hret)
    hret ?_
  rintro rfl hk
  exact hk

/-- Statements that teach nothing. -/
theorem MeansF.of_block {f : Facts} {ps : List PStmt} {O : Prop → Prop} {S : Prop → (List E → Prop) → Prop}
    (h : Ok Γ fp f → BlockSem Γ fp ctx slots B ps O S) : MeansF Γ fp ctx slots B f f ps O S :=
  fun pos N kj kretP khalt g next kret hf hB hfill hsem hG hnext hret =>
    h hf pos N kj kretP khalt g next kret hB hfill hsem hG (hnext hf) hret

/-! ## Instructions -/

section

variable {F : Places} (hP : ∀ v l, F v = some l → G[v]? = some l)
  (hpow : Γ.l.PowOk) (hfr : Γ.frame < 2 ^ 128)

include hpow hfr in
theorem opSem_plain {o : LOp} (h : plain o = true) {pos : ℕ} {N : Prop} {kj : E → E → Prop}
    (hs : OpSem Γ fp o pos N kj) : OpRel Γ fp o ∧ N := by
  cases o with
  | jump => cases h
  | _ => exact ⟨opRel_of_holds hpow hfr rfl hs.1, hs.2⟩

omit hP in
include hpow hfr in
theorem opSem_mi {f : Facts} {m : Mi} {o : LOp} (h : miOp F f m o = true) (hf : Ok Γ fp f)
    {pos : ℕ} {N : Prop} {kj : E → E → Prop} (hs : OpSem Γ fp o pos N kj) : OpRel Γ fp o ∧ N := by
  by_cases hp : plain o = true
  · exact opSem_plain hpow hfr hp hs
  · cases o with
    | jump z a b =>
      cases m <;> simp only [miOp, Bool.false_eq_true] at h
      rw [Bool.and_eq_true] at h
      have h0 : wd Γ.L fp z = 0 := (isConst_ok h.1 hf).trans word_zero
      obtain ⟨c, d, e, hc, hd, he, -, hdK, heK, hN, -⟩ := hs
      rw [wd_of_read hc] at h0
      refine ⟨fun _ => ?_, hN h0⟩
      rw [wd_of_read hd, wd_of_read he]
      exact ⟨hdK, heK⟩
    | _ => exact absurd rfl hp

/-! ## Exits -/

theorem isExit_ok {ex : Exit} {h : List LHint} {o : LOp} {ps : List PStmt}
    (hx : isExit ex h o ps = true) : ExitTail ex (.op h o :: ps) := by
  unfold isExit at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx
    · split at hx
      · simp only [Bool.and_eq_true, Nat.beq_eq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        rfl
      · cases hx
    · split at hx
      · simp only [Bool.and_eq_true, Nat.beq_eq] at hx
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
        exact ⟨_, rfl⟩
      · cases hx

/-- Instructions with no jump go on. -/
def Passes (Γ : Site κ) (fp : K) (qs : List PStmt) : Prop :=
  OpsOnly qs ∧ ∀ (pos : ℕ) (N : Prop) (kj : E → E → Prop) (kretP : Prop) (khalt : E → E → Prop),
    PStmt.SemList Γ fp qs pos N kj kretP khalt → N

theorem exitOk_ok {ex : Exit} : ∀ {ps : List PStmt}, exitOk ex ps = true →
    ∃ qs t, ps = qs ++ t ∧ Passes Γ fp qs ∧ ExitTail ex t
  | [], h => by
    unfold exitOk at h
    split at h
    · exact ⟨[], [], rfl, ⟨opsOnly_nil, fun _ _ _ _ _ h => h⟩, rfl⟩
    · cases h
  | s :: ps, h => by
    unfold exitOk at h
    split at h
    · next hh o =>
      rw [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hp, h⟩
      · exact ⟨[], _, rfl, ⟨opsOnly_nil, fun _ _ _ _ _ h => h⟩, isExit_ok h⟩
      · obtain ⟨qs, t, rfl, hq, ht⟩ := exitOk_ok h
        refine ⟨.op hh o :: qs, t, rfl, ⟨?_, fun pos N kj kretP khalt hs => ?_⟩, ht⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨_, _, rfl⟩
          · exact hq.1 _ hs
        · refine hq.2 (pos + stmtSize (.op hh o)) N kj kretP khalt ?_
          have hs' : OpSem Γ fp o pos _ kj := hs
          cases o with
          | jump => cases hp
          | _ => exact hs'.2
    · cases h

/-- A block of its own, from its check. -/
theorem RunP.block {ss : List Stmt} {ps : List PStmt} {f : Facts} {ex : Exit}
    (h : RunP Γ fp G ctx C U slots B ss ps f fun ps _ => exitOk ex ps) (hf : Ok Γ fp f) :
    ArmP Γ fp G ctx C U slots B ex ss ps := by
  obtain ⟨ps', f', hk, qs, rfl, hm⟩ := h
  obtain ⟨os, t, rfl, ho, ht⟩ := exitOk_ok (Γ := Γ) (fp := fp) hk
  refine ⟨qs ++ os, t, by rw [List.append_assoc], ht, ?_⟩
  intro pos N kj kretP khalt g next kret hB hfill hsem hG hnext hret
  rw [semList_append] at hsem
  rw [blockFills_append] at hfill
  rw [blockSize_append] at hB
  exact hm pos _ kj kretP khalt g next kret hf (by omega) hfill.left hsem hG
    (fun _ hN hg => hnext (ho.2 _ _ _ _ _ hN) hg) hret

end

end
end LeanVM.Compiler.CheckS
