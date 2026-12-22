/-
  LeanVM.Compiler.Check.Complete.Fast.AtomF

  An atom's check on the fast state.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.CheckF
public import LeanVM.Compiler.Check.Complete.Fast.Rel
public import LeanVM.Compiler.Check.Complete.Fast.Slow

/-!
# `atomC` on the fast state

Every reader of the fast state is that of `checkC`, and `atomC` gives related states with the same placed statements.
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

variable {e : FEnv} {f : FSt} {s : CSt}

/-! ## The readers -/

theorem Rel.pair (h : Rel f s) (a b : V) (x y : Nat) : pair e f a b x y = CheckC.pair e.env s a b x y := by
  simp only [Fast.pair, CheckC.pair, band_eq, bor_eq, atCell_eq h]

theorem Rel.prodIs (h : Rel f s) (a b : V) (x y n : Nat) : prodIs e f a b x y n = CheckC.prodIs e.env s a b x y n := by
  simp only [Fast.prodIs, CheckC.prodIs, bor_eq, offs_eq h]

theorem Rel.ptr (h : Rel f s) (p : V) (o : Nat) : ptr e f p o = CheckC.ptr e.env s p o := by
  simp only [Fast.ptr, CheckC.ptr, ife_eq, known_eq h]; rfl

theorem Rel.sameCell (h : Rel f s) (a b : V) : sameCell e f a b = CheckC.sameCell e.env s a b := by
  simp only [Fast.sameCell, CheckC.sameCell, band_eq, known_eq h, atCell_eq h, cellV_eq]; rfl

theorem Rel.loadedAt (h : Rel f s) (d : V) (p o : Nat) : loadedAt e f d p o = CheckC.loadedAt e.env s d p o := by
  simp only [Fast.loadedAt, CheckC.loadedAt, h.R, cellV_eq]; rfl

theorem Rel.isAddr (h : Rel f s) (p : V) (b : Nat) : isAddr e f p b = CheckC.isAddr e.env s p b := by
  have hf : Fast.isFp e f = CheckC.isFp e.env s := funext (isFp_eq h)
  simp only [Fast.isAddr, CheckC.isAddr, band_eq, hf, mat_eq h]; rfl

theorem Rel.allKnown (h : Rel f s) : ∀ vs : List V, allKnown f vs = CheckC.allKnown s vs
  | [] => rfl
  | v :: vs => by simp only [Fast.allKnown, CheckC.allKnown, band_eq, known_eq h, h.allKnown vs]

theorem Rel.atCells (h : Rel f s) : ∀ (vs : List V) (cs : List Nat), atCells e f vs cs = CheckC.atCells e.env s vs cs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | v :: vs, c :: cs => by simp only [Fast.atCells, CheckC.atCells, band_eq, atCell_eq h, h.atCells vs cs]

/-! ## The steps -/

/-- Both states or the fast one's refusal. -/
def RS (a : Option FSt) (b : Option CSt) : Prop := ∀ f1, a = some f1 → ∃ s1, b = some s1 ∧ Rel f1 s1

/-- The same, with the placed statements left. -/
def RO (a : Option (FSt × List PStmt)) (b : Option (CSt × List PStmt)) : Prop :=
  ∀ f1 ps1, a = some (f1, ps1) → ∃ s1, b = some (s1, ps1) ∧ Rel f1 s1

theorem RO.none {b : Option (CSt × List PStmt)} : RO none b := fun _ _ h => nomatch h
theorem RO.some {ps : List PStmt} (h : Rel f s) : RO (some (f, ps)) (some (s, ps)) :=
  fun _ _ e => by cases e; exact ⟨s, rfl, h⟩
theorem RO.cond {c c1 : Bool} {a a1 : Option (FSt × List PStmt)} {b b1 : Option (CSt × List PStmt)} (hc : c = c1)
    (h : c1 = true → RO a b) (h1 : c1 = false → RO a1 b1) : RO (bif c then a else a1) (bif c1 then b else b1) := by
  subst hc; cases c
  · exact h1 rfl
  · exact h rfl

theorem Rel.defV (h : Rel f s) (v : V) : RS (defV e f v) (CheckC.defV e.env s v) := by
  unfold Fast.defV CheckC.defV
  simp only [ife_eq, band_eq, cellV_eq, canon_eq, fr_eq h]
  intro f1 h1
  split at h1
  · next c hc =>
    rw [Bool.cond_eq_ite] at h1
    split at h1
    · next hb => cases h1; exact ⟨_, by simp only [hc, hb, Bool.cond_true], (h.wr c).know v⟩
    · cases h1
  · cases h1

theorem Rel.needV (h : Rel f s) (v : V) : RS (needV e f v) (CheckC.needV e.env s v) := by
  unfold Fast.needV CheckC.needV
  rw [ife_eq, kc_eq h]
  cases (CheckC.kc e.env s v).isSome
  · exact h.defV v
  · intro f1 h1; cases h1; exact ⟨s, rfl, h⟩

theorem Rel.needVs : ∀ (vs : List V) {f : FSt} {s : CSt}, Rel f s → RS (needVs e vs f) (CheckC.needVs e.env vs s)
  | [], _, s, h => fun _ h1 => by cases h1; exact ⟨s, rfl, h⟩
  | v :: vs, f, s, h => by
    intro f1 h1
    rw [Fast.needVs] at h1
    split at h1
    · next f2 h2 =>
      obtain ⟨s2, e2, r2⟩ := h.needV v f2 h2
      obtain ⟨s1, e1, r1⟩ := Rel.needVs vs r2 f1 h1
      exact ⟨s1, by rw [CheckC.needVs, e2]; exact e1, r1⟩
    · cases h1

theorem Rel.byDef (h : Rel f s) (ps : List PStmt) (d : V) {p q : Nat → Def → Bool} {p1 q1 : Nat → LOp → Bool}
    (hp : p = q) (hq : p1 = q1) : RO (byDef e f ps d p p1) (CheckC.byDef e.env s ps d q q1) := by
  subst hp hq
  unfold Fast.byDef CheckC.byDef
  simp only [ife_eq, band_eq, cellV_eq, canon_eq, hitAt_eq h, known_eq h]
  cases CheckC.cellV e.env d
  · exact RO.none
  · refine RO.cond rfl (fun _ => RO.some (h.know d)) fun _ => RO.cond rfl (fun _ => ?_) fun _ => RO.none
    split
    · exact RO.cond rfl (fun _ => RO.some h) fun _ => RO.none
    · exact RO.none

theorem Rel.divA (h : Rel f s) (ps : List PStmt) (d a b : V) :
    RO (divA e f ps d a b) (CheckC.divA e.env s ps d a b) := by
  unfold Fast.divA CheckC.divA
  simp only [ife_eq, band_eq, bor_eq, cellV_eq, canon_eq, atCell_eq h, fr_eq h]
  cases CheckC.cellV e.env b with
  | none => exact RO.none
  | some B =>
  split
  · next hB =>
    cases hB
    exact RO.cond rfl (fun _ => RO.some ((h.wr _).know b)) fun _ => RO.none
  · exact RO.none

theorem Rel.ckAssertInK (h : Rel f s) (a b : V) (ps : List PStmt) :
    RO (ckAssertInK a b e f ps) (CheckC.ckAssertInK a b e.env s ps) := by
  unfold Fast.ckAssertInK CheckC.ckAssertInK
  simp only [ife_eq, band_eq, isConst_eq h, atCell_eq h]
  split
  · exact RO.cond rfl (fun _ => RO.some h) fun _ => RO.none
  · exact RO.none

theorem Rel.ckAssertNe (h : Rel f s) (x i p : V) (ps : List PStmt) :
    RO (ckAssertNe x i p e f ps) (CheckC.ckAssertNe x i p e.env s ps) := by
  unfold Fast.ckAssertNe CheckC.ckAssertNe
  simp only [ife_eq, band_eq, bor_eq, cellV_eq, canon_eq, known_eq h, hitAt_eq h, h.pair]
  cases CheckC.cellV e.env p with
  | none => exact RO.none
  | some C =>
    refine RO.cond rfl (fun _ => ?_) fun _ => RO.none
    split
    · exact RO.cond rfl (fun _ => RO.some (h.know p)) fun _ => RO.none
    · next hn =>
      split
      · next heq => cases heq; exact (hn _ _ _ _ _ _ rfl rfl).elim
      · next heq => cases heq; exact RO.cond rfl (fun _ => RO.some (h.know p)) fun _ => RO.none
      · exact fun _ _ _ => by simp_all
    · exact RO.none

theorem outRun_eq (K : Nat) : ∀ (vs : List V) (c M N : Nat), outRun e K vs c = some (M, N) →
    CheckC.outRun e.env (K >>> 64) vs c = some (M >>> 64, N >>> 64)
  | [], c, M, N, h => by
    rw [Fast.outRun, ife_eq, Bool.cond_eq_ite] at h
    split at h
    · next hb => cases h; rw [CheckC.outRun]; show (bif Nat.ble c e.size then _ else _) = _; rw [hb]; rfl
    · cases h
  | v :: vs, c, M, N, h => by
    rw [Fast.outRun] at h
    rw [CheckC.outRun, ← cellV_eq]
    split at h
    · next n hn =>
      rw [ife_eq, Bool.cond_eq_ite] at h
      split at h
      · next hb =>
        rw [band_eq, canon_eq] at hb
        split at h
        · next M1 N1 h1 =>
          rw [hn, outRun_eq K vs _ _ _ h1]
          simp only [hb, Bool.cond_true]
          rw [ife_eq, bit_eq] at h
          cases hk : (K >>> 64).testBit v.idx <;> rw [hk] at h <;> cases h
          · simp only [Bool.cond_false, sh_ins]
          · rfl
        · cases h
      · cases h
    · cases h

theorem Rel.ckKeccak (h : Rel f s) (is os : List V) (g : KeccakFlags) (ps : List PStmt) :
    RO (ckKeccak is os g e f ps) (CheckC.ckKeccak is os g e.env s ps) := by
  unfold Fast.ckKeccak CheckC.ckKeccak
  simp only [ife_eq, band_eq, h.atCells]
  split
  · refine RO.cond rfl (fun _ => ?_) fun _ => RO.none
    split
    · next M N hM =>
      rw [← h.K, outRun_eq _ _ _ _ _ hM]
      exact RO.cond (by rw [dj_eq, h.W]) (fun _ => RO.some (h.runs M N)) fun _ => RO.none
    · exact RO.none
  · exact RO.none

/-- Equal by cases on an instruction or a definition. -/
local macro "ops" : tactic => `(tactic| (funext _ o; cases o <;> first | rfl | (rename_i v; cases v <;> rfl)))

/-- **An atom.** -/
theorem Rel.atomC (h : Rel f s) (ps : List PStmt) (a : Atom) : RO (atomC e f ps a) (CheckC.atomC e.env s ps a) := by
  cases a with
  | const d c =>
    exact h.byDef ps d (by ops) (by simp only [band_eq]; ops)
  | add d a b =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, known_eq h, h.pair]
    exact RO.cond rfl (fun _ => h.byDef ps d (by ops) (by ops)) fun _ => RO.none
  | mul d a b =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, known_eq h, h.pair, h.prodIs, hitAt_eq h, canon_eq]
    refine RO.cond rfl (fun _ => RO.cond rfl (fun _ => ?_) fun _ => h.divA ps d a b) fun _ => h.divA ps d b a
    rw [show e.env.P = e.P.places from rfl]
    rcases e.P.places d with _ | _ | ⟨o, n⟩
    · exact h.byDef ps d (by ops) (by ops)
    · exact h.byDef ps d (by ops) (by ops)
    · exact RO.cond (congrArg (CheckC.canon d && CheckC.hitAt s o ·) (by funext x; cases x <;> rfl))
        (fun _ => RO.some (h.know d)) fun _ => RO.none
  | copy d a =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, bor_eq, known_eq h, atCell_eq h, isOne_eq h, canon_eq,
      cellV_eq]
    cases CheckC.cellV e.env d with
    | none => exact RO.none
    | some c =>
      exact RO.cond rfl (fun _ => RO.some (h.know d)) fun _ =>
        RO.cond rfl (fun _ => h.byDef ps d (by ops) (by ops)) fun _ => RO.none
  | assertEq a b =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, h.sameCell, isOne_eq h, h.pair]
    refine RO.cond rfl (fun _ => RO.some h) fun _ => ?_
    split
    · exact RO.cond rfl (fun _ => RO.some h) fun _ => RO.none
    · exact RO.none
  | load d p off =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, h.ptr, h.loadedAt, atCell_eq h, fr_eq h, canon_eq, cellV_eq]
    rcases CheckC.ptr e.env s p off with _ | ⟨A, o⟩
    · exact RO.none
    · refine RO.cond rfl (fun _ => RO.some (h.know d)) fun _ => ?_
      split
      · refine RO.cond rfl (fun _ => RO.cond rfl (fun _ => RO.some (h.ld _ _ _)) fun _ => ?_) fun _ => RO.none
        cases CheckC.cellV e.env d with
        | none => exact RO.none
        | some C => exact RO.cond rfl (fun _ => RO.some (((h.wr C).know d).ld _ _ _)) fun _ => RO.none
      · exact RO.none
  | rangeCheck x y t1 t2 k =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, atCell_eq h, cellV_eq]
    cases CheckC.cellV e.env y <;> cases CheckC.cellV e.env t1 <;> cases CheckC.cellV e.env t2 <;>
      try exact RO.none
    split
    · next hY hT hT2 =>
      cases hY; cases hT; cases hT2
      refine RO.cond rfl (fun _ => ?_) fun _ => RO.none
      intro f1 ps1 h1
      split at h1
      · next f2 h2 =>
        obtain ⟨s2, e2, r2⟩ := h.needV y f2 h2
        cases h1
        exact ⟨s2, by rw [e2], r2⟩
      · cases h1
    · exact RO.none
  | touch t p =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, atCell_eq h, cellV_eq]
    cases CheckC.cellV e.env t with
    | none => exact RO.none
    | some T =>
    split
    · next hT =>
      cases hT
      exact RO.cond rfl (fun _ => RO.some h) fun _ => RO.none
    · exact RO.none
  | hint g =>
    simp only [Fast.atomC, CheckC.atomC, ife_eq, h.allKnown]
    refine RO.cond rfl (fun _ => ?_) fun _ => RO.none
    intro f1 ps1 h1
    split at h1
    · next f2 h2 =>
      obtain ⟨s2, e2, r2⟩ := h.needVs _ f2 h2
      cases h1
      exact ⟨s2, by rw [e2], r2⟩
    · cases h1
  | frameAddr p run =>
    cases run with
    | nil => exact RO.none
    | cons r rs =>
      simp only [Fast.atomC, CheckC.atomC, ife_eq, band_eq, h.isAddr, canon_eq, cellV_eq]
      intro f1 ps1 h1
      split at h1
      · next b f2 hb h2 =>
        obtain ⟨s2, e2, r2⟩ := h.needVs _ f2 h2
        rw [hb, e2]
        exact RO.cond rfl (fun _ => RO.some (r2.know p)) (fun _ => RO.none) f1 ps1 h1
      · cases h1
  | assertInK a b => exact h.ckAssertInK a b ps
  | assertNe x i p => exact h.ckAssertNe x i p ps
  | keccak is os g => exact h.ckKeccak is os g ps

end
end LeanVM.Compiler.CheckC.Fast
