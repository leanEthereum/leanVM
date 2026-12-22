module

public import NativeRustcVmX64.Field.ScaledFill.Exec
public import NativeRustcVm.Field.Scaled

/-!
# `Scaled::fill`'s model, as the proof walks it (x86-64)

`limbAcc p k`: a limb's first `k` tables and the next window's power (`Scaled.limb` is its first
component at `k = 11`, `limb_eq`; one more table, `limbAcc_succ`). `window_forms`: the limbs of the
entries and next power of `Scaled.window q` have the forms `windowF` computes from a form of the
limb of `q` (`Lin.Sound`), for either limb (`LimbProj`).
-/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Field
  NativeRustcVmX64.Field.Lin NativeRustcVmX64.Field.LinS

@[expose] public section

/-- A limb's first `k` tables, and the power of the next window. -/
def limbAcc (p : EW) (k : Nat) : Array (Array EW) × EW :=
  (List.range k).foldl (fun (acc : Array (Array EW) × EW) _ ↦
    let (table, power) := Scaled.window acc.2
    (acc.1.push table, power)) (#[], p)

/-- A limb's projection: `xor`-additive, `times_x` limb by limb, `0` at `0`. -/
structure LimbProj (pr : EW → UInt64) : Prop where
  add : ∀ a b, pr (a + b) = pr a ^^^ pr b
  tx : ∀ a, pr a.timesX = mulX (pr a)
  zero : pr 0 = 0

end

public section

theorem limb_eq (p : EW) : Scaled.limb p = (limbAcc p 11).1 := rfl

theorem limbAcc_succ (p : EW) (k : Nat) :
    limbAcc p (k + 1) = ((limbAcc p k).1.push (Scaled.window (limbAcc p k).2).1,
      (Scaled.window (limbAcc p k).2).2) := by
  unfold limbAcc
  rw [List.range_succ, List.foldl_append]
  rfl

theorem size_limbAcc (p : EW) (k : Nat) : (limbAcc p k).1.size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [limbAcc_succ, Array.size_push, ih]

theorem limbProj_c0 : LimbProj EW.c0 := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩
theorem limbProj_c1 : LimbProj EW.c1 := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩
theorem limbProj_c2 : LimbProj EW.c2 := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

theorem mulX_toBitVec (u : UInt64) : (mulX u).toBitVec = NativeRustcVm.Field.timesX u.toBitVec := by
  simp only [NativeRustcVm.Field.timesX, mulX, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  rfl

variable [Kraken.Labels] {env : Env}

/-- **The forms of a window**: its entries' and next power's limbs, from the power's. -/
theorem window_forms {pr : EW → UInt64} (hpr : LimbProj pr) {q : EW} {f : Form}
    (hq : Sound env [] (pr q).toBitVec f) :
    List.Forall₂ (fun e F ↦ Sound env [] (pr e).toBitVec F) (Scaled.window q).1.toList
      (windowF f).1 ∧ Sound env [] (pr (Scaled.window q).2).toBitVec (windowF f).2 := by
  let R : Array EW × EW → List Form × Form → Prop := fun acc accF ↦
    List.Forall₂ (fun e F ↦ Sound env [] (pr e).toBitVec F) acc.1.toList accF.1 ∧
      Sound env [] (pr acc.2).toBitVec accF.2
  have step : ∀ (l : List Nat) acc accF, R acc accF →
      R (l.foldl (fun (acc : Array EW × EW) _ ↦ (acc.1 ++ acc.1.map (· + acc.2), acc.2.timesX)) acc)
        (l.foldl (fun acc _ ↦ (acc.1 ++ acc.1.map (xorF · acc.2), timesXF acc.2)) accF) := by
    intro l
    induction l with
    | nil => intro acc accF h; exact h
    | cons _ l ih =>
      intro acc accF ⟨h1, h2⟩
      refine ih _ _ ⟨?_, ?_⟩
      · simp only [Array.toList_append, Array.toList_map]
        refine List.rel_append h1 ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine h1.imp fun e F h ↦ ?_
        rw [hpr.add, UInt64.toBitVec_xor]
        exact h.xor h2
      · show Sound env [] (pr acc.2.timesX).toBitVec (timesXF accF.2)
        rw [hpr.tx, mulX_toBitVec]
        exact sound_timesX h2
  refine step _ (#[0], q) ([litF 0], f) ⟨List.Forall₂.cons ?_ List.Forall₂.nil, hq⟩
  rw [hpr.zero]
  exact sound_lit 0

end

end NativeRustcVmX64.Field.ScaledFill
