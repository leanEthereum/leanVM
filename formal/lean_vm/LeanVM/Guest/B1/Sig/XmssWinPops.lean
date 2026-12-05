/-
  LeanVM.Guest.B1.Sig.XmssWinPops

  The pops of the leanXMSS path in `main_loop2` (`lx_levels`, `lean_ethereum.py`): the path's
  windows pop the `"lx_path"` entries of the siblings their arms hint, in level order.
-/

module

public import LeanVM.Guest.B1.Sig.BlockPops
public import LeanVM.Guest.B1.Sig.XmssSegWinSpec

/-!
# The path's pops

* `lxLevelT_pops`, `lxLevelsT_pops`, `lxArmT_pops`, `lxWindowT_pops`: each level of the arm a window's selector takes pops its sibling, from any valuation;
* `lxWindowsT_pops`: windows back to back pop each window's siblings when their arms hint them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory

@[expose] public section

variable {rd : Reader}

/-- The `"lx_path"` entries of the siblings `sibs`, in level order. -/
def lxPathPops (n : Nat) (sibs : Nat → E) : List Pop := (List.range n).map fun l => ("lx_path", [sibs l])

/-! ## A window -/

theorem lxLevelT_pops (σ : Val) (w k r : Nat) (cur : V) (outO : Option Nat) (b : Nat) :
    FallPops rd σ (lxLevelT w k r cur outO b).1 [("lx_path", [σ (.n (lxSibCell w r b))])] := by
  have h := fallPops_atoms (rd := rd) σ (lxLevelT_atoms w k r cur outO b)
  convert h using 1
  unfold lxLevelT lxSibCell
  by_cases hw : w + 1 = 4
  · simp [hw, atomsPops, hintW, cst, k64, kecS, Atom.pops, Hint.pops, Dest.words]
  · by_cases hr : r + 1 = 8
    · simp [hw, hr, atomsPops, hintW, cst, addS, k64, kecS, Atom.pops, Hint.pops, Dest.words]
    · simp [hw, hr, atomsPops, hintW, cst, addS, mulS, k64, kecS, Atom.pops, Hint.pops, Dest.words]

theorem lxLevelsT_pops (σ : Val) {w k : Nat} {outO : Option Nat} {b0 : Nat} :
    ∀ m r (cur : V) b, r + m = 8 → b = b0 + lxStride w * r →
      FallPops rd σ (lxLevelsT w k outO m r cur b).1 ((List.range m).map fun j => ("lx_path", [lxSibF σ w b0 (r + j)]))
  | 0, _, _, _, _, _ => FallPops.nil
  | m + 1, r, cur, b, hrm, hb => by
      simp only [lxLevelsT]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← List.singleton_append]
      refine FallPops.append ?_ ?_
      · have := lxLevelT_pops (rd := rd) σ w k r cur outO b
        rwa [lxSibF, Nat.add_zero, ← hb]
      · by_cases hm : m = 0
        · subst hm
          exact FallPops.nil
        · have ih := lxLevelsT_pops σ (k := k) (outO := outO) m (r + 1) (lxLevelT w k r cur outO b).2.2 (lxLevelT w k r cur outO b).2.1
            (by omega) (by rw [lxLevelT_next (by omega), hb]; ring)
          convert ih using 2
          funext j
          show (("lx_path", [lxSibF σ w b0 (r + (j + 1))]) : Pop) = ("lx_path", [lxSibF σ w b0 (r + 1 + j)])
          rw [show r + (j + 1) = r + 1 + j by omega]

theorem lxArmT_pops (σ : Val) (w k : Nat) (cur : V) (outO : Option Nat) (b : Nat) :
    FallPops rd σ (lxArmT w k cur outO b).1 (lxPathPops 8 (lxSibF σ w b)) := by
  have hl := lxLevelsT_pops (rd := rd) σ (w := w) (k := k) (outO := outO) (b0 := b) 8 0 cur b rfl (by simp)
  simp only [Nat.zero_add] at hl
  rw [lxPathPops, ← List.append_nil ((List.range 8).map _)]
  unfold lxArmT
  split_ifs
  · exact hl.append (FallPops.atom _)
  · exact hl.append (FallPops.atom _)
  · exact hl.append ((FallPops.atom _).append ((FallPops.atom _).append (FallPops.atom _)))

/-- **A window pops the siblings of the arm its selector takes**, in level order. -/
theorem lxWindowT_pops {σ : Val} {w k : Nat} (hk : k < 256) (hx : σ (sWin w) = ofK (addressOfIndex k)) (cur : V)
    (b : Nat) : FallPops rd σ (lxWindowT w cur b).1 (lxPathPops 8 (lxSibF σ w (lxArmB w 0 k (b + 5)))) := by
  dsimp only [lxWindowT]
  rw [← List.nil_append (lxPathPops 8 _)]
  have hr : FallPops rd σ (rangeS (sWin w) bound255 b) [] := by
    have h := fallPops_atoms (rd := rd) σ (ss := rangeS (sWin w) bound255 b) (by simp [rangeS, cst, atomsOnly])
    simpa [atomsPops, rangeS, cst, Atom.pops] using h
  refine FallPops.append hr ?_
  rw [← List.nil_append (lxPathPops 8 _)]
  refine FallPops.cons_atom (a := .const (.n (b + 4)) closeLane) ?_
  have hlen : k < (lxArmsT w cur (lxOut0 w (b + 5)) 256 0 (b + 5)).1.length := by rw [lxArmsT_length]; exact hk
  refine FallPops.match_ hlen (by omega) hx ?_
  rw [lxArmsT_getElem]
  simpa using lxArmT_pops (rd := rd) σ w k cur _ (lxArmB w 0 k (b + 5))

/-- **Windows `w ..< w + m` pop their siblings**: `sibs (w + j)` of window `w + j` when the arm its
selector takes hints them. -/
theorem lxWindowsT_pops {σ : Val} {L : Nat}
    (hwin : ∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w))) (sibs : Nat → Nat → E) :
    ∀ (m w : Nat) (cur : V) (b : Nat), w + m ≤ 4 →
      (∀ j < m, ∀ r < 8, lxSibOf σ (w + j) (lxWin L (w + j)) (lxWinIn j w cur b).1 r = sibs (w + j) r) →
      FallPops rd σ (lxWindowsT m w cur b).1 ((List.range m).flatMap fun j => lxPathPops 8 (sibs (w + j)))
  | 0, _, _, _, _, _ => FallPops.nil
  | m + 1, w, cur, b, hwm, h => by
      have e : (List.range (m + 1)).flatMap (fun j => lxPathPops 8 (sibs (w + j))) =
          lxPathPops 8 (sibs w) ++ (List.range m).flatMap fun j => lxPathPops 8 (sibs (w + 1 + j)) := by
        rw [List.range_succ_eq_map (n := m), List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        refine congrArg (_ ++ ·) (List.flatMap_congr fun j _ => ?_)
        simp only [Nat.succ_eq_add_one, show w + (j + 1) = w + 1 + j by omega]
      have p := lxWindowT_pops (rd := rd) (lxWin_lt L w) (hwin w (by omega)) cur b
      have q : lxPathPops 8 (lxSibF σ w (lxArmB w 0 (lxWin L w) (b + 5))) = lxPathPops 8 (sibs w) :=
        List.map_congr_left fun r hr => by
          rw [show lxSibF σ w (lxArmB w 0 (lxWin L w) (b + 5)) r = sibs w r from
            h 0 (by omega) r (List.mem_range.mp hr)]
      have ih := lxWindowsT_pops hwin sibs m (w + 1) (.n (lxWindowT w cur b).2.2) (lxWindowT w cur b).2.1
        (by omega) (fun j hj r hr => by
          have := h (j + 1) (by omega) r hr
          rwa [show w + (j + 1) = w + 1 + j by omega] at this)
      simp only [lxWindowsT]
      rw [e, ← q]
      exact p.append ih

end
end LeanVM.Guest.B1.Sig
