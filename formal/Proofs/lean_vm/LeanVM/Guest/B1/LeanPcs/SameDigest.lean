/-
  LeanVM.Guest.B1.LeanPcs.SameDigest

  `lean_pcs_same_digest`: a node's cells and a sibling's cells are one digest.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathTies
public import LeanVM.Guest.B1.Common.Family
public import LeanVM.Guest.B1.Opening.QueriesT
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.FieldBits

/-!
# `lean_pcs_same_digest`

`lean_pcs_same_digest(n0, n1, n2, s0, s1, s2)` (`LeanVM/Guest/Program/`) splits the sibling's first two
cells into their limbs (`split_limbs`: the low limb hinted, the high one `(s + lo)·Y⁻¹`, both in
`K`) and asserts that they weigh back to the node's cells: `n0 = y·a0`, `n1 = a1 + y·a2`,
`n2 = a3 + y·s2`.

* `leanPcsSameDigestT`: its body, checked by the kernel (`leanPcsSameDigest_found`);
* **`lean_pcs_same_digest_holds`**: its core IR gives `MeaningLeanPcsSameDigest`;
* **`lean_pcs_same_digest_complete`**: its core IR returns on a node's cells and the even cells of the
  same digest.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-- `lean_pcs_same_digest`'s parameters: the node's three cells, then the sibling's. -/
def sdParams : List V := [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5]

/-- **`lean_pcs_same_digest`'s body**: the sibling's first cell split at the values `6` and `9`, its
second at `10` and `13`, and the three cells weighed against the node's. -/
def leanPcsSameDigestT : List Stmt :=
  [.atom (.hint (.limbs (.n 3) [.n 6])), .atom (.add (.n 7) (.n 3) (.n 6)),
    .atom (.const (.n 8) yInvW), .atom (.mul (.n 9) (.n 7) (.n 8)),
    .atom (.assertInK (.n 6) (.n 9)),
    .atom (.hint (.limbs (.n 4) [.n 10])), .atom (.add (.n 11) (.n 4) (.n 10)),
    .atom (.const (.n 12) yInvW), .atom (.mul (.n 13) (.n 11) (.n 12)),
    .atom (.assertInK (.n 10) (.n 13)),
    .atom (.const (.n 14) (word 0 1)), .atom (.mul (.n 15) (.n 14) (.n 6)),
    .atom (.assertEq (.n 0) (.n 15)),
    .atom (.const (.n 16) (word 0 1)), .atom (.mul (.n 17) (.n 16) (.n 10)),
    .atom (.add (.n 18) (.n 9) (.n 17)), .atom (.assertEq (.n 1) (.n 18)),
    .atom (.const (.n 19) (word 0 1)), .atom (.mul (.n 20) (.n 19) (.n 5)),
    .atom (.add (.n 21) (.n 13) (.n 20)), .atom (.assertEq (.n 2) (.n 21)),
    .ret []]

/-- **`lean_pcs_same_digest` is the template**, by the kernel. -/
theorem leanPcsSameDigest_found :
    coreRunB [idx% «lean_pcs_same_digest»] (fun _ ↦ fn_idx% «lean_pcs_same_digest»)
      (shapeB sdParams fun _ ↦ leanPcsSameDigestT) = true := by
  decide +kernel

private theorem yInvW_eq : yInvW = y⁻¹ := by rw [y_inv]; rfl

/-- A cell `(a, b, 0)` split: its low limb, and its high limb in `K`. -/
private theorem split_cell {x lo hi : E} {a b : K} (hx : x = E.ofLimbs a b 0)
    (hk : IsInK lo ∧ IsInK hi) (hhi : hi = (x + lo) * y⁻¹) : lo = ofK a ∧ hi = ofK b := by
  obtain ⟨h2, hlo⟩ := (split_iff x lo).mp ⟨hk.1, hhi ▸ hk.2⟩
  refine ⟨by rw [hlo, hx, ofLimbs_limb0], ?_⟩
  rw [hhi, hlo, split_hi h2, hx, ofLimbs_limb1]

/-- `y · a` for `a` in `K` is the cell `(0, a, 0)`. -/
private theorem y_mul_ofK' (a : K) : y * ofK a = E.ofLimbs 0 a 0 := by
  rw [mul_comm, ofK_eq_ofLimbs, ofLimbs_mul_y, add_zero]

private theorem ofLane_inj {a b : UInt64} (h : K.ofLane a = K.ofLane b) : a = b :=
  congrArg K.lane h

/-- **`lean_pcs_same_digest`'s core IR is its meaning**: a node's cells and a sibling's cells that pass
it are one digest. -/
theorem lean_pcs_same_digest_holds {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «lean_pcs_same_digest» args rets) :
    MeaningLeanPcsSameDigest args rets := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape leanPcsSameDigest_found (i := 0) (by decide)
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact hn.elim
  | succ n =>
    obtain ⟨fn, hfn, σ, hargs, hbody⟩ := hn
    rw [hf] at hfn
    obtain rfl := Option.some.inj hfn
    rw [hp] at hargs
    rw [hb] at hbody
    subst hargs
    show MeaningLeanPcsSameDigest [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] rets
    simp only [leanPcsSameDigestT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil] at hbody
    obtain ⟨-, a7, c8, m9, k6, -, a11, c12, m13, k10, c14, m15, e0, c16, m17, a18, e1, c19, m20,
      a21, e2, hret⟩ := hbody
    refine ⟨hret.symm, fun d d' hn hs ↦ ?_⟩
    simp only [digestOdd, digestEven, List.cons.injEq, and_true] at hn hs
    obtain ⟨n0, n1, n2⟩ := hn
    obtain ⟨s0, s1, s2⟩ := hs
    obtain ⟨l6, h9⟩ := split_cell s0 k6 (by rw [m9, a7, c8, yInvW_eq])
    obtain ⟨l10, h13⟩ := split_cell s1 k10 (by rw [m13, a11, c12, yInvW_eq])
    have q0 := e_add_eq_zero_iff.mp e0
    have q1 := e_add_eq_zero_iff.mp e1
    have q2 := e_add_eq_zero_iff.mp e2
    rw [m15, c14, word_y, l6, y_mul_ofK', n0, ofLimbs_inj] at q0
    rw [a18, m17, c16, word_y, h9, l10, y_mul_ofK', ofK_eq_ofLimbs, add_limbs, n1,
      ofLimbs_inj] at q1
    rw [a21, m20, c19, word_y, h13, s2, mul_comm, ofLimbs_mul_y, ofK_eq_ofLimbs, add_limbs, n2,
      ofLimbs_inj] at q2
    simp only [add_zero, zero_add] at q1 q2
    refine Vector.ext fun i hi ↦ ?_
    rcases i with _ | _ | _ | _ | _ | i
    · exact ofLane_inj q0.2.1
    · exact ofLane_inj q1.1
    · exact ofLane_inj q1.2.1
    · exact ofLane_inj q2.1
    · exact ofLane_inj q2.2.1
    · omega

/-- **`lean_pcs_same_digest` holds of a digest's cells**: on a node's cells (`digestOdd`) and the even
cells of the same digest, its core IR returns. -/
theorem lean_pcs_same_digest_complete (rd : Reader) (d : Digest320) :
    coreProgram.Rel rd fn_idx% «lean_pcs_same_digest» (digestOdd d ++ digestEven d) [] := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape leanPcsSameDigest_found (i := 0) (by decide)
  rw [rel_iff_fnSem hf]
  unfold Fn.Sem
  rw [hp, hb]
  have h1 : (E.ofLimbs (K.ofLane d[0]) (K.ofLane d[1]) 0 + ofK (K.ofLane d[0])) * y⁻¹ =
      ofK (K.ofLane d[1]) := by
    have := split_hi (x := E.ofLimbs (K.ofLane d[0]) (K.ofLane d[1]) 0) rfl
    rwa [ofLimbs_limb0, ofLimbs_limb1] at this
  have h3 : (E.ofLimbs (K.ofLane d[2]) (K.ofLane d[3]) 0 + ofK (K.ofLane d[2])) * y⁻¹ =
      ofK (K.ofLane d[3]) := by
    have := split_hi (x := E.ofLimbs (K.ofLane d[2]) (K.ofLane d[3]) 0) rfl
    rwa [ofLimbs_limb0, ofLimbs_limb1] at this
  refine ⟨Val.ofArgs (digestOdd d ++ digestEven d ++
    [ofK (K.ofLane d[0]), E.ofLimbs (K.ofLane d[0]) (K.ofLane d[1]) 0 + ofK (K.ofLane d[0]), yInvW,
      ofK (K.ofLane d[1]),
      ofK (K.ofLane d[2]), E.ofLimbs (K.ofLane d[2]) (K.ofLane d[3]) 0 + ofK (K.ofLane d[2]), yInvW,
      ofK (K.ofLane d[3]),
      word 0 1, y * ofK (K.ofLane d[0]),
      word 0 1, y * ofK (K.ofLane d[2]), ofK (K.ofLane d[1]) + y * ofK (K.ofLane d[2]),
      word 0 1, y * E.ofLimbs (K.ofLane d[4]) 0 0,
      ofK (K.ofLane d[3]) + y * E.ofLimbs (K.ofLane d[4]) 0 0]), rfl, ?_⟩
  simp only [leanPcsSameDigestT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, ofArgs_n, digestOdd,
    digestEven, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    List.map_nil, true_and, and_true]
  refine ⟨yInvW_eq ▸ h1.symm, ⟨ofK_isInK _, ofK_isInK _⟩, yInvW_eq ▸ h3.symm,
    ⟨ofK_isInK _, ofK_isInK _⟩, by rw [word_y], ?_, by rw [word_y], ?_, by rw [word_y], ?_⟩
  · rw [e_add_eq_zero_iff, y_mul_ofK']
  · rw [e_add_eq_zero_iff, y_mul_ofK', ofK_eq_ofLimbs, add_limbs]
    simp
  · rw [e_add_eq_zero_iff, mul_comm, ofLimbs_mul_y, ofK_eq_ofLimbs, add_limbs]
    simp

end

end LeanVM.Guest.B1.LeanPcs
