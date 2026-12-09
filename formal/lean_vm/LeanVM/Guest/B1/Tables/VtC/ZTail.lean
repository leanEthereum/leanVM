/-
  LeanVM.Guest.B1.Tables.VtC.ZTail

  `verify_tables`' statements `nxt[0]@51 ..< ret`, completely: the public input's binding and the
  return.
-/

module

import LeanVM.Guest.B1.Tables.VtC.ZSetup
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.VtC.ZBase
public import LeanVM.Guest.B1.Tables.VtC.Hon
import LeanVM.Guest.B1.Tables.Vt.Pi
import LeanVM.Guest.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The public input's binding, completely

`vtZt_complete`: on a free reader whose pool holds the two binding claims at `223`, `224` (the
public words' limbs at the challenge `rm`, the oracle's word of the last squeeze), the statements
hold; the function returns the token after `rm`, the cursor `219` words past the rounds', `g^n`,
the bytecode value, `rm` and the rounds' cursor.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The tail's statements evaluation alone does not settle. -/
noncomputable def zTRest : List Stmt := [
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@58"), .n (val% «verify_tables» "rate[1]@58"), .n (val% «verify_tables» "rate[2]@58"), .n (val% «verify_tables» "rate[3]@58"), .n (val% «verify_tables» "rate[4]@57"), .n (val% «verify_tables» "rate[5]@57"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "nxt[2]@57")) [.n (val% «verify_tables» "nxt[0]@58"), .n (val% «verify_tables» "nxt[1]@58"), .n (val% «verify_tables» "nxt[2]@58")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true })),
    .atom (.assertInK (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "hi@1"))),
    .atom (.assertInK (.n (val% «verify_tables» "lo[0]@2")) (.n (val% «verify_tables» "hi@2"))),
    .atom (.load (.n (val% «verify_tables» "s82#2")) (.n (val% «verify_tables» "claim_pool")) 223),
    .atom (.load (.n (val% «verify_tables» "s84#2")) (.n (val% «verify_tables» "claim_pool")) 224)]

theorem zTail_rest : stmtsEqb (((vtAt (pos% «verify_tables» "nxt[0]@58")).take 27).filter (fun s ↦ !autoB s)) zTRest = true := by
  decide +kernel

/-- What the tail gives: `rm` (the oracle's word), the returned token, cursor, `g^n`, bytecode
value, `rm` and the rounds' cursor. -/
def ZtOut (σ : Val) (w : ℕ → E) : Prop :=
  σ (.n (val% «verify_tables» "nxt[0]@58")) = w (val% «verify_tables» "nxt[0]@58") ∧ σ (.n (val% «verify_tables» "s86#0")) = w (val% «verify_tables» "nxt[2]@58") ∧
    σ (.n (val% «verify_tables» "s86#0[1]")) = σ (.n (val% «verify_tables» "cursor@5")) * gen ^ 219 ∧ σ (.n (val% «verify_tables» "s86#0[2]")) = σ (.n (val% «verify_tables» "g_zc_n")) ∧
    σ (.n (val% «verify_tables» "s86#0[3]")) = σ (.n (val% «verify_tables» "x@8")) ∧ σ (.n (val% «verify_tables» "s86#0[4]")) = w (val% «verify_tables» "nxt[0]@58") ∧ σ (.n (val% «verify_tables» "s86#0[5]")) = σ (.n (val% «verify_tables» "cursor@5"))

/-- **Statements `nxt[0]@51 ..< ret`, completely**, on a free reader. -/
theorem vtZt_complete {rd : Reader} (hf : rd.free = true) {w : ℕ → E} {args : List E}
    (hl : args.length = 18)
    (hp0 : LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "claim_pool"))) 223 (multilinearEval
      [ofK ((vtσ rd w args (.n (val% «verify_tables» "pi_0"))).limb 0), ofK ((vtσ rd w args (.n (val% «verify_tables» "pi_1"))).limb 0)] [w (val% «verify_tables» "nxt[0]@58")]))
    (hp1 : LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "claim_pool"))) 224 (multilinearEval
      [ofK ((vtσ rd w args (.n (val% «verify_tables» "pi_0"))).limb 1), ofK ((vtσ rd w args (.n (val% «verify_tables» "pi_1"))).limb 1)] [w (val% «verify_tables» "nxt[0]@58")])) :
    (∀ s ∈ (vtPre.drop (pos% «verify_tables» "nxt[0]@58")).take 27,
      VSH (coreProgram.Rel rd) rd (vtσ rd w args) s) ∧ ZtOut (vtσ rd w args) w := by
  have g : GoodL rd w (vtσ rd w args) zTail := vt_goodL hl _ zTail zTail_at
  simp only [zTail, GoodL, GoodS, Good, fixNe, List.forall_mem_cons, Nat.reduceLT, and_true,
    ↓reduceIte] at g
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26⟩ := g
  set σ := vtσ rd w args with hσ
  have vrm : σ (.n (val% «verify_tables» "nxt[0]@58")) = w (val% «verify_tables» "nxt[0]@58") := g0.2.2.1
  have vtk : σ (.n (val% «verify_tables» "nxt[2]@58")) = w (val% «verify_tables» "nxt[2]@58") := g0.2.2.2.2.1
  -- the public words' limbs
  have l1 : σ (.n (val% «verify_tables» "lo[0]@1")) = ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0) := by
    have := g1 0 (by simp); simpa [limbAt] using this
  have l2 : σ (.n (val% «verify_tables» "lo[0]@2")) = ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0) := by
    have := g6 0 (by simp); simpa [limbAt] using this
  have h1 : σ (.n (val% «verify_tables» "hi@1")) = ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1) := by
    rw [g4, g2, g3, word_y_inv, l1]; exact split_hi _
  have h2 : σ (.n (val% «verify_tables» "hi@2")) = ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1) := by
    rw [g9, g7, g8, word_y_inv, l2]; exact split_hi _
  have i5 : (Atom.assertInK (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "hi@1"))).Holds rd σ := by
    rw [Atom.Holds, l1, h1]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have i10 : (Atom.assertInK (.n (val% «verify_tables» "lo[0]@2")) (.n (val% «verify_tables» "hi@2"))).Holds rd σ := by
    rw [Atom.Holds, l2, h2]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have s14 : (Atom.load (.n (val% «verify_tables» "s82#2")) (.n (val% «verify_tables» "claim_pool")) 223).Holds rd σ := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [w (val% «verify_tables» "nxt[0]@58")] =
        σ (.n (val% «verify_tables» "s82#2")) := by
      rw [g13, g12, g11, l1, l2, vrm]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp0
  have s18 : (Atom.load (.n (val% «verify_tables» "s84#2")) (.n (val% «verify_tables» "claim_pool")) 224).Holds rd σ := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [w (val% «verify_tables» "nxt[0]@58")] =
        σ (.n (val% «verify_tables» "s84#2")) := by
      rw [g17, g16, g15, h1, h2, vrm]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp1
  have hrest : ∀ s ∈ zTRest, s ∈ vtPre → VSH (coreProgram.Rel rd) rd σ s := by
    intro s hs _
    simp only [zTRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain rfl | rfl | rfl | rfl | rfl := hs
    · exact ⟨g0.1, g0.2.1, Or.inl hf⟩
    · exact i5
    · exact i10
    · exact s14
    · exact s18
  refine ⟨vt_blockR hl _ 27 zTRest zTail_rest hrest, vrm, by rw [g19, vtk], by rw [g22, g21, g20, vtW219],
    g23, g24, by rw [g25, vrm], g26⟩

end
end LeanVM.Guest.B1.Tables
