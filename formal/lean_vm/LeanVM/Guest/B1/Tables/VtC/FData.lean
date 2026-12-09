/-
  LeanVM.Guest.B1.Tables.VtC.FData

  The statements of the window `x@9 ..< air_acc@6+1` that evaluation alone does not settle, by kind:
  each evaluation's read and limb check, the permutations, and each table's weight division and
  two weight reads; the kernel checks that they and the reads of `fp_w` cover the window, so the
  honest valuation satisfies the window `VtF` (`vtF_of_vsh`). The data `vtAirD` and `vtFTags` are `VtC/FDataD.lean`'s (`scripts/b1c-vt/genfdata.py`).
-/

module

public import LeanVM.Guest.B1.Tables.Vt.EvalsT
public import LeanVM.Guest.B1.Tables.VtC.FDataD
public import LeanVM.Guest.B1.Tables.Vt.SelFw
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.CoreData

/-!
# The window `x@9 ..< air_acc@6+1`

`VtF rd σ` (`Vt/Base.lean`): every block of statements read inside the window holds. The forms,
the evaluations and the air terms are stated of it, so they hold of the honest valuation, which
satisfies it (`vtF_of_vsh`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

section
variable {rd : Reader} {σ : Val}

theorem mem_take_drop_mono {α : Type} {l : List α} {a b n m : ℕ} (h1 : a ≤ n)
    (h2 : n + m ≤ a + b) {x : α} (hx : x ∈ (l.drop n).take m) : x ∈ (l.drop a).take b := by
  have e : l.drop n = (l.drop a).drop (n - a) := by rw [List.drop_drop]; congr 1; omega
  have e2 : ((l.drop a).drop (n - a)).take m = ((l.drop a).take (n - a + m)).drop (n - a) := by
    rw [List.drop_take]; congr 1; omega
  rw [e, e2] at hx
  exact List.take_subset_take_left _ (by omega) (List.mem_of_mem_drop hx)

/-- **The honest window**: statements `x@9 ..< air_acc@6+1` each holding make `VtF`. -/
theorem vtF_of_vsh
    (hA : ∀ s ∈ (vtPre.drop vtFLo).take (vtFHi - vtFLo), VSH (coreProgram.Rel rd) rd σ s) :
    VtF rd σ := by
  intro n blk heq h1 h2
  have e := stmtsEqb_sound heq
  have hm : ∀ s ∈ blk, s ∈ (vtPre.drop vtFLo).take (vtFHi - vtFLo) := fun s hs ↦
    mem_take_drop_mono h1 (by omega) (e ▸ hs)
  have hok : blk.all iteOk = true := by
    rw [List.all_eq_true]
    intro s hs
    exact List.all_eq_true.mp vt_iteOk s (vt_mem_slice heq hs)
  exact ⟨fun _ ↦ True, holdsList_of_vsh blk hok (fun s hs ↦ hA s (hm s hs)) trivial⟩

end

end
end LeanVM.Guest.B1.Tables

/-!
# The window's statements, by kind

`vtAirD[t]`: table `t`'s weight block (position, value `x`): `g^n = x·g^τ` (a division, `g^τ` the
`kappa_base` word `kb[2 + t]`), `cprod` read at `zc_cprod·x`, `peq` read at
`zc_peq·g^τ` (`vtAirT`). `vtEvRest k`: evaluation `k`'s read at the cursor.
`vtF_cover`: the window's statements not settled by evaluation (`autoB`) nor reads of `fp_w`
(`rdFpw`) are, in order, those of `vtFTags` (evaluations, permutations, weight blocks; generated
by `scripts/b1c-vt/genfdata.py`). `noStoreB p`: no store goes through the pointer `.n p`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Table `t`'s `g^τ`: its `kappa_base` word `kb[2 + t]`. -/
def vtTauV (t : ℕ) : ℕ := val% «verify_tables» "kb[2]" + t

/-- Table `t`'s weight block's first value. -/
def vtAirX (t : ℕ) : ℕ := (vtAirD.getD t (0, 0)).2

/-- Table `t`'s weight block. -/
def vtAirT (t : ℕ) : List Stmt :=
  [.atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (vtAirX t)) (.n (vtTauV t))),
    .atom (.mul (.n (vtAirX t + 1)) (.n (val% «verify_tables» "zc_cprod")) (.n (vtAirX t))),
    .atom (.load (.n (vtAirX t + 2)) (.n (vtAirX t + 1)) 0),
    .atom (.mul (.n (vtAirX t + 3)) (.n (val% «verify_tables» "zc_peq")) (.n (vtTauV t))),
    .atom (.load (.n (vtAirX t + 4)) (.n (vtAirX t + 3)) 0)]

theorem vtAirT_check : ∀ t < 6,
    stmtsEqb (vtAirT t) ((vtAt (vtAirD.getD t (0, 0)).1).take 5) = true := by
  decide +kernel

/-- Evaluation `k`'s statements evaluation alone does not settle. -/
def vtEvRest (k : ℕ) : List Stmt :=
  [.atom (.load (.n (vtEvB k)) (.n (val% «verify_tables» "cursor@5")) k)]

/-- A read of `fp_w`. -/
def rdFpw : Stmt → Bool
  | .atom (.load _ (.n p) _) => p == val% «verify_tables» "fp_w"
  | _ => false

/-- A kind of statement to settle: an evaluation's (`0`), a permutation (`1`), a weight
block's (`3`), table `t`'s row index MLE at `chi`, `KECCAK`'s `idx` the verifier evaluates (`4`). -/
def vtFTagT : ℕ × ℕ → List Stmt
  | (0, k) => vtEvRest k
  | (1, j) => [vtPermT j]
  | (4, t) => [.dispatch (.n (vtTauV t)) vtImNames [.n (val% «verify_tables» "chi")]
      [.n (val% «verify_tables» "col_evals[105]")]]
  | (_, t) => (vtAirT t).filter fun s ↦ !autoB s

theorem vtF_cover : stmtsEqb (((vtPre.drop vtFLo).take (vtFHi - vtFLo)).filter
    (fun s ↦ !(autoB s || rdFpw s))) (vtFTags.flatMap vtFTagT) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem vtFTags_spec : ∀ q ∈ vtFTags, (q.1 = 0 ∧ q.2 < 219) ∨ (q.1 = 1 ∧ q.2 < 54) ∨
    (q.1 = 3 ∧ q.2 < 6) ∨ q = (4, 5) := by
  decide +kernel

/-- No store goes through the pointer `.n p`. -/
def noStoreB (p : ℕ) : Bool :=
  vtSL.all fun a ↦ match a with
    | .load _ (.n q) _ => q != p
    | _ => true

theorem not_mem_vtSL {p : ℕ} (h : noStoreB p = true) (d : V) (off : ℕ) :
    Atom.load d (.n p) off ∉ vtSL := fun hm ↦ by
  have := List.all_eq_true.mp h _ hm
  simp at this

theorem vtF_noStore : noStoreB (val% «verify_tables» "fp_w") = true ∧
    noStoreB (val% «verify_tables» "cursor@5") = true ∧
    ∀ t < 6, noStoreB (vtAirX t + 1) = true ∧ noStoreB (vtAirX t + 3) = true := by
  decide +kernel

theorem vtF_loadsBelow :
    loadsBelow [(val% «verify_tables» "fp_w", 16), (val% «verify_tables» "cursor@5", 219)] = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Tables
