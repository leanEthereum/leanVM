/-
  LeanVM.Guest.B1.Main.Loops2

  B1 for `main`'s raw signatures' loops (`main_loop2`, `main_loop3`), their bodies checked by
  evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# The raw signatures' loops

* `main_loop2`: a raw leanXMSS signature `i`: a slot `s` below the leanXMSS region,
  `cover[g^s] = g^i`, the leanXMSS check (`verify_lean_xmss(lx_table · g^(5s))`, inline, `l2Seg`)
  on the signer `lx_table · g^(5s)`. `l2Fn`: its body without the check (`loop2_split`); `l3_ok`:
  its prelude checked by evaluation.
* `main_loop3`: a raw leanSPHINCS signature `j`: a slot `s` below the leanSPHINCS region,
  `sp_cover[g^s] = n_raw_x · g^j` (`sp_cover = cover · lx_slots`),
  the leanSPHINCS check (`verify_lean_sphincs(ls_table · g^(5s), tabs)`, inline, `l3Seg`).
  `l3Fn`: its body without the check (`loop3_split`); `l4_ok`: its prelude checked by evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.B1.Digest

@[expose] public section

/-- Where the leanXMSS check starts in `main_loop2`: the claim's first cell read. -/
def l2Start : ℕ := pos% «main_loop2» "s3.i4:verify_lean_xmss.s0#0"

/-- Where it ends: the counter's step. -/
def l2End : ℕ := pos% «main_loop2» "s5#0"

/-- `main_loop2`'s prelude: the slot hinted, range-checked below the region, `cover[g^s] = x`, the
signer `lx_table · g^(5s)` at `s3#3`. -/
noncomputable def l2Pre : List Stmt := (fn% «main_loop2»).body.take l2Start

/-- **`verify_lean_xmss`'s statements in `main_loop2`** (`Sig.xSeg`). -/
noncomputable def l2Seg : List Stmt := ((fn% «main_loop2»).body.drop l2Start).take (l2End - l2Start)

/-- `main_loop2`'s statements after the check: the next counter and the self-call. -/
noncomputable def l2Post : List Stmt := (fn% «main_loop2»).body.drop l2End

/-- A body is its statements before `a`, from `a` to `b`, and from `b`. -/
theorem body_split (l : List Stmt) {a b : ℕ} (h : a ≤ b) :
    l = l.take a ++ ((l.drop a).take (b - a) ++ l.drop b) := by
  conv_rhs => rw [show l.drop b = (l.drop a).drop (b - a) by rw [List.drop_drop, Nat.add_sub_cancel' h],
    List.take_append_drop]
  exact (List.take_append_drop a l).symm

theorem loop2_split : (fn% «main_loop2»).body = l2Pre ++ (l2Seg ++ l2Post) :=
  body_split _ (by decide)

/-- `main_loop2` with the leanXMSS check cut out (`loop2_split`). -/
noncomputable def l2Fn : Fn := { fn% «main_loop2» with body := l2Pre ++ l2Post }

def l3Ok (fn : Fn) : Bool :=
  loopShapeF fn fn_idx% «main_loop2» && decide (fn.params.length = 6) &&
    rcBoundOk (atomsIn (loopPre fn)) (.n (val% «main_loop2» "idx")) (.n (val% «main_loop2» "lx_slots_g")) &&
    isMul (atomsIn (loopPre fn)) (.n (val% «main_loop2» "s2#0")) (.n (val% «main_loop2» "cover")) (.n (val% «main_loop2» "idx")) &&
    (atomsIn (loopPre fn)).any (isLoadAt (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "s2#0")) 0) &&
    monoIs (atomsIn (loopPre fn)) (.n (val% «main_loop2» "s3#3")) (.n (val% «main_loop2» "lx_table")) (.n (val% «main_loop2» "idx")) claimCells

theorem l3_ok : l3Ok l2Fn = true := by decide +kernel

/-! ## `main_loop3`: raw leanSPHINCS signatures -/

/-- Where the leanSPHINCS check starts in `main_loop3`: the claim's first cell read. -/
def l3Start : ℕ := pos% «main_loop3» "s3.i4:verify_lean_sphincs.s0#0"

/-- Where it ends: the counter's step. -/
def l3End : ℕ := pos% «main_loop3» "s5#0"

/-- `main_loop3`'s prelude: the slot hinted, range-checked below the region, its mark stored, the
signer `lean_sphincs_table · g^(5s)` at `s3#3`. -/
noncomputable def l3Pre : List Stmt := (fn% «main_loop3»).body.take l3Start

/-- **`verify_lean_sphincs`'s statements in `main_loop3`.** -/
noncomputable def l3Seg : List Stmt := ((fn% «main_loop3»).body.drop l3Start).take (l3End - l3Start)

/-- `main_loop3`'s statements after the check: the next counter and the self-call. -/
noncomputable def l3Post : List Stmt := (fn% «main_loop3»).body.drop l3End

theorem loop3_split : (fn% «main_loop3»).body = l3Pre ++ (l3Seg ++ l3Post) :=
  body_split _ (by decide)

/-- `main_loop3` with the leanSPHINCS check cut out (`loop3_split`). -/
noncomputable def l3Fn : Fn := { fn% «main_loop3» with body := l3Pre ++ l3Post }

/-- `l3Fn`'s body, the kernel comparing the two sides (the body is too long for the
elaborator's). -/
theorem l3Fn_body : l3Fn.body = l3Pre ++ l3Post := by kernel_rfl

theorem l3Pre_noRet : Stmt.noRetList l3Pre = true := by
  unfold l3Pre; decide +kernel

/-- A run of `main_loop3`'s body is its prelude's, then the check's and the epilogue's. -/
theorem l3_holds_split {C : CallRel} {rd : Reader} {σ : Val} {k : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop3»).body False k) :
    Stmt.HoldsList C rd σ l3Pre True k ∧ Stmt.HoldsList C rd σ (l3Seg ++ l3Post) False k := by
  rwa [loop3_split, holdsList_append, holdsList_noRet _ l3Pre_noRet] at hb

-- `l3Post` drops 539 statements, over the default depth 512.
set_option maxRecDepth 2000 in
/-- A run of `l3Fn`'s body, from its prelude's and the epilogue's. -/
theorem l3Fn_holds {C : CallRel} {rd : Reader} {σ : Val} {k : List E → Prop}
    (h0 : Stmt.HoldsList C rd σ l3Pre True k) (h1 : Stmt.HoldsList C rd σ l3Post False k) :
    Stmt.HoldsList C rd σ l3Fn.body False k := by
  rw [l3Fn_body, holdsList_append]
  exact (holdsList_noRet _ l3Pre_noRet _ _).mpr ⟨h0, h1⟩

def l4Ok (fn : Fn) : Bool :=
  loopShapeF fn fn_idx% «main_loop3» && decide (fn.params.length = 7) &&
    rcBoundOk (atomsIn (loopPre fn)) (.n (val% «main_loop3» "off_hint")) (.n (val% «main_loop3» "lean_sphincs_slots_g")) &&
    isMul (atomsIn (loopPre fn)) (.n (val% «main_loop3» "s2#0")) (.n (val% «main_loop3» "n_raw_x_g")) (.n (val% «main_loop3» "xj")) &&
    isMul (atomsIn (loopPre fn)) (.n (val% «main_loop3» "s2#1")) (.n (val% «main_loop3» "sp_cover")) (.n (val% «main_loop3» "off_hint")) &&
    (atomsIn (loopPre fn)).any (isLoadAt (.n (val% «main_loop3» "s2#0")) (.n (val% «main_loop3» "s2#1")) 0) &&
    monoIs (atomsIn (loopPre fn)) (.n (val% «main_loop3» "s3#3")) (.n (val% «main_loop3» "lean_sphincs_table")) (.n (val% «main_loop3» "off_hint")) claimCells

theorem l4_ok : l4Ok l3Fn = true := by decide +kernel

end
end LeanVM.Guest.B1.Main
