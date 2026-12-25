/-
  LeanVM.Guest.B1.Main.Loops2

  B1 for `main`'s raw signatures' loops (`main_loop3`, `main_loop4`), their bodies checked by
  evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# The raw signatures' loops

* `main_loop3`: a raw leanXMSS signature `i`: a slot `s` below the leanXMSS region,
  `cover[g^s] = g^i`, the leanXMSS check (`verify_lean_xmss(lx_table · g^(5s))`, inline, `rawXSeg`)
  on the signer `lx_table · g^(5s)`. `rawXFn`: its body without the check (`rawX_split`); `rawX_ok`:
  its prelude checked by evaluation.
* `main_loop4`: a raw leanSPHINCS signature `j`: a slot `s` below the leanSPHINCS region,
  `sp_cover[g^s] = n_raw_x · g^j` (`sp_cover = cover · lx_slots`),
  the leanSPHINCS check (`verify_lean_sphincs(ls_table · g^(5s), tabs)`, inline, `rawSSeg`).
  `rawSFn`: its body without the check (`rawS_split`); `rawS_ok`: its prelude checked by evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Guest.B1.Digest

@[expose] public section

/-- Where the leanXMSS check starts in `main_loop3`: the claim's first cell read. -/
def rawXStart : ℕ := pos% «main_loop3» "s3.i4:verify_lean_xmss.s0#0"

/-- Where it ends: the counter's step. -/
def rawXEnd : ℕ := pos% «main_loop3» "s5#0"

/-- `main_loop3`'s prelude: the slot hinted, range-checked below the region, `cover[g^s] = x`, the
signer `lx_table · g^(5s)` at `s3#3`. -/
noncomputable def rawXPre : List Stmt := (fn% «main_loop3»).body.take rawXStart

/-- **`verify_lean_xmss`'s statements in `main_loop3`** (`Sig.xSeg`). -/
noncomputable def rawXSeg : List Stmt := ((fn% «main_loop3»).body.drop rawXStart).take (rawXEnd - rawXStart)

/-- `main_loop3`'s statements after the check: the next counter and the self-call. -/
noncomputable def rawXPost : List Stmt := (fn% «main_loop3»).body.drop rawXEnd

/-- A body is its statements before `a`, from `a` to `b`, and from `b`. -/
theorem body_split (l : List Stmt) {a b : ℕ} (h : a ≤ b) :
    l = l.take a ++ ((l.drop a).take (b - a) ++ l.drop b) := by
  conv_rhs => rw [show l.drop b = (l.drop a).drop (b - a) by rw [List.drop_drop, Nat.add_sub_cancel' h],
    List.take_append_drop]
  exact (List.take_append_drop a l).symm

theorem rawX_split : (fn% «main_loop3»).body = rawXPre ++ (rawXSeg ++ rawXPost) :=
  body_split _ (by decide)

/-- `main_loop3` with the leanXMSS check cut out (`rawX_split`). -/
noncomputable def rawXFn : Fn := { fn% «main_loop3» with body := rawXPre ++ rawXPost }

def rawXOk (fn : Fn) : Bool :=
  loopShapeF fn fn_idx% «main_loop3» && decide (fn.params.length = 5) &&
    rcBoundOk (atomsIn (loopPre fn)) (.n (val% «main_loop3» "idx")) (.n (val% «main_loop3» "lx_slots_g")) &&
    isMul (atomsIn (loopPre fn)) (.n (val% «main_loop3» "s2#0")) (.n (val% «main_loop3» "cover")) (.n (val% «main_loop3» "idx")) &&
    (atomsIn (loopPre fn)).any (isLoadAt (.n (val% «main_loop3» "xi")) (.n (val% «main_loop3» "s2#0")) 0) &&
    monoIs (atomsIn (loopPre fn)) (.n (val% «main_loop3» "s3#3")) (.n (val% «main_loop3» "lx_table")) (.n (val% «main_loop3» "idx")) claimCells

theorem rawX_ok : rawXOk rawXFn = true := by decide +kernel

/-! ## `main_loop4`: raw leanSPHINCS signatures -/

/-- Where the leanSPHINCS check starts in `main_loop4`: the claim's first cell read. -/
def rawSStart : ℕ := pos% «main_loop4» "s3.i4:verify_lean_sphincs.s0#0"

/-- Where it ends: the counter's step. -/
def rawSEnd : ℕ := pos% «main_loop4» "s5#0"

/-- `main_loop4`'s prelude: the slot hinted, range-checked below the region, its mark stored, the
signer `lean_sphincs_table · g^(5s)` at `s3#3`. -/
noncomputable def rawSPre : List Stmt := (fn% «main_loop4»).body.take rawSStart

/-- **`verify_lean_sphincs`'s statements in `main_loop4`.** -/
noncomputable def rawSSeg : List Stmt := ((fn% «main_loop4»).body.drop rawSStart).take (rawSEnd - rawSStart)

/-- `main_loop4`'s statements after the check: the next counter and the self-call. -/
noncomputable def rawSPost : List Stmt := (fn% «main_loop4»).body.drop rawSEnd

theorem rawS_split : (fn% «main_loop4»).body = rawSPre ++ (rawSSeg ++ rawSPost) :=
  body_split _ (by decide)

/-- `main_loop4` with the leanSPHINCS check cut out (`rawS_split`). -/
noncomputable def rawSFn : Fn := { fn% «main_loop4» with body := rawSPre ++ rawSPost }

/-- `rawSFn`'s body, the kernel comparing the two sides (the body is too long for the
elaborator's). -/
theorem rawSFn_body : rawSFn.body = rawSPre ++ rawSPost := by kernel_rfl

theorem rawSPre_noRet : Stmt.noRetList rawSPre = true := by
  unfold rawSPre; decide +kernel

/-- A run of `main_loop4`'s body is its prelude's, then the check's and the epilogue's. -/
theorem rawS_holds_split {C : CallRel} {rd : Reader} {σ : Val} {k : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop4»).body False k) :
    Stmt.HoldsList C rd σ rawSPre True k ∧ Stmt.HoldsList C rd σ (rawSSeg ++ rawSPost) False k := by
  rwa [rawS_split, holdsList_append, holdsList_noRet _ rawSPre_noRet] at hb

/-- A run of `rawSFn`'s body, from its prelude's and the epilogue's. -/
theorem rawSFn_holds {C : CallRel} {rd : Reader} {σ : Val} {k : List E → Prop}
    (h0 : Stmt.HoldsList C rd σ rawSPre True k) (h1 : Stmt.HoldsList C rd σ rawSPost False k) :
    Stmt.HoldsList C rd σ rawSFn.body False k := by
  rw [rawSFn_body, holdsList_append]
  exact (holdsList_noRet _ rawSPre_noRet _ _).mpr ⟨h0, h1⟩

def rawSOk (fn : Fn) : Bool :=
  loopShapeF fn fn_idx% «main_loop4» && decide (fn.params.length = 7) &&
    rcBoundOk (atomsIn (loopPre fn)) (.n (val% «main_loop4» "off_hint")) (.n (val% «main_loop4» "lean_sphincs_slots_g")) &&
    isMul (atomsIn (loopPre fn)) (.n (val% «main_loop4» "s2#0")) (.n (val% «main_loop4» "n_raw_x_g")) (.n (val% «main_loop4» "xj")) &&
    isMul (atomsIn (loopPre fn)) (.n (val% «main_loop4» "s2#1")) (.n (val% «main_loop4» "sp_cover")) (.n (val% «main_loop4» "off_hint")) &&
    (atomsIn (loopPre fn)).any (isLoadAt (.n (val% «main_loop4» "s2#0")) (.n (val% «main_loop4» "s2#1")) 0) &&
    monoIs (atomsIn (loopPre fn)) (.n (val% «main_loop4» "s3#3")) (.n (val% «main_loop4» "lean_sphincs_table")) (.n (val% «main_loop4» "off_hint")) claimCells

theorem rawS_ok : rawSOk rawSFn = true := by decide +kernel

end
end LeanVM.Guest.B1.Main
