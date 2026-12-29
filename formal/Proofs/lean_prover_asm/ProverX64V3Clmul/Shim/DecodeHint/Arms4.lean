module

public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Lits.Arith
public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Lits.Start
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `DigitDecomposeExp`

Kind `11` uses all nine words and stores the hint itself (`arm_ret`), its start cell `None` or
`Some`, its destination on the heap or the stack.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.Callees (NoH objAddrs)
open ProverX64V3Clmul.Shim.DecodeOp (toNat_trunc32 eval_orhl_lo eval_orhl_hi eval_lohi_lo eval_lohi_hi)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wArm11 := run code (jumpTable code) cuts (arm 37).i (arm 37).S

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

set_option hygiene false in
/-- `armPart` of `DigitDecomposeExp`, on the facts in context: the start cell's words `0, 0` or
`1, c` given to `simp` (the match reduces on literals), the other cases `armPart_11_bad9`,
`armPart_11_bad10`. -/
local macro "part11" hK:ident : tactic => `(tactic| (
  first
    | (refine armPart_11_bad9 $hK:ident ?_ ?_ <;> omega)
    | (refine armPart_11_bad10 $hK:ident ?_ ?_ <;> omega)
    | (have h9 : w m0 9 = 0 := by omega
       have h10 : w m0 10 = 0 := by omega
       simp (disch := omega) only [armPart, getD_recOf, $hK:ident, h9, h10, u32Of_pos, u32Of_neg,
         bitsDest_eq0, bitsDest_eq1, bitsDest_off, bitsDest_kind, pure_bind, fail_bind, bind_assoc,
         Nat.reduceAdd]; done)
    | (have h9 : w m0 9 = 1 := by omega
       simp (disch := omega) only [armPart, getD_recOf, $hK:ident, h9, u32Of_pos, u32Of_neg,
         bitsDest_eq0, bitsDest_eq1, bitsDest_off, bitsDest_kind, pure_bind, fail_bind, bind_assoc,
         Nat.reduceAdd]; done)))

/-- **A `DigitDecomposeExp` leaf**: the hint stored, its destination `dst` and start cell `sc`
(the word `v32`), and the return. -/
theorem arm11_ret (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 37) (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 37).envAt k g st.data)).toNat =
      w m0 (o / 8))
    {dst : LeanVM.Prover.Exec.BitsDest} {sc : Option Nat} {v32 : Sym}
    (h3 : w m0 3 < 2) (hdst : DestF (w m0 3) (w m0 4) dst)
    (hsc : OptF ((v32.eval ((arm 37).envAt k g st.data)).toNat % 2 ^ 32)
      ((v32.eval ((arm 37).envAt k g st.data)).toNat / 2 ^ 32 % 2 ^ 32) sc)
    (h2 : w m0 2 < 2 ^ 32) (h4 : w m0 4 < 2 ^ 32) (h5 : w m0 5 < 2 ^ 32) (h6 : w m0 6 < 2 ^ 32)
    (h7 : w m0 7 < 2 ^ 32) (h8 : w m0 8 < 2 ^ 32)
    (hpart : armPart (recOf (w m0)) names arms =
      pure (.digitDecomposeExp (w m0 2) dst (w m0 5) (w m0 6) (w m0 7) (w m0 8) sc, 9, arms))
    {st' : MachineState} {Sy : SState} (hm : Match ((arm 37).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((arm 37).envAt k g st.data)))
    (hok : exitOk frameSize (arm 37).toCut Sy (.var 16) [(1, 0, 40)] = true)
    (w0 : ∀ i < 4, findWrite 1 (0 + i) Sy.mem = some (.lit 11, 0 + i))
    (w4 : ∀ i < 4, findWrite 1 (4 + i) Sy.mem = some (.un .trunc .W32 (.load 3 16 8), 0 + i))
    (w8 : ∀ i < 8, findWrite 1 (8 + i) Sy.mem =
      some (.bin .or .W64 (.bin .shl .W64 (.load 3 48 8) (.lit 32)) (.load 3 40 8), i))
    (w16 : ∀ i < 8, findWrite 1 (16 + i) Sy.mem =
      some (.bin .or .W64 (.un .trunc .W32 (.load 3 56 8)) (.bin .shl .W64 (.load 3 64 8) (.lit 32)), i))
    (w24 : ∀ i < 8, findWrite 1 (24 + i) Sy.mem = some (destSym, i))
    (w32 : ∀ i < 8, findWrite 1 (32 + i) Sy.mem = some (v32, i)) :
    Done rt S σ0 names arms m0 st' := by
  have hreg : ((arm 37).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hr1 : ((arm 37).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 40) := by rw [hreg]; rfl
  have hmap : Mapped st'.data.dmem (reg m0 .rdi) 40 := fun i hi ↦ (hm.kept_ro hA.wf) _
    (have ho := hpre.1.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])
     hA.kept.getRt (ho.2.2.2.1 i hi) (ho.1 i hi))
  have e5 : ((Sym.load 3 40 8).eval ((arm 37).envAt k g st.data)).toNat = w m0 5 :=
    hR 40 (by decide) (by decide)
  have e6 : ((Sym.load 3 48 8).eval ((arm 37).envAt k g st.data)).toNat = w m0 6 :=
    hR 48 (by decide) (by decide)
  have e7 : ((Sym.load 3 56 8).eval ((arm 37).envAt k g st.data)).toNat = w m0 7 :=
    hR 56 (by decide) (by decide)
  have e8 : ((Sym.load 3 64 8).eval ((arm 37).envAt k g st.data)).toNat = w m0 8 :=
    hR 64 (by decide) (by decide)
  let E := (arm 37).envAt k g st.data
  let f : Flds := ⟨11, w m0 2, w m0 5, w m0 6, w m0 7, w m0 8, (destSym.eval E).toNat,
    (v32.eval E).toNat⟩
  have hst : Stored st'.data.dmem (reg m0 .rdi) f :=
    stored_of hm hr1 hmap w0 w4 w8 w16 w24 w32 (lit_mod32 _ 11)
      (trunc_mod _ _ (hR 16 (by decide) (by decide)) h2)
      (by rw [eval_orhl_lo, e5, Nat.mod_eq_of_lt h5])
      (by rw [eval_orhl_hi _ _ _ (by rw [e5]; exact h5), e6, Nat.mod_eq_of_lt h6])
      (by rw [eval_lohi_lo, e7, Nat.mod_eq_of_lt h7])
      (by rw [eval_lohi_hi, e8, Nat.mod_eq_of_lt h8]) rfl rfl
  have hh : HintAt f st.data.dmem (.digitDecomposeExp (w m0 2) dst (w m0 5) (w m0 6) (w m0 7)
      (w m0 8) sc) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsc⟩
    show DestF ((destSym.eval E).toNat % 2 ^ 32) ((destSym.eval E).toNat / 2 ^ 32 % 2 ^ 32) dst
    rw [destSym_lo, destSym_hi, wmod hR 3 (hw := by omega), wmod hR 4 (hw := h4)]
    exact hdst
  exact arm_ret hpre hS hA hreg rfl hm hpc hok (by decide) (by decide) hst hh
    (blkOf_nil (show (11 : Nat) ≠ 4 by decide) (show (11 : Nat) ≠ 6 by decide)
      (show (11 : Nat) ≠ 7 by decide) (show (11 : Nat) ≠ 15 by decide)) hpart (zero11_end _)

/-- **`DigitDecomposeExp`**: the start cell (words `9`, `10`), word `2`, the destination (words `3`,
`4`), words `5` to `8`; all nine words used, the hint stored at once. -/
theorem arm11_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hK : w m0 1 = 11)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 37) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 37).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 37).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  -- the start cell's word: `0` for `None`, `1` and the cell for `Some`
  have hnone : OptF (((Sym.lit 0).eval ((arm 37).envAt k g st.data)).toNat % 2 ^ 32)
      (((Sym.lit 0).eval ((arm 37).envAt k g st.data)).toNat / 2 ^ 32 % 2 ^ 32) none := rfl
  have hsome : w m0 10 < 2 ^ 32 →
      OptF (((Sym.bin .or .W64 (.lit 1) (.bin .shl .W64 (.load 3 80 8) (.lit 32))).eval
          ((arm 37).envAt k g st.data)).toNat % 2 ^ 32)
        (((Sym.bin .or .W64 (.lit 1) (.bin .shl .W64 (.load 3 80 8) (.lit 32))).eval
          ((arm 37).envAt k g st.data)).toNat / 2 ^ 32 % 2 ^ 32) (some (w m0 10)) := fun h10 ↦
    ⟨someSym_lo _ _, (someSym_hi _ _).trans (wmod hR 10 (hw := h10))⟩
  refine At2.walk hp hA wArm11 (by simp only [AllOf, Stop.RetOk, and_true]) ?_
  repeat' (first | exact trivial | apply And.intro)
  all_goals
    rintro st' ⟨hm, hc, hpc⟩
    cond_simp hR hc
  -- the error leaves, each check at the tactic level so that a store leaf is left
  all_goals try
    refine .done _ (arm_err hpre hS hA hreg hm hpc ?hok ?hL ?hL' ?hbad ?hf)
    case hf => part11 hK
    all_goals decide +kernel
  -- the four stores: the start cell `None` or `Some`, the destination on the heap or the stack
  · exact .done _ (arm11_ret hpre hS hA hR (dst := .heap (w m0 4)) (sc := none) (by omega)
      ⟨by omega, rfl⟩ hnone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by part11 hK) hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact .done _ (arm11_ret hpre hS hA hR (dst := .stack (w m0 4)) (sc := none) (by omega)
      ⟨by omega, rfl⟩ hnone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by part11 hK) hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact .done _ (arm11_ret hpre hS hA hR (dst := .heap (w m0 4)) (sc := some (w m0 10)) (by omega)
      ⟨by omega, rfl⟩ (hsome (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by part11 hK) hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact .done _ (arm11_ret hpre hS hA hR (dst := .stack (w m0 4)) (sc := some (w m0 10)) (by omega)
      ⟨by omega, rfl⟩ (hsome (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by part11 hK) hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

end

end ProverX64V3Clmul.Shim.DecodeHint
