module

public import ProverX64V3Clmul.Shim.DecodeHint.ArmKit
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arms of several `u32` and a destination

`AllocFrames` (kind `1`), `Log2Ceil` (`8`), `BitDecompose` (`9`), `BitDecomposeExp` (`10`): each
word checked as `armPart` checks it, `BAD_INPUT` on the first that fails (`arm_err`), else the hint
in registers at `chk` (`arm_chk`), one leaf for each kind of `BitsDest`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.Callees (NoH)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wArm1 := run code (jumpTable code) cuts (arm 242).i (arm 242).S
sym_walk wArm8 := run code (jumpTable code) cuts (arm 391).i (arm 391).S
sym_walk wArm9 := run code (jumpTable code) cuts (arm 143).i (arm 143).S
sym_walk wArm10 := run code (jumpTable code) cuts (arm 375).i (arm 375).S

/-- `AllocFrames`'s ghosts at `chk`. -/
def σ1A : List (Nat × Sym) :=
  [(22, .bin .or .W64 (.un .trunc .W32 (.load 3 40 8))
      (.bin .shl .W64 (.bin .shr .W64 (.load 3 40 8) (.lit 32)) (.lit 32))),
    (23, .load 3 16 8), (24, .load 3 24 8), (25, .load 3 32 8), (26, .load 3 48 8), (27, .lit 0),
    (28, .lit 56), (29, .lit 1)]

/-- `Log2Ceil`'s ghosts at `chk`, the destination's kind `d`. -/
def σ8A (d : Nat) : List (Nat × Sym) :=
  [(22, .lit 0), (23, .load 3 32 8), (24, .load 3 40 8), (25, .load 3 48 8), (26, .lit d),
    (27, .load 3 24 8), (28, .lit 56), (29, .lit 8)]

/-- `BitDecompose`'s (`t = 9`) and `BitDecomposeExp`'s (`t = 10`) ghosts at `chk`. -/
def σ9A (t d : Nat) : List (Nat × Sym) :=
  [(22, .lit 0), (23, .load 3 16 8), (24, .load 3 40 8), (25, .lit d), (26, .load 3 32 8),
    (27, .lit 0), (28, .lit 48), (29, .lit t)]

end

public section

set_option hygiene false in
/-- An arm's leaf: its conditions; an error leaf closed by `arm_err`, a `chk` leaf left. -/
local macro "arm_leaf" hK:ident : tactic => `(tactic| (
  rintro st' ⟨hm, hc, hpc⟩
  cond_simp hR hc
  first
    | exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by part_simp $hK))
    | skip))

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **A field from a record's word below `2^32`.** -/
theorem fld {E : Env} (hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval E).toNat = w m0 (o / 8))
    (o : Nat) (h8 : o % 8 = 0 := by decide) (h88 : o < 88 := by decide) (hw : w m0 (o / 8) < 2 ^ 32) :
    ((Sym.load 3 o 8).eval E).toNat % 2 ^ 32 = w m0 (o / 8) := by
  rw [hR o h8 h88]; exact Nat.mod_eq_of_lt hw

theorem lit_mod (E : Env) (n : Nat) (h : n < 2 ^ 32 := by decide) :
    ((Sym.lit n).eval E).toNat % 2 ^ 32 = n := by
  show (BitVec.ofNat 64 n).toNat % 2 ^ 32 = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

/-- **`AllocFrames`**: words `2`, `3`, `4`, `6` below `2^32`, word `5` the lane. -/
theorem arm1_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 1)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 242) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 242).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 242).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  have htag : (fldsOf (gOf σ1A ((arm 242).envAt k g st.data))).tag = 1 := rfl
  refine At2.walk hp hA wArm1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf hK
  exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc (σ := σ1A)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (h := .allocFrames (w m0 2) (w m0 3) (w m0 4) (ProverAsm.Model.Shim.kOf (w m0 5)) (w m0 6))
    (used := 5) (by part_simp hK) rfl (by decide) (htag.trans_lt (by decide))
    (by show ((Sym.load 3 24 8).eval _).toNat < 2 ^ 32; rw [hR 24 (by decide) (by decide)]; simp only [Nat.reduceDiv]; omega)
    (fun _ ↦ ⟨rfl, fld hR 16 (hw := by simp only [Nat.reduceDiv]; omega), fld hR 24 (hw := by simp only [Nat.reduceDiv]; omega), fld hR 32 (hw := by simp only [Nat.reduceDiv]; omega),
      fld hR 48 (hw := by simp only [Nat.reduceDiv]; omega), by
        show (Sym.eval _ (.bin .or .W64 (.un .trunc .W32 (.load 3 40 8))
          (.bin .shl .W64 (.bin .shr .W64 (.load 3 40 8) (.lit 32)) (.lit 32)))).toNat = _
        rw [DecodeOp.eval_split_join, hR 40 (by decide) (by decide), kOf_lane (w_lt _ _)]⟩)
    (blkOf_nil (by rw [htag]; decide) (by rw [htag]; decide) (by rw [htag]; decide)
      (by rw [htag]; decide)))

/-- **`Log2Ceil`**: the destination (words `2`, `3`), words `4` to `6` below `2^32`. -/
theorem arm8_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 8)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 391) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 391).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 391).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  have leaf : ∀ {st' : MachineState} {Sy : SState} (d : Nat) (bd : LeanVM.Prover.Exec.BitsDest),
      d < 2 → DestF d (w m0 3) bd →
      w m0 3 < 2 ^ 32 → w m0 4 < 2 ^ 32 → w m0 5 < 2 ^ 32 → w m0 6 < 2 ^ 32 →
      armPart (recOf (w m0)) names arms = pure (.log2Ceil bd (w m0 4) (w m0 5) (w m0 6), 5, arms) →
      Match ((arm 391).envAt k g st.data) Sy st'.data → st'.pc = Host.addrOf (k + chk.i) →
      edgeOk2 (σ8A d) (arm 391) chk 8 Sy [] = true →
      ((arm 391).dirty ++ []).all (covered (σ8A d) [] (arm 391) chk) = true →
      writesWithin Sy [] = true →
      Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' := by
    intro st' Sy d bd hd hbd h3 h4 h5 h6 hpart hm hpc hok hcv hwl
    have htag : (fldsOf (gOf (σ8A d) ((arm 391).envAt k g st.data))).tag = 8 := by
      rfl
    have e1 : (fldsOf (gOf (σ8A d) ((arm 391).envAt k g st.data))).u16 = d := lit_mod _ d (by omega)
    have e2 : (fldsOf (gOf (σ8A d) ((arm 391).envAt k g st.data))).u20 = w m0 3 :=
      fld hR 24 (hw := h3)
    exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc (σ := σ8A d)
      hok hcv hwl hpart rfl (by decide) (htag.trans_lt (by decide))
      (by show ((Sym.load 3 40 8).eval _).toNat < 2 ^ 32; rw [hR 40 (by decide) (by decide)]; exact h5)
      (fun _ ↦ ⟨htag, fld hR 32 (hw := h4), fld hR 40 (hw := h5), fld hR 48 (hw := h6),
        by rw [e1, e2]; exact hbd⟩)
      (blkOf_nil (by rw [htag]; decide) (by rw [htag]; decide) (by rw [htag]; decide)
        (by rw [htag]; decide)))
  refine At2.walk hp hA wArm8 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf hK
  · exact leaf 1 (.heap (w m0 3)) (by decide) ⟨rfl, rfl⟩ (by omega) (by omega) (by omega) (by omega)
      (by part_simp hK) hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact leaf 0 (.stack (w m0 3)) (by decide) ⟨rfl, rfl⟩ (by omega) (by omega) (by omega) (by omega)
      (by part_simp hK) hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`BitDecompose`** (`t = 9`, word `5` at most `192`) and **`BitDecomposeExp`** (`t = 10`): word
`2`, the destination (words `3`, `4`), word `5` below `2^32`. -/
theorem arm9_leaf {t i d : Nat} (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (ht : t < 16) (hrs : (arm i).rs = stdRs ++ [])
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm i) (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm i).envAt k g st.data)).toNat =
      w m0 (o / 8))
    (hd : d < 2) (h2 : w m0 2 < 2 ^ 32) (h3 : w m0 3 = d) (h4 : w m0 4 < 2 ^ 32)
    (h5 : w m0 5 < 2 ^ 32) {h : RHint}
    (hpart : armPart (recOf (w m0)) names arms = pure (h, 4, arms))
    (hh : ∀ (dm : DataMem) (f : Flds), f.tag = t → f.u4 = w m0 2 → f.u8 = w m0 5 →
      f.u12 = d → f.u16 = w m0 4 → HintAt f dm h)
    (hnil : ∀ f : Flds, f.tag = t → blkOf f = [])
    {st' : MachineState} {Sy : SState} (hm : Match ((arm i).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + chk.i)) (hok : edgeOk2 (σ9A t d) (arm i) chk 8 Sy [] = true)
    (hcv : ((arm i).dirty ++ []).all (covered (σ9A t d) [] (arm i) chk) = true)
    (hwl : writesWithin Sy [] = true) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' := by
  have hreg : ((arm i).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions hrs hA rfl
  have htag : (fldsOf (gOf (σ9A t d) ((arm i).envAt k g st.data))).tag = t := by
    show (BitVec.ofNat 64 t).toNat = t
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc (σ := σ9A t d)
    hok hcv hwl hpart rfl (by decide) (htag.trans_lt ht)
    (by show ((Sym.load 3 40 8).eval _).toNat < 2 ^ 32; rw [hR 40 (by decide) (by decide)]; exact h5)
    (fun dm ↦ hh dm _ htag (fld hR 16 (hw := h2)) (fld hR 40 (hw := h5)) (lit_mod _ d (by omega))
      (fld hR 32 (hw := h4))) (hnil _ htag))

theorem arm9_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 9)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 143) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 143).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 143).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  have hnil : ∀ f : Flds, f.tag = 9 → blkOf f = [] := fun f hf ↦ blkOf_nil (by omega) (by omega)
    (by omega) (by omega)
  refine At2.walk hp hA wArm9 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf hK
  · exact arm9_leaf (t := 9) (d := 1) hp hpre hS hfree hSf (by decide) rfl hA hR (by decide)
      (by omega) (by omega) (by omega) (by omega) (h := .bitDecompose (w m0 2) (.heap (w m0 4)) (w m0 5))
      (by part_simp hK)
      (fun _ f a b c e g ↦ ⟨a, b, c, e, g⟩) hnil hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact arm9_leaf (t := 9) (d := 0) hp hpre hS hfree hSf (by decide) rfl hA hR (by decide)
      (by omega) (by omega) (by omega) (by omega) (h := .bitDecompose (w m0 2) (.stack (w m0 4)) (w m0 5))
      (by part_simp hK)
      (fun _ f a b c e g ↦ ⟨a, b, c, e, g⟩) hnil hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

theorem arm10_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 10)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 375) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 375).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 375).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  have hnil : ∀ f : Flds, f.tag = 10 → blkOf f = [] := fun f hf ↦ blkOf_nil (by omega) (by omega)
    (by omega) (by omega)
  refine At2.walk hp hA wArm10 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf hK
  · exact arm9_leaf (t := 10) (d := 1) hp hpre hS hfree hSf (by decide) rfl hA hR (by decide)
      (by omega) (by omega) (by omega) (by omega) (h := .bitDecomposeExp (w m0 2) (.heap (w m0 4)) (w m0 5))
      (by part_simp hK)
      (fun _ f a b c e g ↦ ⟨a, b, c, e, g⟩) hnil hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact arm9_leaf (t := 10) (d := 0) hp hpre hS hfree hSf (by decide) rfl hA hR (by decide)
      (by omega) (by omega) (by omega) (by omega) (h := .bitDecomposeExp (w m0 2) (.stack (w m0 4)) (w m0 5))
      (by part_simp hK)
      (fun _ f a b c e g ↦ ⟨a, b, c, e, g⟩) hnil hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end

end ProverX64V3Clmul.Shim.DecodeHint
