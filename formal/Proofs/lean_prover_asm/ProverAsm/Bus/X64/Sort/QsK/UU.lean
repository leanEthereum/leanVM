module

public import ProverAsm.Bus.X64.Sort.QsK.Code
public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsK.Shapes
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6

/-!
# `quicksort<(usize, usize)>`'s walks and their checks

The ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt6.code` over the shared cuts (`QsK.Cuts`, shape `uu`), its jump
table the literal `uuJt`.
Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check: the registers, words and
regions the target cut has under the ghosts `σOf` sets (`edgeOk2`, `callOk2`), the frame's writes in its dirty range
(`covered`), the tail call's frame (`tailOk`). The leaves the facts rule out (the bounds checks' `ud2`) have no check.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.UU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeUsizeLt6
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Contract.Sort
open ProverAsm.Model.Sort (LexLe lexLe_trans lexLe_total)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code uuJt (cuts uu) (entry uu).i (entry uu).S

sym_walk wLp := run code uuJt (cuts uu) (lp uu).i (lp uu).S

sym_walk wM3 := run code uuJt (cuts uu) (m3 uu).i (m3 uu).S

sym_walk wAn := run code uuJt (cuts uu) (an uu).i (an uu).S

sym_walk wAnB := run code uuJt (cuts uu) (anB uu).i (anB uu).S

sym_walk wPl0 := run code uuJt (cuts uu) (pl0 uu).i (pl0 uu).S

sym_walk wPl1 := run code uuJt (cuts uu) (pl1 uu).i (pl1 uu).S

sym_walk wPlA := run code uuJt (cuts uu) (plA uu).i (plA uu).S

sym_walk wPe0 := run code uuJt (cuts uu) (pe0 uu).i (pe0 uu).S

sym_walk wPe1 := run code uuJt (cuts uu) (pe1 uu).i (pe1 uu).S

sym_walk wPeA := run code uuJt (cuts uu) (peA uu).i (peA uu).S

sym_walk wM1S := run code uuJt (cuts uu) (m1S uu).i (m1S uu).S

sym_walk wM1A := run code uuJt (cuts uu) (m1A uu).i (m1A uu).S

sym_walk wM2S := run code uuJt (cuts uu) (m2S uu).i (m2S uu).S

sym_walk wM2A := run code uuJt (cuts uu) (m2A uu).i (m2A uu).S

sym_walk wTES := run code uuJt (cuts uu) (tES uu).i (tES uu).S

sym_walk wTEA := run code uuJt (cuts uu) (tEA uu).i (tEA uu).S

sym_walk wTCS := run code uuJt (cuts uu) (tCS uu).i (tCS uu).S

sym_walk wTCA := run code uuJt (cuts uu) (tCA uu).i (tCA uu).S

sym_walk wFs0 := run code uuJt (cuts uu) (fs0 uu).i (fs0 uu).S

sym_walk wFsA := run code uuJt (cuts uu) (fsA uu).i (fsA uu).S

sym_walk wRq := run code uuJt (cuts uu) (rq uu).i (rq uu).S

sym_walk wE1S := run code uuJt (cuts uu) (e1S uu).i (e1S uu).S

sym_walk wE1A := run code uuJt (cuts uu) (e1A uu).i (e1A uu).S

sym_walk wE2S := run code uuJt (cuts uu) (e2S uu).i (e2S uu).S

sym_walk wE2A := run code uuJt (cuts uu) (e2A uu).i (e2A uu).S

sym_walk wUES := run code uuJt (cuts uu) (uES uu).i (uES uu).S

sym_walk wUEA := run code uuJt (cuts uu) (uEA uu).i (uEA uu).S

sym_walk wUCS := run code uuJt (cuts uu) (uCS uu).i (uCS uu).S

sym_walk wUCA := run code uuJt (cuts uu) (uCA uu).i (uCA uu).S

sym_walk wFe0 := run code uuJt (cuts uu) (fe0 uu).i (fe0 uu).S

sym_walk wFeA := run code uuJt (cuts uu) (feA uu).i (feA uu).S

/-! ## The code -/

/-- The ancestor test's condition, `!is_less(ancestor, pivot)`: the pivot (region 1) at most the ancestor pivot
(region 2). -/
def anC : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (InsUU.lessF (.load 2 0 8) (.load 2 8 8) (.load 1 0 8) (.load 1 8 8))
    (InsUU.lessF (.load 2 0 8) (.load 2 8 8) (.load 1 0 8) (.load 1 8 8))) (.lit 0)

theorem hanC [Kraken.Labels] (E : Env) : anC.eval E = true ↔
    LexLe ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat) ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat) := by
  have h := InsUU.lessF_eval (env := E) (a0 := .load 2 0 8) (a1 := .load 2 8 8) (b0 := .load 1 0 8)
    (b1 := .load 1 8 8) (x := ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat))
    (y := ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat)) ⟨BitVec.isLt _, BitVec.isLt _⟩ ⟨BitVec.isLt _, BitVec.isLt _⟩
    (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 _ _) (BitVec.ofNat 64 0) = true ↔ _
  rw [h]
  split <;> rename_i hl <;> simp only [hl, iff_true, iff_false] <;> decide

/-! ## The edges -/

theorem okPl0TES0 : edgeOk2 (σOf (tES uu) wPl0.S0) (pl0 uu) (tES uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem okPl0TEA0 : edgeOk2 (σOf (tEA uu) wPl0.S0) (pl0 uu) (tEA uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem okPl0TCS0 : edgeOk2 (σOf (tCS uu) wPl0.S0) (pl0 uu) (tCS uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem okPl0TCA0 : edgeOk2 (σOf (tCA uu) wPl0.S0) (pl0 uu) (tCA uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem okPl0M1S1 : edgeOk2 (σOf (m1S uu) wPl0.S1) (pl0 uu) (m1S uu) 1 wPl0.S1 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem okPl0M1A1 : edgeOk2 (σOf (m1A uu) wPl0.S1) (pl0 uu) (m1A uu) 1 wPl0.S1 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem okPl1TES0 : edgeOk2 (σOf (tES uu) wPl1.S0) (pl1 uu) (tES uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem okPl1TEA0 : edgeOk2 (σOf (tEA uu) wPl1.S0) (pl1 uu) (tEA uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem okPl1TCS0 : edgeOk2 (σOf (tCS uu) wPl1.S0) (pl1 uu) (tCS uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem okPl1TCA0 : edgeOk2 (σOf (tCA uu) wPl1.S0) (pl1 uu) (tCA uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem okPl1M1S1 : edgeOk2 (σOf (m1S uu) wPl1.S1) (pl1 uu) (m1S uu) 1 wPl1.S1 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem okPl1M1A1 : edgeOk2 (σOf (m1A uu) wPl1.S1) (pl1 uu) (m1A uu) 1 wPl1.S1 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem okPlATES0 : edgeOk2 (σOf (tES uu) wPlA.S0) (plA uu) (tES uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem okPlATEA0 : edgeOk2 (σOf (tEA uu) wPlA.S0) (plA uu) (tEA uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem okPlATCS0 : edgeOk2 (σOf (tCS uu) wPlA.S0) (plA uu) (tCS uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem okPlATCA0 : edgeOk2 (σOf (tCA uu) wPlA.S0) (plA uu) (tCA uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem okPlAM1S1 : edgeOk2 (σOf (m1S uu) wPlA.S1) (plA uu) (m1S uu) 1 wPlA.S1 (limOf (plA uu)) = true := by
  decide +kernel
theorem okPlAM1A1 : edgeOk2 (σOf (m1A uu) wPlA.S1) (plA uu) (m1A uu) 1 wPlA.S1 (limOf (plA uu)) = true := by
  decide +kernel
theorem okPe0UES0 : edgeOk2 (σOf (uES uu) wPe0.S0) (pe0 uu) (uES uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem okPe0UEA0 : edgeOk2 (σOf (uEA uu) wPe0.S0) (pe0 uu) (uEA uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem okPe0UCS0 : edgeOk2 (σOf (uCS uu) wPe0.S0) (pe0 uu) (uCS uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem okPe0UCA0 : edgeOk2 (σOf (uCA uu) wPe0.S0) (pe0 uu) (uCA uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem okPe0E1S1 : edgeOk2 (σOf (e1S uu) wPe0.S1) (pe0 uu) (e1S uu) 1 wPe0.S1 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem okPe0E1A1 : edgeOk2 (σOf (e1A uu) wPe0.S1) (pe0 uu) (e1A uu) 1 wPe0.S1 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem okPe1UES0 : edgeOk2 (σOf (uES uu) wPe1.S0) (pe1 uu) (uES uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem okPe1UEA0 : edgeOk2 (σOf (uEA uu) wPe1.S0) (pe1 uu) (uEA uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem okPe1UCS0 : edgeOk2 (σOf (uCS uu) wPe1.S0) (pe1 uu) (uCS uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem okPe1UCA0 : edgeOk2 (σOf (uCA uu) wPe1.S0) (pe1 uu) (uCA uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem okPe1E1S1 : edgeOk2 (σOf (e1S uu) wPe1.S1) (pe1 uu) (e1S uu) 1 wPe1.S1 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem okPe1E1A1 : edgeOk2 (σOf (e1A uu) wPe1.S1) (pe1 uu) (e1A uu) 1 wPe1.S1 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem okPeAUES0 : edgeOk2 (σOf (uES uu) wPeA.S0) (peA uu) (uES uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem okPeAUEA0 : edgeOk2 (σOf (uEA uu) wPeA.S0) (peA uu) (uEA uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem okPeAUCS0 : edgeOk2 (σOf (uCS uu) wPeA.S0) (peA uu) (uCS uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem okPeAUCA0 : edgeOk2 (σOf (uCA uu) wPeA.S0) (peA uu) (uCA uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem okPeAE1S1 : edgeOk2 (σOf (e1S uu) wPeA.S1) (peA uu) (e1S uu) 1 wPeA.S1 (limOf (peA uu)) = true := by
  decide +kernel
theorem okPeAE1A1 : edgeOk2 (σOf (e1A uu) wPeA.S1) (peA uu) (e1A uu) 1 wPeA.S1 (limOf (peA uu)) = true := by
  decide +kernel
theorem okM1SM2S0 : edgeOk2 (σOf (m2S uu) wM1S.S0) (m1S uu) (m2S uu) 1 wM1S.S0 (limOf (m1S uu)) = true := by
  decide +kernel
theorem okM1SM2A0 : edgeOk2 (σOf (m2A uu) wM1S.S0) (m1S uu) (m2A uu) 1 wM1S.S0 (limOf (m1S uu)) = true := by
  decide +kernel
theorem okM1AM2S0 : edgeOk2 (σOf (m2S uu) wM1A.S0) (m1A uu) (m2S uu) 1 wM1A.S0 (limOf (m1A uu)) = true := by
  decide +kernel
theorem okM1AM2A0 : edgeOk2 (σOf (m2A uu) wM1A.S0) (m1A uu) (m2A uu) 1 wM1A.S0 (limOf (m1A uu)) = true := by
  decide +kernel
theorem okM2SM1S0 : edgeOk2 (σOf (m1S uu) wM2S.S0) (m2S uu) (m1S uu) 1 wM2S.S0 (limOf (m2S uu)) = true := by
  decide +kernel
theorem okM2SM1A0 : edgeOk2 (σOf (m1A uu) wM2S.S0) (m2S uu) (m1A uu) 1 wM2S.S0 (limOf (m2S uu)) = true := by
  decide +kernel
theorem okM2STES1 : edgeOk2 (σOf (tES uu) wM2S.S1) (m2S uu) (tES uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem okM2STEA1 : edgeOk2 (σOf (tEA uu) wM2S.S1) (m2S uu) (tEA uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem okM2STCS1 : edgeOk2 (σOf (tCS uu) wM2S.S1) (m2S uu) (tCS uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem okM2STCA1 : edgeOk2 (σOf (tCA uu) wM2S.S1) (m2S uu) (tCA uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem okM2AM1S0 : edgeOk2 (σOf (m1S uu) wM2A.S0) (m2A uu) (m1S uu) 1 wM2A.S0 (limOf (m2A uu)) = true := by
  decide +kernel
theorem okM2AM1A0 : edgeOk2 (σOf (m1A uu) wM2A.S0) (m2A uu) (m1A uu) 1 wM2A.S0 (limOf (m2A uu)) = true := by
  decide +kernel
theorem okM2ATES1 : edgeOk2 (σOf (tES uu) wM2A.S1) (m2A uu) (tES uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem okM2ATEA1 : edgeOk2 (σOf (tEA uu) wM2A.S1) (m2A uu) (tEA uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem okM2ATCS1 : edgeOk2 (σOf (tCS uu) wM2A.S1) (m2A uu) (tCS uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem okM2ATCA1 : edgeOk2 (σOf (tCA uu) wM2A.S1) (m2A uu) (tCA uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem okTESTES0 : edgeOk2 (σOf (tES uu) wTES.S0) (tES uu) (tES uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem okTESTEA0 : edgeOk2 (σOf (tEA uu) wTES.S0) (tES uu) (tEA uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem okTESTCS0 : edgeOk2 (σOf (tCS uu) wTES.S0) (tES uu) (tCS uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem okTESTCA0 : edgeOk2 (σOf (tCA uu) wTES.S0) (tES uu) (tCA uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem okTESFs01 : edgeOk2 (σOf (fs0 uu) wTES.S1) (tES uu) (fs0 uu) 1 wTES.S1 (limOf (tES uu)) = true := by
  decide +kernel
theorem okTESFsA1 : edgeOk2 (σOf (fsA uu) wTES.S1) (tES uu) (fsA uu) 1 wTES.S1 (limOf (tES uu)) = true := by
  decide +kernel
theorem okTEATES0 : edgeOk2 (σOf (tES uu) wTEA.S0) (tEA uu) (tES uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem okTEATEA0 : edgeOk2 (σOf (tEA uu) wTEA.S0) (tEA uu) (tEA uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem okTEATCS0 : edgeOk2 (σOf (tCS uu) wTEA.S0) (tEA uu) (tCS uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem okTEATCA0 : edgeOk2 (σOf (tCA uu) wTEA.S0) (tEA uu) (tCA uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem okTEAFs01 : edgeOk2 (σOf (fs0 uu) wTEA.S1) (tEA uu) (fs0 uu) 1 wTEA.S1 (limOf (tEA uu)) = true := by
  decide +kernel
theorem okTEAFsA1 : edgeOk2 (σOf (fsA uu) wTEA.S1) (tEA uu) (fsA uu) 1 wTEA.S1 (limOf (tEA uu)) = true := by
  decide +kernel
theorem okTCSTES0 : edgeOk2 (σOf (tES uu) wTCS.S0) (tCS uu) (tES uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem okTCSTEA0 : edgeOk2 (σOf (tEA uu) wTCS.S0) (tCS uu) (tEA uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem okTCSTCS0 : edgeOk2 (σOf (tCS uu) wTCS.S0) (tCS uu) (tCS uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem okTCSTCA0 : edgeOk2 (σOf (tCA uu) wTCS.S0) (tCS uu) (tCA uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem okTCSFs01 : edgeOk2 (σOf (fs0 uu) wTCS.S1) (tCS uu) (fs0 uu) 1 wTCS.S1 (limOf (tCS uu)) = true := by
  decide +kernel
theorem okTCSFsA1 : edgeOk2 (σOf (fsA uu) wTCS.S1) (tCS uu) (fsA uu) 1 wTCS.S1 (limOf (tCS uu)) = true := by
  decide +kernel
theorem okTCATES0 : edgeOk2 (σOf (tES uu) wTCA.S0) (tCA uu) (tES uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem okTCATEA0 : edgeOk2 (σOf (tEA uu) wTCA.S0) (tCA uu) (tEA uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem okTCATCS0 : edgeOk2 (σOf (tCS uu) wTCA.S0) (tCA uu) (tCS uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem okTCATCA0 : edgeOk2 (σOf (tCA uu) wTCA.S0) (tCA uu) (tCA uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem okTCAFs01 : edgeOk2 (σOf (fs0 uu) wTCA.S1) (tCA uu) (fs0 uu) 1 wTCA.S1 (limOf (tCA uu)) = true := by
  decide +kernel
theorem okTCAFsA1 : edgeOk2 (σOf (fsA uu) wTCA.S1) (tCA uu) (fsA uu) 1 wTCA.S1 (limOf (tCA uu)) = true := by
  decide +kernel
theorem okFs0Rq1 : callOk2 (σOf (rq uu) wFs0.S1 []) [] [] (fs0 uu) (rq uu) 1 wFs0.S1 (limOf (fs0 uu)) [] [] = true := by
  decide +kernel
theorem okFsARq1 :
    callOk2 (σOf (rq uu) wFsA.S1 []) [] [] (fsA uu) (rq uu) 1 wFsA.S1 (limOf (fsA uu)) [(1, 0, 16)] [] = true := by
  decide +kernel
theorem okRqLp0 : edgeOk2 (σOf (lp uu) wRq.S0) (rq uu) (lp uu) 1 wRq.S0 (limOf (rq uu)) = true := by
  decide +kernel
theorem okRqSs0 : edgeOk2 (σOf (ss uu) wRq.S0) (rq uu) (ss uu) 1 wRq.S0 (limOf (rq uu)) = true := by
  decide +kernel
theorem okE1SE2S0 : edgeOk2 (σOf (e2S uu) wE1S.S0) (e1S uu) (e2S uu) 1 wE1S.S0 (limOf (e1S uu)) = true := by
  decide +kernel
theorem okE1SE2A0 : edgeOk2 (σOf (e2A uu) wE1S.S0) (e1S uu) (e2A uu) 1 wE1S.S0 (limOf (e1S uu)) = true := by
  decide +kernel
theorem okE1AE2S0 : edgeOk2 (σOf (e2S uu) wE1A.S0) (e1A uu) (e2S uu) 1 wE1A.S0 (limOf (e1A uu)) = true := by
  decide +kernel
theorem okE1AE2A0 : edgeOk2 (σOf (e2A uu) wE1A.S0) (e1A uu) (e2A uu) 1 wE1A.S0 (limOf (e1A uu)) = true := by
  decide +kernel
theorem okE2SE1S0 : edgeOk2 (σOf (e1S uu) wE2S.S0) (e2S uu) (e1S uu) 1 wE2S.S0 (limOf (e2S uu)) = true := by
  decide +kernel
theorem okE2SE1A0 : edgeOk2 (σOf (e1A uu) wE2S.S0) (e2S uu) (e1A uu) 1 wE2S.S0 (limOf (e2S uu)) = true := by
  decide +kernel
theorem okE2SUES1 : edgeOk2 (σOf (uES uu) wE2S.S1) (e2S uu) (uES uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem okE2SUEA1 : edgeOk2 (σOf (uEA uu) wE2S.S1) (e2S uu) (uEA uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem okE2SUCS1 : edgeOk2 (σOf (uCS uu) wE2S.S1) (e2S uu) (uCS uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem okE2SUCA1 : edgeOk2 (σOf (uCA uu) wE2S.S1) (e2S uu) (uCA uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem okE2AE1S0 : edgeOk2 (σOf (e1S uu) wE2A.S0) (e2A uu) (e1S uu) 1 wE2A.S0 (limOf (e2A uu)) = true := by
  decide +kernel
theorem okE2AE1A0 : edgeOk2 (σOf (e1A uu) wE2A.S0) (e2A uu) (e1A uu) 1 wE2A.S0 (limOf (e2A uu)) = true := by
  decide +kernel
theorem okE2AUES1 : edgeOk2 (σOf (uES uu) wE2A.S1) (e2A uu) (uES uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem okE2AUEA1 : edgeOk2 (σOf (uEA uu) wE2A.S1) (e2A uu) (uEA uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem okE2AUCS1 : edgeOk2 (σOf (uCS uu) wE2A.S1) (e2A uu) (uCS uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem okE2AUCA1 : edgeOk2 (σOf (uCA uu) wE2A.S1) (e2A uu) (uCA uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem okUESUES0 : edgeOk2 (σOf (uES uu) wUES.S0) (uES uu) (uES uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem okUESUEA0 : edgeOk2 (σOf (uEA uu) wUES.S0) (uES uu) (uEA uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem okUESUCS0 : edgeOk2 (σOf (uCS uu) wUES.S0) (uES uu) (uCS uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem okUESUCA0 : edgeOk2 (σOf (uCA uu) wUES.S0) (uES uu) (uCA uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem okUESFe01 : edgeOk2 (σOf (fe0 uu) wUES.S1) (uES uu) (fe0 uu) 1 wUES.S1 (limOf (uES uu)) = true := by
  decide +kernel
theorem okUESFeA1 : edgeOk2 (σOf (feA uu) wUES.S1) (uES uu) (feA uu) 1 wUES.S1 (limOf (uES uu)) = true := by
  decide +kernel
theorem okUEAUES0 : edgeOk2 (σOf (uES uu) wUEA.S0) (uEA uu) (uES uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem okUEAUEA0 : edgeOk2 (σOf (uEA uu) wUEA.S0) (uEA uu) (uEA uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem okUEAUCS0 : edgeOk2 (σOf (uCS uu) wUEA.S0) (uEA uu) (uCS uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem okUEAUCA0 : edgeOk2 (σOf (uCA uu) wUEA.S0) (uEA uu) (uCA uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem okUEAFe01 : edgeOk2 (σOf (fe0 uu) wUEA.S1) (uEA uu) (fe0 uu) 1 wUEA.S1 (limOf (uEA uu)) = true := by
  decide +kernel
theorem okUEAFeA1 : edgeOk2 (σOf (feA uu) wUEA.S1) (uEA uu) (feA uu) 1 wUEA.S1 (limOf (uEA uu)) = true := by
  decide +kernel
theorem okUCSUES0 : edgeOk2 (σOf (uES uu) wUCS.S0) (uCS uu) (uES uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem okUCSUEA0 : edgeOk2 (σOf (uEA uu) wUCS.S0) (uCS uu) (uEA uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem okUCSUCS0 : edgeOk2 (σOf (uCS uu) wUCS.S0) (uCS uu) (uCS uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem okUCSUCA0 : edgeOk2 (σOf (uCA uu) wUCS.S0) (uCS uu) (uCA uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem okUCSFe01 : edgeOk2 (σOf (fe0 uu) wUCS.S1) (uCS uu) (fe0 uu) 1 wUCS.S1 (limOf (uCS uu)) = true := by
  decide +kernel
theorem okUCSFeA1 : edgeOk2 (σOf (feA uu) wUCS.S1) (uCS uu) (feA uu) 1 wUCS.S1 (limOf (uCS uu)) = true := by
  decide +kernel
theorem okUCAUES0 : edgeOk2 (σOf (uES uu) wUCA.S0) (uCA uu) (uES uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem okUCAUEA0 : edgeOk2 (σOf (uEA uu) wUCA.S0) (uCA uu) (uEA uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem okUCAUCS0 : edgeOk2 (σOf (uCS uu) wUCA.S0) (uCA uu) (uCS uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem okUCAUCA0 : edgeOk2 (σOf (uCA uu) wUCA.S0) (uCA uu) (uCA uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem okUCAFe01 : edgeOk2 (σOf (fe0 uu) wUCA.S1) (uCA uu) (fe0 uu) 1 wUCA.S1 (limOf (uCA uu)) = true := by
  decide +kernel
theorem okUCAFeA1 : edgeOk2 (σOf (feA uu) wUCA.S1) (uCA uu) (feA uu) 1 wUCA.S1 (limOf (uCA uu)) = true := by
  decide +kernel
theorem okFe0Ss0 : edgeOk2 (σOf (ss uu) wFe0.S0) (fe0 uu) (ss uu) 1 wFe0.S0 (limOf (fe0 uu)) = true := by
  decide +kernel
theorem okFe0Lp0 : edgeOk2 (σOf (lp uu) wFe0.S0) (fe0 uu) (lp uu) 1 wFe0.S0 (limOf (fe0 uu)) = true := by
  decide +kernel
theorem okFeASs0 : edgeOk2 (σOf (ss uu) wFeA.S0) (feA uu) (ss uu) 1 wFeA.S0 (limOf (feA uu)) = true := by
  decide +kernel
theorem okFeALp0 : edgeOk2 (σOf (lp uu) wFeA.S0) (feA uu) (lp uu) 1 wFeA.S0 (limOf (feA uu)) = true := by
  decide +kernel

/-- **The code**, by its walks. -/
def C : Code uu where
  code := code
  jt := uuJt
  lH := heapsortUULabel
  lM := median3UULabel
  lQ := quicksortUULabel
  Le := LexLe
  le_trans := fun _ _ _ => lexLe_trans
  le_total := lexLe_total
  anC := anC
  hanC := hanC
  wE := ⟨_, _, wEntry, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wLp := ⟨_, wLp, by decide +kernel⟩
  wM3 := ⟨_, wM3, by decide +kernel⟩
  wAn := ⟨_, wAn, by decide +kernel⟩
  wAnB := ⟨_, wAnB, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.QsK.UU
