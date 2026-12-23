module

public import ProverAsm.Bus.X64.Sort.QsK.Code
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure05
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsK.Shapes
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure05

/-!
# `quicksort<Range<usize>>`'s walks and their checks

The ingested code `ProverX64V3Clmul.Bus.Closure10Closure2Closure05.code` over the shared cuts (`QsK.Cuts`, shape
`rng`), its jump table the literal `rngJt`.
Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check: the registers, words and
regions the target cut has under the ghosts `σOf` sets (`edgeOk2`, `callOk2`), the frame's writes in its dirty range
(`covered`), the tail call's frame (`tailOk`). The leaves the facts rule out (the bounds checks' `ud2`) have no check.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.Range

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Contract.Sort
open ProverAsm.Model.Sort (LexLe)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code rngJt (cuts rng) (entry rng).i (entry rng).S

sym_walk wLp := run code rngJt (cuts rng) (lp rng).i (lp rng).S

sym_walk wM3 := run code rngJt (cuts rng) (m3 rng).i (m3 rng).S

sym_walk wAn := run code rngJt (cuts rng) (an rng).i (an rng).S

sym_walk wAnB := run code rngJt (cuts rng) (anB rng).i (anB rng).S

sym_walk wPl0 := run code rngJt (cuts rng) (pl0 rng).i (pl0 rng).S

sym_walk wPl1 := run code rngJt (cuts rng) (pl1 rng).i (pl1 rng).S

sym_walk wPlA := run code rngJt (cuts rng) (plA rng).i (plA rng).S

sym_walk wPe0 := run code rngJt (cuts rng) (pe0 rng).i (pe0 rng).S

sym_walk wPe1 := run code rngJt (cuts rng) (pe1 rng).i (pe1 rng).S

sym_walk wPeA := run code rngJt (cuts rng) (peA rng).i (peA rng).S

sym_walk wM1S := run code rngJt (cuts rng) (m1S rng).i (m1S rng).S

sym_walk wM1A := run code rngJt (cuts rng) (m1A rng).i (m1A rng).S

sym_walk wM2S := run code rngJt (cuts rng) (m2S rng).i (m2S rng).S

sym_walk wM2A := run code rngJt (cuts rng) (m2A rng).i (m2A rng).S

sym_walk wTES := run code rngJt (cuts rng) (tES rng).i (tES rng).S

sym_walk wTEA := run code rngJt (cuts rng) (tEA rng).i (tEA rng).S

sym_walk wTCS := run code rngJt (cuts rng) (tCS rng).i (tCS rng).S

sym_walk wTCA := run code rngJt (cuts rng) (tCA rng).i (tCA rng).S

sym_walk wFs0 := run code rngJt (cuts rng) (fs0 rng).i (fs0 rng).S

sym_walk wFsA := run code rngJt (cuts rng) (fsA rng).i (fsA rng).S

sym_walk wRq := run code rngJt (cuts rng) (rq rng).i (rq rng).S

sym_walk wE1S := run code rngJt (cuts rng) (e1S rng).i (e1S rng).S

sym_walk wE1A := run code rngJt (cuts rng) (e1A rng).i (e1A rng).S

sym_walk wE2S := run code rngJt (cuts rng) (e2S rng).i (e2S rng).S

sym_walk wE2A := run code rngJt (cuts rng) (e2A rng).i (e2A rng).S

sym_walk wUES := run code rngJt (cuts rng) (uES rng).i (uES rng).S

sym_walk wUEA := run code rngJt (cuts rng) (uEA rng).i (uEA rng).S

sym_walk wUCS := run code rngJt (cuts rng) (uCS rng).i (uCS rng).S

sym_walk wUCA := run code rngJt (cuts rng) (uCA rng).i (uCA rng).S

sym_walk wFe0 := run code rngJt (cuts rng) (fe0 rng).i (fe0 rng).S

sym_walk wFeA := run code rngJt (cuts rng) (feA rng).i (feA rng).S

/-! ## The code -/

/-- The ancestor test's condition, `!is_less(ancestor, pivot)`: the pivot's start (region 1) at most the ancestor
pivot's (region 2). -/
def anC : SBool := .not (.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8))

theorem hanC [Kraken.Labels] (E : Env) : anC.eval E = true ↔
    (fun x y : Nat × Nat => x.1 ≤ y.1) ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat)
      ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat) := by
  show (!(SBool.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8)).eval E) = true ↔ _
  rw [ev_ult]
  by_cases h : ((Sym.load 2 0 8).eval E).toNat < ((Sym.load 1 0 8).eval E).toNat
  · rw [decide_eq_true h]
    exact ⟨fun h' => (nomatch h'), fun h' => absurd h (Nat.not_lt.mpr h')⟩
  · rw [decide_eq_false h]
    exact ⟨fun _ => Nat.not_lt.mp h, fun _ => rfl⟩

/-! ## The edges -/

theorem okPl0TES0 : edgeOk2 (σOf (tES rng) wPl0.S0) (pl0 rng) (tES rng) 1 wPl0.S0 (limOf (pl0 rng)) = true := by
  decide +kernel
theorem okPl0TEA0 : edgeOk2 (σOf (tEA rng) wPl0.S0) (pl0 rng) (tEA rng) 1 wPl0.S0 (limOf (pl0 rng)) = true := by
  decide +kernel
theorem okPl0TCS0 : edgeOk2 (σOf (tCS rng) wPl0.S0) (pl0 rng) (tCS rng) 1 wPl0.S0 (limOf (pl0 rng)) = true := by
  decide +kernel
theorem okPl0TCA0 : edgeOk2 (σOf (tCA rng) wPl0.S0) (pl0 rng) (tCA rng) 1 wPl0.S0 (limOf (pl0 rng)) = true := by
  decide +kernel
theorem okPl0M1S1 : edgeOk2 (σOf (m1S rng) wPl0.S1) (pl0 rng) (m1S rng) 1 wPl0.S1 (limOf (pl0 rng)) = true := by
  decide +kernel
theorem okPl0M1A1 : edgeOk2 (σOf (m1A rng) wPl0.S1) (pl0 rng) (m1A rng) 1 wPl0.S1 (limOf (pl0 rng)) = true := by
  decide +kernel
theorem okPl1TES0 : edgeOk2 (σOf (tES rng) wPl1.S0) (pl1 rng) (tES rng) 1 wPl1.S0 (limOf (pl1 rng)) = true := by
  decide +kernel
theorem okPl1TEA0 : edgeOk2 (σOf (tEA rng) wPl1.S0) (pl1 rng) (tEA rng) 1 wPl1.S0 (limOf (pl1 rng)) = true := by
  decide +kernel
theorem okPl1TCS0 : edgeOk2 (σOf (tCS rng) wPl1.S0) (pl1 rng) (tCS rng) 1 wPl1.S0 (limOf (pl1 rng)) = true := by
  decide +kernel
theorem okPl1TCA0 : edgeOk2 (σOf (tCA rng) wPl1.S0) (pl1 rng) (tCA rng) 1 wPl1.S0 (limOf (pl1 rng)) = true := by
  decide +kernel
theorem okPl1M1S1 : edgeOk2 (σOf (m1S rng) wPl1.S1) (pl1 rng) (m1S rng) 1 wPl1.S1 (limOf (pl1 rng)) = true := by
  decide +kernel
theorem okPl1M1A1 : edgeOk2 (σOf (m1A rng) wPl1.S1) (pl1 rng) (m1A rng) 1 wPl1.S1 (limOf (pl1 rng)) = true := by
  decide +kernel
theorem okPlATES0 : edgeOk2 (σOf (tES rng) wPlA.S0) (plA rng) (tES rng) 1 wPlA.S0 (limOf (plA rng)) = true := by
  decide +kernel
theorem okPlATEA0 : edgeOk2 (σOf (tEA rng) wPlA.S0) (plA rng) (tEA rng) 1 wPlA.S0 (limOf (plA rng)) = true := by
  decide +kernel
theorem okPlATCS0 : edgeOk2 (σOf (tCS rng) wPlA.S0) (plA rng) (tCS rng) 1 wPlA.S0 (limOf (plA rng)) = true := by
  decide +kernel
theorem okPlATCA0 : edgeOk2 (σOf (tCA rng) wPlA.S0) (plA rng) (tCA rng) 1 wPlA.S0 (limOf (plA rng)) = true := by
  decide +kernel
theorem okPlAM1S1 : edgeOk2 (σOf (m1S rng) wPlA.S1) (plA rng) (m1S rng) 1 wPlA.S1 (limOf (plA rng)) = true := by
  decide +kernel
theorem okPlAM1A1 : edgeOk2 (σOf (m1A rng) wPlA.S1) (plA rng) (m1A rng) 1 wPlA.S1 (limOf (plA rng)) = true := by
  decide +kernel
theorem okPe0UES0 : edgeOk2 (σOf (uES rng) wPe0.S0) (pe0 rng) (uES rng) 1 wPe0.S0 (limOf (pe0 rng)) = true := by
  decide +kernel
theorem okPe0UEA0 : edgeOk2 (σOf (uEA rng) wPe0.S0) (pe0 rng) (uEA rng) 1 wPe0.S0 (limOf (pe0 rng)) = true := by
  decide +kernel
theorem okPe0UCS0 : edgeOk2 (σOf (uCS rng) wPe0.S0) (pe0 rng) (uCS rng) 1 wPe0.S0 (limOf (pe0 rng)) = true := by
  decide +kernel
theorem okPe0UCA0 : edgeOk2 (σOf (uCA rng) wPe0.S0) (pe0 rng) (uCA rng) 1 wPe0.S0 (limOf (pe0 rng)) = true := by
  decide +kernel
theorem okPe0E1S1 : edgeOk2 (σOf (e1S rng) wPe0.S1) (pe0 rng) (e1S rng) 1 wPe0.S1 (limOf (pe0 rng)) = true := by
  decide +kernel
theorem okPe0E1A1 : edgeOk2 (σOf (e1A rng) wPe0.S1) (pe0 rng) (e1A rng) 1 wPe0.S1 (limOf (pe0 rng)) = true := by
  decide +kernel
theorem okPe1UES0 : edgeOk2 (σOf (uES rng) wPe1.S0) (pe1 rng) (uES rng) 1 wPe1.S0 (limOf (pe1 rng)) = true := by
  decide +kernel
theorem okPe1UEA0 : edgeOk2 (σOf (uEA rng) wPe1.S0) (pe1 rng) (uEA rng) 1 wPe1.S0 (limOf (pe1 rng)) = true := by
  decide +kernel
theorem okPe1UCS0 : edgeOk2 (σOf (uCS rng) wPe1.S0) (pe1 rng) (uCS rng) 1 wPe1.S0 (limOf (pe1 rng)) = true := by
  decide +kernel
theorem okPe1UCA0 : edgeOk2 (σOf (uCA rng) wPe1.S0) (pe1 rng) (uCA rng) 1 wPe1.S0 (limOf (pe1 rng)) = true := by
  decide +kernel
theorem okPe1E1S1 : edgeOk2 (σOf (e1S rng) wPe1.S1) (pe1 rng) (e1S rng) 1 wPe1.S1 (limOf (pe1 rng)) = true := by
  decide +kernel
theorem okPe1E1A1 : edgeOk2 (σOf (e1A rng) wPe1.S1) (pe1 rng) (e1A rng) 1 wPe1.S1 (limOf (pe1 rng)) = true := by
  decide +kernel
theorem okPeAUES0 : edgeOk2 (σOf (uES rng) wPeA.S0) (peA rng) (uES rng) 1 wPeA.S0 (limOf (peA rng)) = true := by
  decide +kernel
theorem okPeAUEA0 : edgeOk2 (σOf (uEA rng) wPeA.S0) (peA rng) (uEA rng) 1 wPeA.S0 (limOf (peA rng)) = true := by
  decide +kernel
theorem okPeAUCS0 : edgeOk2 (σOf (uCS rng) wPeA.S0) (peA rng) (uCS rng) 1 wPeA.S0 (limOf (peA rng)) = true := by
  decide +kernel
theorem okPeAUCA0 : edgeOk2 (σOf (uCA rng) wPeA.S0) (peA rng) (uCA rng) 1 wPeA.S0 (limOf (peA rng)) = true := by
  decide +kernel
theorem okPeAE1S1 : edgeOk2 (σOf (e1S rng) wPeA.S1) (peA rng) (e1S rng) 1 wPeA.S1 (limOf (peA rng)) = true := by
  decide +kernel
theorem okPeAE1A1 : edgeOk2 (σOf (e1A rng) wPeA.S1) (peA rng) (e1A rng) 1 wPeA.S1 (limOf (peA rng)) = true := by
  decide +kernel
theorem okM1SM2S0 : edgeOk2 (σOf (m2S rng) wM1S.S0) (m1S rng) (m2S rng) 1 wM1S.S0 (limOf (m1S rng)) = true := by
  decide +kernel
theorem okM1SM2A0 : edgeOk2 (σOf (m2A rng) wM1S.S0) (m1S rng) (m2A rng) 1 wM1S.S0 (limOf (m1S rng)) = true := by
  decide +kernel
theorem okM1AM2S0 : edgeOk2 (σOf (m2S rng) wM1A.S0) (m1A rng) (m2S rng) 1 wM1A.S0 (limOf (m1A rng)) = true := by
  decide +kernel
theorem okM1AM2A0 : edgeOk2 (σOf (m2A rng) wM1A.S0) (m1A rng) (m2A rng) 1 wM1A.S0 (limOf (m1A rng)) = true := by
  decide +kernel
theorem okM2SM1S0 : edgeOk2 (σOf (m1S rng) wM2S.S0) (m2S rng) (m1S rng) 1 wM2S.S0 (limOf (m2S rng)) = true := by
  decide +kernel
theorem okM2SM1A0 : edgeOk2 (σOf (m1A rng) wM2S.S0) (m2S rng) (m1A rng) 1 wM2S.S0 (limOf (m2S rng)) = true := by
  decide +kernel
theorem okM2STES1 : edgeOk2 (σOf (tES rng) wM2S.S1) (m2S rng) (tES rng) 1 wM2S.S1 (limOf (m2S rng)) = true := by
  decide +kernel
theorem okM2STEA1 : edgeOk2 (σOf (tEA rng) wM2S.S1) (m2S rng) (tEA rng) 1 wM2S.S1 (limOf (m2S rng)) = true := by
  decide +kernel
theorem okM2STCS1 : edgeOk2 (σOf (tCS rng) wM2S.S1) (m2S rng) (tCS rng) 1 wM2S.S1 (limOf (m2S rng)) = true := by
  decide +kernel
theorem okM2STCA1 : edgeOk2 (σOf (tCA rng) wM2S.S1) (m2S rng) (tCA rng) 1 wM2S.S1 (limOf (m2S rng)) = true := by
  decide +kernel
theorem okM2AM1S0 : edgeOk2 (σOf (m1S rng) wM2A.S0) (m2A rng) (m1S rng) 1 wM2A.S0 (limOf (m2A rng)) = true := by
  decide +kernel
theorem okM2AM1A0 : edgeOk2 (σOf (m1A rng) wM2A.S0) (m2A rng) (m1A rng) 1 wM2A.S0 (limOf (m2A rng)) = true := by
  decide +kernel
theorem okM2ATES1 : edgeOk2 (σOf (tES rng) wM2A.S1) (m2A rng) (tES rng) 1 wM2A.S1 (limOf (m2A rng)) = true := by
  decide +kernel
theorem okM2ATEA1 : edgeOk2 (σOf (tEA rng) wM2A.S1) (m2A rng) (tEA rng) 1 wM2A.S1 (limOf (m2A rng)) = true := by
  decide +kernel
theorem okM2ATCS1 : edgeOk2 (σOf (tCS rng) wM2A.S1) (m2A rng) (tCS rng) 1 wM2A.S1 (limOf (m2A rng)) = true := by
  decide +kernel
theorem okM2ATCA1 : edgeOk2 (σOf (tCA rng) wM2A.S1) (m2A rng) (tCA rng) 1 wM2A.S1 (limOf (m2A rng)) = true := by
  decide +kernel
theorem okTESTES0 : edgeOk2 (σOf (tES rng) wTES.S0) (tES rng) (tES rng) 1 wTES.S0 (limOf (tES rng)) = true := by
  decide +kernel
theorem okTESTEA0 : edgeOk2 (σOf (tEA rng) wTES.S0) (tES rng) (tEA rng) 1 wTES.S0 (limOf (tES rng)) = true := by
  decide +kernel
theorem okTESTCS0 : edgeOk2 (σOf (tCS rng) wTES.S0) (tES rng) (tCS rng) 1 wTES.S0 (limOf (tES rng)) = true := by
  decide +kernel
theorem okTESTCA0 : edgeOk2 (σOf (tCA rng) wTES.S0) (tES rng) (tCA rng) 1 wTES.S0 (limOf (tES rng)) = true := by
  decide +kernel
theorem okTESFs01 : edgeOk2 (σOf (fs0 rng) wTES.S1) (tES rng) (fs0 rng) 1 wTES.S1 (limOf (tES rng)) = true := by
  decide +kernel
theorem okTESFsA1 : edgeOk2 (σOf (fsA rng) wTES.S1) (tES rng) (fsA rng) 1 wTES.S1 (limOf (tES rng)) = true := by
  decide +kernel
theorem okTEATES0 : edgeOk2 (σOf (tES rng) wTEA.S0) (tEA rng) (tES rng) 1 wTEA.S0 (limOf (tEA rng)) = true := by
  decide +kernel
theorem okTEATEA0 : edgeOk2 (σOf (tEA rng) wTEA.S0) (tEA rng) (tEA rng) 1 wTEA.S0 (limOf (tEA rng)) = true := by
  decide +kernel
theorem okTEATCS0 : edgeOk2 (σOf (tCS rng) wTEA.S0) (tEA rng) (tCS rng) 1 wTEA.S0 (limOf (tEA rng)) = true := by
  decide +kernel
theorem okTEATCA0 : edgeOk2 (σOf (tCA rng) wTEA.S0) (tEA rng) (tCA rng) 1 wTEA.S0 (limOf (tEA rng)) = true := by
  decide +kernel
theorem okTEAFs01 : edgeOk2 (σOf (fs0 rng) wTEA.S1) (tEA rng) (fs0 rng) 1 wTEA.S1 (limOf (tEA rng)) = true := by
  decide +kernel
theorem okTEAFsA1 : edgeOk2 (σOf (fsA rng) wTEA.S1) (tEA rng) (fsA rng) 1 wTEA.S1 (limOf (tEA rng)) = true := by
  decide +kernel
theorem okTCSTES0 : edgeOk2 (σOf (tES rng) wTCS.S0) (tCS rng) (tES rng) 1 wTCS.S0 (limOf (tCS rng)) = true := by
  decide +kernel
theorem okTCSTEA0 : edgeOk2 (σOf (tEA rng) wTCS.S0) (tCS rng) (tEA rng) 1 wTCS.S0 (limOf (tCS rng)) = true := by
  decide +kernel
theorem okTCSTCS0 : edgeOk2 (σOf (tCS rng) wTCS.S0) (tCS rng) (tCS rng) 1 wTCS.S0 (limOf (tCS rng)) = true := by
  decide +kernel
theorem okTCSTCA0 : edgeOk2 (σOf (tCA rng) wTCS.S0) (tCS rng) (tCA rng) 1 wTCS.S0 (limOf (tCS rng)) = true := by
  decide +kernel
theorem okTCSFs01 : edgeOk2 (σOf (fs0 rng) wTCS.S1) (tCS rng) (fs0 rng) 1 wTCS.S1 (limOf (tCS rng)) = true := by
  decide +kernel
theorem okTCSFsA1 : edgeOk2 (σOf (fsA rng) wTCS.S1) (tCS rng) (fsA rng) 1 wTCS.S1 (limOf (tCS rng)) = true := by
  decide +kernel
theorem okTCATES0 : edgeOk2 (σOf (tES rng) wTCA.S0) (tCA rng) (tES rng) 1 wTCA.S0 (limOf (tCA rng)) = true := by
  decide +kernel
theorem okTCATEA0 : edgeOk2 (σOf (tEA rng) wTCA.S0) (tCA rng) (tEA rng) 1 wTCA.S0 (limOf (tCA rng)) = true := by
  decide +kernel
theorem okTCATCS0 : edgeOk2 (σOf (tCS rng) wTCA.S0) (tCA rng) (tCS rng) 1 wTCA.S0 (limOf (tCA rng)) = true := by
  decide +kernel
theorem okTCATCA0 : edgeOk2 (σOf (tCA rng) wTCA.S0) (tCA rng) (tCA rng) 1 wTCA.S0 (limOf (tCA rng)) = true := by
  decide +kernel
theorem okTCAFs01 : edgeOk2 (σOf (fs0 rng) wTCA.S1) (tCA rng) (fs0 rng) 1 wTCA.S1 (limOf (tCA rng)) = true := by
  decide +kernel
theorem okTCAFsA1 : edgeOk2 (σOf (fsA rng) wTCA.S1) (tCA rng) (fsA rng) 1 wTCA.S1 (limOf (tCA rng)) = true := by
  decide +kernel
theorem okFs0Rq1 :
    callOk2 (σOf (rq rng) wFs0.S1 []) [] [] (fs0 rng) (rq rng) 1 wFs0.S1 (limOf (fs0 rng)) [] [] = true := by
  decide +kernel
theorem okFsARq1 :
    callOk2 (σOf (rq rng) wFsA.S1 []) [] [] (fsA rng) (rq rng) 1 wFsA.S1 (limOf (fsA rng)) [(1, 0, 16)] [] = true := by
  decide +kernel
theorem okRqLp0 : edgeOk2 (σOf (lp rng) wRq.S0) (rq rng) (lp rng) 1 wRq.S0 (limOf (rq rng)) = true := by
  decide +kernel
theorem okRqSs0 : edgeOk2 (σOf (ss rng) wRq.S0) (rq rng) (ss rng) 1 wRq.S0 (limOf (rq rng)) = true := by
  decide +kernel
theorem okE1SE2S0 : edgeOk2 (σOf (e2S rng) wE1S.S0) (e1S rng) (e2S rng) 1 wE1S.S0 (limOf (e1S rng)) = true := by
  decide +kernel
theorem okE1SE2A0 : edgeOk2 (σOf (e2A rng) wE1S.S0) (e1S rng) (e2A rng) 1 wE1S.S0 (limOf (e1S rng)) = true := by
  decide +kernel
theorem okE1AE2S0 : edgeOk2 (σOf (e2S rng) wE1A.S0) (e1A rng) (e2S rng) 1 wE1A.S0 (limOf (e1A rng)) = true := by
  decide +kernel
theorem okE1AE2A0 : edgeOk2 (σOf (e2A rng) wE1A.S0) (e1A rng) (e2A rng) 1 wE1A.S0 (limOf (e1A rng)) = true := by
  decide +kernel
theorem okE2SE1S0 : edgeOk2 (σOf (e1S rng) wE2S.S0) (e2S rng) (e1S rng) 1 wE2S.S0 (limOf (e2S rng)) = true := by
  decide +kernel
theorem okE2SE1A0 : edgeOk2 (σOf (e1A rng) wE2S.S0) (e2S rng) (e1A rng) 1 wE2S.S0 (limOf (e2S rng)) = true := by
  decide +kernel
theorem okE2SUES1 : edgeOk2 (σOf (uES rng) wE2S.S1) (e2S rng) (uES rng) 1 wE2S.S1 (limOf (e2S rng)) = true := by
  decide +kernel
theorem okE2SUEA1 : edgeOk2 (σOf (uEA rng) wE2S.S1) (e2S rng) (uEA rng) 1 wE2S.S1 (limOf (e2S rng)) = true := by
  decide +kernel
theorem okE2SUCS1 : edgeOk2 (σOf (uCS rng) wE2S.S1) (e2S rng) (uCS rng) 1 wE2S.S1 (limOf (e2S rng)) = true := by
  decide +kernel
theorem okE2SUCA1 : edgeOk2 (σOf (uCA rng) wE2S.S1) (e2S rng) (uCA rng) 1 wE2S.S1 (limOf (e2S rng)) = true := by
  decide +kernel
theorem okE2AE1S0 : edgeOk2 (σOf (e1S rng) wE2A.S0) (e2A rng) (e1S rng) 1 wE2A.S0 (limOf (e2A rng)) = true := by
  decide +kernel
theorem okE2AE1A0 : edgeOk2 (σOf (e1A rng) wE2A.S0) (e2A rng) (e1A rng) 1 wE2A.S0 (limOf (e2A rng)) = true := by
  decide +kernel
theorem okE2AUES1 : edgeOk2 (σOf (uES rng) wE2A.S1) (e2A rng) (uES rng) 1 wE2A.S1 (limOf (e2A rng)) = true := by
  decide +kernel
theorem okE2AUEA1 : edgeOk2 (σOf (uEA rng) wE2A.S1) (e2A rng) (uEA rng) 1 wE2A.S1 (limOf (e2A rng)) = true := by
  decide +kernel
theorem okE2AUCS1 : edgeOk2 (σOf (uCS rng) wE2A.S1) (e2A rng) (uCS rng) 1 wE2A.S1 (limOf (e2A rng)) = true := by
  decide +kernel
theorem okE2AUCA1 : edgeOk2 (σOf (uCA rng) wE2A.S1) (e2A rng) (uCA rng) 1 wE2A.S1 (limOf (e2A rng)) = true := by
  decide +kernel
theorem okUESUES0 : edgeOk2 (σOf (uES rng) wUES.S0) (uES rng) (uES rng) 1 wUES.S0 (limOf (uES rng)) = true := by
  decide +kernel
theorem okUESUEA0 : edgeOk2 (σOf (uEA rng) wUES.S0) (uES rng) (uEA rng) 1 wUES.S0 (limOf (uES rng)) = true := by
  decide +kernel
theorem okUESUCS0 : edgeOk2 (σOf (uCS rng) wUES.S0) (uES rng) (uCS rng) 1 wUES.S0 (limOf (uES rng)) = true := by
  decide +kernel
theorem okUESUCA0 : edgeOk2 (σOf (uCA rng) wUES.S0) (uES rng) (uCA rng) 1 wUES.S0 (limOf (uES rng)) = true := by
  decide +kernel
theorem okUESFe01 : edgeOk2 (σOf (fe0 rng) wUES.S1) (uES rng) (fe0 rng) 1 wUES.S1 (limOf (uES rng)) = true := by
  decide +kernel
theorem okUESFeA1 : edgeOk2 (σOf (feA rng) wUES.S1) (uES rng) (feA rng) 1 wUES.S1 (limOf (uES rng)) = true := by
  decide +kernel
theorem okUEAUES0 : edgeOk2 (σOf (uES rng) wUEA.S0) (uEA rng) (uES rng) 1 wUEA.S0 (limOf (uEA rng)) = true := by
  decide +kernel
theorem okUEAUEA0 : edgeOk2 (σOf (uEA rng) wUEA.S0) (uEA rng) (uEA rng) 1 wUEA.S0 (limOf (uEA rng)) = true := by
  decide +kernel
theorem okUEAUCS0 : edgeOk2 (σOf (uCS rng) wUEA.S0) (uEA rng) (uCS rng) 1 wUEA.S0 (limOf (uEA rng)) = true := by
  decide +kernel
theorem okUEAUCA0 : edgeOk2 (σOf (uCA rng) wUEA.S0) (uEA rng) (uCA rng) 1 wUEA.S0 (limOf (uEA rng)) = true := by
  decide +kernel
theorem okUEAFe01 : edgeOk2 (σOf (fe0 rng) wUEA.S1) (uEA rng) (fe0 rng) 1 wUEA.S1 (limOf (uEA rng)) = true := by
  decide +kernel
theorem okUEAFeA1 : edgeOk2 (σOf (feA rng) wUEA.S1) (uEA rng) (feA rng) 1 wUEA.S1 (limOf (uEA rng)) = true := by
  decide +kernel
theorem okUCSUES0 : edgeOk2 (σOf (uES rng) wUCS.S0) (uCS rng) (uES rng) 1 wUCS.S0 (limOf (uCS rng)) = true := by
  decide +kernel
theorem okUCSUEA0 : edgeOk2 (σOf (uEA rng) wUCS.S0) (uCS rng) (uEA rng) 1 wUCS.S0 (limOf (uCS rng)) = true := by
  decide +kernel
theorem okUCSUCS0 : edgeOk2 (σOf (uCS rng) wUCS.S0) (uCS rng) (uCS rng) 1 wUCS.S0 (limOf (uCS rng)) = true := by
  decide +kernel
theorem okUCSUCA0 : edgeOk2 (σOf (uCA rng) wUCS.S0) (uCS rng) (uCA rng) 1 wUCS.S0 (limOf (uCS rng)) = true := by
  decide +kernel
theorem okUCSFe01 : edgeOk2 (σOf (fe0 rng) wUCS.S1) (uCS rng) (fe0 rng) 1 wUCS.S1 (limOf (uCS rng)) = true := by
  decide +kernel
theorem okUCSFeA1 : edgeOk2 (σOf (feA rng) wUCS.S1) (uCS rng) (feA rng) 1 wUCS.S1 (limOf (uCS rng)) = true := by
  decide +kernel
theorem okUCAUES0 : edgeOk2 (σOf (uES rng) wUCA.S0) (uCA rng) (uES rng) 1 wUCA.S0 (limOf (uCA rng)) = true := by
  decide +kernel
theorem okUCAUEA0 : edgeOk2 (σOf (uEA rng) wUCA.S0) (uCA rng) (uEA rng) 1 wUCA.S0 (limOf (uCA rng)) = true := by
  decide +kernel
theorem okUCAUCS0 : edgeOk2 (σOf (uCS rng) wUCA.S0) (uCA rng) (uCS rng) 1 wUCA.S0 (limOf (uCA rng)) = true := by
  decide +kernel
theorem okUCAUCA0 : edgeOk2 (σOf (uCA rng) wUCA.S0) (uCA rng) (uCA rng) 1 wUCA.S0 (limOf (uCA rng)) = true := by
  decide +kernel
theorem okUCAFe01 : edgeOk2 (σOf (fe0 rng) wUCA.S1) (uCA rng) (fe0 rng) 1 wUCA.S1 (limOf (uCA rng)) = true := by
  decide +kernel
theorem okUCAFeA1 : edgeOk2 (σOf (feA rng) wUCA.S1) (uCA rng) (feA rng) 1 wUCA.S1 (limOf (uCA rng)) = true := by
  decide +kernel
theorem okFe0Ss0 : edgeOk2 (σOf (ss rng) wFe0.S0) (fe0 rng) (ss rng) 1 wFe0.S0 (limOf (fe0 rng)) = true := by
  decide +kernel
theorem okFe0Lp0 : edgeOk2 (σOf (lp rng) wFe0.S0) (fe0 rng) (lp rng) 1 wFe0.S0 (limOf (fe0 rng)) = true := by
  decide +kernel
theorem okFeASs0 : edgeOk2 (σOf (ss rng) wFeA.S0) (feA rng) (ss rng) 1 wFeA.S0 (limOf (feA rng)) = true := by
  decide +kernel
theorem okFeALp0 : edgeOk2 (σOf (lp rng) wFeA.S0) (feA rng) (lp rng) 1 wFeA.S0 (limOf (feA rng)) = true := by
  decide +kernel

/-- **The code**, by its walks. -/
def C : Code rng where
  code := code
  jt := rngJt
  lH := heapsortRangeLabel
  lM := median3RangeLabel
  lQ := quicksortRangeLabel
  Le := fun x y => x.1 ≤ y.1
  le_trans := fun _ _ _ => Nat.le_trans
  le_total := fun a b => Nat.le_total a.1 b.1
  anC := anC
  hanC := hanC
  wE := ⟨_, _, wEntry, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wLp := ⟨_, wLp, by decide +kernel⟩
  wM3 := ⟨_, wM3, by decide +kernel⟩
  wAn := ⟨_, wAn, by decide +kernel⟩
  wAnB := ⟨_, wAnB, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.QsK.Range
