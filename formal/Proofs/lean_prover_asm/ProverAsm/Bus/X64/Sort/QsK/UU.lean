module

public import ProverAsm.Bus.X64.Sort.QsK.Edges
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

/-! ## The edges -/

theorem okEntryLp0 : edgeOk2 (σOf (lp uu) wEntry.S0) (entry uu) (lp uu) 1 wEntry.S0 (limOf (entry uu)) = true := by
  decide +kernel
theorem covEntryLp0 :
    ((entry uu).dirty ++ frD uu).all (covered (σOf (lp uu) wEntry.S0) [] (entry uu) (lp uu)) = true := by
  decide +kernel
theorem okEntrySs1 : edgeOk2 (σOf (ss uu) wEntry.S1) (entry uu) (ss uu) 1 wEntry.S1 (limOf (entry uu)) = true := by
  decide +kernel
theorem covEntrySs1 :
    ((entry uu).dirty ++ frD uu).all (covered (σOf (ss uu) wEntry.S1) [] (entry uu) (ss uu)) = true := by
  decide +kernel
theorem okLpTail0 : tailOk 848 (lp uu).toCut wLp.S0 (limOf (lp uu)) = true := by decide +kernel
theorem okLpM31 :
    callOk2 (σOf (m3 uu) wLp.S1 [28]) [(.rax, 28)] [] (lp uu) (m3 uu) 1 wLp.S1 (limOf (lp uu)) [] [] = true := by
  decide +kernel
theorem covLpM31 :
    ((lp uu).dirty ++ frD uu ++ []).all (covered (σOf (m3 uu) wLp.S1 [28]) (exOf [(.rax, 28)] []) (lp uu) (m3 uu)) =
      true := by
  decide +kernel
theorem okLpAn2 : edgeOk2 (σOf (an uu) wLp.S2) (lp uu) (an uu) 1 wLp.S2 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpAn2 : ((lp uu).dirty ++ frD uu).all (covered (σOf (an uu) wLp.S2) [] (lp uu) (an uu)) = true := by
  decide +kernel
theorem okLpAnB2 : edgeOk2 (σOf (anB uu) wLp.S2) (lp uu) (anB uu) 1 wLp.S2 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpAnB2 : ((lp uu).dirty ++ frD uu).all (covered (σOf (anB uu) wLp.S2) [] (lp uu) (anB uu)) = true := by
  decide +kernel
theorem okLpPl02 : edgeOk2 (σOf (pl0 uu) wLp.S2) (lp uu) (pl0 uu) 1 wLp.S2 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpPl02 : ((lp uu).dirty ++ frD uu).all (covered (σOf (pl0 uu) wLp.S2) [] (lp uu) (pl0 uu)) = true := by
  decide +kernel
theorem okLpPl12 : edgeOk2 (σOf (pl1 uu) wLp.S2) (lp uu) (pl1 uu) 1 wLp.S2 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpPl12 : ((lp uu).dirty ++ frD uu).all (covered (σOf (pl1 uu) wLp.S2) [] (lp uu) (pl1 uu)) = true := by
  decide +kernel
theorem okLpPlA2 : edgeOk2 (σOf (plA uu) wLp.S2) (lp uu) (plA uu) 1 wLp.S2 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpPlA2 : ((lp uu).dirty ++ frD uu).all (covered (σOf (plA uu) wLp.S2) [] (lp uu) (plA uu)) = true := by
  decide +kernel
theorem okLpAn3 : edgeOk2 (σOf (an uu) wLp.S3) (lp uu) (an uu) 1 wLp.S3 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpAn3 : ((lp uu).dirty ++ frD uu).all (covered (σOf (an uu) wLp.S3) [] (lp uu) (an uu)) = true := by
  decide +kernel
theorem okLpAnB3 : edgeOk2 (σOf (anB uu) wLp.S3) (lp uu) (anB uu) 1 wLp.S3 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpAnB3 : ((lp uu).dirty ++ frD uu).all (covered (σOf (anB uu) wLp.S3) [] (lp uu) (anB uu)) = true := by
  decide +kernel
theorem okLpPl03 : edgeOk2 (σOf (pl0 uu) wLp.S3) (lp uu) (pl0 uu) 1 wLp.S3 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpPl03 : ((lp uu).dirty ++ frD uu).all (covered (σOf (pl0 uu) wLp.S3) [] (lp uu) (pl0 uu)) = true := by
  decide +kernel
theorem okLpPl13 : edgeOk2 (σOf (pl1 uu) wLp.S3) (lp uu) (pl1 uu) 1 wLp.S3 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpPl13 : ((lp uu).dirty ++ frD uu).all (covered (σOf (pl1 uu) wLp.S3) [] (lp uu) (pl1 uu)) = true := by
  decide +kernel
theorem okLpPlA3 : edgeOk2 (σOf (plA uu) wLp.S3) (lp uu) (plA uu) 1 wLp.S3 (limOf (lp uu)) = true := by
  decide +kernel
theorem covLpPlA3 : ((lp uu).dirty ++ frD uu).all (covered (σOf (plA uu) wLp.S3) [] (lp uu) (plA uu)) = true := by
  decide +kernel
theorem okM3Pl00 : edgeOk2 (σOf (pl0 uu) wM3.S0) (m3 uu) (pl0 uu) 1 wM3.S0 (limOf (m3 uu)) = true := by
  decide +kernel
theorem covM3Pl00 : ((m3 uu).dirty ++ frD uu).all (covered (σOf (pl0 uu) wM3.S0) [] (m3 uu) (pl0 uu)) = true := by
  decide +kernel
theorem okM3Pl10 : edgeOk2 (σOf (pl1 uu) wM3.S0) (m3 uu) (pl1 uu) 1 wM3.S0 (limOf (m3 uu)) = true := by
  decide +kernel
theorem covM3Pl10 : ((m3 uu).dirty ++ frD uu).all (covered (σOf (pl1 uu) wM3.S0) [] (m3 uu) (pl1 uu)) = true := by
  decide +kernel
theorem okM3PlA0 : edgeOk2 (σOf (plA uu) wM3.S0) (m3 uu) (plA uu) 1 wM3.S0 (limOf (m3 uu)) = true := by
  decide +kernel
theorem covM3PlA0 : ((m3 uu).dirty ++ frD uu).all (covered (σOf (plA uu) wM3.S0) [] (m3 uu) (plA uu)) = true := by
  decide +kernel
theorem okM3An0 : edgeOk2 (σOf (an uu) wM3.S0) (m3 uu) (an uu) 1 wM3.S0 (limOf (m3 uu)) = true := by
  decide +kernel
theorem covM3An0 : ((m3 uu).dirty ++ frD uu).all (covered (σOf (an uu) wM3.S0) [] (m3 uu) (an uu)) = true := by
  decide +kernel
theorem okM3AnB0 : edgeOk2 (σOf (anB uu) wM3.S0) (m3 uu) (anB uu) 1 wM3.S0 (limOf (m3 uu)) = true := by
  decide +kernel
theorem covM3AnB0 : ((m3 uu).dirty ++ frD uu).all (covered (σOf (anB uu) wM3.S0) [] (m3 uu) (anB uu)) = true := by
  decide +kernel
theorem okAnPe00 : edgeOk2 (σOf (pe0 uu) wAn.S0) (an uu) (pe0 uu) 1 wAn.S0 (limOf (an uu)) = true := by
  decide +kernel
theorem covAnPe00 : ((an uu).dirty ++ frD uu).all (covered (σOf (pe0 uu) wAn.S0) [] (an uu) (pe0 uu)) = true := by
  decide +kernel
theorem okAnPe10 : edgeOk2 (σOf (pe1 uu) wAn.S0) (an uu) (pe1 uu) 1 wAn.S0 (limOf (an uu)) = true := by
  decide +kernel
theorem covAnPe10 : ((an uu).dirty ++ frD uu).all (covered (σOf (pe1 uu) wAn.S0) [] (an uu) (pe1 uu)) = true := by
  decide +kernel
theorem okAnPeA0 : edgeOk2 (σOf (peA uu) wAn.S0) (an uu) (peA uu) 1 wAn.S0 (limOf (an uu)) = true := by
  decide +kernel
theorem covAnPeA0 : ((an uu).dirty ++ frD uu).all (covered (σOf (peA uu) wAn.S0) [] (an uu) (peA uu)) = true := by
  decide +kernel
theorem okAnPl00 : edgeOk2 (σOf (pl0 uu) wAn.S0) (an uu) (pl0 uu) 1 wAn.S0 (limOf (an uu)) = true := by
  decide +kernel
theorem covAnPl00 : ((an uu).dirty ++ frD uu).all (covered (σOf (pl0 uu) wAn.S0) [] (an uu) (pl0 uu)) = true := by
  decide +kernel
theorem okAnPl10 : edgeOk2 (σOf (pl1 uu) wAn.S0) (an uu) (pl1 uu) 1 wAn.S0 (limOf (an uu)) = true := by
  decide +kernel
theorem covAnPl10 : ((an uu).dirty ++ frD uu).all (covered (σOf (pl1 uu) wAn.S0) [] (an uu) (pl1 uu)) = true := by
  decide +kernel
theorem okAnPlA0 : edgeOk2 (σOf (plA uu) wAn.S0) (an uu) (plA uu) 1 wAn.S0 (limOf (an uu)) = true := by
  decide +kernel
theorem covAnPlA0 : ((an uu).dirty ++ frD uu).all (covered (σOf (plA uu) wAn.S0) [] (an uu) (plA uu)) = true := by
  decide +kernel
theorem okAnBPe00 : edgeOk2 (σOf (pe0 uu) wAnB.S0) (anB uu) (pe0 uu) 1 wAnB.S0 (limOf (anB uu)) = true := by
  decide +kernel
theorem covAnBPe00 : ((anB uu).dirty ++ frD uu).all (covered (σOf (pe0 uu) wAnB.S0) [] (anB uu) (pe0 uu)) = true := by
  decide +kernel
theorem okAnBPe10 : edgeOk2 (σOf (pe1 uu) wAnB.S0) (anB uu) (pe1 uu) 1 wAnB.S0 (limOf (anB uu)) = true := by
  decide +kernel
theorem covAnBPe10 : ((anB uu).dirty ++ frD uu).all (covered (σOf (pe1 uu) wAnB.S0) [] (anB uu) (pe1 uu)) = true := by
  decide +kernel
theorem okAnBPeA0 : edgeOk2 (σOf (peA uu) wAnB.S0) (anB uu) (peA uu) 1 wAnB.S0 (limOf (anB uu)) = true := by
  decide +kernel
theorem covAnBPeA0 : ((anB uu).dirty ++ frD uu).all (covered (σOf (peA uu) wAnB.S0) [] (anB uu) (peA uu)) = true := by
  decide +kernel
theorem okAnBPl00 : edgeOk2 (σOf (pl0 uu) wAnB.S0) (anB uu) (pl0 uu) 1 wAnB.S0 (limOf (anB uu)) = true := by
  decide +kernel
theorem covAnBPl00 : ((anB uu).dirty ++ frD uu).all (covered (σOf (pl0 uu) wAnB.S0) [] (anB uu) (pl0 uu)) = true := by
  decide +kernel
theorem okAnBPl10 : edgeOk2 (σOf (pl1 uu) wAnB.S0) (anB uu) (pl1 uu) 1 wAnB.S0 (limOf (anB uu)) = true := by
  decide +kernel
theorem covAnBPl10 : ((anB uu).dirty ++ frD uu).all (covered (σOf (pl1 uu) wAnB.S0) [] (anB uu) (pl1 uu)) = true := by
  decide +kernel
theorem okAnBPlA0 : edgeOk2 (σOf (plA uu) wAnB.S0) (anB uu) (plA uu) 1 wAnB.S0 (limOf (anB uu)) = true := by
  decide +kernel
theorem covAnBPlA0 : ((anB uu).dirty ++ frD uu).all (covered (σOf (plA uu) wAnB.S0) [] (anB uu) (plA uu)) = true := by
  decide +kernel
theorem okPl0TES0 : edgeOk2 (σOf (tES uu) wPl0.S0) (pl0 uu) (tES uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem covPl0TES0 : ((pl0 uu).dirty ++ frD uu).all (covered (σOf (tES uu) wPl0.S0) [] (pl0 uu) (tES uu)) = true := by
  decide +kernel
theorem okPl0TEA0 : edgeOk2 (σOf (tEA uu) wPl0.S0) (pl0 uu) (tEA uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem covPl0TEA0 : ((pl0 uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wPl0.S0) [] (pl0 uu) (tEA uu)) = true := by
  decide +kernel
theorem okPl0TCS0 : edgeOk2 (σOf (tCS uu) wPl0.S0) (pl0 uu) (tCS uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem covPl0TCS0 : ((pl0 uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wPl0.S0) [] (pl0 uu) (tCS uu)) = true := by
  decide +kernel
theorem okPl0TCA0 : edgeOk2 (σOf (tCA uu) wPl0.S0) (pl0 uu) (tCA uu) 1 wPl0.S0 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem covPl0TCA0 : ((pl0 uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wPl0.S0) [] (pl0 uu) (tCA uu)) = true := by
  decide +kernel
theorem okPl0M1S1 : edgeOk2 (σOf (m1S uu) wPl0.S1) (pl0 uu) (m1S uu) 1 wPl0.S1 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem covPl0M1S1 : ((pl0 uu).dirty ++ frD uu).all (covered (σOf (m1S uu) wPl0.S1) [] (pl0 uu) (m1S uu)) = true := by
  decide +kernel
theorem okPl0M1A1 : edgeOk2 (σOf (m1A uu) wPl0.S1) (pl0 uu) (m1A uu) 1 wPl0.S1 (limOf (pl0 uu)) = true := by
  decide +kernel
theorem covPl0M1A1 : ((pl0 uu).dirty ++ frD uu).all (covered (σOf (m1A uu) wPl0.S1) [] (pl0 uu) (m1A uu)) = true := by
  decide +kernel
theorem okPl1TES0 : edgeOk2 (σOf (tES uu) wPl1.S0) (pl1 uu) (tES uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem covPl1TES0 : ((pl1 uu).dirty ++ frD uu).all (covered (σOf (tES uu) wPl1.S0) [] (pl1 uu) (tES uu)) = true := by
  decide +kernel
theorem okPl1TEA0 : edgeOk2 (σOf (tEA uu) wPl1.S0) (pl1 uu) (tEA uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem covPl1TEA0 : ((pl1 uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wPl1.S0) [] (pl1 uu) (tEA uu)) = true := by
  decide +kernel
theorem okPl1TCS0 : edgeOk2 (σOf (tCS uu) wPl1.S0) (pl1 uu) (tCS uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem covPl1TCS0 : ((pl1 uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wPl1.S0) [] (pl1 uu) (tCS uu)) = true := by
  decide +kernel
theorem okPl1TCA0 : edgeOk2 (σOf (tCA uu) wPl1.S0) (pl1 uu) (tCA uu) 1 wPl1.S0 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem covPl1TCA0 : ((pl1 uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wPl1.S0) [] (pl1 uu) (tCA uu)) = true := by
  decide +kernel
theorem okPl1M1S1 : edgeOk2 (σOf (m1S uu) wPl1.S1) (pl1 uu) (m1S uu) 1 wPl1.S1 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem covPl1M1S1 : ((pl1 uu).dirty ++ frD uu).all (covered (σOf (m1S uu) wPl1.S1) [] (pl1 uu) (m1S uu)) = true := by
  decide +kernel
theorem okPl1M1A1 : edgeOk2 (σOf (m1A uu) wPl1.S1) (pl1 uu) (m1A uu) 1 wPl1.S1 (limOf (pl1 uu)) = true := by
  decide +kernel
theorem covPl1M1A1 : ((pl1 uu).dirty ++ frD uu).all (covered (σOf (m1A uu) wPl1.S1) [] (pl1 uu) (m1A uu)) = true := by
  decide +kernel
theorem okPlATES0 : edgeOk2 (σOf (tES uu) wPlA.S0) (plA uu) (tES uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem covPlATES0 : ((plA uu).dirty ++ frD uu).all (covered (σOf (tES uu) wPlA.S0) [] (plA uu) (tES uu)) = true := by
  decide +kernel
theorem okPlATEA0 : edgeOk2 (σOf (tEA uu) wPlA.S0) (plA uu) (tEA uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem covPlATEA0 : ((plA uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wPlA.S0) [] (plA uu) (tEA uu)) = true := by
  decide +kernel
theorem okPlATCS0 : edgeOk2 (σOf (tCS uu) wPlA.S0) (plA uu) (tCS uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem covPlATCS0 : ((plA uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wPlA.S0) [] (plA uu) (tCS uu)) = true := by
  decide +kernel
theorem okPlATCA0 : edgeOk2 (σOf (tCA uu) wPlA.S0) (plA uu) (tCA uu) 1 wPlA.S0 (limOf (plA uu)) = true := by
  decide +kernel
theorem covPlATCA0 : ((plA uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wPlA.S0) [] (plA uu) (tCA uu)) = true := by
  decide +kernel
theorem okPlAM1S1 : edgeOk2 (σOf (m1S uu) wPlA.S1) (plA uu) (m1S uu) 1 wPlA.S1 (limOf (plA uu)) = true := by
  decide +kernel
theorem covPlAM1S1 : ((plA uu).dirty ++ frD uu).all (covered (σOf (m1S uu) wPlA.S1) [] (plA uu) (m1S uu)) = true := by
  decide +kernel
theorem okPlAM1A1 : edgeOk2 (σOf (m1A uu) wPlA.S1) (plA uu) (m1A uu) 1 wPlA.S1 (limOf (plA uu)) = true := by
  decide +kernel
theorem covPlAM1A1 : ((plA uu).dirty ++ frD uu).all (covered (σOf (m1A uu) wPlA.S1) [] (plA uu) (m1A uu)) = true := by
  decide +kernel
theorem okPe0UES0 : edgeOk2 (σOf (uES uu) wPe0.S0) (pe0 uu) (uES uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem covPe0UES0 : ((pe0 uu).dirty ++ frD uu).all (covered (σOf (uES uu) wPe0.S0) [] (pe0 uu) (uES uu)) = true := by
  decide +kernel
theorem okPe0UEA0 : edgeOk2 (σOf (uEA uu) wPe0.S0) (pe0 uu) (uEA uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem covPe0UEA0 : ((pe0 uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wPe0.S0) [] (pe0 uu) (uEA uu)) = true := by
  decide +kernel
theorem okPe0UCS0 : edgeOk2 (σOf (uCS uu) wPe0.S0) (pe0 uu) (uCS uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem covPe0UCS0 : ((pe0 uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wPe0.S0) [] (pe0 uu) (uCS uu)) = true := by
  decide +kernel
theorem okPe0UCA0 : edgeOk2 (σOf (uCA uu) wPe0.S0) (pe0 uu) (uCA uu) 1 wPe0.S0 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem covPe0UCA0 : ((pe0 uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wPe0.S0) [] (pe0 uu) (uCA uu)) = true := by
  decide +kernel
theorem okPe0E1S1 : edgeOk2 (σOf (e1S uu) wPe0.S1) (pe0 uu) (e1S uu) 1 wPe0.S1 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem covPe0E1S1 : ((pe0 uu).dirty ++ frD uu).all (covered (σOf (e1S uu) wPe0.S1) [] (pe0 uu) (e1S uu)) = true := by
  decide +kernel
theorem okPe0E1A1 : edgeOk2 (σOf (e1A uu) wPe0.S1) (pe0 uu) (e1A uu) 1 wPe0.S1 (limOf (pe0 uu)) = true := by
  decide +kernel
theorem covPe0E1A1 : ((pe0 uu).dirty ++ frD uu).all (covered (σOf (e1A uu) wPe0.S1) [] (pe0 uu) (e1A uu)) = true := by
  decide +kernel
theorem okPe1UES0 : edgeOk2 (σOf (uES uu) wPe1.S0) (pe1 uu) (uES uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem covPe1UES0 : ((pe1 uu).dirty ++ frD uu).all (covered (σOf (uES uu) wPe1.S0) [] (pe1 uu) (uES uu)) = true := by
  decide +kernel
theorem okPe1UEA0 : edgeOk2 (σOf (uEA uu) wPe1.S0) (pe1 uu) (uEA uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem covPe1UEA0 : ((pe1 uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wPe1.S0) [] (pe1 uu) (uEA uu)) = true := by
  decide +kernel
theorem okPe1UCS0 : edgeOk2 (σOf (uCS uu) wPe1.S0) (pe1 uu) (uCS uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem covPe1UCS0 : ((pe1 uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wPe1.S0) [] (pe1 uu) (uCS uu)) = true := by
  decide +kernel
theorem okPe1UCA0 : edgeOk2 (σOf (uCA uu) wPe1.S0) (pe1 uu) (uCA uu) 1 wPe1.S0 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem covPe1UCA0 : ((pe1 uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wPe1.S0) [] (pe1 uu) (uCA uu)) = true := by
  decide +kernel
theorem okPe1E1S1 : edgeOk2 (σOf (e1S uu) wPe1.S1) (pe1 uu) (e1S uu) 1 wPe1.S1 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem covPe1E1S1 : ((pe1 uu).dirty ++ frD uu).all (covered (σOf (e1S uu) wPe1.S1) [] (pe1 uu) (e1S uu)) = true := by
  decide +kernel
theorem okPe1E1A1 : edgeOk2 (σOf (e1A uu) wPe1.S1) (pe1 uu) (e1A uu) 1 wPe1.S1 (limOf (pe1 uu)) = true := by
  decide +kernel
theorem covPe1E1A1 : ((pe1 uu).dirty ++ frD uu).all (covered (σOf (e1A uu) wPe1.S1) [] (pe1 uu) (e1A uu)) = true := by
  decide +kernel
theorem okPeAUES0 : edgeOk2 (σOf (uES uu) wPeA.S0) (peA uu) (uES uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem covPeAUES0 : ((peA uu).dirty ++ frD uu).all (covered (σOf (uES uu) wPeA.S0) [] (peA uu) (uES uu)) = true := by
  decide +kernel
theorem okPeAUEA0 : edgeOk2 (σOf (uEA uu) wPeA.S0) (peA uu) (uEA uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem covPeAUEA0 : ((peA uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wPeA.S0) [] (peA uu) (uEA uu)) = true := by
  decide +kernel
theorem okPeAUCS0 : edgeOk2 (σOf (uCS uu) wPeA.S0) (peA uu) (uCS uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem covPeAUCS0 : ((peA uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wPeA.S0) [] (peA uu) (uCS uu)) = true := by
  decide +kernel
theorem okPeAUCA0 : edgeOk2 (σOf (uCA uu) wPeA.S0) (peA uu) (uCA uu) 1 wPeA.S0 (limOf (peA uu)) = true := by
  decide +kernel
theorem covPeAUCA0 : ((peA uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wPeA.S0) [] (peA uu) (uCA uu)) = true := by
  decide +kernel
theorem okPeAE1S1 : edgeOk2 (σOf (e1S uu) wPeA.S1) (peA uu) (e1S uu) 1 wPeA.S1 (limOf (peA uu)) = true := by
  decide +kernel
theorem covPeAE1S1 : ((peA uu).dirty ++ frD uu).all (covered (σOf (e1S uu) wPeA.S1) [] (peA uu) (e1S uu)) = true := by
  decide +kernel
theorem okPeAE1A1 : edgeOk2 (σOf (e1A uu) wPeA.S1) (peA uu) (e1A uu) 1 wPeA.S1 (limOf (peA uu)) = true := by
  decide +kernel
theorem covPeAE1A1 : ((peA uu).dirty ++ frD uu).all (covered (σOf (e1A uu) wPeA.S1) [] (peA uu) (e1A uu)) = true := by
  decide +kernel
theorem okM1SM2S0 : edgeOk2 (σOf (m2S uu) wM1S.S0) (m1S uu) (m2S uu) 1 wM1S.S0 (limOf (m1S uu)) = true := by
  decide +kernel
theorem covM1SM2S0 : ((m1S uu).dirty ++ frD uu).all (covered (σOf (m2S uu) wM1S.S0) [] (m1S uu) (m2S uu)) = true := by
  decide +kernel
theorem okM1SM2A0 : edgeOk2 (σOf (m2A uu) wM1S.S0) (m1S uu) (m2A uu) 1 wM1S.S0 (limOf (m1S uu)) = true := by
  decide +kernel
theorem covM1SM2A0 : ((m1S uu).dirty ++ frD uu).all (covered (σOf (m2A uu) wM1S.S0) [] (m1S uu) (m2A uu)) = true := by
  decide +kernel
theorem okM1AM2S0 : edgeOk2 (σOf (m2S uu) wM1A.S0) (m1A uu) (m2S uu) 1 wM1A.S0 (limOf (m1A uu)) = true := by
  decide +kernel
theorem covM1AM2S0 : ((m1A uu).dirty ++ frD uu).all (covered (σOf (m2S uu) wM1A.S0) [] (m1A uu) (m2S uu)) = true := by
  decide +kernel
theorem okM1AM2A0 : edgeOk2 (σOf (m2A uu) wM1A.S0) (m1A uu) (m2A uu) 1 wM1A.S0 (limOf (m1A uu)) = true := by
  decide +kernel
theorem covM1AM2A0 : ((m1A uu).dirty ++ frD uu).all (covered (σOf (m2A uu) wM1A.S0) [] (m1A uu) (m2A uu)) = true := by
  decide +kernel
theorem okM2SM1S0 : edgeOk2 (σOf (m1S uu) wM2S.S0) (m2S uu) (m1S uu) 1 wM2S.S0 (limOf (m2S uu)) = true := by
  decide +kernel
theorem covM2SM1S0 : ((m2S uu).dirty ++ frD uu).all (covered (σOf (m1S uu) wM2S.S0) [] (m2S uu) (m1S uu)) = true := by
  decide +kernel
theorem okM2SM1A0 : edgeOk2 (σOf (m1A uu) wM2S.S0) (m2S uu) (m1A uu) 1 wM2S.S0 (limOf (m2S uu)) = true := by
  decide +kernel
theorem covM2SM1A0 : ((m2S uu).dirty ++ frD uu).all (covered (σOf (m1A uu) wM2S.S0) [] (m2S uu) (m1A uu)) = true := by
  decide +kernel
theorem okM2STES1 : edgeOk2 (σOf (tES uu) wM2S.S1) (m2S uu) (tES uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem covM2STES1 : ((m2S uu).dirty ++ frD uu).all (covered (σOf (tES uu) wM2S.S1) [] (m2S uu) (tES uu)) = true := by
  decide +kernel
theorem okM2STEA1 : edgeOk2 (σOf (tEA uu) wM2S.S1) (m2S uu) (tEA uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem covM2STEA1 : ((m2S uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wM2S.S1) [] (m2S uu) (tEA uu)) = true := by
  decide +kernel
theorem okM2STCS1 : edgeOk2 (σOf (tCS uu) wM2S.S1) (m2S uu) (tCS uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem covM2STCS1 : ((m2S uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wM2S.S1) [] (m2S uu) (tCS uu)) = true := by
  decide +kernel
theorem okM2STCA1 : edgeOk2 (σOf (tCA uu) wM2S.S1) (m2S uu) (tCA uu) 1 wM2S.S1 (limOf (m2S uu)) = true := by
  decide +kernel
theorem covM2STCA1 : ((m2S uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wM2S.S1) [] (m2S uu) (tCA uu)) = true := by
  decide +kernel
theorem okM2AM1S0 : edgeOk2 (σOf (m1S uu) wM2A.S0) (m2A uu) (m1S uu) 1 wM2A.S0 (limOf (m2A uu)) = true := by
  decide +kernel
theorem covM2AM1S0 : ((m2A uu).dirty ++ frD uu).all (covered (σOf (m1S uu) wM2A.S0) [] (m2A uu) (m1S uu)) = true := by
  decide +kernel
theorem okM2AM1A0 : edgeOk2 (σOf (m1A uu) wM2A.S0) (m2A uu) (m1A uu) 1 wM2A.S0 (limOf (m2A uu)) = true := by
  decide +kernel
theorem covM2AM1A0 : ((m2A uu).dirty ++ frD uu).all (covered (σOf (m1A uu) wM2A.S0) [] (m2A uu) (m1A uu)) = true := by
  decide +kernel
theorem okM2ATES1 : edgeOk2 (σOf (tES uu) wM2A.S1) (m2A uu) (tES uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem covM2ATES1 : ((m2A uu).dirty ++ frD uu).all (covered (σOf (tES uu) wM2A.S1) [] (m2A uu) (tES uu)) = true := by
  decide +kernel
theorem okM2ATEA1 : edgeOk2 (σOf (tEA uu) wM2A.S1) (m2A uu) (tEA uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem covM2ATEA1 : ((m2A uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wM2A.S1) [] (m2A uu) (tEA uu)) = true := by
  decide +kernel
theorem okM2ATCS1 : edgeOk2 (σOf (tCS uu) wM2A.S1) (m2A uu) (tCS uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem covM2ATCS1 : ((m2A uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wM2A.S1) [] (m2A uu) (tCS uu)) = true := by
  decide +kernel
theorem okM2ATCA1 : edgeOk2 (σOf (tCA uu) wM2A.S1) (m2A uu) (tCA uu) 1 wM2A.S1 (limOf (m2A uu)) = true := by
  decide +kernel
theorem covM2ATCA1 : ((m2A uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wM2A.S1) [] (m2A uu) (tCA uu)) = true := by
  decide +kernel
theorem okTESTES0 : edgeOk2 (σOf (tES uu) wTES.S0) (tES uu) (tES uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem covTESTES0 : ((tES uu).dirty ++ frD uu).all (covered (σOf (tES uu) wTES.S0) [] (tES uu) (tES uu)) = true := by
  decide +kernel
theorem okTESTEA0 : edgeOk2 (σOf (tEA uu) wTES.S0) (tES uu) (tEA uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem covTESTEA0 : ((tES uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wTES.S0) [] (tES uu) (tEA uu)) = true := by
  decide +kernel
theorem okTESTCS0 : edgeOk2 (σOf (tCS uu) wTES.S0) (tES uu) (tCS uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem covTESTCS0 : ((tES uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wTES.S0) [] (tES uu) (tCS uu)) = true := by
  decide +kernel
theorem okTESTCA0 : edgeOk2 (σOf (tCA uu) wTES.S0) (tES uu) (tCA uu) 1 wTES.S0 (limOf (tES uu)) = true := by
  decide +kernel
theorem covTESTCA0 : ((tES uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wTES.S0) [] (tES uu) (tCA uu)) = true := by
  decide +kernel
theorem okTESFs01 : edgeOk2 (σOf (fs0 uu) wTES.S1) (tES uu) (fs0 uu) 1 wTES.S1 (limOf (tES uu)) = true := by
  decide +kernel
theorem covTESFs01 : ((tES uu).dirty ++ frD uu).all (covered (σOf (fs0 uu) wTES.S1) [] (tES uu) (fs0 uu)) = true := by
  decide +kernel
theorem okTESFsA1 : edgeOk2 (σOf (fsA uu) wTES.S1) (tES uu) (fsA uu) 1 wTES.S1 (limOf (tES uu)) = true := by
  decide +kernel
theorem covTESFsA1 : ((tES uu).dirty ++ frD uu).all (covered (σOf (fsA uu) wTES.S1) [] (tES uu) (fsA uu)) = true := by
  decide +kernel
theorem okTEATES0 : edgeOk2 (σOf (tES uu) wTEA.S0) (tEA uu) (tES uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem covTEATES0 : ((tEA uu).dirty ++ frD uu).all (covered (σOf (tES uu) wTEA.S0) [] (tEA uu) (tES uu)) = true := by
  decide +kernel
theorem okTEATEA0 : edgeOk2 (σOf (tEA uu) wTEA.S0) (tEA uu) (tEA uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem covTEATEA0 : ((tEA uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wTEA.S0) [] (tEA uu) (tEA uu)) = true := by
  decide +kernel
theorem okTEATCS0 : edgeOk2 (σOf (tCS uu) wTEA.S0) (tEA uu) (tCS uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem covTEATCS0 : ((tEA uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wTEA.S0) [] (tEA uu) (tCS uu)) = true := by
  decide +kernel
theorem okTEATCA0 : edgeOk2 (σOf (tCA uu) wTEA.S0) (tEA uu) (tCA uu) 1 wTEA.S0 (limOf (tEA uu)) = true := by
  decide +kernel
theorem covTEATCA0 : ((tEA uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wTEA.S0) [] (tEA uu) (tCA uu)) = true := by
  decide +kernel
theorem okTEAFs01 : edgeOk2 (σOf (fs0 uu) wTEA.S1) (tEA uu) (fs0 uu) 1 wTEA.S1 (limOf (tEA uu)) = true := by
  decide +kernel
theorem covTEAFs01 : ((tEA uu).dirty ++ frD uu).all (covered (σOf (fs0 uu) wTEA.S1) [] (tEA uu) (fs0 uu)) = true := by
  decide +kernel
theorem okTEAFsA1 : edgeOk2 (σOf (fsA uu) wTEA.S1) (tEA uu) (fsA uu) 1 wTEA.S1 (limOf (tEA uu)) = true := by
  decide +kernel
theorem covTEAFsA1 : ((tEA uu).dirty ++ frD uu).all (covered (σOf (fsA uu) wTEA.S1) [] (tEA uu) (fsA uu)) = true := by
  decide +kernel
theorem okTCSTES0 : edgeOk2 (σOf (tES uu) wTCS.S0) (tCS uu) (tES uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem covTCSTES0 : ((tCS uu).dirty ++ frD uu).all (covered (σOf (tES uu) wTCS.S0) [] (tCS uu) (tES uu)) = true := by
  decide +kernel
theorem okTCSTEA0 : edgeOk2 (σOf (tEA uu) wTCS.S0) (tCS uu) (tEA uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem covTCSTEA0 : ((tCS uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wTCS.S0) [] (tCS uu) (tEA uu)) = true := by
  decide +kernel
theorem okTCSTCS0 : edgeOk2 (σOf (tCS uu) wTCS.S0) (tCS uu) (tCS uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem covTCSTCS0 : ((tCS uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wTCS.S0) [] (tCS uu) (tCS uu)) = true := by
  decide +kernel
theorem okTCSTCA0 : edgeOk2 (σOf (tCA uu) wTCS.S0) (tCS uu) (tCA uu) 1 wTCS.S0 (limOf (tCS uu)) = true := by
  decide +kernel
theorem covTCSTCA0 : ((tCS uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wTCS.S0) [] (tCS uu) (tCA uu)) = true := by
  decide +kernel
theorem okTCSFs01 : edgeOk2 (σOf (fs0 uu) wTCS.S1) (tCS uu) (fs0 uu) 1 wTCS.S1 (limOf (tCS uu)) = true := by
  decide +kernel
theorem covTCSFs01 : ((tCS uu).dirty ++ frD uu).all (covered (σOf (fs0 uu) wTCS.S1) [] (tCS uu) (fs0 uu)) = true := by
  decide +kernel
theorem okTCSFsA1 : edgeOk2 (σOf (fsA uu) wTCS.S1) (tCS uu) (fsA uu) 1 wTCS.S1 (limOf (tCS uu)) = true := by
  decide +kernel
theorem covTCSFsA1 : ((tCS uu).dirty ++ frD uu).all (covered (σOf (fsA uu) wTCS.S1) [] (tCS uu) (fsA uu)) = true := by
  decide +kernel
theorem okTCATES0 : edgeOk2 (σOf (tES uu) wTCA.S0) (tCA uu) (tES uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem covTCATES0 : ((tCA uu).dirty ++ frD uu).all (covered (σOf (tES uu) wTCA.S0) [] (tCA uu) (tES uu)) = true := by
  decide +kernel
theorem okTCATEA0 : edgeOk2 (σOf (tEA uu) wTCA.S0) (tCA uu) (tEA uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem covTCATEA0 : ((tCA uu).dirty ++ frD uu).all (covered (σOf (tEA uu) wTCA.S0) [] (tCA uu) (tEA uu)) = true := by
  decide +kernel
theorem okTCATCS0 : edgeOk2 (σOf (tCS uu) wTCA.S0) (tCA uu) (tCS uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem covTCATCS0 : ((tCA uu).dirty ++ frD uu).all (covered (σOf (tCS uu) wTCA.S0) [] (tCA uu) (tCS uu)) = true := by
  decide +kernel
theorem okTCATCA0 : edgeOk2 (σOf (tCA uu) wTCA.S0) (tCA uu) (tCA uu) 1 wTCA.S0 (limOf (tCA uu)) = true := by
  decide +kernel
theorem covTCATCA0 : ((tCA uu).dirty ++ frD uu).all (covered (σOf (tCA uu) wTCA.S0) [] (tCA uu) (tCA uu)) = true := by
  decide +kernel
theorem okTCAFs01 : edgeOk2 (σOf (fs0 uu) wTCA.S1) (tCA uu) (fs0 uu) 1 wTCA.S1 (limOf (tCA uu)) = true := by
  decide +kernel
theorem covTCAFs01 : ((tCA uu).dirty ++ frD uu).all (covered (σOf (fs0 uu) wTCA.S1) [] (tCA uu) (fs0 uu)) = true := by
  decide +kernel
theorem okTCAFsA1 : edgeOk2 (σOf (fsA uu) wTCA.S1) (tCA uu) (fsA uu) 1 wTCA.S1 (limOf (tCA uu)) = true := by
  decide +kernel
theorem covTCAFsA1 : ((tCA uu).dirty ++ frD uu).all (covered (σOf (fsA uu) wTCA.S1) [] (tCA uu) (fsA uu)) = true := by
  decide +kernel
theorem okFs0Rq1 : callOk2 (σOf (rq uu) wFs0.S1 []) [] [] (fs0 uu) (rq uu) 1 wFs0.S1 (limOf (fs0 uu)) [] [] = true := by
  decide +kernel
theorem covFs0Rq1 :
    ((fs0 uu).dirty ++ frD uu ++ []).all (covered (σOf (rq uu) wFs0.S1 []) (exOf [] []) (fs0 uu) (rq uu)) = true := by
  decide +kernel
theorem okFsARq1 :
    callOk2 (σOf (rq uu) wFsA.S1 []) [] [] (fsA uu) (rq uu) 1 wFsA.S1 (limOf (fsA uu)) [(1, 0, 16)] [] = true := by
  decide +kernel
theorem covFsARq1 :
    ((fsA uu).dirty ++ frD uu ++ []).all (covered (σOf (rq uu) wFsA.S1 []) (exOf [] []) (fsA uu) (rq uu)) = true := by
  decide +kernel
theorem okRqLp0 : edgeOk2 (σOf (lp uu) wRq.S0) (rq uu) (lp uu) 1 wRq.S0 (limOf (rq uu)) = true := by
  decide +kernel
theorem covRqLp0 : ((rq uu).dirty ++ frD uu).all (covered (σOf (lp uu) wRq.S0) [] (rq uu) (lp uu)) = true := by
  decide +kernel
theorem okRqSs0 : edgeOk2 (σOf (ss uu) wRq.S0) (rq uu) (ss uu) 1 wRq.S0 (limOf (rq uu)) = true := by
  decide +kernel
theorem covRqSs0 : ((rq uu).dirty ++ frD uu).all (covered (σOf (ss uu) wRq.S0) [] (rq uu) (ss uu)) = true := by
  decide +kernel
theorem okE1SE2S0 : edgeOk2 (σOf (e2S uu) wE1S.S0) (e1S uu) (e2S uu) 1 wE1S.S0 (limOf (e1S uu)) = true := by
  decide +kernel
theorem covE1SE2S0 : ((e1S uu).dirty ++ frD uu).all (covered (σOf (e2S uu) wE1S.S0) [] (e1S uu) (e2S uu)) = true := by
  decide +kernel
theorem okE1SE2A0 : edgeOk2 (σOf (e2A uu) wE1S.S0) (e1S uu) (e2A uu) 1 wE1S.S0 (limOf (e1S uu)) = true := by
  decide +kernel
theorem covE1SE2A0 : ((e1S uu).dirty ++ frD uu).all (covered (σOf (e2A uu) wE1S.S0) [] (e1S uu) (e2A uu)) = true := by
  decide +kernel
theorem okE1AE2S0 : edgeOk2 (σOf (e2S uu) wE1A.S0) (e1A uu) (e2S uu) 1 wE1A.S0 (limOf (e1A uu)) = true := by
  decide +kernel
theorem covE1AE2S0 : ((e1A uu).dirty ++ frD uu).all (covered (σOf (e2S uu) wE1A.S0) [] (e1A uu) (e2S uu)) = true := by
  decide +kernel
theorem okE1AE2A0 : edgeOk2 (σOf (e2A uu) wE1A.S0) (e1A uu) (e2A uu) 1 wE1A.S0 (limOf (e1A uu)) = true := by
  decide +kernel
theorem covE1AE2A0 : ((e1A uu).dirty ++ frD uu).all (covered (σOf (e2A uu) wE1A.S0) [] (e1A uu) (e2A uu)) = true := by
  decide +kernel
theorem okE2SE1S0 : edgeOk2 (σOf (e1S uu) wE2S.S0) (e2S uu) (e1S uu) 1 wE2S.S0 (limOf (e2S uu)) = true := by
  decide +kernel
theorem covE2SE1S0 : ((e2S uu).dirty ++ frD uu).all (covered (σOf (e1S uu) wE2S.S0) [] (e2S uu) (e1S uu)) = true := by
  decide +kernel
theorem okE2SE1A0 : edgeOk2 (σOf (e1A uu) wE2S.S0) (e2S uu) (e1A uu) 1 wE2S.S0 (limOf (e2S uu)) = true := by
  decide +kernel
theorem covE2SE1A0 : ((e2S uu).dirty ++ frD uu).all (covered (σOf (e1A uu) wE2S.S0) [] (e2S uu) (e1A uu)) = true := by
  decide +kernel
theorem okE2SUES1 : edgeOk2 (σOf (uES uu) wE2S.S1) (e2S uu) (uES uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem covE2SUES1 : ((e2S uu).dirty ++ frD uu).all (covered (σOf (uES uu) wE2S.S1) [] (e2S uu) (uES uu)) = true := by
  decide +kernel
theorem okE2SUEA1 : edgeOk2 (σOf (uEA uu) wE2S.S1) (e2S uu) (uEA uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem covE2SUEA1 : ((e2S uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wE2S.S1) [] (e2S uu) (uEA uu)) = true := by
  decide +kernel
theorem okE2SUCS1 : edgeOk2 (σOf (uCS uu) wE2S.S1) (e2S uu) (uCS uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem covE2SUCS1 : ((e2S uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wE2S.S1) [] (e2S uu) (uCS uu)) = true := by
  decide +kernel
theorem okE2SUCA1 : edgeOk2 (σOf (uCA uu) wE2S.S1) (e2S uu) (uCA uu) 1 wE2S.S1 (limOf (e2S uu)) = true := by
  decide +kernel
theorem covE2SUCA1 : ((e2S uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wE2S.S1) [] (e2S uu) (uCA uu)) = true := by
  decide +kernel
theorem okE2AE1S0 : edgeOk2 (σOf (e1S uu) wE2A.S0) (e2A uu) (e1S uu) 1 wE2A.S0 (limOf (e2A uu)) = true := by
  decide +kernel
theorem covE2AE1S0 : ((e2A uu).dirty ++ frD uu).all (covered (σOf (e1S uu) wE2A.S0) [] (e2A uu) (e1S uu)) = true := by
  decide +kernel
theorem okE2AE1A0 : edgeOk2 (σOf (e1A uu) wE2A.S0) (e2A uu) (e1A uu) 1 wE2A.S0 (limOf (e2A uu)) = true := by
  decide +kernel
theorem covE2AE1A0 : ((e2A uu).dirty ++ frD uu).all (covered (σOf (e1A uu) wE2A.S0) [] (e2A uu) (e1A uu)) = true := by
  decide +kernel
theorem okE2AUES1 : edgeOk2 (σOf (uES uu) wE2A.S1) (e2A uu) (uES uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem covE2AUES1 : ((e2A uu).dirty ++ frD uu).all (covered (σOf (uES uu) wE2A.S1) [] (e2A uu) (uES uu)) = true := by
  decide +kernel
theorem okE2AUEA1 : edgeOk2 (σOf (uEA uu) wE2A.S1) (e2A uu) (uEA uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem covE2AUEA1 : ((e2A uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wE2A.S1) [] (e2A uu) (uEA uu)) = true := by
  decide +kernel
theorem okE2AUCS1 : edgeOk2 (σOf (uCS uu) wE2A.S1) (e2A uu) (uCS uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem covE2AUCS1 : ((e2A uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wE2A.S1) [] (e2A uu) (uCS uu)) = true := by
  decide +kernel
theorem okE2AUCA1 : edgeOk2 (σOf (uCA uu) wE2A.S1) (e2A uu) (uCA uu) 1 wE2A.S1 (limOf (e2A uu)) = true := by
  decide +kernel
theorem covE2AUCA1 : ((e2A uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wE2A.S1) [] (e2A uu) (uCA uu)) = true := by
  decide +kernel
theorem okUESUES0 : edgeOk2 (σOf (uES uu) wUES.S0) (uES uu) (uES uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem covUESUES0 : ((uES uu).dirty ++ frD uu).all (covered (σOf (uES uu) wUES.S0) [] (uES uu) (uES uu)) = true := by
  decide +kernel
theorem okUESUEA0 : edgeOk2 (σOf (uEA uu) wUES.S0) (uES uu) (uEA uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem covUESUEA0 : ((uES uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wUES.S0) [] (uES uu) (uEA uu)) = true := by
  decide +kernel
theorem okUESUCS0 : edgeOk2 (σOf (uCS uu) wUES.S0) (uES uu) (uCS uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem covUESUCS0 : ((uES uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wUES.S0) [] (uES uu) (uCS uu)) = true := by
  decide +kernel
theorem okUESUCA0 : edgeOk2 (σOf (uCA uu) wUES.S0) (uES uu) (uCA uu) 1 wUES.S0 (limOf (uES uu)) = true := by
  decide +kernel
theorem covUESUCA0 : ((uES uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wUES.S0) [] (uES uu) (uCA uu)) = true := by
  decide +kernel
theorem okUESFe01 : edgeOk2 (σOf (fe0 uu) wUES.S1) (uES uu) (fe0 uu) 1 wUES.S1 (limOf (uES uu)) = true := by
  decide +kernel
theorem covUESFe01 : ((uES uu).dirty ++ frD uu).all (covered (σOf (fe0 uu) wUES.S1) [] (uES uu) (fe0 uu)) = true := by
  decide +kernel
theorem okUESFeA1 : edgeOk2 (σOf (feA uu) wUES.S1) (uES uu) (feA uu) 1 wUES.S1 (limOf (uES uu)) = true := by
  decide +kernel
theorem covUESFeA1 : ((uES uu).dirty ++ frD uu).all (covered (σOf (feA uu) wUES.S1) [] (uES uu) (feA uu)) = true := by
  decide +kernel
theorem okUEAUES0 : edgeOk2 (σOf (uES uu) wUEA.S0) (uEA uu) (uES uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem covUEAUES0 : ((uEA uu).dirty ++ frD uu).all (covered (σOf (uES uu) wUEA.S0) [] (uEA uu) (uES uu)) = true := by
  decide +kernel
theorem okUEAUEA0 : edgeOk2 (σOf (uEA uu) wUEA.S0) (uEA uu) (uEA uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem covUEAUEA0 : ((uEA uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wUEA.S0) [] (uEA uu) (uEA uu)) = true := by
  decide +kernel
theorem okUEAUCS0 : edgeOk2 (σOf (uCS uu) wUEA.S0) (uEA uu) (uCS uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem covUEAUCS0 : ((uEA uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wUEA.S0) [] (uEA uu) (uCS uu)) = true := by
  decide +kernel
theorem okUEAUCA0 : edgeOk2 (σOf (uCA uu) wUEA.S0) (uEA uu) (uCA uu) 1 wUEA.S0 (limOf (uEA uu)) = true := by
  decide +kernel
theorem covUEAUCA0 : ((uEA uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wUEA.S0) [] (uEA uu) (uCA uu)) = true := by
  decide +kernel
theorem okUEAFe01 : edgeOk2 (σOf (fe0 uu) wUEA.S1) (uEA uu) (fe0 uu) 1 wUEA.S1 (limOf (uEA uu)) = true := by
  decide +kernel
theorem covUEAFe01 : ((uEA uu).dirty ++ frD uu).all (covered (σOf (fe0 uu) wUEA.S1) [] (uEA uu) (fe0 uu)) = true := by
  decide +kernel
theorem okUEAFeA1 : edgeOk2 (σOf (feA uu) wUEA.S1) (uEA uu) (feA uu) 1 wUEA.S1 (limOf (uEA uu)) = true := by
  decide +kernel
theorem covUEAFeA1 : ((uEA uu).dirty ++ frD uu).all (covered (σOf (feA uu) wUEA.S1) [] (uEA uu) (feA uu)) = true := by
  decide +kernel
theorem okUCSUES0 : edgeOk2 (σOf (uES uu) wUCS.S0) (uCS uu) (uES uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem covUCSUES0 : ((uCS uu).dirty ++ frD uu).all (covered (σOf (uES uu) wUCS.S0) [] (uCS uu) (uES uu)) = true := by
  decide +kernel
theorem okUCSUEA0 : edgeOk2 (σOf (uEA uu) wUCS.S0) (uCS uu) (uEA uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem covUCSUEA0 : ((uCS uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wUCS.S0) [] (uCS uu) (uEA uu)) = true := by
  decide +kernel
theorem okUCSUCS0 : edgeOk2 (σOf (uCS uu) wUCS.S0) (uCS uu) (uCS uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem covUCSUCS0 : ((uCS uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wUCS.S0) [] (uCS uu) (uCS uu)) = true := by
  decide +kernel
theorem okUCSUCA0 : edgeOk2 (σOf (uCA uu) wUCS.S0) (uCS uu) (uCA uu) 1 wUCS.S0 (limOf (uCS uu)) = true := by
  decide +kernel
theorem covUCSUCA0 : ((uCS uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wUCS.S0) [] (uCS uu) (uCA uu)) = true := by
  decide +kernel
theorem okUCSFe01 : edgeOk2 (σOf (fe0 uu) wUCS.S1) (uCS uu) (fe0 uu) 1 wUCS.S1 (limOf (uCS uu)) = true := by
  decide +kernel
theorem covUCSFe01 : ((uCS uu).dirty ++ frD uu).all (covered (σOf (fe0 uu) wUCS.S1) [] (uCS uu) (fe0 uu)) = true := by
  decide +kernel
theorem okUCSFeA1 : edgeOk2 (σOf (feA uu) wUCS.S1) (uCS uu) (feA uu) 1 wUCS.S1 (limOf (uCS uu)) = true := by
  decide +kernel
theorem covUCSFeA1 : ((uCS uu).dirty ++ frD uu).all (covered (σOf (feA uu) wUCS.S1) [] (uCS uu) (feA uu)) = true := by
  decide +kernel
theorem okUCAUES0 : edgeOk2 (σOf (uES uu) wUCA.S0) (uCA uu) (uES uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem covUCAUES0 : ((uCA uu).dirty ++ frD uu).all (covered (σOf (uES uu) wUCA.S0) [] (uCA uu) (uES uu)) = true := by
  decide +kernel
theorem okUCAUEA0 : edgeOk2 (σOf (uEA uu) wUCA.S0) (uCA uu) (uEA uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem covUCAUEA0 : ((uCA uu).dirty ++ frD uu).all (covered (σOf (uEA uu) wUCA.S0) [] (uCA uu) (uEA uu)) = true := by
  decide +kernel
theorem okUCAUCS0 : edgeOk2 (σOf (uCS uu) wUCA.S0) (uCA uu) (uCS uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem covUCAUCS0 : ((uCA uu).dirty ++ frD uu).all (covered (σOf (uCS uu) wUCA.S0) [] (uCA uu) (uCS uu)) = true := by
  decide +kernel
theorem okUCAUCA0 : edgeOk2 (σOf (uCA uu) wUCA.S0) (uCA uu) (uCA uu) 1 wUCA.S0 (limOf (uCA uu)) = true := by
  decide +kernel
theorem covUCAUCA0 : ((uCA uu).dirty ++ frD uu).all (covered (σOf (uCA uu) wUCA.S0) [] (uCA uu) (uCA uu)) = true := by
  decide +kernel
theorem okUCAFe01 : edgeOk2 (σOf (fe0 uu) wUCA.S1) (uCA uu) (fe0 uu) 1 wUCA.S1 (limOf (uCA uu)) = true := by
  decide +kernel
theorem covUCAFe01 : ((uCA uu).dirty ++ frD uu).all (covered (σOf (fe0 uu) wUCA.S1) [] (uCA uu) (fe0 uu)) = true := by
  decide +kernel
theorem okUCAFeA1 : edgeOk2 (σOf (feA uu) wUCA.S1) (uCA uu) (feA uu) 1 wUCA.S1 (limOf (uCA uu)) = true := by
  decide +kernel
theorem covUCAFeA1 : ((uCA uu).dirty ++ frD uu).all (covered (σOf (feA uu) wUCA.S1) [] (uCA uu) (feA uu)) = true := by
  decide +kernel
theorem okFe0Ss0 : edgeOk2 (σOf (ss uu) wFe0.S0) (fe0 uu) (ss uu) 1 wFe0.S0 (limOf (fe0 uu)) = true := by
  decide +kernel
theorem covFe0Ss0 : ((fe0 uu).dirty ++ frD uu).all (covered (σOf (ss uu) wFe0.S0) [] (fe0 uu) (ss uu)) = true := by
  decide +kernel
theorem okFe0Lp0 : edgeOk2 (σOf (lp uu) wFe0.S0) (fe0 uu) (lp uu) 1 wFe0.S0 (limOf (fe0 uu)) = true := by
  decide +kernel
theorem covFe0Lp0 : ((fe0 uu).dirty ++ frD uu).all (covered (σOf (lp uu) wFe0.S0) [] (fe0 uu) (lp uu)) = true := by
  decide +kernel
theorem okFeASs0 : edgeOk2 (σOf (ss uu) wFeA.S0) (feA uu) (ss uu) 1 wFeA.S0 (limOf (feA uu)) = true := by
  decide +kernel
theorem covFeASs0 : ((feA uu).dirty ++ frD uu).all (covered (σOf (ss uu) wFeA.S0) [] (feA uu) (ss uu)) = true := by
  decide +kernel
theorem okFeALp0 : edgeOk2 (σOf (lp uu) wFeA.S0) (feA uu) (lp uu) 1 wFeA.S0 (limOf (feA uu)) = true := by
  decide +kernel
theorem covFeALp0 : ((feA uu).dirty ++ frD uu).all (covered (σOf (lp uu) wFeA.S0) [] (feA uu) (lp uu)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsK.UU
