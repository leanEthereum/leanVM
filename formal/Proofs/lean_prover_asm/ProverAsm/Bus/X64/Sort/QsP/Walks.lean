module

public import ProverAsm.Bus.X64.Sort.QsP.Edges
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsP.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure05

/-!
# `quicksort<(usize, Placement)>`'s walks and their checks

Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check: the registers, words and
regions the target cut has (`edgeOk2`, `callOk2`), the frame's writes in its dirty range (`covered`), the tail calls'
and the return's frames (`tailOk`). A leaf that writes the slice writes the regions `lim...` names; the proofs place
those bytes in the slice. The leaves the facts rule out (the loops' counters, the bounds checks' `ud2`) have no check.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05
open ProverAsm.Commit.X64.Finish (tailOk)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wLp := run code (jumpTable code) cuts lp.i lp.S

sym_walk wM3 := run code (jumpTable code) cuts m3.i m3.S

sym_walk wAn := run code (jumpTable code) cuts an.i an.S

sym_walk wAnB := run code (jumpTable code) cuts anB.i anB.S

sym_walk wPl0 := run code (jumpTable code) cuts pl0.i pl0.S

sym_walk wPl1 := run code (jumpTable code) cuts pl1.i pl1.S

sym_walk wPlA := run code (jumpTable code) cuts plA.i plA.S

sym_walk wPe0 := run code (jumpTable code) cuts pe0.i pe0.S

sym_walk wPe1 := run code (jumpTable code) cuts pe1.i pe1.S

sym_walk wPeA := run code (jumpTable code) cuts peA.i peA.S

sym_walk wMlS := run code (jumpTable code) cuts mlS.i mlS.S

sym_walk wMlA := run code (jumpTable code) cuts mlA.i mlA.S

sym_walk wMeS := run code (jumpTable code) cuts meS.i meS.S

sym_walk wMeA := run code (jumpTable code) cuts meA.i meA.S

sym_walk wTlS := run code (jumpTable code) cuts tlS.i tlS.S

sym_walk wTlA := run code (jumpTable code) cuts tlA.i tlA.S

sym_walk wTeS := run code (jumpTable code) cuts teS.i teS.S

sym_walk wTeA := run code (jumpTable code) cuts teA.i teA.S

sym_walk wFs0 := run code (jumpTable code) cuts fs0.i fs0.S

sym_walk wFsA := run code (jumpTable code) cuts fsA.i fsA.S

sym_walk wRq := run code (jumpTable code) cuts rq.i rq.S

sym_walk wFe0 := run code (jumpTable code) cuts fe0.i fe0.S

sym_walk wFeA := run code (jumpTable code) cuts feA.i feA.S

/-! ## The leaves' registers -/

theorem regsE1 : wEntry.S1.reg .rdi = some (.var 5) ∧ wEntry.S1.reg .rsi = some (.var 4) := ⟨rfl, rfl⟩
theorem regsLp0 : wLp.S0.reg .rdi = some (.var 20) ∧ wLp.S0.reg .rsi = some (.var 21) := ⟨rfl, rfl⟩
theorem regsLp1 : wLp.S1.reg .rdi = some (.var 20) ∧ wLp.S1.reg .rsi = some (vBOf (.var 20) (.var 21)) ∧
    wLp.S1.reg .rdx = some (vCOf (.var 20) (.var 21)) ∧ wLp.S1.reg .rcx = some (q8Of (.var 21)) ∧
    wLp.S1.reg .rsp = some (.ptr 0 0) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem pickLp : pick3 (rg wLp.S2 .rax) = true := by decide +kernel
theorem raxM3 : wM3.S0.reg .rax = some (.bin .sub .W64 (.var 28) (.var 20)) := by decide +kernel

/-! ## The edges -/

theorem okELp : edgeOk2 (σE) entry lp 1 wEntry.S0 (limF) = true := by decide +kernel
theorem covELp : (entry.dirty ++ limF).all (covered (σE) [] entry lp) = true := by decide +kernel
theorem okESmall : tailOk 96 entry.toCut wEntry.S1 (limF) = true := by decide +kernel
theorem okLpHeap : tailOk 96 lp.toCut wLp.S0 (limF) = true := by decide +kernel
theorem okLpM3 : callOk2 ([]) [(.rax, 28)] [] lp m3 1 wLp.S1 (limF) [] [] = true := by decide +kernel
theorem covLpM3 : (lp.dirty ++ limF ++ []).all (covered ([]) (exOf [(.rax, 28)] []) lp m3) = true := by
  decide +kernel
theorem okLpAn : edgeOk2 (σPv wLp.S2) lp an 1 wLp.S2 (limF) = true := by decide +kernel
theorem okLpAnB : edgeOk2 (σPv wLp.S2) lp anB 1 wLp.S2 (limF) = true := by decide +kernel
theorem covLpAn : (lp.dirty ++ limF).all (covered (σPv wLp.S2) [] lp an) = true := by decide +kernel
theorem covLpAnB : (lp.dirty ++ limF).all (covered (σPv wLp.S2) [] lp anB) = true := by decide +kernel
theorem okLpPl0 : edgeOk2 (σPv wLp.S2) lp pl0 1 wLp.S2 (limF) = true := by decide +kernel
theorem covLpPl0 : (lp.dirty ++ limF).all (covered (σPv wLp.S2) [] lp pl0) = true := by decide +kernel
theorem okLpPl1 : edgeOk2 (σPv wLp.S2) lp pl1 1 wLp.S2 (limF) = true := by decide +kernel
theorem covLpPl1 : (lp.dirty ++ limF).all (covered (σPv wLp.S2) [] lp pl1) = true := by decide +kernel
theorem okLpPlA : edgeOk2 (σPv wLp.S2) lp plA 1 wLp.S2 (limF) = true := by decide +kernel
theorem covLpPlA : (lp.dirty ++ limF).all (covered (σPv wLp.S2) [] lp plA) = true := by decide +kernel
theorem okM3An : edgeOk2 (σPv wM3.S0) m3 an 1 wM3.S0 (limF) = true := by decide +kernel
theorem okM3AnB : edgeOk2 (σPv wM3.S0) m3 anB 1 wM3.S0 (limF) = true := by decide +kernel
theorem covM3An : (m3.dirty ++ limF).all (covered (σPv wM3.S0) [] m3 an) = true := by decide +kernel
theorem covM3AnB : (m3.dirty ++ limF).all (covered (σPv wM3.S0) [] m3 anB) = true := by decide +kernel
theorem okM3Pl0 : edgeOk2 (σPv wM3.S0) m3 pl0 1 wM3.S0 (limF) = true := by decide +kernel
theorem covM3Pl0 : (m3.dirty ++ limF).all (covered (σPv wM3.S0) [] m3 pl0) = true := by decide +kernel
theorem okM3Pl1 : edgeOk2 (σPv wM3.S0) m3 pl1 1 wM3.S0 (limF) = true := by decide +kernel
theorem covM3Pl1 : (m3.dirty ++ limF).all (covered (σPv wM3.S0) [] m3 pl1) = true := by decide +kernel
theorem okM3PlA : edgeOk2 (σPv wM3.S0) m3 plA 1 wM3.S0 (limF) = true := by decide +kernel
theorem covM3PlA : (m3.dirty ++ limF).all (covered (σPv wM3.S0) [] m3 plA) = true := by decide +kernel
theorem okAnPe0 : edgeOk2 ([]) an pe0 1 wAn.S0 (limF) = true := by decide +kernel
theorem okAnBPe0 : edgeOk2 ([]) anB pe0 1 wAnB.S0 (limF) = true := by decide +kernel
theorem covAnPe0 : (an.dirty ++ limF).all (covered ([]) [] an pe0) = true := by decide +kernel
theorem covAnBPe0 : (anB.dirty ++ limF).all (covered ([]) [] anB pe0) = true := by decide +kernel
theorem okAnPe1 : edgeOk2 ([]) an pe1 1 wAn.S0 (limF) = true := by decide +kernel
theorem okAnBPe1 : edgeOk2 ([]) anB pe1 1 wAnB.S0 (limF) = true := by decide +kernel
theorem covAnPe1 : (an.dirty ++ limF).all (covered ([]) [] an pe1) = true := by decide +kernel
theorem covAnBPe1 : (anB.dirty ++ limF).all (covered ([]) [] anB pe1) = true := by decide +kernel
theorem okAnPeA : edgeOk2 ([]) an peA 1 wAn.S0 (limF) = true := by decide +kernel
theorem okAnBPeA : edgeOk2 ([]) anB peA 1 wAnB.S0 (limF) = true := by decide +kernel
theorem covAnPeA : (an.dirty ++ limF).all (covered ([]) [] an peA) = true := by decide +kernel
theorem covAnBPeA : (anB.dirty ++ limF).all (covered ([]) [] anB peA) = true := by decide +kernel
theorem okAnPl0 : edgeOk2 ([]) an pl0 1 wAn.S0 (limF) = true := by decide +kernel
theorem okAnBPl0 : edgeOk2 ([]) anB pl0 1 wAnB.S0 (limF) = true := by decide +kernel
theorem covAnPl0 : (an.dirty ++ limF).all (covered ([]) [] an pl0) = true := by decide +kernel
theorem covAnBPl0 : (anB.dirty ++ limF).all (covered ([]) [] anB pl0) = true := by decide +kernel
theorem okAnPl1 : edgeOk2 ([]) an pl1 1 wAn.S0 (limF) = true := by decide +kernel
theorem okAnBPl1 : edgeOk2 ([]) anB pl1 1 wAnB.S0 (limF) = true := by decide +kernel
theorem covAnPl1 : (an.dirty ++ limF).all (covered ([]) [] an pl1) = true := by decide +kernel
theorem covAnBPl1 : (anB.dirty ++ limF).all (covered ([]) [] anB pl1) = true := by decide +kernel
theorem okAnPlA : edgeOk2 ([]) an plA 1 wAn.S0 (limF) = true := by decide +kernel
theorem okAnBPlA : edgeOk2 ([]) anB plA 1 wAnB.S0 (limF) = true := by decide +kernel
theorem covAnPlA : (an.dirty ++ limF).all (covered ([]) [] an plA) = true := by decide +kernel
theorem covAnBPlA : (anB.dirty ++ limF).all (covered ([]) [] anB plA) = true := by decide +kernel
theorem okPl0Ml : edgeOk2 (σIn wPl0.S0 .rax .rcx .rdx) pl0 mlS 1 wPl0.S0 (lim1 48) = true := by decide +kernel
theorem covPl0Ml : (pl0.dirty ++ limF).all (covered (σIn wPl0.S0 .rax .rcx .rdx) [] pl0 mlS) = true := by decide +kernel
theorem okPl1Ml : edgeOk2 (σIn wPl1.S0 .rax .rcx .rdx) pl1 mlS 1 wPl1.S0 (lim1 48) = true := by decide +kernel
theorem covPl1Ml : (pl1.dirty ++ limF).all (covered (σIn wPl1.S0 .rax .rcx .rdx) [] pl1 mlS) = true := by decide +kernel
theorem okPlAMl : edgeOk2 (σIn wPlA.S0 .rax .rcx .rdx) plA mlS 1 wPlA.S0 (lim2 48) = true := by decide +kernel
theorem covPlAMl : (plA.dirty ++ limF).all (covered (σIn wPlA.S0 .rax .rcx .rdx) [] plA mlS) = true := by decide +kernel
theorem okPe0Me : edgeOk2 (σIn wPe0.S0 .rcx .rdx .rsi) pe0 meS 1 wPe0.S0 (lim1 48) = true := by decide +kernel
theorem covPe0Me : (pe0.dirty ++ limF).all (covered (σIn wPe0.S0 .rcx .rdx .rsi) [] pe0 meS) = true := by decide +kernel
theorem okPe1Me : edgeOk2 (σIn wPe1.S0 .rcx .rdx .rsi) pe1 meS 1 wPe1.S0 (lim1 48) = true := by decide +kernel
theorem covPe1Me : (pe1.dirty ++ limF).all (covered (σIn wPe1.S0 .rcx .rdx .rsi) [] pe1 meS) = true := by decide +kernel
theorem okPeAMe : edgeOk2 (σIn wPeA.S0 .rcx .rdx .rsi) peA meS 1 wPeA.S0 (lim2 48) = true := by decide +kernel
theorem covPeAMe : (peA.dirty ++ limF).all (covered (σIn wPeA.S0 .rcx .rdx .rsi) [] peA meS) = true := by decide +kernel
theorem okMlSMlS : edgeOk2 (σTurn wMlS.S0 .rsi) mlS mlS 1 wMlS.S0 (lim1 48) = true := by decide +kernel
theorem covMlSMlS : (mlS.dirty ++ limF).all (covered (σTurn wMlS.S0 .rsi) [] mlS mlS) = true := by decide +kernel
theorem okMlSTlS : edgeOk2 (σLast wMlS.S1 .rsi) mlS tlS 1 wMlS.S1 (lim1 48) = true := by decide +kernel
theorem covMlSTlS : (mlS.dirty ++ limF).all (covered (σLast wMlS.S1 .rsi) [] mlS tlS) = true := by decide +kernel
theorem okMlSMlA : edgeOk2 (σTurn wMlS.S0 .rsi) mlS mlA 1 wMlS.S0 (lim1 48) = true := by decide +kernel
theorem covMlSMlA : (mlS.dirty ++ limF).all (covered (σTurn wMlS.S0 .rsi) [] mlS mlA) = true := by decide +kernel
theorem okMlSTlA : edgeOk2 (σLast wMlS.S1 .rsi) mlS tlA 1 wMlS.S1 (lim1 48) = true := by decide +kernel
theorem covMlSTlA : (mlS.dirty ++ limF).all (covered (σLast wMlS.S1 .rsi) [] mlS tlA) = true := by decide +kernel
theorem okMlAMlS : edgeOk2 (σTurn wMlA.S0 .rsi) mlA mlS 1 wMlA.S0 (lim2 48) = true := by decide +kernel
theorem covMlAMlS : (mlA.dirty ++ limF).all (covered (σTurn wMlA.S0 .rsi) [] mlA mlS) = true := by decide +kernel
theorem okMlATlS : edgeOk2 (σLast wMlA.S1 .rsi) mlA tlS 1 wMlA.S1 (lim2 48) = true := by decide +kernel
theorem covMlATlS : (mlA.dirty ++ limF).all (covered (σLast wMlA.S1 .rsi) [] mlA tlS) = true := by decide +kernel
theorem okMlAMlA : edgeOk2 (σTurn wMlA.S0 .rsi) mlA mlA 1 wMlA.S0 (lim2 48) = true := by decide +kernel
theorem covMlAMlA : (mlA.dirty ++ limF).all (covered (σTurn wMlA.S0 .rsi) [] mlA mlA) = true := by decide +kernel
theorem okMlATlA : edgeOk2 (σLast wMlA.S1 .rsi) mlA tlA 1 wMlA.S1 (lim2 48) = true := by decide +kernel
theorem covMlATlA : (mlA.dirty ++ limF).all (covered (σLast wMlA.S1 .rsi) [] mlA tlA) = true := by decide +kernel
theorem okMeSMeS : edgeOk2 (σTurn wMeS.S0 .rax) meS meS 1 wMeS.S0 (lim1 48) = true := by decide +kernel
theorem covMeSMeS : (meS.dirty ++ limF).all (covered (σTurn wMeS.S0 .rax) [] meS meS) = true := by decide +kernel
theorem okMeSTeS : edgeOk2 (σLast wMeS.S1 .rax) meS teS 1 wMeS.S1 (lim1 48) = true := by decide +kernel
theorem covMeSTeS : (meS.dirty ++ limF).all (covered (σLast wMeS.S1 .rax) [] meS teS) = true := by decide +kernel
theorem okMeSMeA : edgeOk2 (σTurn wMeS.S0 .rax) meS meA 1 wMeS.S0 (lim1 48) = true := by decide +kernel
theorem covMeSMeA : (meS.dirty ++ limF).all (covered (σTurn wMeS.S0 .rax) [] meS meA) = true := by decide +kernel
theorem okMeSTeA : edgeOk2 (σLast wMeS.S1 .rax) meS teA 1 wMeS.S1 (lim1 48) = true := by decide +kernel
theorem covMeSTeA : (meS.dirty ++ limF).all (covered (σLast wMeS.S1 .rax) [] meS teA) = true := by decide +kernel
theorem okMeAMeS : edgeOk2 (σTurn wMeA.S0 .rax) meA meS 1 wMeA.S0 (lim2 48) = true := by decide +kernel
theorem covMeAMeS : (meA.dirty ++ limF).all (covered (σTurn wMeA.S0 .rax) [] meA meS) = true := by decide +kernel
theorem okMeATeS : edgeOk2 (σLast wMeA.S1 .rax) meA teS 1 wMeA.S1 (lim2 48) = true := by decide +kernel
theorem covMeATeS : (meA.dirty ++ limF).all (covered (σLast wMeA.S1 .rax) [] meA teS) = true := by decide +kernel
theorem okMeAMeA : edgeOk2 (σTurn wMeA.S0 .rax) meA meA 1 wMeA.S0 (lim2 48) = true := by decide +kernel
theorem covMeAMeA : (meA.dirty ++ limF).all (covered (σTurn wMeA.S0 .rax) [] meA meA) = true := by decide +kernel
theorem okMeATeA : edgeOk2 (σLast wMeA.S1 .rax) meA teA 1 wMeA.S1 (lim2 48) = true := by decide +kernel
theorem covMeATeA : (meA.dirty ++ limF).all (covered (σLast wMeA.S1 .rax) [] meA teA) = true := by decide +kernel
theorem okTlSFs0 : edgeOk2 (σFin wTlS.S1 .rsi) tlS fs0 1 wTlS.S1 (lim1 24) = true := by decide +kernel
theorem covTlSFs0 : (tlS.dirty ++ limF).all (covered (σFin wTlS.S1 .rsi) [] tlS fs0) = true := by decide +kernel
theorem okTlSFsA : edgeOk2 (σFin wTlS.S1 .rsi) tlS fsA 1 wTlS.S1 (lim1 24) = true := by decide +kernel
theorem covTlSFsA : (tlS.dirty ++ limF).all (covered (σFin wTlS.S1 .rsi) [] tlS fsA) = true := by decide +kernel
theorem okTlAFs0 : edgeOk2 (σFin wTlA.S1 .rsi) tlA fs0 1 wTlA.S1 (lim2 24) = true := by decide +kernel
theorem covTlAFs0 : (tlA.dirty ++ limF).all (covered (σFin wTlA.S1 .rsi) [] tlA fs0) = true := by decide +kernel
theorem okTlAFsA : edgeOk2 (σFin wTlA.S1 .rsi) tlA fsA 1 wTlA.S1 (lim2 24) = true := by decide +kernel
theorem covTlAFsA : (tlA.dirty ++ limF).all (covered (σFin wTlA.S1 .rsi) [] tlA fsA) = true := by decide +kernel
theorem okTeSFe0 : edgeOk2 (σFin wTeS.S1 .rax) teS fe0 1 wTeS.S1 (lim1 24) = true := by decide +kernel
theorem covTeSFe0 : (teS.dirty ++ limF).all (covered (σFin wTeS.S1 .rax) [] teS fe0) = true := by decide +kernel
theorem okTeSFeA : edgeOk2 (σFin wTeS.S1 .rax) teS feA 1 wTeS.S1 (lim1 24) = true := by decide +kernel
theorem covTeSFeA : (teS.dirty ++ limF).all (covered (σFin wTeS.S1 .rax) [] teS feA) = true := by decide +kernel
theorem okTeAFe0 : edgeOk2 (σFin wTeA.S1 .rax) teA fe0 1 wTeA.S1 (lim2 24) = true := by decide +kernel
theorem covTeAFe0 : (teA.dirty ++ limF).all (covered (σFin wTeA.S1 .rax) [] teA fe0) = true := by decide +kernel
theorem okTeAFeA : edgeOk2 (σFin wTeA.S1 .rax) teA feA 1 wTeA.S1 (lim2 24) = true := by decide +kernel
theorem covTeAFeA : (teA.dirty ++ limF).all (covered (σFin wTeA.S1 .rax) [] teA feA) = true := by decide +kernel
theorem okFs0Rq : callOk2 (σRq wFs0.S1) [] [] fs0 rq 1 wFs0.S1 (lim1 24) [] [] = true := by decide +kernel
theorem covFs0Rq : (fs0.dirty ++ limF ++ []).all (covered (σRq wFs0.S1) (exOf [] []) fs0 rq) = true := by
  decide +kernel
theorem okFsARq : callOk2 (σRq wFsA.S1) [] [] fsA rq 1 wFsA.S1 (lim2 24) [(1, 0, 24)] [] = true := by decide +kernel
theorem covFsARq : (fsA.dirty ++ limF ++ []).all (covered (σRq wFsA.S1) (exOf [] []) fsA rq) = true := by
  decide +kernel
theorem okRqLp : edgeOk2 (σRqLp) rq lp 1 wRq.S0 (limF) = true := by decide +kernel
theorem covRqLp : (rq.dirty ++ limF).all (covered (σRqLp) [] rq lp) = true := by decide +kernel
theorem okRqSmall : tailOk 96 rq.toCut wRq.S1 (limF) = true := by decide +kernel
theorem okFe0Small : tailOk 96 fe0.toCut wFe0.S0 (lim1 24) = true := by decide +kernel
theorem okFe0Lp : edgeOk2 (σFeLp wFe0.S1) fe0 lp 1 wFe0.S1 (lim1 24) = true := by decide +kernel
theorem covFe0Lp : (fe0.dirty ++ limF).all (covered (σFeLp wFe0.S1) [] fe0 lp) = true := by decide +kernel
theorem okFeASmall : tailOk 96 feA.toCut wFeA.S0 (lim2 24) = true := by decide +kernel
theorem okFeALp : edgeOk2 (σFeLp wFeA.S1) feA lp 1 wFeA.S1 (lim2 24) = true := by decide +kernel
theorem covFeALp : (feA.dirty ++ limF).all (covered (σFeLp wFeA.S1) [] feA lp) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsP
