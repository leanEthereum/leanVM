module

public import ProverAsm.Bus.X64.Sort.SmallP.Edges
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.SmallP.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure03

/-!
# `small_sort_general<(usize, Placement)>`'s walks and their checks

Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check (`edgeOk2`: the registers,
words and regions the target cut has, the writes in `lim...`), the frame's writes in its dirty range (`covered`), and
the return's (`exitOk`). The leaves at the panic block (`panicI`) have no check: the facts rule them out.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wS8 := run code (jumpTable code) cuts s8.i s8.S

sym_walk wQ1 := run code (jumpTable code) cuts q1.i q1.S

sym_walk wQ2 := run code (jumpTable code) cuts q2.i q2.S

sym_walk wS2 := run code (jumpTable code) cuts s2.i s2.S

sym_walk wLa := run code (jumpTable code) cuts la.i la.S

sym_walk wLb := run code (jumpTable code) cuts lb.i lb.S

sym_walk wLz := run code (jumpTable code) cuts lz.i lz.S

sym_walk wRa := run code (jumpTable code) cuts ra.i ra.S

sym_walk wRb := run code (jumpTable code) cuts rb.i rb.S

sym_walk wRz := run code (jumpTable code) cuts rz.i rz.S

sym_walk wMg := run code (jumpTable code) cuts mg.i mg.S

sym_walk wOd := run code (jumpTable code) cuts od.i od.S

/-! ## The `sort4_stable` picks the edges into `q1` and `q2` set -/

theorem wS8_picks : rg wS8.S0 .rsi = minS 1 (.var 5) ∧ rg wS8.S0 .r15 = ulS 1 (.var 5) ∧
    rg wS8.S0 .rdx = urS 1 (.var 5) ∧ rg wS8.S0 .rcx = maxS 1 (.var 5) := by decide +kernel

theorem wQ1_picks : rg wQ1.S0 .rdi = urS 2 vH ∧ rg wQ1.S0 .r12 = ulS 2 vH ∧ rg wQ1.S0 .r8 = minS 2 vH ∧
    rg wQ1.S0 .rsi = maxS 2 vH := by decide +kernel

/-- The first group's three below its maximum, to the scratch: the minimum, then the unknowns by `c5q`. -/
theorem wQ1_copy : (List.range 24).all (fun i =>
    findWrite 3 i wQ1.S0.mem == some (.load 5 (8 * (i / 8)) 8, i % 8) &&
    findWrite 3 (24 + i) wQ1.S0.mem == some (.ite c5q (.load 7 (8 * (i / 8)) 8) (.load 6 (8 * (i / 8)) 8), i % 8) &&
    findWrite 3 (48 + i) wQ1.S0.mem == some (.ite c5q (.load 6 (8 * (i / 8)) 8) (.load 7 (8 * (i / 8)) 8), i % 8)) =
      true := by decide +kernel

/-! ## The leaves' registers -/

theorem rQ20 : toLa wQ2.S0 (.lit 4) (.lit 4) (.lit 96) = true := by decide +kernel
theorem rQ21 : toMg wQ2.S1 spH (subL spH 24) = true := by decide +kernel
theorem rQ22 : toRa wQ2.S2 (.lit 4) vH spH (.lit 96) = true := by decide +kernel
theorem rS20 : toMg wS2.S0 spH (subL spH 24) = true := by decide +kernel
theorem rS21 : toRa wS2.S1 (.lit 1) vH spH (.lit 24) = true := by decide +kernel
theorem rS22 : toLa wS2.S2 (.lit 1) (.lit 1) (.lit 24) = true := by decide +kernel
theorem rLa0 : toMg wLa.S0 spH (subL spH 24) = true := by decide +kernel
theorem rLa1 : toRa wLa.S1 (.var 21) vH spH p24 = true := by decide +kernel
theorem rLa2 : toLa wLa.S2 (.var 21) (addL (.var 22) 1) nx24 = true := by decide +kernel
theorem rLa3 : toLh wLa.S3 (.bin .add .W64 (.var 5) (x24 (.var 22))) (.var 29) (.load 1 16 8) = true := by
  decide +kernel
theorem rLb0 : toLh wLb.S0 (.var 23) (subL (.var 25) 24) (.var 26) = true := by decide +kernel
theorem rLb1 : toMg wLb.S1 spH (subL spH 24) = true := by decide +kernel
theorem rLb2 : toRa wLb.S2 (.var 21) vH spH p24 = true := by decide +kernel
theorem rLb3 : toLa wLb.S3 (.var 21) (addL (.var 22) 1) nx24 = true := by decide +kernel
theorem rLz0 : toMg wLz.S0 spH (subL spH 24) = true := by decide +kernel
theorem rLz1 : toRa wLz.S1 (.var 21) vH spH p24 = true := by decide +kernel
theorem rLz2 : toLa wLz.S2 (.var 21) (addL (.var 22) 1) nx24 = true := by decide +kernel
theorem rRa0 : toMg wRa.S0 (.var 28) (subL (.var 28) 24) = true := by decide +kernel
theorem rRa1 : toRa wRa.S1 (addL (.var 22) 1) (.var 27) (.var 28) nx24 = true := by decide +kernel
theorem rRa2 : toRh wRa.S2 (.bin .add .W64 (.var 27) (x24 (.var 22))) (.var 29) (.load 1 16 8) = true := by
  decide +kernel
theorem rRb0 : toRh wRb.S0 (.var 23) (subL (.var 25) 24) (.var 26) = true := by decide +kernel
theorem rRb1 : toMg wRb.S1 (.var 28) (subL (.var 28) 24) = true := by decide +kernel
theorem rRb2 : toRa wRb.S2 (addL (.var 22) 1) (.var 27) (.var 28) nx24 = true := by decide +kernel
theorem rRz0 : toMg wRz.S0 (.var 28) (subL (.var 28) 24) = true := by decide +kernel
theorem rRz1 : toRa wRz.S1 (addL (.var 22) 1) (.var 27) (.var 28) nx24 = true := by decide +kernel
theorem rMg0 : (mgStep wMg.S0 && mgStep2 wMg.S0) = true := by decide +kernel

/-! ## The elements the leaves store -/

theorem cQ20 : (cpW wQ2.S0 4 0 (ldW 8) && cpW wQ2.S0 4 24 (iteW c5r 6 7) && cpW wQ2.S0 4 48 (iteW c5r 7 6) &&
    cpW wQ2.S0 4 72 (ldW 9) && cpB wQ2.S0 3 72 16 (ldW 5)) = true := by decide +kernel
theorem cQ21 : (cpW wQ2.S1 4 0 (ldW 8) && cpW wQ2.S1 4 24 (iteW c5r 6 7) && cpW wQ2.S1 4 48 (iteW c5r 7 6) &&
    cpW wQ2.S1 4 72 (ldW 9) && cpB wQ2.S1 3 72 16 (ldW 5)) = true := by decide +kernel
theorem cQ22 : (cpW wQ2.S2 4 0 (ldW 8) && cpW wQ2.S2 4 24 (iteW c5r 6 7) && cpW wQ2.S2 4 48 (iteW c5r 7 6) &&
    cpW wQ2.S2 4 72 (ldW 9) && cpB wQ2.S2 3 72 16 (ldW 5)) = true := by decide +kernel
theorem cS20 : (cpW wS2.S0 3 0 (ldW 1) && cpW wS2.S0 4 0 (ldW 2)) = true := by decide +kernel
theorem cS21 : (cpW wS2.S1 3 0 (ldW 1) && cpW wS2.S1 4 0 (ldW 2)) = true := by decide +kernel
theorem cS22 : (cpW wS2.S2 3 0 (ldW 1) && cpW wS2.S2 4 0 (ldW 2)) = true := by decide +kernel
theorem cLa0 : cpW wLa.S0 2 24 (ldW 1) = true := by decide +kernel
theorem cLa1 : cpW wLa.S1 2 24 (ldW 1) = true := by decide +kernel
theorem cLa2 : cpW wLa.S2 2 24 (ldW 1) = true := by decide +kernel
theorem cLa3 : cpW wLa.S3 2 24 (ldW 2) = true := by decide +kernel
theorem cLb0 : cpW wLb.S0 2 24 (ldW 2) = true := by decide +kernel
theorem cLb1 : cpW wLb.S1 2 24 (tmpW) = true := by decide +kernel
theorem cLb2 : cpW wLb.S2 2 24 (tmpW) = true := by decide +kernel
theorem cLb3 : cpW wLb.S3 2 24 (tmpW) = true := by decide +kernel
theorem cLz0 : cpW wLz.S0 2 0 tmpW = true := by decide +kernel
theorem cLz1 : cpW wLz.S1 2 0 tmpW = true := by decide +kernel
theorem cLz2 : cpW wLz.S2 2 0 tmpW = true := by decide +kernel
theorem cRa0 : cpW wRa.S0 2 24 (ldW 1) = true := by decide +kernel
theorem cRa1 : cpW wRa.S1 2 24 (ldW 1) = true := by decide +kernel
theorem cRa2 : cpW wRa.S2 2 24 (ldW 2) = true := by decide +kernel
theorem cRb0 : cpW wRb.S0 2 24 (ldW 2) = true := by decide +kernel
theorem cRb1 : cpW wRb.S1 2 24 (tmpW) = true := by decide +kernel
theorem cRb2 : cpW wRb.S2 2 24 (tmpW) = true := by decide +kernel
theorem cRz0 : cpW wRz.S0 2 0 tmpW = true := by decide +kernel
theorem cRz1 : cpW wRz.S1 2 0 tmpW = true := by decide +kernel
theorem cMg0 : (cpW wMg.S0 5 0 (iteW cF 2 1) && cpW wMg.S0 6 0 (iteW cB 3 4)) = true := by decide +kernel
theorem cOd0 : cpW wOd.S0 3 0 (iteW cO 1 2) = true := by decide +kernel
theorem cOd1 : cpW wOd.S1 3 0 (iteW cO 1 2) = true := by decide +kernel
theorem cOd2 : cpW wOd.S2 3 0 (iteW cO 1 2) = true := by decide +kernel
theorem cOd3 : cpW wOd.S3 3 0 (iteW cO 1 2) = true := by decide +kernel

/-! ## The edges -/

theorem okEntryRet0 : exitOk 40 entry.toCut wEntry.S0 (.var 16) (limF) = true := by decide +kernel
theorem okEntryS2 : edgeOk2 (σS) entry s2 1 wEntry.S1 (limF) = true := by decide +kernel
theorem covEntryS2 : (entry.dirty ++ limF).all (covered (σS) [] entry s2) = true := by
  decide +kernel
theorem okEntryS8 : edgeOk2 (σS) entry s8 1 wEntry.S1 (limF) = true := by decide +kernel
theorem covEntryS8 : (entry.dirty ++ limF).all (covered (σS) [] entry s8) = true := by
  decide +kernel
theorem okS8Q1 : edgeOk2 (σQ1 wS8.S0) s8 q1 5 wS8.S0 (limF) = true := by decide +kernel
theorem covS8Q1 : (s8.dirty ++ limF).all (covered (σQ1 wS8.S0) [] s8 q1) = true := by
  decide +kernel
theorem okQ1Q2 : edgeOk2 (σQ2 wQ1.S0) q1 q2 6 wQ1.S0 (limR 3 0 96) = true := by decide +kernel
theorem covQ1Q2 : (q1.dirty ++ limF).all (covered (σQ2 wQ1.S0) [] q1 q2) = true := by
  decide +kernel
theorem okQ2La : edgeOk2 (σLa wQ2.S0) q2 la 1 wQ2.S0 (limQ2) = true := by decide +kernel
theorem covQ2La : (q2.dirty ++ limF).all (covered (σLa wQ2.S0) [] q2 la) = true := by
  decide +kernel
theorem okQ2Mg : edgeOk2 (σMg wQ2.S1) q2 mg 1 wQ2.S1 (limQ2) = true := by decide +kernel
theorem covQ2Mg : (q2.dirty ++ limF).all (covered (σMg wQ2.S1) [] q2 mg) = true := by
  decide +kernel
theorem okQ2Ra : edgeOk2 (σRa wQ2.S2) q2 ra 1 wQ2.S2 (limQ2) = true := by decide +kernel
theorem covQ2Ra : (q2.dirty ++ limF).all (covered (σRa wQ2.S2) [] q2 ra) = true := by
  decide +kernel
theorem okS2Mg : edgeOk2 (σMg wS2.S0) s2 mg 1 wS2.S0 (limS 1) = true := by decide +kernel
theorem covS2Mg : (s2.dirty ++ limF).all (covered (σMg wS2.S0) [] s2 mg) = true := by
  decide +kernel
theorem okS2Ra : edgeOk2 (σRa wS2.S1) s2 ra 1 wS2.S1 (limS 1) = true := by decide +kernel
theorem covS2Ra : (s2.dirty ++ limF).all (covered (σRa wS2.S1) [] s2 ra) = true := by
  decide +kernel
theorem okS2La : edgeOk2 (σLa wS2.S2) s2 la 1 wS2.S2 (limS 1) = true := by decide +kernel
theorem covS2La : (s2.dirty ++ limF).all (covered (σLa wS2.S2) [] s2 la) = true := by
  decide +kernel
theorem okLaMg : edgeOk2 (σMg wLa.S0) la mg 1 wLa.S0 (limR 2 24 48) = true := by decide +kernel
theorem covLaMg : (la.dirty ++ limF).all (covered (σMg wLa.S0) [] la mg) = true := by
  decide +kernel
theorem okLaRa : edgeOk2 (σRa wLa.S1) la ra 1 wLa.S1 (limR 2 24 48) = true := by decide +kernel
theorem covLaRa : (la.dirty ++ limF).all (covered (σRa wLa.S1) [] la ra) = true := by
  decide +kernel
theorem okLaLa : edgeOk2 (σLa wLa.S2) la la 1 wLa.S2 (limR 2 24 48) = true := by decide +kernel
theorem covLaLa : (la.dirty ++ limF).all (covered (σLa wLa.S2) [] la la) = true := by
  decide +kernel
theorem okLaLz : edgeOk2 (σLz wLa.S3) la lz 1 wLa.S3 (limR 2 24 48) = true := by decide +kernel
theorem covLaLz : (la.dirty ++ limF).all (covered (σLz wLa.S3) [] la lz) = true := by
  decide +kernel
theorem okLaLb : edgeOk2 (σLb wLa.S3) la lb 1 wLa.S3 (limR 2 24 48) = true := by decide +kernel
theorem covLaLb : (la.dirty ++ limF).all (covered (σLb wLa.S3) [] la lb) = true := by
  decide +kernel
theorem okLbLz : edgeOk2 (σLz wLb.S0) lb lz 1 wLb.S0 (limR 2 24 48) = true := by decide +kernel
theorem covLbLz : (lb.dirty ++ limF).all (covered (σLz wLb.S0) [] lb lz) = true := by
  decide +kernel
theorem okLbLb : edgeOk2 (σLb wLb.S0) lb lb 1 wLb.S0 (limR 2 24 48) = true := by decide +kernel
theorem covLbLb : (lb.dirty ++ limF).all (covered (σLb wLb.S0) [] lb lb) = true := by
  decide +kernel
theorem okLbMg : edgeOk2 (σMg wLb.S1) lb mg 1 wLb.S1 (limR 2 24 48) = true := by decide +kernel
theorem covLbMg : (lb.dirty ++ limF).all (covered (σMg wLb.S1) [] lb mg) = true := by
  decide +kernel
theorem okLbRa : edgeOk2 (σRa wLb.S2) lb ra 1 wLb.S2 (limR 2 24 48) = true := by decide +kernel
theorem covLbRa : (lb.dirty ++ limF).all (covered (σRa wLb.S2) [] lb ra) = true := by
  decide +kernel
theorem okLbLa : edgeOk2 (σLa wLb.S3) lb la 1 wLb.S3 (limR 2 24 48) = true := by decide +kernel
theorem covLbLa : (lb.dirty ++ limF).all (covered (σLa wLb.S3) [] lb la) = true := by
  decide +kernel
theorem okLzMg : edgeOk2 (σMg wLz.S0) lz mg 1 wLz.S0 (limR 2 0 24) = true := by decide +kernel
theorem covLzMg : (lz.dirty ++ limF).all (covered (σMg wLz.S0) [] lz mg) = true := by
  decide +kernel
theorem okLzRa : edgeOk2 (σRa wLz.S1) lz ra 1 wLz.S1 (limR 2 0 24) = true := by decide +kernel
theorem covLzRa : (lz.dirty ++ limF).all (covered (σRa wLz.S1) [] lz ra) = true := by
  decide +kernel
theorem okLzLa : edgeOk2 (σLa wLz.S2) lz la 1 wLz.S2 (limR 2 0 24) = true := by decide +kernel
theorem covLzLa : (lz.dirty ++ limF).all (covered (σLa wLz.S2) [] lz la) = true := by
  decide +kernel
theorem okRaMg : edgeOk2 (σMg wRa.S0) ra mg 1 wRa.S0 (limR 2 24 48) = true := by decide +kernel
theorem covRaMg : (ra.dirty ++ limF).all (covered (σMg wRa.S0) [] ra mg) = true := by
  decide +kernel
theorem okRaRa : edgeOk2 (σRa wRa.S1) ra ra 1 wRa.S1 (limR 2 24 48) = true := by decide +kernel
theorem covRaRa : (ra.dirty ++ limF).all (covered (σRa wRa.S1) [] ra ra) = true := by
  decide +kernel
theorem okRaRz : edgeOk2 (σRz wRa.S2) ra rz 1 wRa.S2 (limR 2 24 48) = true := by decide +kernel
theorem covRaRz : (ra.dirty ++ limF).all (covered (σRz wRa.S2) [] ra rz) = true := by
  decide +kernel
theorem okRaRb : edgeOk2 (σRb wRa.S2) ra rb 1 wRa.S2 (limR 2 24 48) = true := by decide +kernel
theorem covRaRb : (ra.dirty ++ limF).all (covered (σRb wRa.S2) [] ra rb) = true := by
  decide +kernel
theorem okRbRz : edgeOk2 (σRz wRb.S0) rb rz 1 wRb.S0 (limR 2 24 48) = true := by decide +kernel
theorem covRbRz : (rb.dirty ++ limF).all (covered (σRz wRb.S0) [] rb rz) = true := by
  decide +kernel
theorem okRbRb : edgeOk2 (σRb wRb.S0) rb rb 1 wRb.S0 (limR 2 24 48) = true := by decide +kernel
theorem covRbRb : (rb.dirty ++ limF).all (covered (σRb wRb.S0) [] rb rb) = true := by
  decide +kernel
theorem okRbMg : edgeOk2 (σMg wRb.S1) rb mg 1 wRb.S1 (limR 2 24 48) = true := by decide +kernel
theorem covRbMg : (rb.dirty ++ limF).all (covered (σMg wRb.S1) [] rb mg) = true := by
  decide +kernel
theorem okRbRa : edgeOk2 (σRa wRb.S2) rb ra 1 wRb.S2 (limR 2 24 48) = true := by decide +kernel
theorem covRbRa : (rb.dirty ++ limF).all (covered (σRa wRb.S2) [] rb ra) = true := by
  decide +kernel
theorem okRzMg : edgeOk2 (σMg wRz.S0) rz mg 1 wRz.S0 (limR 2 0 24) = true := by decide +kernel
theorem covRzMg : (rz.dirty ++ limF).all (covered (σMg wRz.S0) [] rz mg) = true := by
  decide +kernel
theorem okRzRa : edgeOk2 (σRa wRz.S1) rz ra 1 wRz.S1 (limR 2 0 24) = true := by decide +kernel
theorem covRzRa : (rz.dirty ++ limF).all (covered (σRa wRz.S1) [] rz ra) = true := by
  decide +kernel
theorem okMgMg : edgeOk2 (σMg wMg.S0) mg mg 1 wMg.S0 (limM) = true := by decide +kernel
theorem covMgMg : (mg.dirty ++ limF).all (covered (σMg wMg.S0) [] mg mg) = true := by
  decide +kernel
theorem okMgOd : edgeOk2 (σOd wMg.S0) mg od 1 wMg.S0 (limM) = true := by decide +kernel
theorem covMgOd : (mg.dirty ++ limF).all (covered (σOd wMg.S0) [] mg od) = true := by
  decide +kernel
/-- The odd tail's writes: the frame and the output's last element. -/
theorem wwOd1 : writesWithin wOd.S1 (frD ++ [(3, 0, 24), (3, 0, 24)]) = true := by decide +kernel
/-- The even end writes only the frame. -/
theorem wwOd7 : writesWithin wOd.S7 limF = true := by decide +kernel
theorem okOdRet1 : exitOk 40 od.toCut wOd.S1 (.var 16) (limR 3 0 24) = true := by decide +kernel
theorem okOdRet2 : exitOk 40 od.toCut wOd.S2 (.var 16) (limR 3 0 24) = true := by decide +kernel
theorem okOdRet4 : exitOk 40 od.toCut wOd.S4 (.var 16) (limR 3 0 24) = true := by decide +kernel
theorem okOdRet7 : exitOk 40 od.toCut wOd.S7 (.var 16) (limR 3 0 24) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.SmallP
