module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSpec
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSite
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `step_sums`' sums dispatch: the kit's walks (x86-64)

The kit's hypotheses on the site's code hold of `WitnessProve.code` for `K2` (the segment
`1018 → 1153`), on `DispKitSites`' pattern: `kitD2 : DispCode code K2` (the head to `POOL`'s test
`1031`, the lock to the wake loop `1313`, the loop `1322`/`1329`/`1341` to `drain`'s call `1068`,
the join from `1072`, the CLOSED loop `1075`, `1086`, the release `1091`, to `1153`) and
`kitI2 : InlCode code K2 kitRs2` (the inline path `1143`, the clear `1151`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The head's registers at the inline path and the pool. -/
@[expose] def kitRs2 : List (Reg64 × Sym) :=
  [(.rbx, .reg .rbx), (.r13, .reg .r13), (.rbp, .reg .rbp)]

/-- The wake loop's registers. -/
@[expose] def kitR2 : WakeRegs := ⟨.r13, .rbx, .rbp, .r12, [.r14, .r15]⟩

sym_walk k2Head := run code jt (sCuts [1143, 1031]) 1018 K2.headS
sym_walk k2Lock := run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1031 lockS
sym_walk k2Setup := run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1313 (wake0S .r15)
sym_walk k2Call := run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1068 callS
sym_walk k2J0 := run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1072 (joinS .r15)
sym_walk k2Close := run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1075 (joinS .r15)
sym_walk k2Un := run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1091 (unS 48 312 .r15)
sym_walk k2WHead := run code jt (sCuts [1322, 1068, 1329]) 1322 kitR2.wakeS
sym_walk k2WPark := run code jt (sCuts [1322, 1068, 1329]) 1329 kitR2.parkSG
sym_walk k2WBack := run code jt (sCuts [1322, 1068, 1329]) 1341 (init [])
sym_walk k2Inl := run code jt (sCuts [1151, 1153]) 1143 inlS
sym_walk k2Clr := run code jt (sCuts [1151, 1153]) 1151 (clrS K2 [.r13])

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def kitH2 : HeadCode code K2 kitRs2 where
  jt := jt
  cuts := sCuts [1143, 1031]
  sIT := 2283
  sTopo := 2291
  pool := 1031
  cN := .cmp .ult .W64 (.reg .rbx) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := k2Head.S0
  s1 := k2Head.S1
  s2 := k2Head.S2
  s3 := k2Head.S3
  s4 := k2Head.S3
  wH := k2Head
  cN_eval := fun env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.reg .rbx).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.reg .rbx).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
        BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show (CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 1)) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  ok := by heavy_decide

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def kitW2 : WakeCodeG code kitR2 where
  jt := jt
  cuts := sCuts [1322, 1068, 1329]
  head := 1322
  park := 1329
  back := 1341
  done := 1068
  h0 := k2WHead.S0
  h1 := k2WHead.S1
  h2 := k2WHead.S2
  wH_eq := k2WHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := k2WPark.S0
  p1 := k2WPark.S1
  wP_eq := k2WPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := k2WBack.S0
  wO_eq := k2WBack
  o0_S := by heavy_decide
  saved := by decide

/-- **The site's walks on the pool's path.** -/
@[expose] def kitD2 : DispCode code K2 where
  rs := kitRs2
  H := kitH2
  jt := jt
  cuts := sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]
  pR := .r15
  lim := .rbx
  kr := []
  wake0 := 1313
  lvL := (run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1031 lockS).getD []
  wL := k2Lock.trans (by rw [k2Lock]; rfl)
  okL := by rw [k2Lock]; heavy_decide
  R := kitR2
  Wk := .got kitW2
  lvS := (run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1313 (wake0S .r15)).getD []
  wS := k2Setup.trans (by rw [k2Setup]; rfl)
  okS := by rw [k2Setup]; heavy_decide
  okKr := by decide
  lvC := (run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1068 callS).getD []
  wC := k2Call.trans (by rw [k2Call]; rfl)
  okC := by rw [k2Call]; heavy_decide
  cl := 1075
  un := 1091
  lockO := 312
  lvJ := (run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1072 (joinS .r15)).getD []
  wJ := k2J0.trans (by rw [k2J0]; rfl)
  okJ := by rw [k2J0]; heavy_decide
  lvCl := (run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1075 (joinS .r15)).getD []
  wCl := k2Close.trans (by rw [k2Close]; rfl)
  okCl := by rw [k2Close]; heavy_decide
  lvU := (run code jt (sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]) 1091
    (unS 48 312 .r15)).getD []
  wU := k2Un.trans (by rw [k2Un]; rfl)
  okU := by rw [k2Un]; heavy_decide
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

/-- **The site's inline path and clear** (the trampoline's return and the clear both at `1151`). -/
@[expose] def kitI2 : InlCode code K2 kitRs2 where
  jt := jt
  cuts := sCuts [1151, 1153]
  tr := [(.r13, .it), (.rbp, .kept .rbp)]
  itR := [.r13]
  lvI := (run code jt (sCuts [1151, 1153]) 1143 inlS).getD []
  wI := k2Inl.trans (by rw [k2Inl]; rfl)
  okI := by rw [k2Inl]; heavy_decide
  lvT := (run code jt (sCuts [1151, 1153]) 1151 (clrS K2 [.r13])).getD []
  wT := k2Clr.trans (by rw [k2Clr]; rfl)
  okT := by rw [k2Clr]; heavy_decide
  lvE := (run code jt (sCuts [1151, 1153]) 1151 (clrS K2 [.r13])).getD []
  wE := k2Clr.trans (by rw [k2Clr]; rfl)
  okE := by rw [k2Clr]; heavy_decide
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
