module

public import ProverX64V3Clmul.BitFold.TabStep
public meta import ProverX64V3Clmul.BitFold.TabStep
public meta import Elf.X64.Sym.WalkCmd

/-!
# `BitFold::new`, x86v3clmul: after `memcpy`

`copied_step`: with table `j` in the block, `memset` for chunk `j + 1`, or, after the last chunk,
`tabDone` with all the tables (`Pd`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wCopied := run code (jumpTable code) cuts copied.i copied.S

/-- `j + 1`. -/
def j1 : Sym := .bin .add .W64 (.var 23) (.lit 1)

/-- The next chunk. -/
def σC1 : List (Nat × Sym) := [(23, j1)]

/-- The next chunk's weights: `w + 192 (j + 1)`. -/
def rbxSym : Sym := .bin .add .W64 (.var 4) (.bin .shl .W64 (x3 j1) (.lit 6))

end

public theorem ok_copied :
    callOk2 σC1 [(.rbx, 24)] [] copied zeroed 5 wCopied.S0 lim0 climZ [] = true ∧
    (copied.dirty ++ lim0 ++ climZ).all (covered σC1 (exOf [(.rbx, 24)] []) copied zeroed) = true ∧
    writesWithin wCopied.S0 lim0 = true ∧
    wCopied.S0.reg .rsp = some (.ptr 0 0) ∧ wCopied.S0.reg .rdi = some (.ptr 0 184) ∧
    wCopied.S0.reg .rdx = some (.lit 6216) ∧ wCopied.S0.reg .rsi = some (.lit 0) ∧
    wCopied.S0.reg .rbx = some rbxSym ∧
    edgeOkF 18 [] copied tabDone 5 wCopied.S1 [] = true ∧
    (copied.dirty ++ []).all (covered [] [] copied tabDone) = true ∧ wCopied.S1.mem = [] := by
  heavy_decide

public section

theorem eval_j1 [Kraken.Labels] (env : Env) : j1.eval env = env.vars 23 + BitVec.ofNat 64 1 := by
  show BinOp.apply .add .W64 (env.vars 23) (BitVec.ofNat 64 1) = _
  simp [BinOp.apply]

theorem eval_rbxSym [Kraken.Labels] (env : Env) :
    rbxSym.eval env = env.vars 4 + BitVec.ofNat 64 (192 * ((env.vars 23).toNat + 1)) := by
  show BinOp.apply .add .W64 (env.vars 4) (BinOp.apply .shl .W64
    (BinOp.apply .add .W64 (j1.eval env) (BinOp.apply .mul .W64 (j1.eval env) (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 6)) = _
  rw [eval_j1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 6) = 6 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

theorem copied_labels : copied.labels = gotLs := rfl

variable [Host] {k : Nat} {c : Call}

/-- **After `memcpy`**: `memset` for the next chunk, or all the tables. -/
theorem copied_step (hp : Placed code k) (he : Entry c) (hset : MemsetSpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH copied (Pc c) g st (rtRel c.σ.own)) : Goal k c 4 g st := by
  obtain ⟨hok, hcv, hW, hrsp, hrdi, hrdx, hrsi, hrbx, hokD, hcvD, hmemD⟩ := ok_copied
  have hP := hA.p
  have hj := hP.jlt
  have hnc := hP.rows.nc_lt
  have h22 : (g 22).toNat = c.nc := by rw [hP.g22, BitVec.toNat_ofNat]; omega
  have hj1 : (g 23 + BitVec.ofNat 64 1).toNat = (g 23).toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨σ', hrt⟩ := hP.rt
  refine At2.walk hp hA wCopied ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next chunk
    have hne : (g 23).toNat + 1 ≠ c.nc := by
      have h1 := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
      rw [show Sym.eval (copied.envAt k g st.data) (.bin .add .W64 (.var 23) (.lit 1)) =
        g 23 + BitVec.ofNat 64 1 from eval_j1 _] at h1
      intro h
      apply h1
      apply BitVec.eq_of_toNat_eq
      show (g 23 + BitVec.ofNat 64 1).toNat = (g 22).toNat
      rw [hj1, h22, h]
    refine (memset_call he hset rfl copied_labels hA hm hpc (σ := σC1) hok hcv hW hrsp hrdi hrdx hrsi
      (j := (g 23).toNat + 1) (by omega) ?_ hP.rows hP.df (fun i hi => ?_) ?_ hP.g22 hP.t0 hrt
      hP.tabs).mono fun st2 ⟨g', hA', h22', h23'⟩ => .inr ⟨2, g', hA', ?_⟩
    · rw [hm.regs .rbx _ hrbx, eval_rbxSym]
      show g 4 + BitVec.ofNat 64 (192 * ((g 23).toNat + 1)) = _
      rw [show g 4 = c.w from hA.fixed.regs .rsi]
    · simp [gOf, sv, σC1, List.lookup, show (i == 23) = false from by simpa using hi]
      rfl
    · show j1.eval (copied.envAt k g st.data) = _
      rw [eval_j1]
      apply BitVec.eq_of_toNat_eq
      show (g 23 + BitVec.ofNat 64 1).toNat = _
      rw [hj1, BitVec.toNat_ofNat]
      omega
    · show 1000000 + 1000 * ((g' 22).toNat - (g' 23).toNat) + 900 <
        1000000 + 1000 * ((g 22).toNat - (g 23).toNat)
      rw [h22', h23', BitVec.toNat_ofNat, h22]
      omega
  · -- all the tables
    have heq : (g 23).toNat + 1 = c.nc := by
      have h1 := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h1
      rw [show Sym.eval (copied.envAt k g st.data) (.bin .add .W64 (.var 23) (.lit 1)) =
        g 23 + BitVec.ofNat 64 1 from eval_j1 _] at h1
      have := congrArg BitVec.toNat h1
      change (g 23 + BitVec.ofNat 64 1).toNat = (g 22).toNat at this
      rw [hj1, h22] at this
      exact this
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmemD
    refine .done _ (.inr ⟨5, _, At2.nextF (B := tabDone) (P' := Pd c) (H' := NoH) hA hm hpc
      (k0 := 18) (σ := []) (p := 5) (lim := []) hokD (fresh2_none (Nat.le_refl _))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (fun _ _ => rfl) hcvD fun a h => h) ?_, ?_⟩)
    · refine ⟨hP.rows, hP.g22, hm.df.trans hP.df, hP.t0, ⟨σ', ?_⟩, ?_⟩
      · exact hrt.keep (R := fun _ => False) (fun a _ => by rw [hdm]) (by rw [hdm]; exact Kept.refl _)
          fun a h => h.elim
      · show TabsAt c (g 21) c.nc st'.data.dmem
        rw [hdm, ← heq]
        exact hP.tabs
    · show 900000 < 1000000 + 1000 * ((g 22).toNat - (g 23).toNat)
      omega

end

end ProverX64V3Clmul.BitFold
