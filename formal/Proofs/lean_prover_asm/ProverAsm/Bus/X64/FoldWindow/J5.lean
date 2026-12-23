module

public import ProverAsm.Bus.X64.FoldWindow.Loop

/-!
# `fold_scalar`'s window: the search done, to the first slot

`j5_step`: no output (`len = 0`) returns at once; else the slots' loop's head `h7` with no row done,
the iterator at the base: no front, the position the base, the next run the first that ends past it
(`Iter.ahead_init`), not peeked; the rows' `Vec` and the challenge new (regions 10, 11).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (eq64 and64 add64 shl4)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

public section

theorem h7_kinds : kindsOk h7 ks1 10 = true := by decide +kernel

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **The search done**: the return with no output, or the first slot's head. -/
theorem j5_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH j5 (fun g d => Bs S n m0 g d ∧ Q5 identity base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => Ret S n identity values r base m0 st' ∨ ∃ g',
      At2 k m0 440 (Out S n m0) NoH h7 (fun g d => Bs S n m0 g d ∧ Q7 n identity values r base m0 g d) g' st')
      st := by
  obtain ⟨hB, ⟨h112, h113⟩, h29⟩ := hA.p
  have hf := hA.fixed
  have h2 : (g 2).toNat = 4 * n := by rw [show (2 : Nat) = Reg64.rcx.idx from rfl, hf.regs]; exact hI.cnt
  have h3 : g 3 = reg m0 .rdx := hf.regs .rdx
  have h4 := g4_base hI hf
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wJ5 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no output: the return
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, and64, eq64] at hc1
    have h0 : n = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
      rw [show (j5.envAt k g st.data).vars 2 = g 2 from rfl, h2] at this
      simp at this; omega
    subst h0
    exact .done _ (.inl (exit_post hI hS rfl hA hm hpc xJ5 (esAt_nil _ _)))
  · -- the first slot's head
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, and64, eq64] at hc1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have : (j5.envAt k g st.data).vars 2 = BitVec.ofNat 64 0 := BitVec.eq_of_toNat_eq (by
          rw [show (j5.envAt k g st.data).vars 2 = g 2 from rfl, h2]; rfl)
        rw [this] at hc1; simp at hc1
      · exact h0
    let env := j5.envAt k g st.data
    have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σH7.lookup j == none) = true := by decide
    have h18 := edgeOk2_low eJ5
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σH7) (env := env) rfl h18 hkp
    have b8 : env.base 8 = fA m0 := by rw [base_rs (rs := rs0) rfl (by decide)]; exact hB.f
    have hfo : (fA m0, 16) ∈ objs m0 identity values := by simp [objs]
    have h25 : gOf σH7 env 25 = vA m0 := by
      rw [gOf_lookup (T := .load 8 0 8) rfl]
      show env.load 8 0 8 = _
      rw [load_obj hI hB.mem (env := env) rfl hfo (t := 0) (by simp) (by rw [b8])]
      simp only [off, BitVec.add_zero, vA]
    have h26 : gOf σH7 env 26 = xA m0 := by
      rw [gOf_lookup (T := .load 8 8 8) rfl]
      show env.load 8 8 8 = _
      rw [load_obj hI hB.mem (env := env) rfl hfo (t := 8) (by simp) (by rw [b8])]
      rfl
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl h18
    refine .done _ (.inr ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := j5) (B := h7) (σ := σH7) (p := 10)
      (Q' := Q7 n identity values r base m0)
      eJ5 hkp (fresh_by hI (by omega) hk ks1 h7_kinds fun j b len h => ?_)
      (fun _ => al0_ok rfl h27) (fun q hq => by cases hq) fun _ => ?_⟩)
    · have hj : j < rs1.length := by
        rw [Cut.regions_get] at h
        by_contra hc'; rw [List.getElem?_eq_none (by simp [h7]; omega)] at h; cases h
      exact rs1_inK (k := k) (d := st'.data) hI hS (c := h7) rfl hfix hlb h23 h24 h27 h25 h26 j hj b len h
    · have f34 : flag (gOf σH7 env 34) = 2 := by
        show flag (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 2)) = 2
        rw [flag_merge]; rfl
      have p37 : (gOf σH7 env 37).toNat = base := h4
      have p38 : (gOf σH7 env 38).toNat = 0 := rfl
      have p40 : gOf σH7 env 40 = pA m0 + BitVec.ofNat 64 (16 * (g 29).toNat) := by
        show BinOp.apply .add .W64 (g 112) (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 4)) = _
        rw [add64, shl4, run_at, h112]
      have ha := ahead_init base identity
      rw [← h29] at ha
      refine ⟨⟨⟨?_, ?_⟩, h25, h26⟩, 0, hn, ?_, ?_, esAt_nil _ _, (g 29).toNat,
        ⟨by omega, fun _ => by rw [p37, Nat.add_zero], fun h => absurd f34 h,
          fun h => absurd h (by rw [p38]; decide), fun _ _ => by rw [p37]; exact ha⟩,
        ⟨by rw [p38]; decide, ha.1, fun _ => p40, fun h => absurd h (by rw [p38]; decide)⟩,
        fun h => absurd f34 h⟩
      · rw [gOf_keep rfl]; exact h112
      · rw [gOf_keep rfl]; exact h113
      · show (g 2).toNat = _; rw [h2]; omega
      · show g 3 = _; rw [h3]; simp

end

end

end ProverAsm.Bus.X64.FoldWindow
