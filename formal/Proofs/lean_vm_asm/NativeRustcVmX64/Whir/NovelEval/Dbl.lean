module

public import NativeRustcVmX64.Whir.NovelEval.Inv
public meta import NativeRustcVmX64.Whir.NovelEval.Exec

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.NovelEval NativeVm.Model
open NativeRustcVmX64.Ring NativeRustcVmX64.Program
open NativeRustcVmX64.Transcript (after)
open NativeRustcVmX64.Arrays (load8_eq eval_load eval_lit)
open NativeRustcVm (wordOf)

public section

variable [Host] {m0 : MachineData} {k : Nat}

abbrev AtN (m0 : MachineData) (k off : Nat) (rs : List (BitVec 64 × Nat)) (T : SState) :=
  At m0 F N k off rs ro T (vals m0) (fun _ ↦ True)

omit [Host] in
theorem noOut {rs : List (BitVec 64 × Nat)} {q : BitVec 64} : ¬outsOf rs ro q := by
  rintro ⟨i, e, hi, he⟩
  cases hi

theorem whatLayout (hpre : NovelEvalPre m0) {j : Nat} (hj : j < wn m0) :
    Lay m0 F N (whatWin m0 j) := by
  have hw : WhirIn m0 (whatPtr m0 j) 8 N := WhirIn.sub hpre.2.2.1 (by unfold wn at hj; omega)
  exact ⟨hpre.1, by native_decide, by native_decide, ⟨⟨hw.1.1, hw.1.2, hw.2⟩, trivial⟩, List.pairwise_singleton _ _⟩

theorem whatAlias {j : Nat} {T : SState} {m : MachineData} {ret : BitVec 64} :
    AliasesOk (useWhat j T) (envS m0 m F (whatWin m0 j) (vals m0) ret) := by
  apply alOk_cons _ alOk_nil
  by_cases hj : j = 0
  · subst j
    change reg m0 .rcx = reg m0 .rcx + 0 + 0
    simp
  · simp only [whatAddr, hj, ite_false, Arrays.eval_add, Arrays.eval_lit]
    change reg m0 .rcx + BitVec.ofNat 64 (8 * j) = reg m0 .rcx + BitVec.ofNat 64 (8 * j) + 0
    exact (BitVec.add_zero _).symm

theorem whatLoad (hpre : NovelEvalPre m0) {j : Nat} (hj : j < wn m0)
    {T : SState} {m : MachineData} {ret : BitVec 64}
    (hm : Bnd m0 F N (whatWin m0 j) ro T (vals m0) m) :
    (envS m0 m F (whatWin m0 j) (vals m0) ret).load 1 0 8 = vals m0 (64 + j) := by
  rw [load8_eq]
  change (wordOf m.dmem (whatPtr m0 j + BitVec.ofNat 64 0)).toBitVec = _
  rw [BitVec.add_zero]
  have he : vals m0 (64 + j) = ((whatOf m0).getD j 0).toBitVec := by
    simp only [vals, show ¬64 + j < 6 by omega, show 64 + j ≠ 6 by omega, show 64 + j ≠ 7 by omega,
      show 64 + j ≠ 8 by omega, show 64 + j ≠ 9 by omega, show 64 + j ≠ 10 by omega,
      show ¬64 + j < 64 by omega, show 64 + j - 64 = j by omega, ite_false]
  rw [he, whatOf_getD m0 hj]
  apply congrArg UInt64.toBitVec
  apply NativeRustcVm.wordOf_congr
  intro p hp
  rw [← hm.same]
  rintro (hs | ho)
  · have hw := (whatLayout hpre hj).arr.1
    have hn := stack_noWrap hpre.1
    apply NativeRustcVmX64.Arrays.not_inRange_of_apart hw.2.2 hw.2.1 hn hp
    change InRange (stackBelow m0 N) (N + 8) (whatPtr m0 j + BitVec.ofNat 64 p)
    rw [Sym.inRange_iff hn]
    rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono hn (Nat.le_add_right _ _))] at hs
    omega
  · exact noOut ho

theorem normEval {j : Nat} {env : Env} (hvals : env.vars = vals m0) (hload : env.load 1 0 8 = vals m0 (64 + j))
    (v : Sym) : (norm j v).eval env = v.eval env := by
  unfold norm
  split
  · rename_i h; rw [beq_iff_eq] at h; subst v
    simp [Sym.eval, hvals, vals_one]
  · split
    · rename_i h; rw [beq_iff_eq] at h; subst v
      simp [Sym.eval, hvals, hload]
    · rfl

theorem wordLinks {j : Nat} {env : Env} {T U : SState} {call : Bool}
    (hvals : env.vars = vals m0) (hload : env.load 1 0 8 = vals m0 (64 + j))
    (h : linksOk j T U call = true) :
    ∀ p ∈ rL call T U ++ wL T U, p.2.eval env = vals m0 p.1 := by
  intro p hp
  have he := List.all_eq_true.mp h p hp
  rw [beq_iff_eq] at he
  rw [← normEval hvals hload, he]
  exact congrFun hvals _

/-- The compiler unrolled each doubling into scalar calls. This checker links each spill and
saved register to the next template, and checks both scalar operands. -/
theorem oneCall (hp : Placed code k) (hkmul : Spec (Labels.label scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) {j i o : Nat} (hj : j < wn m0)
    (hs : (basisOf m0 j).size = 2 ^ j) (hlt : 2 ^ j < cnt m0) (hi : i < 2 ^ j)
    (hb : 2 ^ j + i < 32) {T : SState} {s : Site} (hc : callOk j i o T s = true)
    {st : MachineState} (h : AtN m0 k o (whatWin m0 j) T st) :
    Eventually (step1 Host.exe) (AtN m0 k (o + s.block.length) (whatWin m0 j) (afterCall j i T s)) st := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, _⟩, hne⟩, hok⟩, hlinks⟩, hdi⟩, hsi⟩, hax⟩, hdx⟩ := hc
  have hin : s.block.IsInfixAt code o := by
    refine ⟨(code.drop o).drop s.block.length, ?_⟩
    exact (congrArg (· ++ (code.drop o).drop s.block.length) hc.symm).trans (List.take_append_drop ..)
  have hnorm (d : MachineData) (hd : Bnd m0 F N (whatWin m0 j) ro T (vals m0) d) (ret : BitVec 64) :=
    normEval (m0 := m0) (env := envS m0 d F (whatWin m0 j) (vals m0) ret) rfl (whatLoad hpre hj hd)
  refine cstep hp hkmul (S := kmulStack) (by native_decide) (whatLayout hpre hj) hin hne rfl hok
    (fun _ _ _ _ _ _ hk ↦ hk) (fun _ _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
    (fun _ hd _ _ ↦ wordLinks rfl (whatLoad hpre hj hd) hlinks) ?_ ?_ rfl rfl rfl (fun _ _ ↦ whatAlias)
    rfl (fun _ _ _ _ _ _ _ _ ↦ trivial) h
  · intro d hd _ v hv mc m' hm hq
    have hv' : v = 32 + 2 ^ j + i := by rw [hax] at hv; cases hv; rfl
    subst v
    have eat {r : Reg64} {t : Nat} (hr : ((after s.block T).reg r).map (norm j) = some (.var t)) :
        reg mc r = vals m0 t := by
      cases hv : (after s.block T).reg r with
      | none => simp [hv] at hr
      | some u =>
        have he : norm j u = .var t := by simpa [hv] using hr
        change mc.regs.get64 r = _
        refine (hm.regs _ _ hv).trans ((hnorm d hd _ u).symm.trans ?_)
        rw [he]
        rfl
    rw [hq.1, eat hdi, eat hsi]
    exact vals_product m0 hj hs hlt hi hb
  · intro _ _ _ v hv
    rw [hdx] at hv
    cases hv

/-- Execute all consecutive scalar calls of one doubling at their checked code locations. -/
theorem chain (hp : Placed code k) (hkmul : Spec (Labels.label scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) {j : Nat} (hj : j < wn m0)
    (hs : (basisOf m0 j).size = 2 ^ j) (hlt : 2 ^ j < cnt m0) (hb : 2 ^ j ≤ 16) :
    ∀ (ss : List Site) {i o : Nat} {T : SState} {st : MachineState}, i + ss.length ≤ 2 ^ j →
      chainOk j i o T ss = true → AtN m0 k o (whatWin m0 j) T st →
      Eventually (step1 Host.exe) (AtN m0 k (o + stepsLen ss) (whatWin m0 j) (chainTpl j i T ss)) st
  | [], i, o, T, st, _, _, h => .done _ (by simpa [stepsLen, chainTpl] using h)
  | s :: ss, i, o, T, st, hlen, hok, h => by
    simp only [chainOk, Bool.and_eq_true] at hok
    simp only [List.length_cons] at hlen
    refine (oneCall hp hkmul hpre hj hs hlt (by omega) (by omega) hok.1 h).bind fun st' hh ↦ ?_
    have he := chain hp hkmul hpre hj hs hlt hb ss (i := i + 1) (by omega) hok.2 hh
    simpa [stepsLen, chainTpl, Nat.add_assoc] using he

end

end NativeRustcVmX64.Whir.NovelEval
