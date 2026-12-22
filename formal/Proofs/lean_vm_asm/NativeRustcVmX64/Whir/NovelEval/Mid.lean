module

public import NativeRustcVmX64.Whir.NovelEval.Inner

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.NovelEval
open NativeRustcVmX64.Ring NativeRustcVmX64.Program
open NativeRustcVmX64.Transcript (after)

public section

variable [Host] {m0 : MachineData} {k : Nat}

abbrev At0 (m0 : MachineData) (k off : Nat) (T : SState) := AtN m0 k off [] T

theorem lay0 (hpre : NovelEvalPre m0) : Lay m0 F N [] :=
  ⟨hpre.1, by decide, by decide, trivial, .nil⟩

theorem plainLinks {ds : List Directive} {T U : SState} {x : Exit}
    (hok : plainOk ds T U x = true) {m : MachineData} {ret : BitVec 64} :
    ∀ p ∈ rL false (after ds T) U ++ wL (after ds T) U,
      p.2.eval (envS m0 m F [] (vals m0) ret) = vals m0 p.1 := by
  intro p hp
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hok).2 p hp
  rw [beq_iff_eq] at he
  unfold litOne at he
  split at he
  · rename_i h; rw [beq_iff_eq] at h
    rw [h]; change 1 = _
    rw [← Sym.var.inj he]
    exact (vals_one m0).symm
  · rw [he]; rfl

theorem branch (hp : Placed code k) (hpre : NovelEvalPre m0) {ds : List Directive} {off next dest : Nat}
    (hin : ds.IsInfixAt code off) (hne : ds ≠ []) (hn : off + ds.length = next)
    {l : Label} (hl : Kraken.Labels.label! l = Host.addrOf (k + dest)) {T U : SState} {b : Bool}
    (hc : ∀ d : MachineData, (condOf ds T).eval (envS m0 d F [] (vals m0) 0) = b)
    (hok : plainOk ds T U (.cond (condOf ds T) l) = true)
    (hU : U.regions = [F + 8] ∧ U.flags = atomFlags ∧ U.labels = [] ∧ U.aliases = [] ∧ U.bounds = [] ∧
      U.known = [] ∧ U.roRegions = [])
    {st : MachineState} (h : At0 m0 k off T st) (hvregs : U.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At0 m0 k (if b then dest else next) U) st := by
  obtain ⟨hsz, hfl, hlab, hal, hbd, hkw, hro⟩ := hU
  exact jcond (hknown := hkw) (hro := hro) (hvregs := hvregs) hp (lay0 hpre) hin hne hn hl (Bool.and_eq_true_iff.mp hok).1
    (fun d _ _ ↦ hc d) (fun _ _ _ _ ↦ plainLinks hok) hsz hfl hlab (fun _ _ ↦ noAl hal) hbd
    (fun _ _ _ _ _ ↦ trivial) h

theorem jump (hp : Placed code k) (hpre : NovelEvalPre m0) {ds : List Directive} {off dest : Nat}
    (hin : ds.IsInfixAt code off) (hne : ds ≠ []) {l : Label} (hl : Kraken.Labels.label! l = Host.addrOf (k + dest))
    {T U : SState} (hok : plainOk ds T U (.jump l) = true)
    (hU : U.regions = [F + 8] ∧ U.flags = atomFlags ∧ U.labels = [] ∧ U.aliases = [] ∧ U.bounds = [] ∧
      U.known = [] ∧ U.roRegions = [])
    {st : MachineState} (h : At0 m0 k off T st) (hvregs : U.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At0 m0 k dest U) st := by
  obtain ⟨hsz, hfl, hlab, hal, hbd, hkw, hro⟩ := hU
  exact jjump (hknown := hkw) (hro := hro) (hvregs := hvregs) hp (lay0 hpre) hin hne hl (Bool.and_eq_true_iff.mp hok).1
    (fun _ _ _ _ ↦ plainLinks hok) hsz hfl hlab (fun _ _ ↦ noAl hal) hbd (fun _ _ _ _ _ ↦ trivial) h

theorem fall (hp : Placed code k) (hpre : NovelEvalPre m0) {ds : List Directive} {off next : Nat}
    (hin : ds.IsInfixAt code off) (hne : ds ≠ []) (hn : off + ds.length = next)
    {T U : SState} (hok : plainOk ds T U .fall = true)
    (hU : U.regions = [F + 8] ∧ U.flags = atomFlags ∧ U.labels = [] ∧ U.aliases = [] ∧ U.bounds = [] ∧
      U.known = [] ∧ U.roRegions = [])
    {st : MachineState} (h : At0 m0 k off T st) (hvregs : U.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At0 m0 k next U) st := by
  obtain ⟨hsz, hfl, hlab, hal, hbd, hkw, hro⟩ := hU
  exact jfall (hknown := hkw) (hro := hro) (hvregs := hvregs) hp (lay0 hpre) hin hne hn (Bool.and_eq_true_iff.mp hok).1
    (fun _ _ _ _ ↦ plainLinks hok) hsz hfl hlab (fun _ _ ↦ noAl hal) hbd (fun _ _ _ _ _ ↦ trivial) h

theorem window {off j : Nat} {T : SState} {st : MachineState} (h : At0 m0 k off T st)
    (hok : SwOk T (useWhat j T) = true) (hkw : T.known = []) (hro : T.roRegions = [])
    (hvregs : (useWhat j T).vregs = [] := by rfl) : AtN m0 k off (whatWin m0 j) (useWhat j T) st := by
  -- A template has no known bytes in the region being replaced.
  exact At.relay (hknown := hkw) (hro := hro) (hvregs := hvregs) h hok rfl (fun _ _ ↦ whatAlias) (fun _ ho ↦ (noOut ho).elim)

theorem unwindow {off j : Nat} {T : SState} {st : MachineState}
    (h : AtN m0 k off (whatWin m0 j) T st) (hok : SwOk T (noWindow T) = true)
    (hkw : T.known = []) (hro : T.roRegions = []) (hvregs : (noWindow T).vregs = [] := by rfl) :
    At0 m0 k off (noWindow T) st :=
  At.relay (hknown := hkw) (hro := hro) (hvregs := hvregs) h hok rfl (fun _ _ ↦ noAl rfl) (fun _ ho ↦ (noOut ho).elim)

/-- By the time the count is limited, exactly the model's basis words have been stored. -/
@[expose] def Ready (m0 : MachineData) (k : Nat) (st : MachineState) : Prop :=
  (∃ n, n ≤ 32 ∧ 0 < cnt m0 ∧ (basisOf m0 (wn m0)).size = n ∧ At0 m0 k b46Offset (tMin n) st) ∨
    ((basisOf m0 (wn m0)).size = 1 ∧ At0 m0 k b11Offset t11 st)

omit [Host] in
theorem sizeAfter {j : Nat} (hj : j < wn m0) (hs : (basisOf m0 j).size = 2 ^ j)
    (hc : 2 ^ j < cnt m0) : (basisOf m0 (j + 1)).size = 2 ^ (j + 1) := by
  rw [basisOf_succ m0 hj (by omega), Array.size_append, Array.size_map, hs, Nat.pow_succ]; omega

omit [Host] in
theorem finalSize {j n : Nat} (hj : j ≤ wn m0) (hs : (basisOf m0 j).size = n)
    (hstop : j = wn m0 ∨ cnt m0 ≤ n) : (basisOf m0 (wn m0)).size = n := by
  rcases hstop with rfl | hc
  · exact hs
  · rwa [basisOf_final m0 hj (by omega)]

end

set_option Elab.async false

public section

variable [Host] {m0 : MachineData} {k : Nat}

theorem cond1_eval (d : MachineData) :
    (condOf b1 t1).eval (envS m0 d F [] (vals m0) 0) = decide (32 < cnt m0) := by
  rw [show condOf b1 t1 = (.and (.not (.cmp .ult .W64 (.var 6) (.lit 32))) (.not (.cmp .eq .W64 (.var 6) (.lit 32)))) by decide +kernel]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult_eq_decide, bv_beq_toNat]
  change ((!(decide (cnt m0 < 32))) && (!(decide (cnt m0 = 32)))) = _
  by_cases h : 32 < cnt m0
  · simp [h, show ¬cnt m0 < 32 by omega, show cnt m0 ≠ 32 by omega]
  · rcases Nat.lt_or_eq_of_le (show cnt m0 ≤ 32 by omega) with hh | hh <;> simp [h, hh]

theorem cond2_eval (d : MachineData) :
    (condOf b2 t1).eval (envS m0 d F [] (vals m0) 0) = decide (wn m0 = 0) := by
  rw [show condOf b2 t1 = (.cmp .eq .W64 (.bin .and .W64 (.var 7) (.var 7)) (.lit 0)) by decide +kernel]
  simp only [Arrays.eval_test, Sym.eval, bv_beq_toNat]
  change decide (wn m0 = 0) = _
  rfl

theorem cond3_eval (d : MachineData) :
    (condOf b3 t3).eval (envS m0 d F [] (vals m0) 0) = decide (cnt m0 < 2) := by
  rw [show condOf b3 t3 = (.cmp .ult .W64 (.var 6) (.lit 2)) by decide +kernel]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult_eq_decide]
  change decide (cnt m0 < 2) = _
  rfl

theorem cond5_eval (d : MachineData) :
    (condOf b5 t5).eval (envS m0 d F [] (vals m0) 0) = decide (wn m0 = 1) := by
  rw [show condOf b5 t5 = (.cmp .eq .W64 (.var 7) (.lit 1)) by decide +kernel]
  simp only [Arrays.eval_cmp_eq, Sym.eval, bv_beq_toNat]
  change decide (wn m0 = 1) = _
  rfl

theorem cond6_eval (d : MachineData) :
    (condOf b6 t6).eval (envS m0 d F [] (vals m0) 0) = decide (cnt m0 = 2) := by
  rw [show condOf b6 t6 = (.cmp .eq .W64 (.var 6) (.lit 2)) by decide +kernel]
  simp only [Arrays.eval_cmp_eq, Sym.eval, bv_beq_toNat]
  change decide (cnt m0 = 2) = _
  rfl

theorem cond9_eval (d : MachineData) :
    (condOf b9 t9).eval (envS m0 d F [] (vals m0) 0) = decide (wn m0 ≠ 2) := by
  rw [show condOf b9 t9 = (.not (.cmp .eq .W64 (.var 7) (.lit 2))) by decide +kernel]
  simp only [Arrays.eval_not, Arrays.eval_cmp_eq, Sym.eval, bv_beq_toNat]
  change (!(decide (wn m0 = 2))) = _
  by_cases h : wn m0 = 2 <;> simp [h]

theorem cond11_eval (d : MachineData) :
    (condOf b11 t11).eval (envS m0 d F [] (vals m0) 0) = decide (cnt m0 ≠ 0) := by
  rw [show condOf b11 t11 = (.not (.cmp .eq .W64 (.bin .and .W64 (.var 6) (.var 6)) (.lit 0))) by decide +kernel]
  simp only [Arrays.eval_not, Arrays.eval_test, Sym.eval, bv_beq_toNat]
  change (!(decide (cnt m0 = 0))) = _
  by_cases h : cnt m0 = 0 <;> simp [h]

theorem cond13_eval (d : MachineData) :
    (condOf b13 t10a).eval (envS m0 d F [] (vals m0) 0) = decide (cnt m0 < 5) := by
  rw [show condOf b13 t10a = (.cmp .ult .W64 (.var 6) (.lit 5)) by decide +kernel]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult_eq_decide]
  change decide (cnt m0 < 5) = _
  rfl

theorem cond18_eval (d : MachineData) :
    (condOf b18 t18).eval (envS m0 d F [] (vals m0) 0) = decide (wn m0 = 3) := by
  rw [show condOf b18 t18 = (.cmp .eq .W64 (.var 7) (.lit 3)) by decide +kernel]
  simp only [Arrays.eval_cmp_eq, Sym.eval, bv_beq_toNat]
  change decide (wn m0 = 3) = _
  rfl

theorem cond19_eval (d : MachineData) :
    (condOf b19 t10b).eval (envS m0 d F [] (vals m0) 0) = decide (cnt m0 < 9) := by
  rw [show condOf b19 t10b = (.cmp .ult .W64 (.var 6) (.lit 9)) by decide +kernel]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult_eq_decide]
  change decide (cnt m0 < 9) = _
  rfl

private def guard28 (a b : SBool) : SBool :=
  let x := Sym.bin .merge .W8 (.reg .rcx) (.ite a (.lit 1) (.lit 0))
  let y := Sym.bin .merge .W8 (.reg .rdx) (.ite b (.lit 1) (.lit 0))
  .not (.cmp .eq .W8 (.bin .merge .W8 x (.bin .and .W8 x y)) (.lit 1))

private theorem guard28_eval (a b : SBool) (env : Env) :
    (guard28 a b).eval env = !(a.eval env && b.eval env) := by
  simp only [guard28, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, Arrays.low8_replaceLow]
  cases a.eval env <;> cases b.eval env <;> decide +kernel

theorem cond28_eval (d : MachineData) :
    (condOf b28 t28).eval (envS m0 d F [] (vals m0) 0) = decide (wn m0 = 4 ∨ cnt m0 < 17) := by
  rw [show condOf b28 t28 = guard28 (.not (.cmp .ult .W64 (.var 6) (.lit 17)))
    (.not (.cmp .eq .W64 (.var 7) (.lit 4))) by decide +kernel, guard28_eval]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult_eq_decide, bv_beq_toNat]
  change (!(!decide (cnt m0 < 17) && !decide (wn m0 = 4))) = _
  by_cases hc : cnt m0 < 17 <;> by_cases hw : wn m0 = 4 <;> simp [hc, hw]

theorem run1_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (32 < cnt m0) = true)
    (h : At0 m0 k b1Offset t1 st) : Eventually (step1 Host.exe) (At0 m0 k b53Offset t1) st :=
  branch (T := t1) (U := t1) (l := label_19) (dest := b53Offset) (next := b2Offset) hp hpre b1_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_19_at) (fun d ↦ (cond1_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run1_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (32 < cnt m0) = false)
    (h : At0 m0 k b1Offset t1 st) : Eventually (step1 Host.exe) (At0 m0 k b2Offset t1) st :=
  branch (T := t1) (U := t1) (l := label_19) (dest := b53Offset) (next := b2Offset) hp hpre b1_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_19_at) (fun d ↦ (cond1_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run2_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 0) = true)
    (h : At0 m0 k b2Offset t1 st) : Eventually (step1 Host.exe) (At0 m0 k b11Offset t11) st :=
  branch (T := t1) (U := t11) (l := label_7) (dest := b11Offset) (next := b3Offset) hp hpre b2_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_7_at) (fun d ↦ (cond2_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run2_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 0) = false)
    (h : At0 m0 k b2Offset t1 st) : Eventually (step1 Host.exe) (At0 m0 k b3Offset t3) st :=
  branch (T := t1) (U := t3) (l := label_7) (dest := b11Offset) (next := b3Offset) hp hpre b2_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_7_at) (fun d ↦ (cond2_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run3_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 < 2) = true)
    (h : At0 m0 k b3Offset t3 st) : Eventually (step1 Host.exe) (At0 m0 k b11Offset t11) st :=
  branch (T := t3) (U := t11) (l := label_7) (dest := b11Offset) (next := b4Offset) hp hpre b3_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_7_at) (fun d ↦ (cond3_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run3_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 < 2) = false)
    (h : At0 m0 k b3Offset t3 st) : Eventually (step1 Host.exe) (At0 m0 k b4Offset t3) st :=
  branch (T := t3) (U := t3) (l := label_7) (dest := b11Offset) (next := b4Offset) hp hpre b3_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_7_at) (fun d ↦ (cond3_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run5_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 1) = true)
    (h : At0 m0 k b5Offset t5 st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 2)) st :=
  branch (T := t5) (U := (tMin 2)) (l := label_15) (dest := b46Offset) (next := b6Offset) hp hpre b5_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond5_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run5_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 1) = false)
    (h : At0 m0 k b5Offset t5 st) : Eventually (step1 Host.exe) (At0 m0 k b6Offset t6) st :=
  branch (T := t5) (U := t6) (l := label_15) (dest := b46Offset) (next := b6Offset) hp hpre b5_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond5_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run6_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 = 2) = true)
    (h : At0 m0 k b6Offset t6 st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 2)) st :=
  branch (T := t6) (U := (tMin 2)) (l := label_15) (dest := b46Offset) (next := b7Offset) hp hpre b6_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond6_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run6_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 = 2) = false)
    (h : At0 m0 k b6Offset t6 st) : Eventually (step1 Host.exe) (At0 m0 k b7Offset (noWindow t7)) st :=
  branch (T := t6) (U := (noWindow t7)) (l := label_15) (dest := b46Offset) (next := b7Offset) hp hpre b6_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond6_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run9_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 ≠ 2) = true)
    (h : At0 m0 k b9Offset t9 st) : Eventually (step1 Host.exe) (At0 m0 k b13Offset t10a) st :=
  branch (T := t9) (U := t10a) (l := label_9) (dest := b13Offset) (next := b10Offset) hp hpre b9_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_9_at) (fun d ↦ (cond9_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run9_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 ≠ 2) = false)
    (h : At0 m0 k b9Offset t9 st) : Eventually (step1 Host.exe) (At0 m0 k b10Offset t10a) st :=
  branch (T := t9) (U := t10a) (l := label_9) (dest := b13Offset) (next := b10Offset) hp hpre b9_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_9_at) (fun d ↦ (cond9_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run11_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 ≠ 0) = true)
    (h : At0 m0 k b11Offset t11 st) : Eventually (step1 Host.exe) (At0 m0 k b47Offset (tSmall (.lit 1))) st :=
  branch (T := t11) (U := (tSmall (.lit 1))) (l := label_16) (dest := b47Offset) (next := b12Offset) hp hpre b11_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_16_at) (fun d ↦ (cond11_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run11_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 ≠ 0) = false)
    (h : At0 m0 k b11Offset t11 st) : Eventually (step1 Host.exe) (At0 m0 k b12Offset (tSmall (.lit 1))) st :=
  branch (T := t11) (U := (tSmall (.lit 1))) (l := label_16) (dest := b47Offset) (next := b12Offset) hp hpre b11_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_16_at) (fun d ↦ (cond11_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run13_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 < 5) = true)
    (h : At0 m0 k b13Offset t10a st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 4)) st :=
  branch (T := t10a) (U := (tMin 4)) (l := label_15) (dest := b46Offset) (next := b14Offset) hp hpre b13_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond13_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run13_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 < 5) = false)
    (h : At0 m0 k b13Offset t10a st) : Eventually (step1 Host.exe) (At0 m0 k b14Offset (noWindow t14)) st :=
  branch (T := t10a) (U := (noWindow t14)) (l := label_15) (dest := b46Offset) (next := b14Offset) hp hpre b13_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond13_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run18_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 3) = true)
    (h : At0 m0 k b18Offset t18 st) : Eventually (step1 Host.exe) (At0 m0 k b10Offset t10b) st :=
  branch (T := t18) (U := t10b) (l := label_6) (dest := b10Offset) (next := b19Offset) hp hpre b18_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_6_at) (fun d ↦ (cond18_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run18_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 3) = false)
    (h : At0 m0 k b18Offset t18 st) : Eventually (step1 Host.exe) (At0 m0 k b19Offset t10b) st :=
  branch (T := t18) (U := t10b) (l := label_6) (dest := b10Offset) (next := b19Offset) hp hpre b18_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_6_at) (fun d ↦ (cond18_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run19_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 < 9) = true)
    (h : At0 m0 k b19Offset t10b st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 8)) st :=
  branch (T := t10b) (U := (tMin 8)) (l := label_15) (dest := b46Offset) (next := b20Offset) hp hpre b19_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond19_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run19_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (cnt m0 < 9) = false)
    (h : At0 m0 k b19Offset t10b st) : Eventually (step1 Host.exe) (At0 m0 k b20Offset (noWindow t20)) st :=
  branch (T := t10b) (U := (noWindow t20)) (l := label_15) (dest := b46Offset) (next := b20Offset) hp hpre b19_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond19_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run28_true (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 4 ∨ cnt m0 < 17) = true)
    (h : At0 m0 k b28Offset t28 st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 16)) st :=
  branch (T := t28) (U := (tMin 16)) (l := label_15) (dest := b46Offset) (next := b29Offset) hp hpre b28_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond28_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run28_false (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (hc : decide (wn m0 = 4 ∨ cnt m0 < 17) = false)
    (h : At0 m0 k b28Offset t28 st) : Eventually (step1 Host.exe) (At0 m0 k b29Offset (noWindow t29)) st :=
  branch (T := t28) (U := (noWindow t29)) (l := label_15) (dest := b46Offset) (next := b29Offset) hp hpre b28_in_code (by decide +kernel) (by decide +kernel)
    (hp.label label_15_at) (fun d ↦ (cond28_eval d).trans hc) (by decide +kernel)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run10_t10a (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (h : At0 m0 k b10Offset t10a st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 4)) st :=
  jump hp hpre b10_in_code (by decide +kernel) (hp.label label_15_at)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run10_t10b (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (h : At0 m0 k b10Offset t10b st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 8)) st :=
  jump hp hpre b10_in_code (by decide +kernel) (hp.label label_15_at)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem run45_t45 (hp : Placed code k) (hpre : NovelEvalPre m0) {st : MachineState}
    (h : At0 m0 k b45Offset t45 st) : Eventually (step1 Host.exe) (At0 m0 k b46Offset (tMin 32)) st :=
  fall hp hpre b45_in_code (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h

theorem double0 (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hj : 0 < wn m0) (hs : (basisOf m0 0).size = 1) (hc : 1 < cnt m0)
    {st : MachineState} (h : At0 m0 k b4Offset t3 st) :
    Eventually (step1 Host.exe) (At0 m0 k b5Offset t5) st := by
  have hw : AtN m0 k b4Offset (whatWin m0 0) t4 st := window h (by decide +kernel) rfl rfl
  have hC := chain hp hkmul hpre hj hs hc (by decide) group0 (by decide) group0_ok hw
  exact hC.mono fun _ h' ↦ unwindow h' (by decide +kernel) rfl rfl

theorem double1 (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hj : 1 < wn m0) (hs : (basisOf m0 1).size = 2) (hc : 2 < cnt m0)
    {st : MachineState} (h : At0 m0 k b7Offset (noWindow t7) st) :
    Eventually (step1 Host.exe) (At0 m0 k b9Offset t9) st := by
  have hw : AtN m0 k b7Offset (whatWin m0 1) t7 st := window h (by decide +kernel) rfl rfl
  have hC := chain hp hkmul hpre hj hs hc (by decide) group1 (by decide) group1_ok hw
  exact hC.mono fun _ h' ↦ unwindow h' (by decide +kernel) rfl rfl

theorem double2 (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hj : 2 < wn m0) (hs : (basisOf m0 2).size = 4) (hc : 4 < cnt m0)
    {st : MachineState} (h : At0 m0 k b14Offset (noWindow t14) st) :
    Eventually (step1 Host.exe) (At0 m0 k b18Offset t18) st := by
  have hw : AtN m0 k b14Offset (whatWin m0 2) t14 st := window h (by decide +kernel) rfl rfl
  have hC := chain hp hkmul hpre hj hs hc (by decide) group2 (by decide) group2_ok hw
  exact hC.mono fun _ h' ↦ unwindow h' (by decide +kernel) rfl rfl

theorem double3 (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hj : 3 < wn m0) (hs : (basisOf m0 3).size = 8) (hc : 8 < cnt m0)
    {st : MachineState} (h : At0 m0 k b20Offset (noWindow t20) st) :
    Eventually (step1 Host.exe) (At0 m0 k b28Offset t28) st := by
  have hw : AtN m0 k b20Offset (whatWin m0 3) t20 st := window h (by decide +kernel) rfl rfl
  have hC := chain hp hkmul hpre hj hs hc (by decide) group3 (by decide) group3_ok hw
  exact hC.mono fun _ h' ↦ unwindow h' (by decide +kernel) rfl rfl

theorem double4 (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hj : 4 < wn m0) (hs : (basisOf m0 4).size = 16) (hc : 16 < cnt m0)
    {st : MachineState} (h : At0 m0 k b29Offset (noWindow t29) st) :
    Eventually (step1 Host.exe) (At0 m0 k b45Offset t45) st := by
  have hw : AtN m0 k b29Offset (whatWin m0 4) t29 st := window h (by decide +kernel) rfl rfl
  have hC := chain hp hkmul hpre hj hs hc (by decide) group4 (by decide) group4_ok hw
  exact hC.mono fun _ h' ↦ unwindow h' (by decide +kernel) rfl rfl

/-- The guarded straight-line `What` blocks finish with the same stopped basis as the model. -/
theorem basis (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hc : cnt m0 ≤ 32) {st : MachineState} (h : At0 m0 k b2Offset t1 st) :
    Eventually (step1 Host.exe) (Ready m0 k) st := by
  have h0 : (basisOf m0 0).size = 1 := by simp [basisOf, NativeRustcVm.Whir.novelPre_zero]
  by_cases hw0 : wn m0 = 0
  · exact (run2_true hp hpre (by simp [hw0]) h).mono fun _ h' ↦ .inr ⟨by rwa [hw0], h'⟩
  refine (run2_false hp hpre (by simp [hw0]) h).bind fun s3 h3 ↦ ?_
  by_cases hc0 : cnt m0 < 2
  · exact (run3_true hp hpre (by simp [hc0]) h3).mono fun _ h' ↦
      .inr ⟨finalSize (Nat.zero_le _) h0 (.inr (by omega)), h'⟩
  refine (run3_false hp hpre (by simp [hc0]) h3).bind fun s4 h4 ↦ ?_
  have hw1 : 0 < wn m0 := by omega
  have hs1 : (basisOf m0 1).size = 2 := sizeAfter hw1 h0 (by omega)
  refine (double0 hp hkmul hpre hw1 h0 (by omega) h4).bind fun s5 h5 ↦ ?_
  by_cases hwe1 : wn m0 = 1
  · exact (run5_true hp hpre (by simp [hwe1]) h5).mono fun _ h' ↦ .inl ⟨2, by decide, by omega, by rwa [hwe1], h'⟩
  refine (run5_false hp hpre (by simp [hwe1]) h5).bind fun s6 h6 ↦ ?_
  by_cases hce2 : cnt m0 = 2
  · exact (run6_true hp hpre (by simp [hce2]) h6).mono fun _ h' ↦
      .inl ⟨2, by decide, by omega, finalSize (by omega) hs1 (.inr (by omega)), h'⟩
  refine (run6_false hp hpre (by simp [hce2]) h6).bind fun s7 h7 ↦ ?_
  have hw2 : 1 < wn m0 := by omega
  have hc2 : 2 < cnt m0 := by omega
  have hs2 : (basisOf m0 2).size = 4 := sizeAfter hw2 hs1 hc2
  refine (double1 hp hkmul hpre hw2 hs1 hc2 h7).bind fun s9 h9 ↦ ?_
  by_cases hwe2 : wn m0 = 2
  · refine (run9_false hp hpre (by simp [hwe2]) h9).bind fun _ h10 ↦ ?_
    exact (run10_t10a hp hpre h10).mono fun _ h' ↦ .inl ⟨4, by decide, by omega, by rwa [hwe2], h'⟩
  refine (run9_true hp hpre (by simp [hwe2]) h9).bind fun s13 h13 ↦ ?_
  by_cases hc4 : cnt m0 < 5
  · exact (run13_true hp hpre (by simp [hc4]) h13).mono fun _ h' ↦
      .inl ⟨4, by decide, by omega, finalSize (by omega) hs2 (.inr (by omega)), h'⟩
  refine (run13_false hp hpre (by simp [hc4]) h13).bind fun s14 h14 ↦ ?_
  have hw3 : 2 < wn m0 := by omega
  have hs3 : (basisOf m0 3).size = 8 := sizeAfter hw3 hs2 (by omega)
  refine (double2 hp hkmul hpre hw3 hs2 (by omega) h14).bind fun s18 h18 ↦ ?_
  by_cases hwe3 : wn m0 = 3
  · refine (run18_true hp hpre (by simp [hwe3]) h18).bind fun _ h10 ↦ ?_
    exact (run10_t10b hp hpre h10).mono fun _ h' ↦ .inl ⟨8, by decide, by omega, by rwa [hwe3], h'⟩
  refine (run18_false hp hpre (by simp [hwe3]) h18).bind fun s19 h19 ↦ ?_
  by_cases hc8 : cnt m0 < 9
  · exact (run19_true hp hpre (by simp [hc8]) h19).mono fun _ h' ↦
      .inl ⟨8, by decide, by omega, finalSize (by omega) hs3 (.inr (by omega)), h'⟩
  refine (run19_false hp hpre (by simp [hc8]) h19).bind fun s20 h20 ↦ ?_
  have hw4 : 3 < wn m0 := by omega
  have hs4 : (basisOf m0 4).size = 16 := sizeAfter hw4 hs3 (by omega)
  refine (double3 hp hkmul hpre hw4 hs3 (by omega) h20).bind fun s28 h28 ↦ ?_
  by_cases hstop : wn m0 = 4 ∨ cnt m0 < 17
  · exact (run28_true hp hpre (by simp [hstop]) h28).mono fun _ h' ↦
      .inl ⟨16, by decide, by omega, finalSize (by omega) hs4 (by omega), h'⟩
  refine (run28_false hp hpre (by simp [hstop]) h28).bind fun s29 h29 ↦ ?_
  have hw5 : 4 < wn m0 := by omega
  have hs5 : (basisOf m0 5).size = 32 := sizeAfter hw5 hs4 (by omega)
  refine (double4 hp hkmul hpre hw5 hs4 (by omega) h29).bind fun s45 h45 ↦ ?_
  exact (run45_t45 hp hpre h45).mono fun _ h' ↦
    .inl ⟨32, by decide, by omega, finalSize (by omega) hs5 (.inr hc), h'⟩

end

end NativeRustcVmX64.Whir.NovelEval
