module

public import NativeRustcVmArm.Whir.NovelEval.Inner
public meta import Lean

/-! The compiler duplicates the five potential doublings. The dataflow checker proves
that every taken exit contains the model prefix; the branch guards prove the model
would not grow it further. -/

namespace NativeRustcVmArm.Whir.NovelEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NovelEval NativeVm.Model
open NativeRustcVm.Whir

private def shape : Nat → Array BasisExpr
  | 0 => #[.lit 1]
  | j + 1 => shape j ++ (shape j).map (fun p ↦ .mul p (.what j))

private theorem shape_size (j : Nat) : (shape j).size = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [shape, ih, Nat.pow_succ]; omega

private theorem shape_eval {m0 : MachineData} {j : Nat} (hj : j ≤ wn m0)
    (hc : ∀ i < j, 2 ^ i < cnt m0) : (shape j).map (BasisExpr.eval m0) = basisOf m0 j := by
  induction j with
  | zero => simp [shape, basisOf, novelPre_zero, BasisExpr.eval]
  | succ j ih =>
    have he := ih (by omega) (fun i hi ↦ hc i (by omega))
    have hsize : (basisOf m0 j).size = 2 ^ j := by rw [← he, Array.size_map, shape_size]
    rw [basisOf_succ m0 (j := j) (by omega) (hsize ▸ hc j (by omega)), shape, Array.map_append,
      ← he, Array.map_map, Array.map_map]
    rfl

private theorem stable_shape {m0 : MachineData} {j : Nat} (hj : j ≤ wn m0)
    (hc : ∀ i < j, 2 ^ i < cnt m0) (hstop : wn m0 = j ∨ cnt m0 ≤ 2 ^ j) :
    (shape j).map (BasisExpr.eval m0) = basisOf m0 (wn m0) := by
  have he := shape_eval hj hc
  rcases hstop with h | h
  · rwa [h]
  · have hs : (basisOf m0 j).size = 2 ^ j := by rw [← he, Array.size_map, shape_size]
    exact he.trans ((novelPre_stable (whatOf m0) (hs ▸ h) (wn m0) hj).symm)

private theorem guard_prefix {m0 : MachineData} {j : Nat} (h : 2 ^ j < cnt m0) :
    ∀ i < j + 1, 2 ^ i < cnt m0 := fun i hi ↦
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j)).trans_lt h

private theorem basis_mid {m0 st : MachineData} {V : BasisView} {j : Nat}
    (hfr : NFrame m0 st) (hf : BasisFit m0 st V) (hj : j ≤ wn m0)
    (hc : ∀ i < j, 2 ^ i < cnt m0) (hstop : wn m0 = j ∨ cnt m0 ≤ 2 ^ j)
    (h19 : V.reg .X19 = some (.arg .X0)) (h20 : V.reg .X20 = some (.arg .X1))
    (h21 : V.reg .X21 = some (.arg .X2))
    (hw : ∀ i (hi : i < (shape j).size), V.word (80 + 8 * i) = some ((shape j)[i]'hi)) :
    Mid m0 st := by
  refine ⟨hfr, ⟨hf.reg .X19 _ h19, hf.reg .X20 _ h20, hf.reg .X21 _ h21⟩, ?_⟩
  unfold BasisAt
  rw [← stable_shape hj hc hstop]
  apply NativeRustcVm.wordsAt_iff.mpr
  intro i hi
  have hi' : i < (shape j).size := by simpa using hi
  rw [addr_add, Array.getElem_toList, Array.getElem_map]
  exact (hf.word _ _ (hw i hi')).2

private theorem basis_pc [Host] {k : Nat} {m0 : MachineData} {s : MachineState} {V : BasisView}
    {j : Nat} (hfr : NFrame m0 s.data) (hf : BasisFit m0 s.data V) (hj : j ≤ wn m0)
    (hc : ∀ i < j, 2 ^ i < cnt m0) (hstop : wn m0 = j ∨ cnt m0 ≤ 2 ^ j)
    (h19 : V.reg .X19 = some (.arg .X0)) (h20 : V.reg .X20 = some (.arg .X1))
    (h21 : V.reg .X21 = some (.arg .X2))
    (hw : ∀ i (hi : i < (shape j).size), V.word (80 + 8 * i) = some ((shape j)[i]'hi))
    (hj5 : j ≤ 5) (h8 : V.reg .X8 = some (.lit (2 ^ j : Nat).toUInt64)) (hp : s.pc = Host.addrOf (k + b8Offset))
    (hpos : 0 < cnt m0) : BasisExit k m0 s := by
  refine ⟨basis_mid hfr hf hj hc hstop h19 h20 h21 hw, .inl ⟨hp, ?_, hpos⟩⟩
  have e := hf.reg .X8 _ h8
  change s.data.regs.X8 = _ at e
  rw [e, BasisExpr.eval, ← stable_shape hj hc hstop, Array.size_map, shape_size]
  exact natCast_toUInt64_toNat ((Nat.pow_le_pow_right (by decide : 0 < 2) hj5).trans_lt (by native_decide))

private theorem basis_pc_one [Host] {k : Nat} {m0 : MachineData} {s : MachineState} {V : BasisView}
    (hfr : NFrame m0 s.data) (hf : BasisFit m0 s.data V) (hstop : wn m0 = 0 ∨ cnt m0 ≤ 1)
    (h19 : V.reg .X19 = some (.arg .X0)) (h20 : V.reg .X20 = some (.arg .X1))
    (h21 : V.reg .X21 = some (.arg .X2)) (hw : V.word 80 = some (.lit 1))
    (hp : s.pc = Host.addrOf (k + b10Offset)) : BasisExit k m0 s := by
  have hj : 0 ≤ wn m0 := Nat.zero_le _
  have hc : ∀ i < 0, 2 ^ i < cnt m0 := fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
  refine ⟨basis_mid hfr hf hj hc hstop h19 h20 h21 ?_, .inr ⟨hp, ?_⟩⟩
  · intro i hi
    have h0 : i = 0 := by simpa [shape] using hi
    subst i; exact hw
  · rw [← stable_shape hj hc hstop, Array.size_map, shape_size]; rfl

/-- Snapshot the live inputs of the last doubling. The low frame words are spills of
basis entries 14 down to 7, then entry 4; the 16-word basis starts at byte 80. -/
private def finalInputs : BasisView where
  reg
    | .X0 => (shape 4)[15]?
    | .X19 => some (.arg .X0)
    | .X20 => some (.arg .X1)
    | .X21 => some (.arg .X2)
    | .X22 => some (.arg .X3)
    | .X24 => (shape 4)[1]?
    | .X25 => (shape 4)[2]?
    | .X26 => (shape 4)[3]?
    | .X28 => (shape 4)[5]?
    | .X29 => (shape 4)[6]?
    | _ => none
  word o := if o % 8 = 0 ∧ o / 8 < 26 then
    ((#[none] ++ (#[14, 13, 12, 11, 10, 9, 8, 7, 4].map (fun i ↦ (shape 4)[i]?)) ++
      (shape 4).map some)[o / 8]?).join
    else none

private theorem cache_final_inputs {m0 st : MachineData} {V : BasisView} (hf : BasisFit m0 st V)
    (hr : ∀ r, finalInputs.reg r = none ∨ finalInputs.reg r = V.reg r)
    (hw : ∀ i < 26, finalInputs.word (8 * i) = V.word (8 * i)) :
    BasisFit m0 st finalInputs := by
  constructor
  · intro r e he
    rcases hr r with h | h
    · rw [h] at he; contradiction
    · exact hf.reg r e (h ▸ he)
  · intro o e he
    have he' := he
    simp only [finalInputs] at he'
    split at he'
    next ho =>
      have hz : o = 8 * (o / 8) := by omega
      have h := hw (o / 8) ho.2
      rw [← hz] at h
      exact hf.word o e (h ▸ he)
    next => contradiction

open Lean in
macro "nv_block " n:num : tactic => do
  let b := n.getNat
  let inf := mkIdent (Name.mkSimple ("b" ++ toString b ++ "_in_code"))
  let run := mkIdent (Name.mkSimple ("run_basis" ++ toString b))
  let writes := mkIdent (Name.mkSimple ("basis" ++ toString b ++ "_writes"))
  let id := fun name ↦ mkIdent (Name.mkSimple name)
  let hp := id "hp"; let hpre := id "hpre"; let hfr := id "hfr"; let hf := id "hf"
  let hpc := id "hpc"; let st := id "st"
  -- The only indexed load in a basis block is its stage's scalar.
  `(tactic|
    refine basis_block $hpre $hfr $hf (List.IsInfixAt.trans $inf ($hp).1 (List.cons_ne_nil _ _))
      $run $writes $hpc (by intro i hi; simp at hi <;> subst i <;> omega)
      (by intro hi; first | contradiction | rfl) fun $st $hfr $hf $hpc ↦ ?_)

open Lean in
macro "nv_mul " b:num : tactic => do
  let id := fun name ↦ mkIdent (Name.mkSimple name)
  let hpre := id "hpre"; let hfr := id "hfr"; let hf := id "hf"
  let hpc := id "hpc"; let st := id "st"; let hkmul := id "hkmul"
  `(tactic| (nv_block $b; refine basis_call $hpre $hfr $hf $hkmul $hpc fun $st $hfr $hf $hpc ↦ ?_))

macro "nv_branch " loc:Lean.Parser.Tactic.location : tactic => `(tactic|
  (simp only [PcOk] $loc; sym_simp $loc;
   simp only [Env.ofMachine_regs, bv_beq_toNat, bv_ult_toNat, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.one_mod, show 2 % 2 ^ 64 = 2 from rfl, show 3 % 2 ^ 64 = 3 from rfl,
      show 4 % 2 ^ 64 = 4 from rfl, show 5 % 2 ^ 64 = 5 from rfl,
      show 9 % 2 ^ 64 = 9 from rfl, show 16 % 2 ^ 64 = 16 from rfl] $loc))

private theorem reg_count {m0 st : MachineData} {V : BasisView} (hf : BasisFit m0 st V)
    (h : V.reg .X21 = some (.arg .X2)) : (st.regs.getXReg .X21).toBitVec.toNat = cnt m0 :=
  congrArg UInt64.toNat (hf.reg .X21 _ h)

private theorem reg_what {m0 st : MachineData} {V : BasisView} (hf : BasisFit m0 st V)
    (h : V.reg .X23 = some (.arg .X4)) : (st.regs.getXReg .X23).toBitVec.toNat = wn m0 :=
  congrArg UInt64.toNat (hf.reg .X23 _ h)

public section

variable [Host] {k : Nat}

/-- The final doubling is unconditional once both residual guards permit it. -/
private theorem final_doubling (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {m0 : MachineData} (hpre : NovelEvalPre m0) (hc : cnt m0 ≤ 32)
    (hw : 4 < wn m0) (hn : 16 < cnt m0) {st : MachineState}
    (hfr : NFrame m0 st.data) (hf : BasisFit m0 st.data finalInputs)
    (hpc : st.pc = Host.addrOf (k + b40Offset)) :
    Eventually (step1 Host.exe) (BasisExit k m0) st := by
  nv_mul 40
  nv_mul 41
  nv_mul 42
  nv_mul 43
  nv_mul 44
  nv_mul 45
  nv_mul 46
  nv_mul 47
  nv_mul 48
  nv_mul 49
  nv_mul 50
  nv_mul 51
  nv_mul 52
  nv_mul 53
  nv_mul 54
  nv_mul 55
  nv_block 56
  simp only [PcOk] at hpc
  exact .done _ (basis_pc hfr hf (j := 5) (by omega) (guard_prefix (by omega : 2 ^ 4 < cnt m0))
    (.inr hc) rfl rfl rfl (by native_decide) (by native_decide) rfl
    (hpc.trans (hp.label (j := b8Offset) label_6_at)) (by omega))

/-- The basis-building control flow implements precisely the early-stop conditions. -/
theorem build_basis (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {m0 : MachineData} (hpre : NovelEvalPre m0) (hc : cnt m0 ≤ 32)
    {st : MachineState} (hfr : NFrame m0 st.data) (hf : BasisFit m0 st.data BasisView.entry)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) :
    Eventually (step1 Host.exe) (BasisExit k m0) st := by
  have hw0 := reg_what hf rfl
  nv_block 2
  nv_branch at hpc
  rw [hw0] at hpc
  by_cases h0 : wn m0 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc
    exact .done _ (basis_pc_one hfr hf (.inl h0) rfl rfl rfl rfl
      (hpc.trans (hp.label (j := b10Offset) label_8_at)))
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  have hn0 := reg_count hf rfl
  nv_block 3
  nv_branch at hpc
  rw [hn0] at hpc
  by_cases hc0 : cnt m0 < 2
  · simp only [hc0, decide_true, ↓reduceIte] at hpc
    exact .done _ (basis_pc_one hfr hf (.inr (by omega)) rfl rfl rfl rfl
      (hpc.trans (hp.label (j := b10Offset) label_8_at)))
  simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  nv_mul 4
  have hw1 := reg_what hf rfl
  nv_block 5
  nv_branch at hpc
  rw [hw1] at hpc
  by_cases h1 : wn m0 = 1
  · simp only [h1, decide_true, ↓reduceIte] at hpc
    rw [hp.label (j := b7Offset) label_5_at] at hpc
    nv_block 7
    exact .done _ (basis_pc hfr hf (j := 1) (by omega) (guard_prefix (by omega : 2 ^ 0 < cnt m0))
      (.inl h1) rfl rfl rfl (by native_decide) (by native_decide) rfl hpc (by omega))
  simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  have hn1 := reg_count hf rfl
  nv_block 6
  nv_branch at hpc
  rw [hn1] at hpc
  by_cases hc1 : cnt m0 = 2
  · simp only [hc1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    nv_block 7
    exact .done _ (basis_pc hfr hf (j := 1) (by omega) (guard_prefix (by omega : 2 ^ 0 < cnt m0))
      (.inr (by omega)) rfl rfl rfl (by native_decide) (by native_decide) rfl hpc (by omega))
  simp only [hc1, decide_false, Bool.not_false, ↓reduceIte] at hpc
  rw [hp.label (j := b21Offset) label_15_at] at hpc
  nv_mul 21
  nv_mul 22
  have hw2 := reg_what hf rfl
  nv_block 23
  nv_branch at hpc
  rw [hw2] at hpc
  by_cases h2 : wn m0 = 2
  · simp only [h2, decide_true, ↓reduceIte] at hpc
    rw [hp.label (j := b57Offset) label_21_at] at hpc
    nv_block 57
    simp only [PcOk] at hpc
    exact .done _ (basis_pc hfr hf (j := 2) (by omega) (guard_prefix (by omega : 2 ^ 1 < cnt m0))
      (.inl h2) rfl rfl rfl (by native_decide) (by native_decide) rfl
      (hpc.trans (hp.label (j := b8Offset) label_6_at)) (by omega))
  simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  have hn2 := reg_count hf rfl
  nv_block 24
  nv_branch at hpc
  rw [hn2] at hpc
  by_cases hc2 : cnt m0 < 5
  · simp only [hc2, decide_true, ↓reduceIte] at hpc
    rw [hp.label (j := b57Offset) label_21_at] at hpc
    nv_block 57
    simp only [PcOk] at hpc
    exact .done _ (basis_pc hfr hf (j := 2) (by omega) (guard_prefix (by omega : 2 ^ 1 < cnt m0))
      (.inr (by omega)) rfl rfl rfl (by native_decide) (by native_decide) rfl
      (hpc.trans (hp.label (j := b8Offset) label_6_at)) (by omega))
  simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  nv_mul 25
  nv_mul 26
  nv_mul 27
  nv_mul 28
  have hw3 := reg_what hf rfl
  nv_block 29
  nv_branch at hpc
  rw [hw3] at hpc
  by_cases h3 : wn m0 = 3
  · simp only [h3, decide_true, ↓reduceIte] at hpc
    rw [hp.label (j := b58Offset) label_22_at] at hpc
    nv_block 58
    simp only [PcOk] at hpc
    exact .done _ (basis_pc hfr hf (j := 3) (by omega) (guard_prefix (by omega : 2 ^ 2 < cnt m0))
      (.inl h3) rfl rfl rfl (by native_decide) (by native_decide) rfl
      (hpc.trans (hp.label (j := b8Offset) label_6_at)) (by omega))
  simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  have hn3 := reg_count hf rfl
  nv_block 30
  nv_branch at hpc
  rw [hn3] at hpc
  by_cases hc3 : cnt m0 < 9
  · simp only [hc3, decide_true, ↓reduceIte] at hpc
    rw [hp.label (j := b58Offset) label_22_at] at hpc
    nv_block 58
    simp only [PcOk] at hpc
    exact .done _ (basis_pc hfr hf (j := 3) (by omega) (guard_prefix (by omega : 2 ^ 2 < cnt m0))
      (.inr (by omega)) rfl rfl rfl (by native_decide) (by native_decide) rfl
      (hpc.trans (hp.label (j := b8Offset) label_6_at)) (by omega))
  simp only [hc3, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
  nv_mul 31
  nv_mul 32
  nv_mul 33
  nv_mul 34
  nv_mul 35
  nv_mul 36
  nv_mul 37
  nv_mul 38
  have hw4 := reg_what hf rfl
  have hn4 := reg_count hf rfl
  nv_block 39
  nv_branch at hpc
  rw [hn4, hw4] at hpc
  by_cases h4 : wn m0 = 4 ∨ cnt m0 ≤ 16
  · have he : (!decide (cnt m0 < 16) && !decide (cnt m0 = 16)) = false ∨ wn m0 = 4 := by
      rcases h4 with h | h
      · exact .inr h
      · left; by_cases h' : cnt m0 = 16 <;> simp [h', show cnt m0 < 16 ↔ ¬cnt m0 = 16 by omega]
    rcases he with he | he <;> simp [he] at hpc
    all_goals
      rw [hp.label (j := b59Offset) label_23_at] at hpc
      nv_block 59
      simp only [PcOk] at hpc
      exact .done _ (basis_pc hfr hf (j := 4) (by omega) (guard_prefix (by omega : 2 ^ 3 < cnt m0))
        h4 rfl rfl rfl (by native_decide) (by native_decide) rfl
        (hpc.trans (hp.label (j := b8Offset) label_6_at)) (by omega))
  have hw5 : wn m0 ≠ 4 := fun h ↦ h4 (.inl h)
  have hc5 : ¬cnt m0 < 16 := by omega
  have hc5' : cnt m0 ≠ 16 := by omega
  simp [hw5, hc5, hc5'] at hpc
  have hf := cache_final_inputs hf (by
    intro r; cases r <;> first | exact .inl rfl | exact .inr (by native_decide)) (by native_decide)
  exact final_doubling hp hkmul hpre hc (by omega) (by omega) hfr hf hpc

end

end NativeRustcVmArm.Whir.NovelEval
