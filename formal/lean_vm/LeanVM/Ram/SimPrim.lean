module

public import LeanVM.Ram.Sim
public import LeanVM.Ram.Steps
public import LeanVM.Ram.Repr
public import LeanVM.Ram.SimPrim.Basic
public import LeanVM.Ram.SimPrim.Scalar
public import LeanVM.Ram.SimPrim.Arrays
public import LeanVM.Cost.Spec
public import LeanVM.Ram.Code.Basic
public import LeanVM.Ram.Code.Arrays

/-!
# The simulation of a primitive

`sim_primitive`: the arguments' code, then the operation's: its
first three operands fetched into `rA`, `rB`, `rG` (`fetchAll_spec`), then its own code
(`body_spec`): one RAM operation for `and`, `xor`, the shifts, `+`, `−`, `·`, `/` and the
carry-less product, three for `or`, `%` and `=`, two for `<`; a header and a pointer loop for each
array operation (`Ram/SimPrim/Scalar.lean`, `Ram/SimPrim/Arrays.lean`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs
  linearlyPricedResult quadraticallyPricedResult)

open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

section Fetch

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State}

end Fetch

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

/-- A primitive's own code, from its operands in `rA`, `rB`, `rG`. -/
theorem body_spec {o : PrimitiveOperation} {vs : List MachineValue} {v : MachineValue} {d : ℕ}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L o s.pc dest))
    (hargs : ArgsIn L D s.m vs) (ho : o.apply vs = some (v, d)) (hroom : s.m rHP + d ≤ Hmax) :
    BodyPost Q L Hmax a D s dest v d (s.pc + primBodyLen o) := by
  have hd1 : ∀ r x y : ℕ, 1 ≤ max (limbs r) (max (limbs x) (limbs y)) :=
    fun _ _ _ ↦ (one_le_limbs _).trans (Nat.le_max_left _ _)
  have hq1 : ∀ r x y : ℕ, 1 ≤ max (limbs r) (limbs x * limbs y) :=
    fun _ _ _ ↦ (one_le_limbs _).trans (Nat.le_max_left _ _)
  unfold PrimitiveOperation.apply at ho
  split at ho
  all_goals try first
    | (simp only [reduceCtorEq] at ho)
    | (simp only [linearlyPricedResult, quadraticallyPricedResult, Option.some.injEq,
        Prod.mk.injEq] at ho
       obtain ⟨rfl, rfl⟩ := ho)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hd1 _ _ _)
  · rename_i x y
    exact body_or pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hd1 _ _ _)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hd1 _ _ _)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hd1 _ _ _)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hd1 _ _ _)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hd1 _ _ _)
  · rename_i x y
    exact body_equal pre hc (hargs.nat (j := 0) (by decide) rfl)
      (hargs.nat (j := 1) (by decide) rfl)
  · rename_i x y
    exact body_lt pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hq1 _ _ _)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hq1 _ _ _)
  · rename_i x y
    exact body_mod pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
  · rename_i x y
    exact body_bin pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (Nat.le_refl _) (hq1 _ _ _)
  · exact body_size pre hc (hargs 0 _ (by decide) rfl)
  · exact body_get pre hc (hargs 0 _ (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (hargs 2 _ (by decide) rfl)
  · exact body_set pre hc (hargs 0 _ (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (hargs 2 _ (by decide) rfl) hroom
  · exact body_push pre hc (hargs 0 _ (by decide) rfl) (hargs 1 _ (by decide) rfl) hroom
  · obtain ⟨xs, hxs, he⟩ := Option.map_eq_some_iff.1 ho
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact body_ofList pre hc (hargs 0 _ (by decide) rfl) hxs hroom
  · exact body_toList pre hc (hargs 0 _ (by decide) rfl) hroom
  · exact body_append pre hc (hargs 0 _ (by decide) rfl) (hargs 1 _ (by decide) rfl) hroom
  · exact body_extract pre hc (hargs 0 _ (by decide) rfl) (hargs.nat (j := 1) (by decide) rfl)
      (hargs.nat (j := 2) (by decide) rfl) hroom
  · exact body_replicate pre hc (hargs.nat (j := 0) (by decide) rfl) (hargs 1 _ (by decide) rfl)
      hroom

end Body

/-- **A primitive**: its arguments' code, its operands fetched, its own code. -/
theorem sim_primitive {P : MachineProgram} {a Hmax : ℕ} {env : List MachineValue}
    {o : PrimitiveOperation} {ts : List Term} {vs : List MachineValue} {v : MachineValue}
    {c d : ℕ} (_hP : RamSupported P = true) (ha : limbs Hmax ≤ a)
    (hl : SimList P a Hmax env ts vs c)
    (ho : o.apply vs = some (v, d)) :
    SimTerm P a Hmax env (.primitive o ts) v (c + d) := by
  refine ⟨fun h ↦ absurd h (by simp [isLeaf]), ?_⟩
  intro ops next pc dest s D f fp
  dsimp only
  intro hin hc hpc hfs hinv hfr henv hops hdest hroom
  obtain ⟨hcA, hcP⟩ := codeAt_primitive hc
  have hin' : ∀ t ∈ ts, InProgram P t := fun t ht ↦ hin.of_child (by simpa [Term.children] using ht)
  have hW : 1 ≤ (layoutOf P).maxFrame + 2 := by omega
  have hWc : ((layoutOf P).maxFrame + 2) * (c + d) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * d := Nat.mul_add _ _ _
  have hWd : d ≤ ((layoutOf P).maxFrame + 2) * d := Nat.le_mul_of_pos_left d hW
  obtain ⟨sA, DA, stA, pcA, invA, frA, extA, ftA, envA, lenA, slotsA, hpA, hpA', costA, inA,
    outA⟩ := hl hin' hcA hpc hfs hinv hfr henv hops (by omega)
  set L := layoutOf P with hL
  set ra := compileArgs L ops next pc ts with hra
  have hfs' : ra.2.2 ≤ L.frameSize f := hfs
  have hnext : next ≤ ra.2.2 := by rw [hra, compileArgs_snd]; omega
  have hfsm : L.frameSize f ≤ L.maxFrame := frameSize_le_maxFrame f
  have hpool : L.maxFrame + 3 ≤ L.poolSize := by
    show (layoutOf P).maxFrame + 3 ≤ (layoutOf P).poolSize
    rw [layoutOf_poolSize]; omega
  have hmf : 3 ≤ L.maxFrame := by
    show 3 ≤ (layoutOf P).maxFrame
    have := one_le_argCap (P := P); rw [layoutOf_maxFrame]; omega
  have hrh : regEnd ≤ L.heapBase := regEnd_le_heapBase
  have hfpA : sA.m rFP = fp := frA.fpReg
  have hfpH : L.heapBase ≤ fp ∧ fp + L.frameSize f ≤ sA.m rHP := frA.inHeap
  have hHA : sA.m rHP ≤ Hmax := invA.hp.2
  obtain ⟨hcF, hcB⟩ := codeAt_primI hcP
  obtain ⟨sF, stF, pcF, keepF, argsF, costF, inF, outF⟩ := fetchAll_spec (s := sA)
    (by rw [pcA]; exact hcF) invA hfpA (by omega) envA lenA
    (fun off h ↦ by have := slotsA off h; omega) ha
  have hpcF : sF.pc = pc + ra.1.length + (fetchAllI L ra.2.1).length := by rw [pcF, pcA]
  rw [← hpcF] at hcB
  have hfpF : sF.m rFP = fp := (keepF _ (.inl (by decide))).trans hfpA
  have hhpF : sF.m rHP = sA.m rHP := keepF _ (.inl (by decide))
  have hfr0 := hfr.inHeap
  have pre : BodyPre L Hmax a DA sF dest :=
    { inv := invA.of_regs keepF
      ha := ha
      pool := by omega
      tags := two_le_tagCount
      tagEnd := by
        show (layoutOf P).tagBase + (layoutOf P).tagCount ≤ (layoutOf P).heapBase
        rw [layoutOf_heapBase, layoutOf_jtBase]; omega
      regHeap := hrh
      dest := fun off h ↦ by
        subst h
        obtain ⟨hoff, hD⟩ := hdest
        rw [hfpF, hhpF]
        refine ⟨by omega, by omega, fun hx ↦ ?_, by omega⟩
        rcases ftA _ hx hD with h' | ⟨_, h', _⟩ | h'
        · omega
        · cases h'
        · omega }
  obtain ⟨s', D', st', pc', inv', ext', ft', dh', fp', hp1', hp2', cost', in', out'⟩ :=
    body_spec pre hcB argsF ho (by rw [hhpF]; omega)
  have hextF : Extends DA DA sA.m sF.m :=
    extends_of_regs invA.noReg fun x hx ↦ keepF x (.inr hx)
  refine ⟨s', D', stA.trans (stF.trans st'), ?_, inv', ?_, extA.trans (hextF.trans ext'), ?_, ?_,
    by omega, by omega, ?_, by rw [out', outF, outA] at *; exact in'.trans (inF.trans inA),
    out'.trans (outF.trans outA)⟩
  · rw [pc', hpcF]
    simp only [compileTerm, List.length_append, primI, primBodyI_length, ← hra]
    omega
  · refine (frA.congr (by rw [fp', hfpF, hfpA]) (by omega)).extend fun x hx ↦ ?_
    by_cases hxA : DA x
    · exact .inl hxA
    · rcases ft' x hx hxA with ⟨off, rfl, rfl⟩ | h'
      · obtain ⟨hoff, -⟩ := hdest
        exact .inr (.inl (by rw [hfpF]; omega))
      · exact .inr (.inr (by omega))
  · intro x hx hxD
    by_cases hxA : DA x
    · rcases ftA x hxA hxD with h' | ⟨_, h', _⟩ | h'
      · exact .inl h'
      · cases h'
      · exact .inr (.inr h')
    · rcases ft' x hx hxA with ⟨off, rfl, rfl⟩ | h'
      · exact .inr (.inl ⟨off, rfl, by rw [hfpF]⟩)
      · exact .inr (.inr (by omega))
  · rw [← hfpF]; exact dh'
  · have h4 : reserve a * vs.length = 2 * (2 * a * vs.length) := by unfold reserve; ring
    have hF : priceFactor a * (c + d) = priceFactor a * c + priceFactor a * d := Nat.mul_add _ _ _
    omega

end

end LeanVM.Ram
