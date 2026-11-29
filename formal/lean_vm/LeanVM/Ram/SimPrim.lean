module

public import LeanVM.Ram.Sim
public import LeanVM.Ram.Steps
public import LeanVM.Ram.Repr
public import LeanVM.Ram.SimPrim.Basic
public import LeanVM.Ram.SimPrim.Scalar
public import LeanVM.Ram.SimPrim.Arrays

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

/-- Writes to registers keep the frozen cells. -/
theorem extends_of_regs {D : ℕ → Prop} {m m' : ℕ → ℕ} (hD : ∀ x, D x → regEnd ≤ x)
    (h : ∀ x, regEnd ≤ x → m' x = m x) : Extends D D m m' :=
  .of_eq fun x hx ↦ h x (hD x hx)

/-- An operand's word, its slot unchanged. -/
theorem Operand.read_congr {m m' : ℕ → ℕ} {fp : ℕ} {o : Operand}
    (h : ∀ off, o = .slot off → m' (fp + off) = m (fp + off)) : o.read m' fp = o.read m fp := by
  cases o with
  | slot off => exact h off rfl
  | imm n => rfl

/-- One operand into register `R`. -/
theorem fetch_one {R fp : ℕ} {o : Operand} (hc : CodeAt Q s.pc (fetchI L R o))
    (hinv : Inv L D s Hmax) (hfp : s.m rFP = fp) (hfp' : regEnd ≤ fp)
    (hslot : ∀ off, o = .slot off → off < L.poolSize ∧ fp + off ≤ Hmax)
    (ha : limbs Hmax ≤ a) :
    ∃ s', Steps Q s s' ∧ s'.pc = s.pc + (fetchI L R o).length ∧
      (∀ x, x ≠ rT → x ≠ R → s'.m x = s.m x) ∧ s'.m R = o.read s.m fp ∧
      s'.cost ≤ s.cost + 2 * a ∧ s'.input = s.input ∧ s'.output = s.output := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  obtain ⟨s', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := fetchI_spec (L := L) (R := R) (o := o) hc
    (fun off _ ↦ by rw [hfp]; unfold rT; unfold regEnd at hfp'; omega) ha1
    (fun off h ↦ (hinv.static.1 off (hslot off h).1).2)
    (fun off h ↦ by rw [hfp]; exact limbs_le_of ha (hslot off h).2)
  exact ⟨s', h₁, h₂, h₃, by rw [h₄, hfp], h₅, h₆, h₇⟩

/-- `fetch_one` keeps the invariant. -/
theorem Inv.of_regs {s' : State} (h : Inv L D s Hmax)
    (hm : ∀ x, x < rT ∨ regEnd ≤ x → s'.m x = s.m x) : Inv L D s' Hmax :=
  h.of_kept fun x hx ↦ hm x (by
    rcases hx with h' | h' | h' | h'
    · exact .inl (by rw [h']; decide)
    · exact .inl (by rw [h']; decide)
    · exact .inl (by rw [h']; decide)
    · exact .inr (h.noReg x h'))

theorem EnvOK.get {m : ℕ → ℕ} {fp i : ℕ} {os : List Operand} {vs : List MachineValue}
    {o : Operand} {v : MachineValue} (h : EnvOK L D m fp os vs) (ho : os[i]? = some o)
    (hv : vs[i]? = some v) : OpOK L D m fp o v := by
  obtain ⟨o', ho', hok⟩ := h i v hv
  rw [ho] at ho'; cases ho'; exact hok

/-- The first three operands into `rA`, `rB`, `rG`. -/
theorem fetchAll_spec {os : List Operand} {vs : List MachineValue} {fp : ℕ}
    (hc : CodeAt Q s.pc (fetchAllI L os)) (hinv : Inv L D s Hmax) (hfp : s.m rFP = fp)
    (hfp' : regEnd ≤ fp) (henv : EnvOK L D s.m fp os vs) (hlen : os.length = vs.length)
    (hslot : ∀ off, Operand.slot off ∈ os → off < L.poolSize ∧ fp + off ≤ Hmax)
    (ha : limbs Hmax ≤ a) :
    ∃ s', Steps Q s s' ∧ s'.pc = s.pc + (fetchAllI L os).length ∧
      (∀ x, x < rT ∨ regEnd ≤ x → s'.m x = s.m x) ∧ ArgsIn L D s'.m vs ∧
      s'.cost ≤ s.cost + 2 * a * vs.length ∧ s'.input = s.input ∧ s'.output = s.output := by
  have hreg : ∀ x, regEnd ≤ x → x ≠ rT ∧ x ≠ rA ∧ x ≠ rB ∧ x ≠ rG := fun x hx ↦ by
    simp only [regEnd, rT, rA, rB, rG] at *; omega
  have hlow : ∀ x, x < rT → x ≠ rT ∧ x ≠ rA ∧ x ≠ rB ∧ x ≠ rG := fun x hx ↦ by
    simp only [rT, rA, rB, rG] at *; omega
  have hkeep : ∀ x, x < rT ∨ regEnd ≤ x → x ≠ rT ∧ x ≠ rA ∧ x ≠ rB ∧ x ≠ rG := fun x hx ↦
    hx.elim (hlow x) (hreg x)
  have hslotc : ∀ {m m' : ℕ → ℕ} (o : Operand), (∀ x, regEnd ≤ x → m' x = m x) →
      o.read m' fp = o.read m fp := fun o h ↦
    Operand.read_congr fun off _ ↦ h _ (by omega)
  have hval : ∀ {m : ℕ → ℕ} {o : Operand} {v : MachineValue}, OpOK L D s.m fp o v →
      (∀ x, regEnd ≤ x → m x = s.m x) → ValRep L D m (o.read s.m fp) v := fun hok h ↦
    hok.2.mono (extends_of_regs hinv.noReg h)
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  match os, vs, hlen, hc, henv, hslot with
  | [], [], _, _, _, _ =>
    exact ⟨s, .refl s, by simp [fetchAllI], fun _ _ ↦ rfl, fun _ _ _ h ↦ by simp at h, by simp, rfl,
      rfl⟩
  | [o₁], [v₁], _, hc, henv, hslot =>
    obtain ⟨s₁, st₁, pc₁, k₁, r₁, c₁, i₁, u₁⟩ := fetch_one (R := rA) hc hinv hfp hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    refine ⟨s₁, st₁, pc₁, fun x hx ↦ k₁ x (hkeep x hx).1 (hkeep x hx).2.1, ?_, by simp; omega,
      i₁, u₁⟩
    intro j v hj hv
    match j, hv with
    | 0, hv =>
      cases hv
      show ValRep L D s₁.m (s₁.m rA) v₁
      rw [r₁]
      exact hval (henv.get (i := 0) rfl rfl) fun x hx ↦ k₁ x (hreg x hx).1 (hreg x hx).2.1
    | j + 1, hv => simp at hv
  | [o₁, o₂], [v₁, v₂], _, hc, henv, hslot =>
    obtain ⟨s₁, st₁, pc₁, k₁, r₁, c₁, i₁, u₁⟩ := fetch_one (R := rA) hc.left hinv hfp hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    have hinv₁ : Inv L D s₁ Hmax :=
      hinv.of_regs fun x hx ↦ k₁ x (hkeep x hx).1 (hkeep x hx).2.1
    obtain ⟨s₂, st₂, pc₂, k₂, r₂, c₂, i₂, u₂⟩ := fetch_one (R := rB) (s := s₁)
      (by rw [pc₁]; exact hc.right) hinv₁ (by rw [k₁ _ (by decide) (by decide), hfp]) hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    refine ⟨s₂, st₁.trans st₂, by rw [pc₂, pc₁]; simp [fetchAllI]; omega,
      fun x hx ↦ (k₂ x (hkeep x hx).1 (hkeep x hx).2.2.1).trans
        (k₁ x (hkeep x hx).1 (hkeep x hx).2.1), ?_, by simp; omega, i₂.trans i₁, u₂.trans u₁⟩
    have h₂₁ : ∀ x, regEnd ≤ x → s₂.m x = s.m x := fun x hx ↦
      (k₂ x (hreg x hx).1 (hreg x hx).2.2.1).trans (k₁ x (hreg x hx).1 (hreg x hx).2.1)
    intro j v hj hv
    match j, hv with
    | 0, hv =>
      cases hv
      show ValRep L D s₂.m (s₂.m rA) v₁
      rw [k₂ _ (by decide) (by decide), r₁]
      exact hval (henv.get (i := 0) rfl rfl) h₂₁
    | 1, hv =>
      cases hv
      show ValRep L D s₂.m (s₂.m rB) v₂
      rw [r₂, hslotc o₂ fun x hx ↦ k₁ x (hreg x hx).1 (hreg x hx).2.1]
      exact hval (henv.get (i := 1) rfl rfl) h₂₁
    | j + 2, hv => simp at hv
  | o₁ :: o₂ :: o₃ :: os, v₁ :: v₂ :: v₃ :: vs, _, hc, henv, hslot =>
    have hc' := hc.left
    obtain ⟨s₁, st₁, pc₁, k₁, r₁, c₁, i₁, u₁⟩ := fetch_one (R := rA) hc'.left hinv hfp hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    have hinv₁ : Inv L D s₁ Hmax :=
      hinv.of_regs fun x hx ↦ k₁ x (hkeep x hx).1 (hkeep x hx).2.1
    obtain ⟨s₂, st₂, pc₂, k₂, r₂, c₂, i₂, u₂⟩ := fetch_one (R := rB) (s := s₁)
      (by rw [pc₁]; exact hc'.right) hinv₁ (by rw [k₁ _ (by decide) (by decide), hfp]) hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    have hinv₂ : Inv L D s₂ Hmax :=
      hinv₁.of_regs fun x hx ↦ k₂ x (hkeep x hx).1 (hkeep x hx).2.2.1
    obtain ⟨s₃, st₃, pc₃, k₃, r₃, c₃, i₃, u₃⟩ := fetch_one (R := rG) (s := s₂)
      (by have := hc.right; rw [List.length_append] at this; rw [pc₂, pc₁, Nat.add_assoc]
          exact this) hinv₂
      (by rw [k₂ _ (by decide) (by decide), k₁ _ (by decide) (by decide), hfp]) hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    refine ⟨s₃, (st₁.trans st₂).trans st₃, by rw [pc₃, pc₂, pc₁]; simp [fetchAllI]; omega,
      fun x hx ↦ ((k₃ x (hkeep x hx).1 (hkeep x hx).2.2.2).trans
        (k₂ x (hkeep x hx).1 (hkeep x hx).2.2.1)).trans
        (k₁ x (hkeep x hx).1 (hkeep x hx).2.1), ?_, by simp; nlinarith, (i₃.trans i₂).trans i₁,
      (u₃.trans u₂).trans u₁⟩
    have h₁ : ∀ x, regEnd ≤ x → s₁.m x = s.m x := fun x hx ↦ k₁ x (hreg x hx).1 (hreg x hx).2.1
    have h₂ : ∀ x, regEnd ≤ x → s₂.m x = s.m x := fun x hx ↦
      (k₂ x (hreg x hx).1 (hreg x hx).2.2.1).trans (h₁ x hx)
    have h₃ : ∀ x, regEnd ≤ x → s₃.m x = s.m x := fun x hx ↦
      (k₃ x (hreg x hx).1 (hreg x hx).2.2.2).trans (h₂ x hx)
    intro j v hj hv
    match j, hv with
    | 0, hv =>
      cases hv
      show ValRep L D s₃.m (s₃.m rA) v₁
      rw [k₃ _ (by decide) (by decide), k₂ _ (by decide) (by decide), r₁]
      exact hval (henv.get (i := 0) rfl rfl) h₃
    | 1, hv =>
      cases hv
      show ValRep L D s₃.m (s₃.m rB) v₂
      rw [k₃ _ (by decide) (by decide), r₂, hslotc o₂ h₁]
      exact hval (henv.get (i := 1) rfl rfl) h₃
    | 2, hv =>
      cases hv
      show ValRep L D s₃.m (s₃.m rG) v₃
      rw [r₃, hslotc o₃ h₂]
      exact hval (henv.get (i := 2) rfl rfl) h₃
    | j + 3, _ => omega

end Fetch

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

theorem ArgsIn.nat {vs : List MachineValue} {j x : ℕ} (h : ArgsIn L D s.m vs) (hj : j < 3)
    (hv : vs[j]? = some (.nat x)) : s.m (argReg j) = x :=
  (h j _ hj hv).nat_inv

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
