module

import LeanVM.Ram.Rules.Kit
import LeanVM.Ram.Code.Call
public import LeanVM.Ram.Runs
import LeanVM.Ram.Code.Data
import LeanVM.Ram.Repr
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic

/-!
# Core rules: calls, closures applied, bodies

A body (`RunsBodyS.intro`) runs from its entry to its return: the prologue allocates its frame,
its term runs into `rRes` (as a leaf if it is one, `RunsS.code`), the return; its price includes
the prologue and the return (`Price.body`). A call (`RunsS.call`) and a closure's application
(`RunsS.applyClosure`) run their arguments, write the callee's frame at the heap pointer, jump to
its entry, and from there run its body and put its result (`RunsBodyS.run_put`): their own price
is the caller's sequence and the result's put (`Price.call`, `Price.apply`); a closure's
application also pays the copy of its captured values (`Price.capture`, in `RunsAppS`). Specs of
recursive functions are by strong induction on a measure (`RunsBodyS.induction`).

Every address the code computes is below `heapCap`, so of at most `A` limbs (`limbs_le_A`). The
cells from `heapCap` on, the dictionary's, are never written here: each step keeps `DictOK`.
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term limbs_mono)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

variable {P : MachineProgram} {env : List MachineValue}

/-! ## The cells a call keeps -/

/-- The cells a call's sequence keeps: the registers below `rFP`, the cells from the registers'
end below the callee's frame at `B`, the dictionary's. -/
private abbrev Out (B x : ℕ) : Prop := x < rFP ∨ (regEnd ≤ x ∧ x < B) ∨ heapCap ≤ x

private theorem Out.ne_reg {x r B : ℕ} (hx : Out B x) (hr : rFP ≤ r := by native_decide)
    (hr' : r < regEnd := by native_decide) : x ≠ r := by
  have := regEnd_lt_heapCap
  rcases hx with h | h | h <;> omega

private theorem Out.ne_heap {x y B : ℕ} (hx : Out B x) (hy : B ≤ y) (hy' : y < heapCap)
    (hB : regEnd ≤ B) : x ≠ y := by
  have : rFP < regEnd := by native_decide
  rcases hx with h | h | h <;> omega

/-- A cell below `rT` or past the registers is no scratch register. -/
private theorem ne_scratch {x r : ℕ} (hx : x < rT ∨ regEnd ≤ x) (hr : rT ≤ r := by native_decide)
    (hr' : r < regEnd := by native_decide) : x ≠ r := by
  rcases hx with h | h <;> omega

/-- The result's store (`putI L dest rRes`), with the cells it keeps: those past the registers from the heap pointer on. -/
private theorem putRes_spec_keep {Q : Program} {L : Layout} {D : ℕ → Prop} {s : State}
    {Hmax a pc fp : ℕ} {dest : Dest} {w : MachineValue} (hc : CodeAt Q pc (putI L dest rRes))
    (hpc : s.pc = pc) (hInv : Inv L D s Hmax) (hfp : s.m rFP = fp) (ha1 : 1 ≤ a)
    (hslot : ∀ o, dest = .slot o → o < L.poolSize ∧ ¬ D (fp + o) ∧ regEnd ≤ fp + o ∧
      fp + o < s.m rHP ∧ limbs (fp + o) ≤ a)
    (hw : ValRep L D s.m (s.m rRes) w) :
    ∃ s' D', StepsWithin Q s s' (2 * a) ∧ s'.pc = pc + 2 ∧ Inv L D' s' Hmax ∧
      Extends D D' s.m s'.m ∧ (∀ x, D' x → ¬ D x → ∃ o, dest = .slot o ∧ x = fp + o) ∧
      DestHolds L D' s'.m fp dest w ∧ s'.m rHP = s.m rHP ∧ s'.m rFP = fp ∧
      ∀ x, regEnd ≤ x → s.m rHP ≤ x → s'.m x = s.m x := by
  cases dest with
  | res =>
    obtain ⟨s', h', hpc', hm'⟩ := putI_res_spec hc hpc (by native_decide)
    have hsame : ∀ x, x ≠ rT → x ≠ rRes → s'.m x = s.m x := fun x h1 h2 ↦ by
      rw [hm', Function.update_of_ne h2, Function.update_of_ne h1]
    have hI : Inv L D {s with m := Function.update s.m rT rRes} Hmax :=
      hInv.update_reg rfl (by native_decide) (by native_decide)
    have hE : Extends D D s.m s'.m := Extends.of_eq fun x hx ↦
      hsame x (reg_ne (by native_decide) (hInv.noReg x hx)) (reg_ne (by native_decide) (hInv.noReg x hx))
    refine ⟨s', D, h'.mono (by omega), hpc', hI.update_reg hm' (by native_decide) (by native_decide), hE,
      fun x h1 h2 ↦ absurd h1 h2, ?_, hsame _ (by native_decide) (by native_decide),
      by rw [hsame _ (by native_decide) (by native_decide), hfp],
      fun x hx _ ↦ hsame x (reg_ne (by native_decide) hx) (reg_ne (by native_decide) hx)⟩
    show ValRep L D s'.m (s'.m rRes) w
    rw [show s'.m rRes = s.m rRes by rw [hm', Function.update_self]]
    exact hw.mono hE
  | slot o =>
    obtain ⟨hp, hnD, hr, hlt, hla⟩ := hslot o rfl
    obtain ⟨s', h', hpc', hm'⟩ := putI_slot_spec (a := a) hc hpc (by native_decide)
      (hInv.static.1 o hp).2 (by rw [hfp]; exact hla)
    rw [hfp] at hm'
    have hI : Inv L D {s with m := Function.update s.m rT (fp + o)} Hmax :=
      hInv.update_reg rfl (by native_decide) (by native_decide)
    have hsame : ∀ x, x ≠ rT → x ≠ fp + o → s'.m x = s.m x := fun x h1 h2 ↦ by
      rw [hm', Function.update_of_ne h2, Function.update_of_ne h1]
    have hE : Extends D (fun y ↦ D y ∨ y = fp + o) s.m s'.m := by
      rw [hm']
      exact (Extends.update_reg (by native_decide) hInv.noReg).trans
        (Extends.update_fresh (m := Function.update s.m rT (fp + o)) hnD)
    refine ⟨s', fun y ↦ D y ∨ y = fp + o, h', hpc',
      hI.write_freeze hm' hr hnD (by
        show fp + o < Function.update s.m rT (fp + o) rHP
        rw [Function.update_of_ne (by native_decide)]; exact hlt),
      hE, fun x h1 h2 ↦ ⟨o, rfl, h1.resolve_left h2⟩, ⟨.inr rfl, ?_⟩,
      hsame _ (by native_decide) (reg_ne (by native_decide) hr).symm,
      by rw [hsame _ (by native_decide) (reg_ne (by native_decide) hr).symm, hfp],
      fun x hx hx' ↦ hsame x (reg_ne (by native_decide) hx) (by omega)⟩
    rw [show s'.m (fp + o) = s.m rRes by rw [hm', Function.update_self]]
    exact hw.mono hE

/-! ## A body -/

/-- A body from its entry to its return: the prologue allocates the frame, the term's code
writes `rRes`, the return. -/
theorem RunsBodyS.intro {d d' : Dict} {f : ℕ} {b : Term} {vs : List MachineValue}
    {v : MachineValue} {c : ℕ} (hb : P[f]? = some b) (h : RunsS P vs d b v d' c) :
    RunsBodyS P f d vs v d' (c + Price.body) := by
  intro hP s D callerFp ret
  dsimp only
  intro hpc hInv hCF hd hHeap
  have ha := limbs_heapTop
  have hrh := regEnd_lt_heapCap
  have hFS := frameSize_le_maxFrame (P := P) f
  have hA2 := two_add_argCap_le_frameSize (P := P) f
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hmul : ((layoutOf P).maxFrame + 2) * (c + Price.body) =
      ((layoutOf P).maxFrame + 2) * (c + Price.leaf) +
        ((layoutOf P).maxFrame + 2) * (4 * A + 1) := by
    unfold Price.body; ring
  have hW : (layoutOf P).maxFrame + 2 ≤ ((layoutOf P).maxFrame + 2) * (4 * A + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hfpH : (layoutOf P).heapBase ≤ s.m rFP := hCF.hpEq ▸ hInv.hp.1
  have hHP := hCF.hpEq
  have hcb := compile_body_at hP hb
  simp only [compileBody] at hcb
  have hcode : CodeAt (compile P) ((layoutOf P).entry f + 1)
      (compileTerm (layoutOf P) (argOps (layoutOf P)) (2 + (layoutOf P).argCap)
        ((layoutOf P).entry f + 1) .res b).1 := hcb.left.right
  -- the prologue
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := op_spec (o := .add) (d := rHP) (x := rFP)
    (y := (layoutOf P).poolBase + (layoutOf P).frameSize f) hcb.left.left hpc
  rw [(hInv.static.1 _ (by omega)).2] at hm₁ h₁
  simp only [Op.eval] at hm₁
  have hHP₁ : s₁.m rHP = s.m rFP + (layoutOf P).frameSize f := upd_eq hm₁
  have hFP₁ : s₁.m rFP = s.m rFP := upd_ne hm₁ (by native_decide)
  have hsame₁ : ∀ x, x ≠ rHP → s₁.m x = s.m x := fun x hx ↦ upd_ne hm₁ hx
  let D₁ : ℕ → Prop := fun y ↦ D y ∨ y = s.m rFP ∨ y = s.m rFP + 1 ∨
    ∃ j, j < vs.length ∧ y = s.m rFP + 2 + j
  have hE₁ : Extends D D₁ s.m s₁.m := by
    have : Extends D D s.m s₁.m := by rw [hm₁]; exact Extends.update_reg (by native_decide) hInv.noReg
    exact this.trans (Extends.of_imp fun _ ↦ Or.inl)
  have hvs := hCF.argsLen
  have hInv₁ : Inv (layoutOf P) D₁ s₁ heapCap := by
    refine (hInv.bump hm₁ (by omega) (by omega)).extend (fun _ ↦ Or.inl) fun x hx ↦ ?_
    rcases hx with hx | rfl | rfl | ⟨j, hj, rfl⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  have hFI₁ : FrameInv (layoutOf P) D₁ s₁ f (s.m rFP) (2 + (layoutOf P).argCap) := by
    refine ⟨hFP₁, ⟨hfpH, by omega⟩, fun j hj hj' hD ↦ ?_⟩
    rcases hD with hD | hD | hD | ⟨j', hj'', hD⟩
    · exact hInv.fresh _ (by omega) hD
    · omega
    · omega
    · omega
  have hEnv₁ : EnvOK (layoutOf P) D₁ s₁.m (s.m rFP) (argOps (layoutOf P)) vs := by
    intro i u hu
    have hi : i < vs.length := (List.getElem?_eq_some_iff.1 hu).1
    refine ⟨_, argOps_getElem? (by omega), fun off ho ↦ ?_, ?_⟩
    · cases ho; exact .inr (.inr (.inr ⟨i, hi, by omega⟩))
    · show ValRep _ _ _ (s₁.m (s.m rFP + (2 + i))) u
      rw [hsame₁ _ (reg_ne (by native_decide) (by omega)), ← Nat.add_assoc]
      exact (hCF.args i u hu).mono hE₁
  -- the term
  obtain ⟨s₂, D₂, h₂, hpc₂, hFI₂, hFp₂, hres₂⟩ := RunsS.code h hP ⟨f, b, hb, .refl⟩ hcode hpc₁
    (compileTerm_slots_le_temps hP hb _) hInv₁ hFI₁ hEnv₁ (fun _ ho ↦ argOps_slot ho) trivial
    (hd.frame fun x hx ↦ hsame₁ x (reg_ne (by native_decide) (by omega))) (by omega)
  have hInv₂ := h₂.inv
  have hE₂ := h₂.ext
  have hHP₂ := h₂.hp_le
  have hHP₂' := h₂.hp_grow
  have hFP₂ : s₂.m rFP = s.m rFP := hFI₂.fpReg
  have hret₂ : s₂.m (s.m rFP + 1) = ret := by
    rw [(hE₂ _ (.inr (.inr (.inl rfl)))).2, hsame₁ _ (reg_ne (by native_decide) (by omega))]
    exact hCF.retAddr
  have hcal₂ : s₂.m (s.m rFP) = callerFp := by
    rw [(hE₂ _ (.inr (.inl rfl))).2, hsame₁ _ (reg_ne (by native_decide) (by omega))]
    exact hCF.caller
  have hlen : ∀ (X : List Instruction), (prologueI (layoutOf P) f ++ X).length = 1 + X.length :=
    fun X ↦ by simp only [prologueI, List.length_append, List.length_singleton]
  have hcr := hcb.right
  rw [hlen] at hcr
  have hlt₂ : s.m rFP + 1 < heapCap := by
    have := hFI₂.inHeap.2; have := hInv₂.hp.2; omega
  -- the return
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := addrI_spec (L := layoutOf P) (X := rFP) (j := 1) (a := A)
    (hcr.get (i := 0) rfl) (by omega) (hInv₂.static.1 1 (by omega)).2
    (by rw [hFP₂]; exact limbs_le_A hlt₂)
  rw [hFP₂] at hm₃
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := load_spec (d := rT) (x := rT) (hcr.get (i := 1) rfl) (by omega)
  rw [upd_eq hm₃, upd_ne hm₃ (reg_ne (by native_decide) (by omega)), hret₂] at hm₄
  rw [upd_eq hm₃] at h₄
  obtain ⟨s₅, h₅, hpc₅, hm₅⟩ := load_spec (d := rFP) (x := rFP) (hcr.get (i := 2) rfl)
    (by omega)
  have hFP₄ : s₄.m rFP = s.m rFP := by rw [upd_ne hm₄ (by native_decide), upd_ne hm₃ (by native_decide), hFP₂]
  rw [hFP₄, upd_ne hm₄ (reg_ne (by native_decide) (by omega)), upd_ne hm₃ (reg_ne (by native_decide) (by omega)),
    hcal₂] at hm₅
  rw [hFP₄] at h₅
  obtain ⟨s₆, h₆, hpc₆, hm₆⟩ := jumpIf_spec (c := rOne) (x := rT) (hcr.get (i := 3) rfl)
    (by omega)
  have hsame₅ : ∀ x, x ≠ rT → x ≠ rFP → s₆.m x = s₂.m x := fun x h1 h2 ↦ by
    rw [hm₆, upd_ne hm₅ h2, upd_ne hm₄ h1, upd_ne hm₃ h1]
  have hInv₆ : Inv (layoutOf P) D₂ s₆ heapCap := by
    refine hInv₂.of_kept fun x hx ↦ hsame₅ x ?_ ?_
    · exact hx.ne_reg hInv₂ (by native_decide) (by native_decide)
    · exact hx.ne_reg hInv₂ (le_refl _) (by native_decide)
  have hE₆ : Extends D₂ D₂ s₂.m s₆.m := Extends.of_eq fun x hx ↦
    hsame₅ x (reg_ne (by native_decide) (hInv₂.noReg x hx)) (reg_ne (by native_decide) (hInv₂.noReg x hx))
  have l₁ := add_price_le (x := s.m rFP) (y := (layoutOf P).frameSize f) (H := heapCap - 1)
    (by omega) ha
  have l₄ := limbs_le_A hlt₂
  have l₅ := limbs_le_A (x := s.m rFP) (by omega)
  refine ⟨s₆, D₂, ⟨(h₁.trans (h₂.run.trans (h₃.trans (h₄.trans (h₅.trans h₆))))).mono
      (by unfold Price.body; omega), hInv₆, (hE₁.trans hE₂).trans hE₆,
      by rw [hsame₅ rHP (by native_decide) (by native_decide)]; omega,
      by rw [hsame₅ rHP (by native_decide) (by native_decide)]; omega,
      h₂.dict.frame fun x hx ↦ hsame₅ x (reg_ne (by native_decide) (by omega))
        (reg_ne (by native_decide) (by omega))⟩, ?_, by rw [hm₆, upd_eq hm₅], ?_, ?_⟩
  · rw [hpc₆, hm₅]
    have : s₄.m rOne = 1 := by
      rw [upd_ne hm₄ (by native_decide), upd_ne hm₃ (by native_decide)]; exact hInv₂.one
    simp only [Function.update_of_ne (show rOne ≠ rFP by native_decide), this, ne_eq, one_ne_zero,
      not_false_eq_true, ite_true, Function.update_of_ne (show rT ≠ rFP by native_decide), upd_eq hm₄]
  · intro x hx hx'
    by_cases hx₁ : D₁ x
    · rcases hx₁ with hx₁ | rfl | rfl | ⟨j, -, rfl⟩
      · exact absurd hx₁ hx'
      · exact le_refl _
      · omega
      · omega
    · rcases hFp₂ x hx hx₁ with hr | ⟨_, hd, _⟩ | hh
      · omega
      · cases hd
      · omega
  · rw [hsame₅ rRes (by native_decide) (by native_decide)]; exact ValRep.mono hres₂ hE₆

/-! ## A call's end -/

/-- From the callee's entry `s₂`, reached from `s₁` within `k` with its frame written at
`B = m[rHP]` (the caller's frame pointer `fp`, the return address `ret`, the arguments) and every
cell of `Out B` kept: the body's run, then its result put into the destination. -/
private theorem RunsBodyS.run_put {d₁ d₂ : Dict} {f : ℕ} {vs : List MachineValue}
    {w : MachineValue} {e k : ℕ} (hb : RunsBodyS P f d₁ vs w d₂ e) (hP : RamSupported P = true)
    {s₁ s₂ : State} {D₁ : ℕ → Prop} {g fp n ret : ℕ} {dest : Dest}
    (hI₁ : Inv (layoutOf P) D₁ s₁ heapCap) (hF₁ : FrameInv (layoutOf P) D₁ s₁ g fp n)
    (hn : n ≤ (layoutOf P).frameSize g) (hdf : DestFree D₁ fp n dest) (hd₁ : DictOK s₁.m d₁)
    (hH : s₁.m rHP + ((layoutOf P).maxFrame + 2) * e ≤ heapCap)
    (h₂ : StepsWithin (compile P) s₁ s₂ k) (hpc₂ : s₂.pc = (layoutOf P).entry f)
    (hout : ∀ x, Out (s₁.m rHP) x → s₂.m x = s₁.m x) (hfp₂ : s₂.m rFP = s₁.m rHP)
    (hcaller : s₂.m (s₁.m rHP) = fp) (hret : s₂.m (s₁.m rHP + 1) = ret)
    (hargs : ∀ j u, vs[j]? = some u →
      ValRep (layoutOf P) D₁ s₁.m (s₂.m (s₁.m rHP + 2 + j)) u)
    (hlen : vs.length ≤ (layoutOf P).argCap)
    (hcP : CodeAt (compile P) ret (putI (layoutOf P) dest rRes)) :
    ∃ s' D', RunPost P s₁ s' D₁ D' d₂ (k + e + 2 * A) ∧ s'.pc = ret + 2 ∧
      FrameInv (layoutOf P) D' s' g fp n ∧ Footprint D₁ D' fp n n dest (s₁.m rHP) ∧
      DestHolds (layoutOf P) D' s'.m fp dest w := by
  have hrh := regEnd_lt_heapCap
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hfB := hF₁.inHeap
  have hlow : ∀ y, D₁ y → Out (s₁.m rHP) y := fun y hy ↦
    .inr (.inl ⟨hI₁.noReg y hy, hI₁.lt_hp hy⟩)
  have hE₂ : Extends D₁ D₁ s₁.m s₂.m := Extends.of_eq fun x hx ↦ hout x (hlow x hx)
  have hHP₂ : s₂.m rHP = s₁.m rHP := hout _ (.inl (by native_decide))
  have hkeep : ∀ x, Kept D₁ x → s₂.m x = s₁.m x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hout _ (.inl (by native_decide))
    · exact hout _ (.inl (by native_decide))
    · exact hHP₂
    · exact hout _ (hlow x hx)
  -- the body
  obtain ⟨s₃, D₃, h₃, hpc₃, hFP₃, hnew₃, hres₃⟩ := hb hP hpc₂ (hI₁.of_kept hkeep)
    { hpEq := by rw [hHP₂, hfp₂]
      caller := by rw [hfp₂, hcaller]
      retAddr := by rw [hfp₂, hret]
      args := fun j u hu ↦ by rw [hfp₂]; exact (hargs j u hu).mono hE₂
      argsLen := hlen }
    (hd₁.frame fun x hx ↦ hout x (.inr (.inr (by omega)))) (by rw [hHP₂]; exact hH)
  have hl₃ := h₃.hp_le
  have hg₃ := h₃.hp_grow
  have hI₃ := h₃.inv.hp
  -- the result
  obtain ⟨s₄, D₄, h₄, hpc₄, hI₄, hE₄, hnew₄, hdest₄, hHP₄, hFP₄, hm₄⟩ := putRes_spec_keep (w := w)
    (a := A) hcP hpc₃ h₃.inv hFP₃ (by native_decide)
    (fun o ho ↦ by
      subst ho
      obtain ⟨hon, hoD⟩ := hdf
      refine ⟨by omega, fun hD₃ ↦ ?_, by omega, by omega, limbs_le_A (by omega)⟩
      by_cases hD₁ : D₁ (fp + o)
      · exact hoD hD₁
      · have := hnew₃ _ hD₃ hD₁
        omega)
    hres₃
  have hW := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2) (by omega : e ≤ k + e + 2 * A)
  refine ⟨s₄, D₄, ⟨(h₂.trans (h₃.run.trans h₄)).mono (by omega), hI₄,
      hE₂.trans (h₃.ext.trans hE₄), by omega, by omega,
      h₃.dict.frame fun x hx ↦ hm₄ x (by omega) (by omega)⟩, hpc₄,
    ⟨hFP₄, ⟨hfB.1, by omega⟩, fun j hj hj' hD ↦ ?_⟩, fun x hx hx₁ ↦ ?_, hdest₄⟩
  · by_cases hD₃ : D₃ (fp + j)
    · by_cases hD₁ : D₁ (fp + j)
      · exact hF₁.unwritten j hj hj' hD₁
      · have := hnew₃ _ hD₃ hD₁
        omega
    · obtain ⟨o, rfl, ho⟩ := hnew₄ _ hD hD₃
      have := hdf.1
      omega
  · by_cases hx₃ : D₃ x
    · have := hnew₃ x hx₃ hx₁
      exact .inr (.inr (by omega))
    · obtain ⟨o, ho, rfl⟩ := hnew₄ x hx hx₃
      exact .inr (.inl ⟨o, ho, rfl⟩)

/-! ## A call -/

theorem RunsS.call {d₀ d₁ d₂ : Dict} {f : ℕ} {ts : List Term} {vs : List MachineValue}
    {w : MachineValue} {c e : ℕ} (hl : RunsListS P env d₀ ts vs d₁ c)
    (hb : RunsBodyS P f d₁ vs w d₂ e) :
    RunsS P env d₀ (.call f ts) w d₂ (c + e + Price.call ts.length) := by
  intro hP hIP
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hc hpc hle hInv hFI hEnv hops hDF hd hHeap
  simp only [compileTerm] at hc hle ⊢
  have ha := limbs_heapTop
  have hrh := regEnd_lt_heapCap
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hPH := pool_le_heapBase P
  have hAC := argCap_add_two_le_maxFrame P
  have hPB := layoutOf_poolBase (P := P)
  have hmul : ((layoutOf P).maxFrame + 2) * (c + e + Price.call ts.length) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * e +
      ((layoutOf P).maxFrame + 2) * Price.call ts.length := by ring
  have hW : (layoutOf P).maxFrame + 2 ≤ ((layoutOf P).maxFrame + 2) * Price.call ts.length :=
    Nat.le_mul_of_pos_right _ (by unfold Price.call; omega)
  have hts := argCap_of_call hIP
  have hosl := compileArgs_ops_length (layoutOf P) ops next pc ts
  have hn₁ := compileArgs_next_le (layoutOf P) ops next pc ts
  have hfpH := hFI.inHeap.1
  have hfpS := hFI.inHeap.2
  have hFPr : rFP < regEnd := by native_decide
  -- the arguments
  obtain ⟨s₁, D₁, h₁, hpc₁, hFI₁, hFp₁, hEnv₁, hlen₁, hslot₁⟩ :=
    hl hP (fun t ht ↦ hIP.of_child ht) hc.left hpc hle hInv hFI hEnv hops hd (by omega)
  generalize hra : compileArgs (layoutOf P) ops next pc ts = ra at *
  have hInv₁ := h₁.inv
  have hg₁ := h₁.hp_grow
  have hcc := hc.right
  simp only [callI] at hcc
  have hcA := hcc.left.left.left
  have hcB := hcc.left.left.right
  have hcC := hcc.left.right
  have hcD := hcc.right
  simp only [List.length_append, callCoreI_length, jmpI_length] at hcB hcC hcD
  have hB₁ := hInv₁.hp.1
  have hfB : fp + (layoutOf P).frameSize g ≤ s₁.m rHP := hFI₁.inHeap.2
  have hFP₁ : s₁.m rFP = fp := hFI₁.fpReg
  have hBH : s₁.m rHP + ((layoutOf P).maxFrame + 2) ≤ heapCap := by omega
  -- the arguments forwarded
  obtain ⟨s₂, h₂, hpc₂, hm₂, hcell₂⟩ := fwdArgs_spec (X := rHP) (B := s₁.m rHP) (fp := fp)
    (H := heapCap - 1) (by native_decide) (by native_decide) (by native_decide) (by omega) (by omega) ha
    (by native_decide) ra.2.1 2 hcA (by omega) rfl hFP₁ (fun n hn ↦ (hInv₁.static.1 n hn).2)
    (fun off ho ↦ by have := hslot₁ off ho; exact ⟨by omega, by omega, by omega⟩)
    (by omega) (by omega)
  have hreg : ∀ x, x < regEnd → x < s₁.m rHP + 2 := fun x hx ↦ by omega
  have hlow₂ : ∀ x, x ≠ rT → x ≠ rV → x < s₁.m rHP + 2 → s₂.m x = s₁.m x := fun x h1 h2 h3 ↦
    hm₂ x h1 h2 (.inl h3)
  -- the call
  obtain ⟨s₃, h₃, hpc₃, hB₃, hret₃, hFP₃, hm₃⟩ := callCoreI_spec (a := A) (B := s₁.m rHP)
    (fp := fp) hcB (by omega) (hlow₂ _ (by native_decide) (by native_decide) (hreg _ (by native_decide)))
    (by rw [hlow₂ _ (by native_decide) (by native_decide) (hreg _ (by native_decide)), hFP₁])
    (by rw [hlow₂ _ (by native_decide) (by native_decide) (hreg _ (by native_decide))]; exact hInv₁.zero)
    (by rw [hlow₂ _ (reg_ne (by native_decide) (by omega)) (reg_ne (by native_decide) (by omega)) (by omega)]
        exact (hInv₁.static.1 1 (by omega)).2)
    (by omega) (by omega) (limbs_le_A (by omega))
  obtain ⟨s₄, h₄, hpc₄, hm₄⟩ := jmpI_spec (ℓ := (layoutOf P).entry f) hcC (by omega)
    (by rw [hm₃ _ (by native_decide) (by native_decide) (by native_decide) (reg_ne (by native_decide) (by omega)).symm
          (reg_ne (by native_decide) (by omega)).symm,
        hlow₂ _ (by native_decide) (by native_decide) (hreg _ (by native_decide))]; exact hInv₁.one)
  have hout : ∀ x, Out (s₁.m rHP) x → s₄.m x = s₁.m x := fun x hx ↦ by
    rw [upd_ne hm₄ hx.ne_reg, hm₃ x hx.ne_reg hx.ne_reg (hx.ne_reg (le_refl _))
      (hx.ne_heap (le_refl _) (by omega) (by omega)) (hx.ne_heap (by omega) (by omega) (by omega)),
      hm₂ x hx.ne_reg hx.ne_reg (by rcases hx with h | h | h <;> omega)]
  -- the body, the result
  obtain ⟨s₆, D₆, h₆, hpc₆, hFI₆, hFp₆, hdest₆⟩ := RunsBodyS.run_put
    (ret := pc + ra.1.length + (fwdArgs (layoutOf P) rHP 2 ra.2.1).length + 7) hb hP hInv₁ hFI₁ hle
    (hDF.of_footprint hFp₁ hn₁ fun off ho ↦ by subst ho; have := hDF.1; omega) h₁.dict
    (by omega) ((h₂.trans h₃).trans h₄) hpc₄ hout (by rw [upd_ne hm₄ (by native_decide), hFP₃])
    (by rw [upd_ne hm₄ (reg_ne (by native_decide) (by omega)), hB₃])
    (by rw [upd_ne hm₄ (reg_ne (by native_decide) (by omega)), hret₃])
    (fun j u hu ↦ by
      obtain ⟨o, ho, hok⟩ := hEnv₁ j u hu
      have hj : j < ra.2.1.length := (List.getElem?_eq_some_iff.1 ho).1
      rw [upd_ne hm₄ (reg_ne (by native_decide) (by omega)),
        hm₃ _ (reg_ne (by native_decide) (by omega)) (reg_ne (by native_decide) (by omega))
          (reg_ne (by native_decide) (by omega)) (by omega) (by omega), hcell₂ j o ho]
      exact hok.2)
    (by omega) (hcD.of_eq (by omega))
  have hk : ra.2.1.length * (4 * A) = 4 * A * ts.length := by rw [hosl]; ring
  refine ⟨s₆, D₆, (h₁.trans h₆).mono (by unfold Price.call; omega), ?_, hFI₆,
    hFp₁.of_res.trans (hFp₆.mono hn₁ le_rfl h₁.hp_le), hdest₆⟩
  rw [hpc₆, List.length_append, callI_length]; omega

/-! ## A closure's application -/

/-- The pieces of a closure application's own code at `p` (`applyI`), `g` and `F` the lengths of
its fetch and of its arguments' forwarding. -/
private structure ApplyAt (og : Operand) (os : List Operand) (p : ℕ) (dest : Dest) (g F : ℕ) :
    Prop where
  fetch : CodeAt (compile P) p (fetchI (layoutOf P) rG og)
  entry : CodeAt (compile P) (p + g) [.load rA rG]
  next : CodeAt (compile P) (p + g + 1) (addrI (layoutOf P) rG 1)
  header : CodeAt (compile P) (p + g + 2) [.load rM rT, .op .add rS rT rOne, .op .add rE rS rM,
    .op .add rD rHP ((layoutOf P).poolBase + 2)]
  copy : CodeAt (compile P) (p + g + 6) (copyLoopI (p + g + 6) rS rE rD)
  fwd : CodeAt (compile P) (p + g + 15) (fwdArgs (layoutOf P) rD 0 os)
  call : CodeAt (compile P) (p + g + F + 15) (callCoreI (layoutOf P) (p + g + F + 21))
  jump : CodeAt (compile P) (p + g + F + 20) [.jumpIf rOne rA]
  put : CodeAt (compile P) (p + g + F + 21) (putI (layoutOf P) dest rRes)

private theorem ApplyAt.of_codeAt {og : Operand} {os : List Operand} {p : ℕ} {dest : Dest}
    (h : CodeAt (compile P) p (applyI (layoutOf P) og os p dest)) :
    ApplyAt (P := P) og os p dest (fetchI (layoutOf P) rG og).length
      (fwdArgs (layoutOf P) rD 0 os).length := by
  simp only [applyI] at h
  obtain ⟨h, hput⟩ := codeAt_append.1 h
  obtain ⟨h, hjump⟩ := codeAt_append.1 h
  obtain ⟨h, hcall⟩ := codeAt_append.1 h
  obtain ⟨h, hfwd⟩ := codeAt_append.1 h
  obtain ⟨h, hcopy⟩ := codeAt_append.1 h
  obtain ⟨h, hheader⟩ := codeAt_append.1 h
  obtain ⟨h, hnext⟩ := codeAt_append.1 h
  obtain ⟨hfetch, hentry⟩ := codeAt_append.1 h
  simp only [List.length_append, List.length_cons, List.length_nil, addrI_length,
    copyLoopI_length, callCoreI_length] at hput hjump hcall hfwd hcopy hheader hnext
  exact ⟨hfetch, hentry, hnext.of_eq (by omega), hheader.of_eq (by omega),
    hcopy.of_eq (by omega), hfwd.of_eq (by omega), hcall.of_eq (by omega),
    hjump.of_eq (by omega), hput.of_eq (by omega)⟩

/-- The application's header, the closure's record at `G` in the operand `og`: `rA :=` its entry
`e`, `rS := G + 2`, `rE := G + 2 + n` (its `n` captured values), `rD := m[rHP] + 2`; only
registers from `rT` on written. -/
private theorem applyHeader_spec {og : Operand} {os : List Operand} {p : ℕ} {dest : Dest}
    {g F : ℕ} {s : State} {G e n : ℕ} (hc : ApplyAt (P := P) og os p dest g F)
    (hg : (fetchI (layoutOf P) rG og).length = g) (hpc : s.pc = p)
    (hog : ∀ off, og = .slot off → regEnd ≤ s.m rFP + off ∧ s.m rFP + off < heapCap ∧
      s.m ((layoutOf P).poolBase + off) = off)
    (hG : og.read s.m (s.m rFP) = G) (hGr : regEnd ≤ G) (hGe : s.m G = e)
    (hGn : s.m (G + 1) = n) (hGH : G + 2 + n < heapCap) (hHP : s.m rHP + 2 < heapCap)
    (h1 : s.m rOne = 1) (hp1 : s.m ((layoutOf P).poolBase + 1) = 1)
    (hp2 : s.m ((layoutOf P).poolBase + 2) = 2) :
    ∃ s', StepsWithin (compile P) s s' (8 * A) ∧ s'.pc = p + g + 6 ∧ s'.m rA = e ∧
      s'.m rS = G + 2 ∧ s'.m rE = G + 2 + n ∧ s'.m rD = s.m rHP + 2 ∧
      ∀ x, x < rT ∨ regEnd ≤ x → s'.m x = s.m x := by
  have hrh := regEnd_lt_heapCap
  have hPB := layoutOf_poolBase (P := P)
  -- the closure's pointer into `rG`
  obtain ⟨sa, ha, hpca, hma, hGa, hcosta, hina, houta⟩ := fetchI_spec (a := A) (R := rG) (s := s)
    (by rw [hpc]; exact hc.fetch) (fun off ho ↦ reg_ne (by native_decide) (hog off ho).1) (by native_decide)
    (fun off ho ↦ (hog off ho).2.2) (fun off ho ↦ limbs_le_A (hog off ho).2.1)
  rw [hG] at hGa
  rw [hg, hpc] at hpca
  have hka : ∀ x, x < rT ∨ regEnd ≤ x → sa.m x = s.m x := fun x hx ↦
    hma x (ne_scratch hx) (ne_scratch hx)
  -- its entry into `rA`, `rT := G + 1`
  obtain ⟨sb, hb, hpcb, hmb⟩ := load_spec (d := rA) (x := rG) hc.entry hpca
  rw [hGa, hka G (.inr hGr), hGe] at hmb
  rw [hGa] at hb
  obtain ⟨sc, hc', hpcc, hmc⟩ := addrI_spec (X := rG) (j := 1) (a := A) hc.next (by omega)
    (by rw [upd_ne hmb (reg_ne (by native_decide) (by omega)), hka _ (.inr (by omega))]; exact hp1)
    (by rw [upd_ne hmb (by native_decide), hGa]; exact limbs_le_A (by omega))
  rw [upd_ne hmb (by native_decide), hGa] at hmc
  -- `rM := n`, `rS := G + 2`, `rE := G + 2 + n`, `rD := m[rHP] + 2`
  obtain ⟨sd, hd, hpcd, hmd⟩ := load_spec (d := rM) (x := rT) (hc.header.get (i := 0) rfl)
    (by omega)
  rw [upd_eq hmc, upd_ne hmc (reg_ne (by native_decide) (by omega)), upd_ne hmb (reg_ne (by native_decide)
    (by omega)), hka _ (.inr (by omega)), hGn] at hmd
  rw [upd_eq hmc] at hd
  obtain ⟨se, he, hpce, hme⟩ := op_spec (o := .add) (d := rS) (x := rT) (y := rOne)
    (hc.header.get (i := 1) rfl) (by omega)
  have hTd : sd.m rT = G + 1 := by rw [upd_ne hmd (by native_decide), upd_eq hmc]
  have hOd : sd.m rOne = 1 := by
    rw [upd_ne hmd (by native_decide), upd_ne hmc (by native_decide), upd_ne hmb (by native_decide),
      hka _ (.inl (by native_decide)), h1]
  rw [hTd, hOd] at hme he
  obtain ⟨sf, hf, hpcf, hmf⟩ := op_spec (o := .add) (d := rE) (x := rS) (y := rM)
    (hc.header.get (i := 2) rfl) (by omega)
  have hMe : se.m rM = n := by rw [upd_ne hme (by native_decide), upd_eq hmd]
  rw [upd_eq hme, hMe] at hmf hf
  obtain ⟨sg, hg', hpcg, hmg⟩ := op_spec (o := .add) (d := rD) (x := rHP)
    (y := (layoutOf P).poolBase + 2) (hc.header.get (i := 3) rfl) (by omega)
  have hkf : ∀ x, x < rT ∨ regEnd ≤ x → sf.m x = s.m x := fun x hx ↦ by
    rw [upd_ne hmf (ne_scratch hx), upd_ne hme (ne_scratch hx), upd_ne hmd (ne_scratch hx),
      upd_ne hmc (ne_scratch hx), upd_ne hmb (ne_scratch hx), hka x hx]
  rw [hkf rHP (.inl (by native_decide)), hkf ((layoutOf P).poolBase + 2) (.inr (by omega)), hp2]
    at hmg hg'
  have lG : limbs G ≤ A := limbs_le_A (by omega)
  have lG1 : limbs (G + 1) ≤ A := limbs_le_A (by omega)
  have le := add_price_le (x := G + 1) (y := 1) (H := heapCap - 1) (by omega) limbs_heapTop
  have lf : Op.price .add (Op.eval .add (G + 1) 1) n ≤ A :=
    add_price_le (H := heapCap - 1) (by show G + 1 + 1 + n ≤ heapCap - 1; omega) limbs_heapTop
  have lg := add_price_le (x := s.m rHP) (y := 2) (H := heapCap - 1) (by omega) limbs_heapTop
  refine ⟨sg, ((((((StepsWithin.mk ha hcosta hina houta).trans hb).trans hc').trans hd).trans
    he).trans hf).trans hg' |>.mono (by omega), by omega, ?_, ?_, ?_, upd_eq hmg, fun x hx ↦ ?_⟩
  · rw [upd_ne hmg (by native_decide), upd_ne hmf (by native_decide), upd_ne hme (by native_decide),
      upd_ne hmd (by native_decide), upd_ne hmc (by native_decide), upd_eq hmb]
  · rw [upd_ne hmg (by native_decide), upd_ne hmf (by native_decide), upd_eq hme]; rfl
  · rw [upd_ne hmg (by native_decide), upd_eq hmf]; rfl
  · rw [upd_ne hmg (ne_scratch hx), hkf x hx]

/-- The application's call, from `s` after its header (`rA` the entry `e`, the `n` captured values
at `[S, S + n)`, `rD = B + 2` with `B = m[rHP]`): the captured values copied, the arguments `os`
from the frame at `fp` after them, the caller's `fp` and the return address at `B`, the jump to the
entry; every cell of `Out B` kept. -/
private theorem applyCall_spec {og : Operand} {os : List Operand} {p : ℕ} {dest : Dest}
    {g F : ℕ} {s : State} {e S n B fp : ℕ} (hc : ApplyAt (P := P) og os p dest g F)
    (hF : (fwdArgs (layoutOf P) rD 0 os).length = F) (hpc : s.pc = p + g + 6) (hA : s.m rA = e)
    (hS : s.m rS = S) (hE : s.m rE = S + n) (hD : s.m rD = B + 2) (hB : s.m rHP = B)
    (hfp : s.m rFP = fp) (h0 : s.m rZero = 0) (h1 : s.m rOne = 1)
    (hpool : ∀ j, j < (layoutOf P).poolSize → s.m ((layoutOf P).poolBase + j) = j)
    (hSr : regEnd ≤ S) (hSB : S + n ≤ B)
    (hpB : (layoutOf P).poolBase + (layoutOf P).poolSize ≤ B)
    (hslot : ∀ off, Operand.slot off ∈ os →
      off < (layoutOf P).poolSize ∧ regEnd ≤ fp + off ∧ fp + off < B)
    (hos : os.length ≤ (layoutOf P).poolSize) (hH : B + 2 + n + os.length < heapCap) :
    ∃ s', StepsWithin (compile P) s s'
        (n * (5 * A + 2) + A + 4 + os.length * (4 * A) + (4 * A + 1) + 1) ∧
      s'.pc = e ∧ s'.m rFP = B ∧ s'.m B = fp ∧ s'.m (B + 1) = p + g + F + 21 ∧
      (∀ j, j < n → s'.m (B + 2 + j) = s.m (S + j)) ∧
      (∀ j o, os[j]? = some o → s'.m (B + 2 + n + j) = o.read s.m fp) ∧
      ∀ x, Out B x → s'.m x = s.m x := by
  have hrh := regEnd_lt_heapCap
  have hFT : rFP < rT := by native_decide
  have hFPr : rFP < regEnd := by native_decide
  have hPB := layoutOf_poolBase (P := P)
  have hBr : regEnd ≤ B := by omega
  have hPS := maxFrame_add_three_le_poolSize P
  have hreg : ∀ x, x < regEnd → x < B + 2 := fun x hx ↦ by omega
  -- the captured values copied to `B + 2`
  obtain ⟨sh, hh, hpch, hDh, hkh, hcph⟩ := copyLoop_spec (p := p + g + 6) (src := S)
    (dst := B + 2) (n := n) (H := heapCap - 1) (a := A) hc.copy hpc h1 hS hE hD (by omega) hSr
    (by omega) limbs_heapTop
  have hlh : ∀ x, x < rT ∨ regEnd ≤ x → x < B + 2 ∨ B + 2 + n ≤ x → sh.m x = s.m x :=
    fun x hx hx' ↦ hkh x (ne_scratch hx) (ne_scratch hx) (ne_scratch hx) (ne_scratch hx)
      (ne_scratch hx) hx'
  -- the arguments after them
  obtain ⟨si, hi, hpci, hmi, hcelli⟩ := fwdArgs_spec (s := sh) (X := rD) (B := B + 2 + n)
    (fp := fp) (H := heapCap - 1) (by native_decide) (by native_decide) (by native_decide) (by omega) (by omega)
    limbs_heapTop (by native_decide) os 0 hc.fwd (by omega) hDh
    (by rw [hlh _ (.inl (by native_decide)) (.inl (hreg _ (by native_decide))), hfp])
    (fun j hj ↦ by rw [hlh _ (.inr (by omega)) (.inl (by omega))]; exact hpool j hj)
    (fun off ho ↦ by have := hslot off ho; exact ⟨this.1, this.2.1, by omega⟩)
    (by omega) (by omega)
  have hli : ∀ x, x < rT ∨ regEnd ≤ x → x < B + 2 ∨ B + 2 + n + os.length ≤ x →
      si.m x = s.m x := fun x hx hx' ↦ by
    rw [hmi x (ne_scratch hx) (ne_scratch hx) (by omega), hlh x hx (by omega)]
  -- the call
  obtain ⟨sj, hj, hpcj, hBj, hretj, hFPj, hmj⟩ := callCoreI_spec (s := si) (a := A) (B := B)
    (fp := fp) hc.call (by omega) (by rw [hli _ (.inl (by native_decide)) (.inl (hreg _ (by native_decide))), hB])
    (by rw [hli _ (.inl (by native_decide)) (.inl (hreg _ (by native_decide))), hfp])
    (by rw [hli _ (.inl (by native_decide)) (.inl (hreg _ (by native_decide))), h0])
    (by rw [hli _ (.inr (by omega)) (.inl (by omega))]; exact hpool 1 (by omega))
    (by omega) (by omega) (limbs_le_A (by omega))
  have hlj : ∀ x, x < rT ∨ regEnd ≤ x → x ≠ rFP → x ≠ B → x ≠ B + 1 →
      x < B + 2 ∨ B + 2 + n + os.length ≤ x → sj.m x = s.m x := fun x hx h3 h4 h5 hx' ↦ by
    rw [hmj x (ne_scratch hx) (ne_scratch hx) h3 h4 h5, hli x hx hx']
  have hAj : sj.m rA = e := by
    have := hreg rA (by native_decide)
    rw [hmj rA (by native_decide) (by native_decide) (by native_decide) (reg_ne (by native_decide) hBr).symm
      (reg_ne (by native_decide) (by omega)).symm, hmi rA (by native_decide) (by native_decide) (.inl (by omega)),
      hkh rA (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (.inl this), hA]
  -- the jump to the entry
  obtain ⟨sk, hk, hpck, hmk⟩ := jumpIf_spec (s := sj) (c := rOne) (x := rA) hc.jump (by omega)
  rw [hlj rOne (.inl (by native_decide)) (by native_decide) (reg_ne (by native_decide) hBr).symm
    (reg_ne (by native_decide) (by omega)).symm (.inl (hreg _ (by native_decide))), h1, hAj] at hpck
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ite_true] at hpck
  refine ⟨sk, (((hh.trans hi).trans hj).trans hk), hpck, by rw [hmk, hFPj], by rw [hmk, hBj],
    by rw [hmk, hretj], fun j hjn ↦ ?_, fun j o ho ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hmk, hmj _ (reg_ne (by native_decide) (by omega)) (reg_ne (by native_decide) (by omega))
      (reg_ne (by native_decide) (by omega)) (by omega) (by omega),
      hmi _ (reg_ne (by native_decide) (by omega)) (reg_ne (by native_decide) (by omega)) (.inl (by omega)),
      hcph j hjn]
  · have hc := hcelli j o ho
    rw [Nat.add_zero] at hc
    rw [hmk, hmj _ (reg_ne (by native_decide) (by omega)) (reg_ne (by native_decide) (by omega))
      (reg_ne (by native_decide) (by omega)) (by omega) (by omega), hc]
    cases o with
    | slot off =>
      have := hslot off (List.mem_of_getElem? ho)
      exact hlh _ (.inr (by omega)) (.inl (by omega))
    | imm k => rfl
  · rw [hmk]
    exact hlj x (by rcases hx with h | h | h <;> omega) (hx.ne_reg (le_refl _))
      (hx.ne_heap le_rfl (by omega) hBr) (hx.ne_heap (by omega) (by omega) hBr)
      (by rcases hx with h | h | h <;> omega)

theorem RunsS.applyClosure {d₀ d₁ d₂ d₃ : Dict} {t : Term} {ts : List Term} {g : MachineValue}
    {vs : List MachineValue} {w : MachineValue} {c e e' : ℕ} (ht : RunsS P env d₀ t g d₁ c)
    (hl : RunsListS P env d₁ ts vs d₂ e) (ha : RunsAppS P d₂ g vs w d₃ e') :
    RunsS P env d₀ (.applyClosure t ts) w d₃ (c + e + e' + Price.apply ts.length) := by
  obtain ⟨f, us, e₀, rfl, hb, he⟩ := ha
  intro hP hIP
  refine ⟨fun h ↦ by simp [isLeaf] at h, fun _ ↦ ?_⟩
  intro ops next pc dest s D g fp
  dsimp only
  intro hc hpc hle hInv hFI hEnv hops hDF hd hHeap
  simp only [compileTerm] at hc hle ⊢
  generalize hr : subOf (operand? (layoutOf P) ops t) next
    (compileTerm (layoutOf P) ops (next + 1) pc (.slot next) t) = r at hc hle ⊢
  have hrh := regEnd_lt_heapCap
  have hFT : rFP < rT := by native_decide
  have hFS := frameSize_le_maxFrame (P := P) g
  have hPS := maxFrame_add_three_le_poolSize P
  have hRH := regEnd_le_heapBase (P := P)
  have hPH := pool_le_heapBase P
  have hAC := argCap_add_two_le_maxFrame P
  have hPB := layoutOf_poolBase (P := P)
  have hcap := argCap_of_applyClosure hIP
  have hmul : ((layoutOf P).maxFrame + 2) * (c + e + e' + Price.apply ts.length) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * e +
      ((layoutOf P).maxFrame + 2) * e' +
      ((layoutOf P).maxFrame + 2) * Price.apply ts.length := by ring
  have hW : (layoutOf P).maxFrame + 2 ≤ ((layoutOf P).maxFrame + 2) * Price.apply ts.length :=
    Nat.le_mul_of_pos_right _ (by unfold Price.apply; omega)
  have hW₀ : ((layoutOf P).maxFrame + 2) * e₀ ≤ ((layoutOf P).maxFrame + 2) * e' :=
    Nat.mul_le_mul_left _ (by omega)
  have hosl := compileArgs_ops_length (layoutOf P) ops r.2.2 (pc + r.1.length) ts
  have hn₁ := compileArgs_next_le (layoutOf P) ops r.2.2 (pc + r.1.length) ts
  have hfpS := hFI.inHeap.2
  -- the closure, the arguments
  obtain ⟨s₀, D₀, h₀, hpc₀, hFI₀, hFp₀, hop₀, hsl₀, hnr⟩ :=
    ht.sub hP (hIP.of_child (by simp [Term.children])) hr hc.left.left hpc (Nat.le_trans hn₁ hle)
      hInv hFI hEnv hops hd (by omega)
  obtain ⟨s₁, D₁, h₁, hpc₁, hFI₁, hFp₁, hEnv₁, hlen₁, hslot₁⟩ :=
    hl hP (fun u hu ↦ hIP.of_child (by simp [Term.children, hu])) hc.left.right hpc₀ hle h₀.inv
      hFI₀ (hEnv.mono h₀.ext) (fun off ho ↦ hsl₀ off (List.mem_cons_of_mem _ ho)) h₀.dict
      (h₀.room hHeap (by omega))
  generalize hra : compileArgs (layoutOf P) ops r.2.2 (pc + r.1.length) ts = sa at *
  have hcA : CodeAt (compile P) (pc + r.1.length + sa.1.length)
      (applyI (layoutOf P) r.2.1 sa.2.1 (pc + r.1.length + sa.1.length) dest) :=
    hc.right.of_eq (by simp only [List.length_append]; omega)
  generalize hp : pc + r.1.length + sa.1.length = p at hcA hpc₁
  have hA := ApplyAt.of_codeAt hcA
  generalize hg : (fetchI (layoutOf P) rG r.2.1).length = gl at hA
  generalize hF : (fwdArgs (layoutOf P) rD 0 sa.2.1).length = Fl at hA
  -- the closure's record at `G`
  have hI₁ := h₁.inv
  have hg₀ := h₀.hp_grow
  have hg₁ := h₁.hp_grow
  have hle₀ := h₀.hp_le
  have hle₁ := h₁.hp_le
  have hB₁ := hI₁.hp.1
  have hfpH := hFI₁.inHeap.1
  have hfB : fp + (layoutOf P).frameSize g ≤ s₁.m rHP := hFI₁.inHeap.2
  have hFP₁ : s₁.m rFP = fp := hFI₁.fpReg
  have hBH : s₁.m rHP + ((layoutOf P).maxFrame + 2) ≤ heapCap := by omega
  have hBe : s₁.m rHP + ((layoutOf P).maxFrame + 2) * e₀ ≤ heapCap := by omega
  obtain ⟨G, hG⟩ : ∃ G, Operand.read s₁.m fp r.2.1 = G := ⟨_, rfl⟩
  obtain ⟨hGD, hG1D, hGe, hGm, hGcap, hGfs⟩ := (hG ▸ (hop₀.mono h₁.ext).2).closure_inv
  have hGr : regEnd ≤ G := hI₁.noReg G hGD
  have hG1 : G + 1 < s₁.m rHP := hI₁.lt_hp hG1D
  have hGus : G + 2 + us.length ≤ s₁.m rHP := by
    rcases Nat.eq_zero_or_pos us.length with h0 | hpos
    · omega
    · obtain ⟨u, hu⟩ : ∃ u, us[us.length - 1]? = some u :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := hI₁.lt_hp (hGfs.get hu).1
      omega
  have hargs : us.length + sa.2.1.length ≤ (layoutOf P).argCap := by omega
  -- the header, the callee's frame, the jump to its entry
  obtain ⟨sH, hH, hpcH, hAH, hSH, hEH, hDH, hkH⟩ := applyHeader_spec hA hg hpc₁
    (fun off ho ↦ by
      have := hsl₀ off (ho ▸ List.mem_cons_self)
      rw [hFP₁]
      exact ⟨by omega, by omega, (hI₁.static.1 off (by omega)).2⟩)
    (by rw [hFP₁]; exact hG) hGr hGe hGm (by omega) (by omega) hI₁.one
    (hI₁.static.1 1 (by omega)).2 (hI₁.static.1 2 (by omega)).2
  obtain ⟨sK, hK, hpcK, hFPK, hBK, hretK, hcopyK, hfwdK, houtK⟩ :=
    applyCall_spec (B := s₁.m rHP) (fp := fp) hA hF hpcH hAH hSH hEH hDH
      (hkH _ (.inl (by native_decide))) (by rw [hkH _ (.inl (by native_decide)), hFP₁])
      (by rw [hkH _ (.inl (by native_decide))]; exact hI₁.zero)
      (by rw [hkH _ (.inl (by native_decide))]; exact hI₁.one)
      (fun j hj ↦ by rw [hkH _ (.inr (by omega))]; exact (hI₁.static.1 j hj).2) (by omega) hGus
      (by omega) (fun off ho ↦ by have := hslot₁ off ho; exact ⟨by omega, by omega, by omega⟩)
      (by omega) (by omega)
  have hFp01 : Footprint D D₁ fp next sa.2.2 .res (s.m rHP) :=
    (hFp₀.mono le_rfl hn₁ le_rfl).trans (hFp₁.mono hnr le_rfl hle₀)
  -- the body, the result
  obtain ⟨s₆, D₆, h₆, hpc₆, hFI₆, hFp₆, hdest₆⟩ := RunsBodyS.run_put (ret := p + gl + Fl + 21)
    hb hP hI₁ hFI₁ hle
    (hDF.of_footprint hFp01 (by omega) fun off ho ↦ by subst ho; have := hDF.1; omega) h₁.dict
    hBe (hH.trans hK) hpcK
    (fun x hx ↦ (houtK x hx).trans (hkH x (by rcases hx with h | h | h <;> omega))) hFPK hBK
    hretK
    (fun j u hu ↦ by
      by_cases hj : j < us.length
      · rw [List.getElem?_append_left hj] at hu
        rw [hcopyK j hj, hkH _ (.inr (by omega))]
        exact (hGfs.get hu).2
      · rw [List.getElem?_append_right (by omega)] at hu
        obtain ⟨o, ho, hok⟩ := hEnv₁ _ u hu
        rw [show s₁.m rHP + 2 + j = s₁.m rHP + 2 + us.length + (j - us.length) by omega,
          hfwdK _ o ho]
        cases o with
        | slot off =>
          have := hslot₁ off (List.mem_of_getElem? ho)
          rw [Operand.read, hkH _ (.inr (by omega))]
          exact hok.2
        | imm k => exact hok.2)
    (by simp only [List.length_append]; omega) hA.put
  have hk₁ : sa.2.1.length * (4 * A) = 4 * A * ts.length := by rw [hosl]; ring
  have hk₂ : us.length * (5 * A + 2) = Price.capture us.length := by
    unfold Price.capture; ring
  refine ⟨s₆, D₆, (h₀.trans (h₁.trans h₆)).mono (by unfold Price.apply; omega), ?_, hFI₆,
    hFp01.of_res.trans (hFp₆.mono (by omega) le_rfl (by omega)), hdest₆⟩
  rw [hpc₆, ← hp]
  simp only [applyI, List.length_append, List.length_cons, List.length_nil, addrI_length,
    copyLoopI_length, callCoreI_length, putI_length, hg, hF]
  omega

/-! ## Without the dictionary -/

theorem Runs.call {f : ℕ} {ts : List Term} {vs : List MachineValue} {w : MachineValue} {c e : ℕ}
    (hl : RunsList P env ts vs c) (hb : RunsBody P f vs w e) :
    Runs P env (.call f ts) w (c + e + Price.call ts.length) := fun d ↦ RunsS.call (hl d) (hb d)

theorem Runs.applyClosure {t : Term} {ts : List Term} {g : MachineValue}
    {vs : List MachineValue} {w : MachineValue} {c e e' : ℕ} (ht : Runs P env t g c)
    (hl : RunsList P env ts vs e) (ha : RunsApp P g vs w e') :
    Runs P env (.applyClosure t ts) w (c + e + e' + Price.apply ts.length) :=
  fun d ↦ RunsS.applyClosure (ht d) (hl d) (ha d)

theorem RunsBody.intro {f : ℕ} {b : Term} {vs : List MachineValue} {v : MachineValue} {c : ℕ}
    (hb : P[f]? = some b) (h : Runs P vs b v c) : RunsBody P f vs v (c + Price.body) :=
  fun d ↦ RunsBodyS.intro hb (h d)

/-- A closure of function `f` with its captured values `us`, applied. -/
theorem RunsApp.of_body {f : ℕ} {us vs : List MachineValue} {w : MachineValue} {e : ℕ}
    (h : RunsBody P f (us ++ vs) w e) :
    RunsApp P (.closure f us) vs w (e + Price.capture us.length) :=
  fun d ↦ ⟨f, us, e, rfl, h d, Nat.le_refl _⟩

end

end LeanVM.Ram
