/-
  Rv64mc.Proof.Layout.BuildLayoutB.OuterL

  `build_layout`'s inner loop (label 272, pc 544) with no abort, per count column of table `k`: `BuildLayoutT`'s
  `in_ok` and `in_loop` from `IIB` (the heap at `N1 + pC k + j cntCol`) to `IIB` at `j + 1` or, after the last column,
  `P208B` (the heap at `N1 + outerB (k + 1)`, `pC_add`).

  The four calls (labels 275, 281, 288, 296) are sealed as in `BuildLayoutT.OuterW`, over their no-abort contracts,
  carrying `NEXT` since the iteration's start `Mj`: at most `NEXT Mj + 31` after `alloc(24)` (`al_sealedB`), `+ 93`
  after `col` (`co_sealedB`, which also gives the `Form` it builds, whose clone costs `93`), `+ 186 = cntCol` after
  the clone (`cl_sealedB`) and the drop (`dg_sealedB`, through `DropNB`: a drop keeping `NEXT`). Each callee's `Fits`
  is discharged from the room `NEXT Mj + 186 ≤ heapEnd` (`roomB`, from `col_le` within `outerB 6`). The
  `panic_nounwind_fmt` after `alloc` is not reached: `alloc` returns at least `NEXT`. The six stores into `count`'s
  slot keep `NEXT` and the three headers (`xs_iterB`).

  ## Main definitions

  * `DropNB`, `AlPreB`, `AlPostB`, `CoPreB`, `CoPostB`, `ClPreB`, `ClPostB`, `DgPreB`, `DgPostB`

  ## Main results

  * `al_sealedB`, `co_sealedB`, `cl_sealedB`, `dg_sealedB`, `drpre_ofB`, `xs_iterB`, `dec1_eqB`, `in_okB`,
    `in_loopB`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterL
import Rv64mc.Proof.Layout.BuildLayoutInvB
import Rv64mc.Proof.Layout.StateDerivedB
import Rv64mc.Proof.Layout.ColB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open LeanVM.Protocol.Verifier (Form)
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FormSizeB (cloneFormsBudget)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- A count column's charge. -/
theorem cntCol_eqB : cntCol = 186 := by decide

theorem vf_colB : vfCost [Form.col 0 0] = 93 := by decide

/-- A drop keeping `NEXT`. -/
def DropNB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- At `alloc(24)`: `AlPre`, `NEXT` that of the iteration's start. -/
@[irreducible] def AlPreB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  AlPre env top ret regs m Mj r M ∧ (env.next M).toNat ≤ (env.next Mj).toNat

/-- After `alloc(24)`: `AlPost`, `NEXT` at most `NEXT Mj + 31`. -/
@[irreducible] def AlPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  AlPost env top ret regs m Mj r M r' X ∧ (env.next X).toNat ≤ (env.next Mj).toNat + 31

/-- **`alloc`'s no-abort contract at the inner loop's call.** -/
theorem al_sealedB {p : Lprog (Op Reg) Reg} {j needA : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (halloc : StateDerivedB.AllocW env p j needA)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hR : (env.next Mj).toNat + 186 ≤ env.heapEnd.toNat) :
    HoldsT env p j needA (AlPreB env top ret regs m Mj) (AlPostB env top ret regs m Mj) := by
  unfold StateDerivedB.AllocW at halloc
  refine Isa.TContract.mono halloc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold AlPreB at hcp
    obtain ⟨hcp, hn⟩ := hcp
    unfold AlPre at hcp
    refine ⟨by unfold AllocPre; rw [hcp.2.1]; decide, ?_⟩
    unfold Fits Runtime.AllocB.allocBudget
    rw [hcp.2.1]
    have : (24#64 : Word).toNat = 24 := rfl
    omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold AlPreB at hcp
    obtain ⟨hcp, hn⟩ := hcp
    unfold AlPre at hcp
    obtain ⟨r2, r10, hF⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold AlPostB AlPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨⟨hP1, hP2, hP3⟩, hN⟩ := hP'
    unfold Runtime.AllocB.allocBudget at hN
    rw [r10] at hP3 hN
    have : (24#64 : Word).toNat = 24 := rfl
    have := hF.get.2.1
    exact ⟨⟨(Fr.callH hlim hF hf (fun _ h => h.elim) hc' hst).1, by omega, hP2, hP3⟩, by omega⟩

/-- At `col(a, ..)`: `CoPre`, `NEXT` at most `NEXT Mj + 31`. -/
@[irreducible] def CoPreB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  CoPre env top ret regs m Mj r M ∧ (env.next M).toNat ≤ (env.next Mj).toNat + 31

/-- After `col`: `CoPost`, `NEXT` at most `NEXT Mj + 93`, the `Form` at `a` one whose clone costs `93`. -/
@[irreducible] def CoPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  CoPost env top ret regs m Mj r M r' X ∧ (env.next X).toNat ≤ (env.next Mj).toNat + 93 ∧
    ∃ lo hi f, ElemsAt 24 (FormIn lo hi) X (r .x10) [f] ∧ vfCost [f] = 93

/-- **`col`'s no-abort contract at the inner loop's call.** -/
theorem co_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState}
    (hcol : HoldsT env p j needC (ColB.ColPreB env)
      (fun regs m r' m' => (Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m
        r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hnm : 0x10000000 ≤ (env.next Mj).toNat)
    (hR : (env.next Mj).toNat + 186 ≤ env.heapEnd.toNat) :
    HoldsT env p j needC (CoPreB env top ret regs m Mj) (CoPostB env top ret regs m Mj) Spec.Layout.Term.Out := by
  refine Isa.TContract.mono hcol (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CoPreB at hcp
    obtain ⟨hcp, hn⟩ := hcp
    unfold CoPre at hcp
    obtain ⟨-, -, h1, h2, h3⟩ := hcp
    unfold ColB.ColPreB
    refine ⟨?_, ?_⟩
    · unfold Spec.Layout.Constant.ColPre Spec.Layout.Constant.SretPre ConstantT.SretWin Env.Owned
      simp only [Layouts.Form.byteSize]
      exact ⟨⟨.inl (by omega), by have := hW'.heapEnd_le; omega⟩, .inl ⟨by omega, by have := hW'.heapEnd_le; omega⟩,
        h2⟩
    · unfold Fits ColB.colBudget; omega
  · have hcp := hpre.1.2.2.2.2.1
    have hW' := hpre.2
    unfold CoPreB at hcp
    obtain ⟨hcp, hn⟩ := hcp
    unfold CoPre at hcp
    obtain ⟨r2, hF, h1, h2, h3⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold CoPostB CoPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨⟨hP1, hP2⟩, hN⟩ := hP'
    unfold ColB.colBudget at hN
    unfold Spec.Layout.Constant.Post at hP1
    have hE := hW'.heapEnd_le
    have hnx := hf.2.1
    have hF' := (Fr.callH hlim hF hf (fun b hb => by
      unfold Spec.Layout.Term.Out InRange at hb; simp only [Layouts.Form.byteSize] at hb
      exact .inr ⟨by omega, by omega⟩) hc' hst).1
    refine ⟨⟨hF', TermAlT.formT_of hP1 hP2 (by have := hF.get.2.1; omega) (Nat.le_refl _) hnx hE
      (.inl ⟨by omega, by have := hf.1; omega⟩) h2, h1, h2, by have := hf.1; omega⟩, by omega,
      env.next M', env.next m', Model.colRust (r .x11).toNat (r .x12).toNat,
      ⟨by simp only [List.length_singleton]; have := hf.1; omega, fun k hk => ?_⟩, by rw [col_cost]; exact vf_colB⟩
    have : k = 0 := by simp at hk; omega
    subst this
    simpa using hP1

/-- At `clone(sp + 0xd8, a, 1)`: `ClPre`, `NEXT` at most `NEXT Mj + 93`, the `Form` at `a` one whose clone costs
    `93`. -/
@[irreducible] def ClPreB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ClPre env top ret regs m Mj r M ∧ (env.next M).toNat ≤ (env.next Mj).toNat + 93 ∧
    ∃ lo hi f, ElemsAt 24 (FormIn lo hi) M (r .x11) [f] ∧ vfCost [f] = 93

/-- After the clone: `ClPost`, `NEXT` at most `NEXT Mj + 186`. -/
@[irreducible] def ClPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  ClPost env top ret regs m Mj r M r' X ∧ (env.next X).toNat ≤ (env.next Mj).toNat + 186

/-- **`<Vec<Form> as Clone>::clone`'s no-abort contract at the inner loop's call.** -/
theorem cl_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (hcl : ExtendTrustedB.CloneFormsW env p j needC)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hnm : 0x10000000 ≤ (env.next Mj).toNat) (hR : (env.next Mj).toNat + 186 ≤ env.heapEnd.toNat) :
    HoldsT env p j needC (ClPreB env top ret regs m Mj) (ClPostB env top ret regs m Mj) SretVecOut := by
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  unfold ExtendTrustedB.CloneFormsW at hcl
  refine Isa.TContract.mono hcl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ClPreB at hcp
    obtain ⟨hcp, hn, lo, hi, f, hEl, hvf⟩ := hcp
    unfold ClPre at hcp
    obtain ⟨r2, r10, r12, -, hFo, h1, h2, h3⟩ := hcp
    have hb : cloneFormsBudget r M' = 93 := by
      rw [CloneFormsBudB.budget_eq hEl (by rw [r12]; rfl), hvf]
    unfold CloneFormsB.PreB
    refine ⟨?_, by unfold Fits; rw [hb]; omega⟩
    unfold CloneFormsT.PreT SretPre Env.Owned
    obtain ⟨s, hs⟩ : ∃ s, top.toNat = s + 544 := ⟨top.toNat - 544, by omega⟩
    have q1 : (hD top).toNat = s + 216 := by rw [qD]; omega
    have q2 : (top + 18446744073709551072#64).toNat = s := by rw [hsp]; omega
    rw [r2, r10, r12, q2, q1]
    simp only [Layouts.Vec.byteSize]
    refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, .inr ⟨by omega, ?_, h2⟩, ?_⟩
    · unfold Env.Live; simp; omega
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; simpa using hFo
  · have hcp := hpre.1.2.2.2.2.1
    unfold ClPreB at hcp
    obtain ⟨hcp, hn, lo, hi, f, hEl, hvf⟩ := hcp
    unfold ClPre at hcp
    obtain ⟨r2, r10, r12, hF, -, h1, h2, h3⟩ := hcp
    have hb : cloneFormsBudget r M' = 93 := by
      rw [CloneFormsBudB.budget_eq hEl (by rw [r12]; rfl), hvf]
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold ClPostB ClPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨⟨⟨⟨hV, hl, hfr⟩, hFs⟩, hFT, -⟩, hN⟩ := hP'
    rw [hb] at hN
    rw [r10] at hV hl hfr hFs hFT
    rw [r12] at hl hfr hFs hFT
    have hl1 : (vecLen m' (hD top)).toNat = 1 := by rw [hl]; rfl
    have hF' := (Fr.callH hlim hF hf (fun b hb => by
      unfold SretVecOut InRange at hb; rw [r10] at hb; simp only [Layouts.Vec.byteSize] at hb
      exact .inl ⟨by omega, by omega⟩) hc' hst).1
    have hn' := hF.get.2.1
    refine ⟨⟨hF', ⟨hV, by rw [hl1]; simpa using hFs⟩, fun x hx => ?_⟩, by omega⟩
    rcases hx with ⟨g1, g2⟩ | ⟨i, hi, g1, g2⟩
    · rcases hfr with h0 | ⟨f1, -⟩
      · simp at h0
      · omega
    · rw [hl1] at hi
      rcases hFT i (by simpa using hi) with h0 | ⟨f1, -⟩
      · omega
      · omega

/-- At `drop(a, 1)`: `DgPre`, `NEXT` at most `NEXT Mj + 186`. -/
@[irreducible] def DgPreB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  DgPre env top ret regs m Mj r M ∧ (env.next M).toNat ≤ (env.next Mj).toNat + 186

/-- After the drop: the same. -/
@[irreducible] def DgPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  DgPost env top ret regs m Mj r M r' X ∧ (env.next X).toNat ≤ (env.next Mj).toNat + 186

/-- **The drop's contract at the inner loop's call**, keeping `NEXT`. -/
theorem dg_sealedB {p : Lprog (Op Reg) Reg} {j needD : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (hdr : DropNB env p j needD)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needD (DgPreB env top ret regs m Mj) (DgPostB env top ret regs m Mj) := by
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  unfold DropNB at hdr
  refine Isa.TContract.mono hdr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  have hcp := hpre.1.2.2.2.2.1
  unfold DgPreB at hcp
  obtain ⟨hcp, hn⟩ := hcp
  unfold DgPre at hcp
  obtain ⟨r2, hF, hV, hfo⟩ := hcp
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  unfold DgPostB DgPost
  rw [← hpre.1.1.2, r2] at hf
  obtain ⟨hF', rd⟩ := Fr.callH hlim hF hf (fun _ h => h.elim) hc' hst
  have hlay := env.layout
  have hnx := (Fr.mem hF).1.2.1
  have hk : ∀ x : Word, x.toNat < (env.next M').toNat → m'.getMem x = M'.getMem x := fun x hx =>
    hf.2.2 x fun hw => by
      rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
      · omega
      · omega
      · subst h1; omega
      · exact h1
  have hlt := FormReprT.vecT_lt hV.1
  obtain ⟨hV', hsub⟩ := ExtendTrustedT.VecFormT.keep' hV hf.1 (fun b h1 h2 => rd b (by omega) id)
    fun x hx => hk x (ExtendTrustedT.VecFormT.foot_lt hV hx)
  exact ⟨⟨hF', hV', fun x hx => hfo x (hsub x hx)⟩, by have := hP'.2; omega⟩

/-- `DgPreB` after the three stores of labels 290 to 292. -/
theorem drpre_ofB {ret top : Word} {regs r : Reg → Word} {m Mj X : MachineState} {v1 v2 v3 : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (r2 : r .x2 = top + 18446744073709551072#64) (hF : Fr env ret top regs m Mj X) (hV : VecFormT env X (hD top))
    (hfo : ∀ x, InFoot X (hD top) x → (env.next Mj).toNat ≤ x.toNat)
    (hn : (env.next X).toNat ≤ (env.next Mj).toNat + 186) :
    DgPreB env top ret regs m Mj r (((X.setMem (top + 18446744073709551312#64) v1).setMem
      (top + 18446744073709551320#64) v2).setMem (top + 18446744073709551328#64) v3) := by
  unfold DgPreB
  exact ⟨drpre_of hlim htop r2 hF hV hfo, by nxf; exact hn⟩


/-- **The heap's state across an iteration**: `NEXT` at most `186` higher, the three headers kept (below `sp + 0xa0`
    by `Fr`, `count`'s by the calls, all by the stores into the heap). -/
theorem xs_iterB {ret top : Word} {regs : Reg → Word} {m M m5 X : MachineState} {N cP cQ cC lP lQ lC : Nat}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h : XS env top N cP cQ cC lP lQ lC M)
    (hF : Fr env ret top regs m M m5) (k0 : m5.getMem (hC top) = M.getMem (hC top))
    (k16 : m5.getMem (hC top + 16#64) = M.getMem (hC top + 16#64))
    (rd : ∀ x : Word, env.stackLimit.toNat ≤ x.toNat → X.getMem x = m5.getMem x)
    (hn : env.next X = env.next m5) (hN : (env.next m5).toNat ≤ (env.next M).toNat + 186) :
    XS env top (N + 186) cP cQ cC lP lQ lC X := by
  have lo := fun (c : Word) (h1 : 18446744073709551072 ≤ c.toNat) (h2 : c.toNat < 18446744073709551232) =>
    hF.lo hlim h1 h2
  have st : ∀ c : Word, 18446744073709551072 ≤ c.toNat → X.getMem (top + c) = m5.getMem (top + c) := fun c hc =>
    rd _ (by have := c.isLt; rw [BitVec.toNat_add]; omega)
  have g : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551216 →
      X.getMem (top + c) = M.getMem (top + c) ∧ X.getMem (top + c + 16#64) = M.getMem (top + c + 16#64) :=
    fun c h1 h2 => by
      refine ⟨(st c h1).trans (lo c h1 (by omega)), ?_⟩
      rw [BitVec.add_assoc]
      exact (st _ (by simp; omega)).trans (lo _ (by simp; omega) (by simp; omega))
  unfold XS at h ⊢
  simp only [vecCap_eq, vecLen_eq] at h ⊢
  have c0 : X.getMem (hC top) = M.getMem (hC top) := (st _ (by decide)).trans k0
  have c16 : X.getMem (hC top + 16#64) = M.getMem (hC top + 16#64) := by
    have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
    have := top.isLt
    rw [← k16]; exact rd _ (by rw [toNat_add_ofNat (by omega), qC]; omega)
  rw [hn, (g (18446744073709551160#64) (by decide) (by decide)).1,
    (g (18446744073709551184#64) (by decide) (by decide)).1, c0,
    (g (18446744073709551160#64) (by decide) (by decide)).2,
    (g (18446744073709551184#64) (by decide) (by decide)).2, c16]
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, h2⟩

/-- No columns left after the decrement. -/
theorem dec1_eqB {n j : Nat} (hj : j < n) (hn : n < 2 ^ 60)
    (h : BitVec.ofNat 64 (n - j) + 18446744073709551615#64 = 0#64) : j + 1 = n := by
  rw [dec1 hj] at h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
  simp at h'
  omega

/-- The heap's prefix after column `j`. -/
theorem nstepB (a b j : Nat) : a + (b + j * cntCol) + 186 = a + (b + (j + 1) * cntCol) := by
  rw [cntCol_eqB, Nat.succ_mul]; omega

/-- The room for an iteration at its start. -/
theorem roomB {n N1 k j H : Nat} (hn : n ≤ N1 + (pC k + j * cntCol)) (hj : j < countN.getD k 0) (hk : k < 6)
    (hroom : N1 + outerB 6 ≤ H) : n + 186 ≤ H := by
  have h2 := col_le hj
  have h3 := outerB_mono (show k + 1 ≤ 6 by omega)
  rw [cntCol_eqB] at h2 hn
  generalize outerB (k + 1) = a at h2 h3
  generalize outerB 6 = b at h3 hroom
  generalize pC k = c at h2 hn
  omega

/-- The last column closes table `k`'s pass. -/
theorem lastB {a k j : Nat} (h : j + 1 = countN.getD k 0) : a + (pC k + (j + 1) * cntCol) = a + outerB (k + 1) := by
  rw [h, pC_add]

/-- `count`'s blocks after table `k`'s last column. -/
theorem ncB {L0 k j : Nat} (hL : L0 ≤ pre countN k) (h : j + 1 = countN.getD k 0) :
    L0 + j + 1 ≤ pre countN (k + 1) := by
  rw [pre_succ]
  generalize pre countN k = a at hL
  generalize countN.getD k 0 = b at h
  omega

theorem pre_monoB (k : Nat) : pre countN k ≤ pre countN (k + 1) := by
  rw [pre_succ]; exact Nat.le_add_right _ _

set_option rv_sym.heap true in
/-- **One iteration of the inner loop with no abort** (pc 544): `alloc(24)`, `col` into it, its clone into
    `sp + 0xd8`, the drop, the six stores into `count`'s next slot; back to the head (pc 544) or to label 208
    (pc 416). -/
theorem in_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needL needD needP : Nat} (hnA : 544 + needA ≤ need) (hnC : 544 + needC ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hcol : HoldsT env p L.col.idx needC (ColB.ColPreB env)
      (fun regs m r' m' => (Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m
        r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out)
    (hcl : ExtendTrustedB.CloneFormsW env p L.clone.idx needL)
    (hdr : DropNB env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N1 k n j : Nat} (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat)
    (hnext : ∀ R M, IIB env top ret regs m N1 k n (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩)
    (h416 : ∀ R M, P208B env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IIB env top ret regs m N1 k n j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, cols, L0, r2, r27, r21, r9, r20, r22, hk, hnm, hS, hL0, hcapC, hj, r18, r8, r24,
    r23, hcols, hTM, hnk, hXS⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hS.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hS.2.2.2.1.2.1; omega
  have hTw := hS.2.2.2.2.1.2.1
  have hTa := hS.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have hng : 0x10000000 ≤ (env.next M).toNat := hWM.next_ge
  have hR : (env.next M).toNat + 186 ≤ env.heapEnd.toNat := roomB hXS.1 (by rw [← hnk]; exact hj) hk6 hroom
  have w72 : inWindow (R .x22 + 72#64) 8 = true ∧ (R .x22 + 72#64).toNat % 8 = 0 := by
    rw [r22]
    exact hTw.dword_add (k := 72) hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have wc : inWindow (R .x23) 8 = true ∧ (R .x23).toNat % 8 = 0 := by rw [r23]; exact hcols j hj
  have hFr := Fr.init hM
  have vC := hS.2.2.2.2.2.2.2.1
  obtain ⟨g1, g2, g3⟩ := vC.buf.resolve_left (by omega)
  unfold ExtendTrustedT.bufHi at g2
  have hcap63 : (vecCap M (hC top)).toNat * 48 < 2 ^ 63 := vC.1.2.1.2.2.2
  have hbig := env.heapEnd.isLt
  have hx8 : (R .x8).toNat = (vecPtr M (hC top)).toNat + 48 * (L0 + j) := by
    rw [r8]; exact toNat_add_ofNat (by omega)
  have hBw : InWin env (vecPtr M (hC top)) (48 * (vecCap M (hC top)).toNat) := .inl ⟨g1, by omega⟩
  have ws : ∀ c, c % 8 = 0 → c + 8 ≤ 48 → inWindow (R .x8 + BitVec.ofNat 64 c) 8 = true ∧
      (R .x8 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c h1 h2 =>
    hBw.dword_add hWM g3 hx8 (by omega) (by omega)
  have w0 : inWindow (R .x8) 8 = true ∧ (R .x8).toNat % 8 = 0 := hBw.dword hWM g3 hx8 (by omega) (by omega)
  have w8 := ws 8 (by decide) (by decide)
  have w16 := ws 16 (by decide) (by decide)
  have w24 := ws 24 (by decide) (by decide)
  have w32 := ws 32 (by decide) (by decide)
  have w40 := ws 40 (by decide) (by decide)
  have hS8 : (R .x8).toNat + 48 ≤ (env.next M).toNat := by
    have : (L0 + j + 1) * 48 ≤ (vecCap M (hC top)).toNat * 48 := Nat.mul_le_mul_right 48 (by omega)
    omega
  clear ws
  replace hS := fun _ : True => hS
  replace hFr := fun _ : True => hFr
  replace hcols := fun _ : True => hcols
  replace hx8 := fun _ : True => hx8
  replace hXS := fun _ : True => hXS
  replace hTM := fun _ : True => hTM
  clear vC hBw
  rv_introT r2
  rv_symT hp stop [544, 416] with [hL, hnA, hnC, hnL, hnD, hnP] using [al_sealedB (ret := ret) (regs := regs)
    (m := m) (Mj := M) halloc hlim hR, co_sealedB (ret := ret) (regs := regs) (m := m) (Mj := M) hcol hlim hng hR,
    cl_sealedB (ret := ret) (regs := regs) (m := m) (Mj := M) hcl hlim htl h16 hng hR,
    dg_sealedB (ret := ret) (regs := regs) (m := m) (Mj := M) hdr hlim htl, hpanic]
  · exact wc.1
  · unfold AlPreB AlPre
    exact ⟨⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], hFr trivial⟩, Nat.le_refl _⟩
  · intro _ _ _ _ _ _
    exfalso
    unfold AlPostB AlPost at hret1_16
    have h0 : (r1 .x10).toNat = 0 := by rw [hc]; rfl
    have := hret1_16.1.2.1
    omega
  · unfold AlPostB AlPost at hret1_16
    obtain ⟨⟨f1, f2, f3, f4⟩, fn⟩ := hret1_16
    unfold CoPreB CoPre
    rw [up1, Tactic.rf_get_x2, up1, Tactic.rf_get_x10]
    exact ⟨⟨rfl, f1, f2, f3, f4⟩, fn⟩
  · unfold CoPostB CoPost at hret3_16
    rw [up1, Tactic.rf_get_x10] at hret3_16
    obtain ⟨⟨f1, f2, f3, f4, f5⟩, fn, fe⟩ := hret3_16
    unfold ClPreB ClPre
    refine ⟨⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x12], f1, ?_,
      ?_, ?_, ?_⟩, fn, ?_⟩ <;> rw [up1, Tactic.rf_get_x11] <;> assumption
  · exact w72.1
  · unfold ClPostB ClPost at hret4_16
    obtain ⟨⟨f1, f2, f3⟩, fn⟩ := hret4_16
    exact drpre_ofB hlim htl (by rw [up1, Tactic.rf_get_x2]) f1 f2 f3 fn
  · exact w32.1
  · exact w40.1
  · exact w0.1
  · exact w8.1
  · exact w16.1
  · exact w24.1
  all_goals
    unfold DgPostB DgPost at hret5_16
    obtain ⟨⟨d1, d2, d3⟩, dn⟩ := hret5_16
    have hS5 := SFc.fr hlim (hS trivial) d1
    obtain ⟨hSf, k0, k8, k16⟩ := hS5
    have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
    have kd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → m5.getMem (top + c) = _ := fun c hc =>
      keep5_1 (top + c) (Tactic.le_of_toNat (by have := c.isLt; rw [hsp, BitVec.toNat_add]; omega))
    have e0 : m5.getMem (hD top) = m4.getMem (top + 18446744073709551288#64) := by
      rw [kd _ (by decide)]; rdf
    have e8 : m5.getMem (hD top + 8#64) = m4.getMem (top + 18446744073709551296#64) := by
      rw [show hD top + 8#64 = top + 18446744073709551296#64 by rw [BitVec.add_assoc]; rfl, kd _ (by decide)]; rdf
    have e16 : m5.getMem (hD top + 16#64) = m4.getMem (top + 18446744073709551304#64) := by
      rw [show hD top + 16#64 = top + 18446744073709551304#64 by rw [BitVec.add_assoc]; rfl, kd _ (by decide)]; rdf
    rw [← e0, ← e8, ← e16]
    have cC : vecCap m5 (hC top) = vecCap M (hC top) := by rw [vecCap_eq, vecCap_eq, k0]
    have pC : vecPtr m5 (hC top) = vecPtr M (hC top) := by rw [vecPtr_eq, vecPtr_eq, k8]
    have lC : vecLen m5 (hC top) = vecLen M (hC top) := by rw [vecLen_eq, vecLen_eq, k16]
    have hb2 : ∀ {o : Word} {c : Word}, o = top + c → 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551216 →
        ((vecCap M o).toNat = 0 ∨ ExtendTrustedT.bufHi M o ≤ (env.next M).toNat) →
        ((vecCap m5 o).toNat = 0 ∨ ExtendTrustedT.bufHi m5 o ≤ (env.next M).toNat) := fun {o c} ho h1 h2 hb => by
      have e1 : vecCap m5 o = vecCap M o := by rw [vecCap_eq, vecCap_eq, ho]; exact d1.lo hlim h1 (by omega)
      have e2 : vecPtr m5 o = vecPtr M o := by
        rw [vecPtr_eq, vecPtr_eq, ho, BitVec.add_assoc]; exact d1.lo hlim (by simp; omega) (by simp; omega)
      unfold ExtendTrustedT.bufHi at *; rw [e1, e2]; exact hb
    have vP := (hS trivial).2.2.2.2.2.1
    have vQ := (hS trivial).2.2.2.2.2.2.1
    have bP := hb2 (c := 18446744073709551160#64) rfl (by decide) (by decide)
      (by rcases vP.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h])
    have bQ := hb2 (c := 18446744073709551184#64) rfl (by decide) (by decide)
      (by rcases vQ.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h])
    obtain ⟨hS6, c0, c8, rd5, eS⟩ := inner_st (nC := L0 + j) (Nf := (env.next M).toNat)
      (S := R .x8) (v1 := MachineState.getMem m3 (top + 18446744073709551400#64))
      (v2 := MachineState.getMem m4 (R .x22 + 72#64)) (v3 := MachineState.getMem m3 (top + 18446744073709551488#64))
      hlim htl hSf hnm (by rw [cC]; omega) (by rw [pC, r8]) d2 d3 bP bQ
      (by unfold ExtendTrustedT.bufHi; rw [cC, pC]; omega)
    have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
    have hsl : (env.stackLimit).toNat ≤ top.toNat - 544 := by omega
    have hlay := env.layout
    have hx8' := hx8 trivial
    have hX5 := fun (x : Word) (hx : env.stackLimit.toNat ≤ x.toNat) => rd5 x (.inr (by omega))
    have hnX := rd5 env.nextAddr (.inr (by omega))
    have hXS6 := xs_iterB hlim (hXS trivial) d1 k0 k16 hX5 hnX dn
    rw [nstepB] at hXS6
    have hLC : L0 ≤ pre countN k := hL0 ▸ (hXS trivial).2.2.2.2.2.2
    have l5 : (vecLen (((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64)))) (hC top)).toNat = L0 := by
      rw [vecLen_eq, rd5 _ (.inr (by rw [toNat_add_ofNat (by omega), qC]; omega)), ← vecLen_eq, lC, hL0]
    have c5 : vecCap (((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64)))) (hC top) = vecCap M (hC top) := by
      rw [vecCap_eq, c0, ← vecCap_eq, cC]
    have p5 : vecPtr (((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64)))) (hC top) = vecPtr M (hC top) := by
      rw [vecPtr_eq, c8, ← vecPtr_eq, pC]
    have hn60 : n < 2 ^ 60 := by omega
  · have hj1 : j + 1 < n := by
      have h := ‹¬R .x24 + 18446744073709551615#64 = 0#64›
      rw [r24] at h
      exact dec1_ne hj h
    refine hnext _ _ ⟨MT, B, hcx, hq, hl, cols, L0, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, r22], hk, hnm, by rw [← Nat.add_assoc]; exact hS6, l5, by rw [c5]; exact hcapC,
      hj1, ?_, ?_, ?_, ?_, hcols trivial, hTM trivial, hnk, hXS6⟩
    · rw [Tactic.rf_get_x18, r18, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    · rw [Tactic.rf_get_x8, p5, r8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
    · rw [Tactic.rf_get_x24, r24, dec1 hj]
    · rw [Tactic.rf_get_x23, r23, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · have hj1 : j + 1 = countN.getD k 0 := by
      have h := hc
      rw [r24] at h
      rw [← hnk]; exact dec1_eqB hj hn60 h
    rw [lastB hj1] at hXS6
    refine h416 _ _ ⟨MT, B, hcx, hq, hl, L0 + j + 1, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20], hk, hnm,
      by rw [Tactic.rf_get_x18, r18, BitVec.ofNat_add_ofNat], by rw [l5]; omega, by rw [c5]; omega, hS6, hTM trivial,
      ncB hLC hj1, hXS6.mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (pre_monoB k)⟩

/-- **The inner loop with no abort** (pc 544) by `Total.loop` on the columns left, to label 208 (pc 416). -/
theorem in_loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needL needD needP : Nat} (hnA : 544 + needA ≤ need) (hnC : 544 + needC ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hcol : HoldsT env p L.col.idx needC (ColB.ColPreB env)
      (fun regs m r' m' => (Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m
        r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out)
    (hcl : ExtendTrustedB.CloneFormsW env p L.clone.idx needL)
    (hdr : DropNB env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N1 k n : Nat} (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat)
    (h416 : ∀ R M, P208B env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IIB env top ret regs m N1 k n j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩ := by
  intro j
  induction h : n - j generalizing j with
  | zero =>
    intro R M hI
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hI
    omega
  | succ d ih =>
    intro R M hI
    have hj : j < n := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hI; exact hj
    exact in_okB hp hL hnA hnC hnL hnD hnP halloc hcol hcl hdr hpanic hneed hW h16 hroom
      (fun R M h' => ih (j + 1) (by omega) R M h') h416 R M hI

end Rv64mc.Proof.Layout.BuildLayoutB
