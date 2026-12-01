/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterW

  The four calls of `build_layout`'s inner loop (labels 275, 281, 288, 296), each sealed at its call with `Fr` since
  the iteration's start `Mj` (`Fr.callH`: `Fr` across a callee writing frame words from `sp + 0xa0` up or heap words
  allocated since `Mj`): `alloc(24)` (`al_sealed`), `col` into that block (`co_sealed`, `ColAlT`'s contract: a
  `FormT`), its clone into `sp + 0xd8` (`cl_sealed`, `CloneFormsFreshT`'s contract: a `Vec<Form>` whose footprint
  was allocated since `Mj`), the block's drop (`dg_sealed`, writing nothing).

  ## Main definitions

  * `AlPre`, `AlPost`, `CoPre`, `CoPost`, `hD`, `ClPre`, `ClPost`, `DgPre`, `DgPost`

  ## Main results

  * `Fr.callH`, `al_sealed`, `co_sealed`, `cl_sealed`, `dg_sealed`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterC
import Rv64mc.Proof.Layout.BuildLayoutT.Fr
import Rv64mc.Proof.Layout.ColAlT
import Rv64mc.Proof.Layout.CloneFormsFreshT
import Rv64mc.Proof.Runtime.DropT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`Fr` across a callee** from `sp` writing frame words from `sp + 0xa0` to the saved words, or heap words
    allocated since `M0`. -/
theorem Fr.callH {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState} {out : Word → Prop}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h : Fr env ret top regs m M0 M)
    (hf : env.Frame (top + 18446744073709551072#64) out M X)
    (hout : ∀ a, out a → (top.toNat - 384 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next M0).toNat ≤ a.toNat ∧ a.toNat < (env.next M).toNat))
    (hc : X.code = M.code) (hst : env.Static X) :
    Fr env ret top regs m M0 X ∧ ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a := by
  unfold Fr at h ⊢
  obtain ⟨hM, h1, h2, hk0, hl⟩ := h
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hf.getMem_above (by omega) (by omega) h2
  have hM' : Mem env ret top regs m X := by
    refine hM.call (K := 104) Runtime.SavedT.slots_le (by omega) (by omega) hf hc hst (fun a ho => ?_)
      fun a h1 h2 => rd a (by omega) fun ho => by rcases hout a ho with h | h <;> omega
    rcases hout a ho with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl ⟨by omega, by have := hf.1; omega⟩)
  have hkb : Kb (env.next M0).toNat M X := Kb.frame hf (by omega) hnx fun a ha => by
    rcases hout a ha with h | h <;> omega
  refine ⟨⟨hM', h1, by have := hf.1; omega, hk0.trans hkb (Nat.le_refl _), fun a ha1 ha2 => ?_⟩, rd⟩
  rw [rd a ha1 fun ho => by rcases hout a ho with h | h <;> omega]; exact hl a ha1 ha2

/-! ## The calls of the inner loop, sealed -/

/-- At `alloc(24)`: the stack pointer, the size, `Fr` since the iteration's start `Mj`. -/
@[irreducible] def AlPre (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = 24#64 ∧ Fr env ret top regs m Mj M

/-- After `alloc(24)`: `Fr`, the block fresh since `Mj`, aligned, ending at `NEXT`. -/
@[irreducible] def AlPost (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (_r : Reg → Word)
    (_M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  Fr env ret top regs m Mj X ∧ (env.next Mj).toNat ≤ (r' .x10).toNat ∧ (r' .x10).toNat % 8 = 0 ∧
    (r' .x10).toNat + 24 = (env.next X).toNat

/-- **`alloc`'s contract at the inner loop's call.** -/
theorem al_sealed {p : Lprog (Op Reg) Reg} {j needA : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (halloc : HoldsT env p j needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) :
    HoldsT env p j needA (AlPre env top ret regs m Mj) (AlPost env top ret regs m Mj) (Stop := AbortStop) := by
  refine Isa.TContract.mono halloc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold AlPre at hcp
    unfold AllocPre; rw [hcp.2.1]; decide
  · have hcp := hpre.1.2.2.2.2.1
    unfold AlPre at hcp
    obtain ⟨r2, r10, hF⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold AlPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨hP1, hP2, hP3⟩ := hP'
    rw [r10] at hP3
    have := hF.get.2.1
    exact ⟨(Fr.callH hlim hF hf (fun _ h => h.elim) hc' hst).1, by omega, hP2, hP3⟩

/-- At `col(a, ..)`: the block `a` of 24 bytes fresh since `Mj`, ending at `NEXT`, `Fr`. -/
@[irreducible] def CoPre (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ Fr env ret top regs m Mj M ∧
    (env.next Mj).toNat ≤ (r .x10).toNat ∧ (r .x10).toNat % 8 = 0 ∧ (r .x10).toNat + 24 = (env.next M).toNat

/-- After `col`: `Fr`, a `Form` at `a`. -/
@[irreducible] def CoPost (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (X : MachineState) : Prop :=
  Fr env ret top regs m Mj X ∧ FormT env X (r .x10) ∧ (env.next Mj).toNat ≤ (r .x10).toNat ∧
    (r .x10).toNat % 8 = 0 ∧ (r .x10).toNat + 24 ≤ (env.next X).toNat

/-- **`col`'s second contract at the inner loop's call.** -/
theorem co_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (hcol : ColAlT.colSpecT env p j needC)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hnm : 0x10000000 ≤ (env.next Mj).toNat) :
    HoldsT env p j needC (CoPre env top ret regs m Mj) (CoPost env top ret regs m Mj) Spec.Layout.Term.Out
      AbortStop := by
  refine Isa.TContract.mono hcol (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CoPre at hcp
    obtain ⟨-, -, h1, h2, h3⟩ := hcp
    unfold Spec.Layout.Constant.ColPre Spec.Layout.Constant.SretPre ConstantT.SretWin Env.Owned
    simp only [Layouts.Form.byteSize]
    exact ⟨⟨.inl (by omega), by have := hW'.heapEnd_le; omega⟩, .inl ⟨by omega, by have := hW'.heapEnd_le; omega⟩,
      h2⟩
  · have hcp := hpre.1.2.2.2.2.1
    have hW' := hpre.2
    unfold CoPre at hcp
    obtain ⟨r2, hF, h1, h2, h3⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold CoPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨hP1, hP2⟩ := hP'
    unfold Spec.Layout.Constant.Post at hP1
    have hE := hW'.heapEnd_le
    have hnx := hf.2.1
    have hF' := (Fr.callH hlim hF hf (fun b hb => by
      unfold Spec.Layout.Term.Out InRange at hb; simp only [Layouts.Form.byteSize] at hb
      exact .inr ⟨by omega, by omega⟩) hc' hst).1
    exact ⟨hF', TermAlT.formT_of hP1 hP2 (by have := hF.get.2.1; omega) (Nat.le_refl _) hnx hE
      (.inl ⟨by omega, by have := hf.1; omega⟩) h2, h1, h2, by have := hf.1; omega⟩

/-- The clone's slot `sp + 0xd8`. -/
abbrev hD (top : Word) : Word := top + 18446744073709551288#64

/-- At `clone(sp + 0xd8, a, 1)`: a `Form` at `a`, fresh since `Mj`, `Fr`. -/
@[irreducible] def ClPre (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = hD top ∧ r .x12 = 1#64 ∧
    Fr env ret top regs m Mj M ∧ FormT env M (r .x11) ∧ (env.next Mj).toNat ≤ (r .x11).toNat ∧
    (r .x11).toNat % 8 = 0 ∧ (r .x11).toNat + 24 ≤ (env.next M).toNat

/-- After the clone: `Fr`, a `Vec<Form>` at `sp + 0xd8` whose footprint was allocated since `Mj`. -/
@[irreducible] def ClPost (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (X : MachineState) : Prop :=
  Fr env ret top regs m Mj X ∧ VecFormT env X (hD top) ∧ ∀ x, InFoot X (hD top) x → (env.next Mj).toNat ≤ x.toNat

/-- **`<Vec<Form> as Clone>::clone`'s second contract at the inner loop's call.** -/
theorem cl_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (hcl : CloneFormsFreshT.SpecT env p j needC)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hnm : 0x10000000 ≤ (env.next Mj).toNat) :
    HoldsT env p j needC (ClPre env top ret regs m Mj) (ClPost env top ret regs m Mj) SretVecOut AbortStop := by
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine Isa.TContract.mono hcl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ClPre at hcp
    obtain ⟨r2, r10, r12, -, hFo, h1, h2, h3⟩ := hcp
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
    unfold ClPre at hcp
    obtain ⟨r2, r10, r12, hF, -, h1, h2, h3⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold ClPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨⟨⟨hV, hl, hfr⟩, hFs⟩, hFT, -⟩ := hP'
    rw [r10] at hV hl hfr hFs hFT
    rw [r12] at hl hfr hFs hFT
    have hl1 : (vecLen m' (hD top)).toNat = 1 := by rw [hl]; rfl
    have hF' := (Fr.callH hlim hF hf (fun b hb => by
      unfold SretVecOut InRange at hb; rw [r10] at hb; simp only [Layouts.Vec.byteSize] at hb
      exact .inl ⟨by omega, by omega⟩) hc' hst).1
    have hn := hF.get.2.1
    refine ⟨hF', ⟨hV, by rw [hl1]; simpa using hFs⟩, fun x hx => ?_⟩
    rcases hx with ⟨g1, g2⟩ | ⟨i, hi, g1, g2⟩
    · rcases hfr with h0 | ⟨f1, -⟩
      · simp at h0
      · omega
    · rw [hl1] at hi
      rcases hFT i (by simpa using hi) with h0 | ⟨f1, -⟩
      · omega
      · omega

/-- At `drop(a, 1)`: the clone at `sp + 0xd8`, its footprint allocated since `Mj`, `Fr`. -/
@[irreducible] def DgPre (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ Fr env ret top regs m Mj M ∧ VecFormT env M (hD top) ∧
    ∀ x, InFoot M (hD top) x → (env.next Mj).toNat ≤ x.toNat

/-- After the drop: the same. -/
@[irreducible] def DgPost (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState)
    (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (X : MachineState) : Prop :=
  Fr env ret top regs m Mj X ∧ VecFormT env X (hD top) ∧ ∀ x, InFoot X (hD top) x → (env.next Mj).toNat ≤ x.toNat

/-- **The drop's contract at the inner loop's call.** -/
theorem dg_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (hdr : Runtime.DropT.DropSpecT env p j needD)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needD (DgPre env top ret regs m Mj) (DgPost env top ret regs m Mj) := by
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  refine Isa.TContract.mono hdr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  have hcp := hpre.1.2.2.2.2.1
  unfold DgPre at hcp
  obtain ⟨r2, hF, hV, hfo⟩ := hcp
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  unfold DgPost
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
  exact ⟨hF', hV', fun x hx => hfo x (hsub x hx)⟩

end Rv64mc.Proof.Layout.BuildLayoutT
