/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBW

  The four calls of `build_layout`'s inner loop with the values, each sealed at its call as `BuildLayoutT.OuterW`'s
  with more: `alloc(24)` and `col` keep the frame's height and row words since the iteration's start `Mj`
  (`SlotsEq`); `col`'s result holds `Model.colRust l 0` (`ColAlT`'s postcondition) for the column `l` in `a1`; the
  clone at `sp + 0xd8` holds `[f]` (`CloneFormsF`'s contract, the source `f` the `col` result), in a region allocated
  since `Mj`, kept by the three stores before the drop (`drpre_ofF`) and by the drop.

  ## Main definitions

  * `SlotsEq`, `AlPreF`, `AlPostF`, `CoPreF`, `CoPostF`, `ClPreF`, `ClPostF`, `ClV`, `DgPreF`, `DgPostF`

  ## Main results

  * `al_sealedF`, `co_sealedF`, `cl_sealedF`, `dg_sealedF`, `drpre_ofF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterBV
import Rv64mc.Proof.Layout.CloneFormsFTotal

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (Fr hD AlPre AlPost CoPre CoPost ClPre ClPost DgPre DgPost)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn coordsIn_move)
open Rv64mc.Spec.Layout (FormIn ElemsAt)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-- **The frame's height and row words as at `Mj`.** -/
def SlotsEq (top : Word) (Mj M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551488#64) = Mj.getMem (top + 18446744073709551488#64) ∧
    M.getMem (top + 18446744073709551400#64) = Mj.getMem (top + 18446744073709551400#64)

/-- `SlotsEq` across a callee keeping every frame word outside its `out`, which misses the two words. -/
theorem SlotsEq.call {top : Word} {Mj M X : MachineState} {out : Word → Prop} (h : SlotsEq top Mj M)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a)
    (h1 : ¬ out (top + 18446744073709551488#64)) (h2 : ¬ out (top + 18446744073709551400#64)) :
    SlotsEq top Mj X := by
  have q1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
  exact ⟨(rd _ (by omega) h1).trans h.1, (rd _ (by omega) h2).trans h.2⟩

/-- At `alloc(24)`: `AlPre` and the two words. -/
@[irreducible] def AlPreF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  AlPre env top ret regs m Mj r M ∧ SlotsEq top Mj M

/-- After `alloc(24)`: `AlPost` and the two words. -/
@[irreducible] def AlPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  AlPost env top ret regs m Mj r M r' X ∧ SlotsEq top Mj X

theorem al_sealedF {p : Lprog (Op Reg) Reg} {j needA : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} (halloc : HoldsT env p j needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) :
    HoldsT env p j needA (AlPreF env top ret regs m Mj) (AlPostF env top ret regs m Mj) (Stop := AbortStop) := by
  refine Isa.TContract.mono halloc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold AlPreF AlPre at hcp
    unfold AllocPre; rw [hcp.1.2.1]; decide
  · have hcp := hpre.1.2.2.2.2.1
    unfold AlPreF at hcp
    obtain ⟨hA, hsl⟩ := hcp
    have hA' := hA
    unfold AlPre at hA'
    obtain ⟨r2, r10, hF⟩ := hA'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold AlPostF AlPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨hP1, hP2, hP3⟩ := hP'
    rw [r10] at hP3
    have := hF.get.2.1
    obtain ⟨hF', rd⟩ := BuildLayoutT.Fr.callH hlim hF hf (fun _ h => h.elim) hc' hst
    exact ⟨⟨hF', by omega, hP2, hP3⟩, hsl.call hlim rd id id⟩

/-- At `col(a, l, 0)`: `CoPre`, the two words, the column `l` and `0` in `a1`, `a2`. -/
@[irreducible] def CoPreF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (l : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  CoPre env top ret regs m Mj r M ∧ SlotsEq top Mj M ∧ r .x11 = BitVec.ofNat 64 l ∧ r .x12 = 0#64

/-- After `col`: `CoPost`, the two words, `Model.colRust l 0` at `a` in `[NEXT at the call, NEXT)`. -/
@[irreducible] def CoPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (l : Nat)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  CoPost env top ret regs m Mj r M r' X ∧ SlotsEq top Mj X ∧
    FormIn (env.next M) (env.next X) X (r .x10) (colRust l 0)

theorem co_sealedF {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} {l : Nat} (hcol : ColAlT.colSpecT env p j needC)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hnm : 0x10000000 ≤ (env.next Mj).toNat) (hl : l < 2 ^ 64) :
    HoldsT env p j needC (CoPreF env top ret regs m Mj l) (CoPostF env top ret regs m Mj l) Spec.Layout.Term.Out
      AbortStop := by
  refine Isa.TContract.mono hcol (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CoPreF CoPre at hcp
    obtain ⟨⟨-, -, h1, h2, h3⟩, -⟩ := hcp
    unfold Spec.Layout.Constant.ColPre Spec.Layout.Constant.SretPre ConstantT.SretWin Env.Owned
    simp only [Layouts.Form.byteSize]
    exact ⟨⟨.inl (by omega), by have := hW'.heapEnd_le; omega⟩, .inl ⟨by omega, by have := hW'.heapEnd_le; omega⟩,
      h2⟩
  · have hcp := hpre.1.2.2.2.2.1
    have hW' := hpre.2
    unfold CoPreF at hcp
    obtain ⟨hC, hsl, r11, r12⟩ := hcp
    have hC' := hC
    unfold CoPre at hC'
    obtain ⟨r2, hF, h1, h2, h3⟩ := hC'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold CoPostF CoPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨hP1, hP2⟩ := hP'
    unfold Spec.Layout.Constant.Post at hP1
    have hE := hW'.heapEnd_le
    have hnx := hf.2.1
    have hlay := env.layout
    obtain ⟨hF', rd⟩ := BuildLayoutT.Fr.callH hlim hF hf (fun b hb => by
      unfold Spec.Layout.Term.Out InRange at hb; simp only [Layouts.Form.byteSize] at hb
      exact .inr ⟨by omega, by omega⟩) hc' hst
    have hno : ∀ c : Word, 18446744073709551072 ≤ c.toNat → ¬ Spec.Layout.Term.Out r M' (top + c) := fun c hc hb => by
      unfold Spec.Layout.Term.Out InRange at hb; simp only [Layouts.Form.byteSize] at hb
      have := c.isLt
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
      have := hf.1
      omega
    have e11 : (r .x11).toNat = l := by rw [r11, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl
    have e12 : (r .x12).toNat = 0 := by rw [r12]; rfl
    rw [e11, e12] at hP1
    exact ⟨⟨hF', TermAlT.formT_of hP1 hP2 (by have := hF.get.2.1; omega) (Nat.le_refl _) hnx hE
      (.inl ⟨by omega, by have := hf.1; omega⟩) h2, h1, h2, by have := hf.1; omega⟩,
      hsl.call hlim rd (hno _ (by decide)) (hno _ (by decide)), hP1⟩

/-- At `clone(sp + 0xd8, a, 1)`: `ClPre`, the source holding `[f]`. -/
@[irreducible] def ClPreF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (f : Form)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ClPre env top ret regs m Mj r M ∧ CloneFormsF.SrcEx env [f] r M ∧ SlotsEq top Mj M

/-- **The clone at `sp + 0xd8` holds `[f]`**, in a region allocated since `Mj`, below `NEXT`. -/
def ClV (env : Env) (top : Word) (Mj : MachineState) (f : Form) (X : MachineState) : Prop :=
  ∃ lo hi : Word, (env.next Mj).toNat ≤ lo.toNat ∧ hi.toNat ≤ (env.next X).toNat ∧ CoordsIn lo hi X (hD top) [f]

/-- After the clone: `ClPost`, `ClV` and the two words. -/
@[irreducible] def ClPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (f : Form)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  ClPost env top ret regs m Mj r M r' X ∧ ClV env top Mj f X ∧ SlotsEq top Mj X

theorem cl_sealedF {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} {f : Form} (hcl : CloneFormsF.SpecF env p j needC)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hnm : 0x10000000 ≤ (env.next Mj).toNat) :
    HoldsT env p j needC (ClPreF env top ret regs m Mj f) (ClPostF env top ret regs m Mj f) SretVecOut AbortStop := by
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine Isa.TContract.mono (hcl [f]) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ClPreF at hcp
    obtain ⟨hcp, hsrc, -⟩ := hcp
    unfold ClPre at hcp
    obtain ⟨r2, r10, r12, -, hFo, h1, h2, h3⟩ := hcp
    refine ⟨?_, hsrc⟩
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
    unfold ClPreF at hcp
    obtain ⟨hcp, -, hsl⟩ := hcp
    have hcp' := hcp
    unfold ClPre at hcp'
    obtain ⟨r2, r10, r12, hF, -, h1, h2, h3⟩ := hcp'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold ClPostF ClPost
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨⟨⟨⟨hV, hl, hfr⟩, hFs⟩, hFT, -⟩, hco⟩ := hP'
    rw [r10] at hV hl hfr hFs hFT hco
    rw [r12] at hl hfr hFs hFT
    have hl1 : (vecLen m' (hD top)).toNat = 1 := by rw [hl]; rfl
    obtain ⟨hF', rd⟩ := BuildLayoutT.Fr.callH hlim hF hf (fun b hb => by
      unfold SretVecOut InRange at hb; rw [r10] at hb; simp only [Layouts.Vec.byteSize] at hb
      exact .inl ⟨by omega, by omega⟩) hc' hst
    have hno : ∀ c : Word, 18446744073709551312 ≤ c.toNat → ¬ SretVecOut r M' (top + c) := fun c hc hb => by
      unfold SretVecOut InRange at hb; rw [r10] at hb; simp only [Layouts.Vec.byteSize] at hb
      have := c.isLt
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
      omega
    have hn := hF.get.2.1
    refine ⟨⟨hF', ⟨hV, by rw [hl1]; simpa using hFs⟩, fun x hx => ?_⟩, ⟨env.next M', env.next m', hn,
      Nat.le_refl _, hco⟩, hsl.call hlim rd (hno _ (by decide)) (hno _ (by decide))⟩
    rcases hx with ⟨g1, g2⟩ | ⟨i, hi, g1, g2⟩
    · rcases hfr with h0 | ⟨f1, -⟩
      · simp at h0
      · omega
    · rw [hl1] at hi
      rcases hFT i (by simpa using hi) with h0 | ⟨f1, -⟩
      · omega
      · omega

/-- At the drop: `DgPre`, `ClV` and the two words. -/
@[irreducible] def DgPreF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (f : Form)
    (r : Reg → Word) (M : MachineState) : Prop :=
  DgPre env top ret regs m Mj r M ∧ ClV env top Mj f M ∧ SlotsEq top Mj M

/-- After the drop: `DgPost`, `ClV` and the two words. -/
@[irreducible] def DgPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m Mj : MachineState) (f : Form)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  DgPost env top ret regs m Mj r M r' X ∧ ClV env top Mj f X ∧ SlotsEq top Mj X

theorem dg_sealedF {p : Lprog (Op Reg) Reg} {j needD : Nat} {ret top : Word} {regs : Reg → Word}
    {m Mj : MachineState} {f : Form} (hdr : Runtime.DropT.DropSpecT env p j needD)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needD (DgPreF env top ret regs m Mj f) (DgPostF env top ret regs m Mj f) := by
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  refine Isa.TContract.mono hdr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  have hcp := hpre.1.2.2.2.2.1
  unfold DgPreF at hcp
  obtain ⟨hcp, ⟨lo, hi, hlo, hhi, hco⟩, hsl⟩ := hcp
  have hcp' := hcp
  unfold DgPre at hcp'
  obtain ⟨r2, hF, hV, hfo⟩ := hcp'
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  unfold DgPostF DgPost
  rw [← hpre.1.1.2, r2] at hf
  obtain ⟨hF', rd⟩ := BuildLayoutT.Fr.callH hlim hF hf (fun _ h => h.elim) hc' hst
  have hlay := env.layout
  have hnx := (BuildLayoutT.Fr.mem hF).1.2.1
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
  refine ⟨⟨hF', hV', fun x hx => hfo x (hsub x hx)⟩, ⟨lo, hi, hlo, by have := hf.1; omega,
    coordsIn_move hco (fun i hi => rd _ ?_ id) fun x h1 h2 => hk x (by omega)⟩, hsl.call hlim rd id id⟩
  rw [toNat_add_ofNat (by omega), qD]; omega

/-- **`DgPreF` after the three stores into the frame** at `sp + 0xf0`, `sp + 0xf8`, `sp + 0x100`. -/
theorem drpre_ofF {ret top : Word} {regs r : Reg → Word} {m Mj X : MachineState} {v1 v2 v3 : Word} {f : Form}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (r2 : r .x2 = top + 18446744073709551072#64) (hF : Fr env ret top regs m Mj X)
    (hV : FromElemVecFormT.VecFormT env X (hD top))
    (hfo : ∀ x, ExtendTrustedT.InFoot X (hD top) x → (env.next Mj).toNat ≤ x.toNat) (hcv : ClV env top Mj f X)
    (hsl : SlotsEq top Mj X) :
    DgPreF env top ret regs m Mj f r (((X.setMem (top + 18446744073709551312#64) v1).setMem
      (top + 18446744073709551320#64) v2).setMem (top + 18446744073709551328#64) v3) := by
  unfold DgPreF
  refine ⟨BuildLayoutT.drpre_of hlim htop r2 hF hV hfo, ?_, ?_⟩
  rotate_left
  · unfold SlotsEq; rw [Transcript.getMem_setMem_off (by decide), Transcript.getMem_setMem_off (by decide),
      Transcript.getMem_setMem_off (by decide), Transcript.getMem_setMem_off (by decide),
      Transcript.getMem_setMem_off (by decide), Transcript.getMem_setMem_off (by decide)]
    exact hsl
  obtain ⟨lo, hi, hlo, hhi, hco⟩ := hcv
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q1 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
  have q3 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := top_sub rfl (by omega)
  have hlay := env.layout
  have hnx := (BuildLayoutT.Fr.mem hF).1.2.1
  have hn : env.next (((X.setMem (top + 18446744073709551312#64) v1).setMem
      (top + 18446744073709551320#64) v2).setMem (top + 18446744073709551328#64) v3) = env.next X := by
    simp (disch := decide) only [BuildLayoutT.next_slot hlim]
  refine ⟨lo, hi, hlo, by rw [hn]; exact hhi, coordsIn_move hco (fun i hi => ?_) fun x h1 h2 => ?_⟩
  · have e : (hD top + BitVec.ofNat 64 (8 * i)).toNat = top.toNat - 328 + 8 * i := by
      rw [toNat_add_ofNat (by omega), qD]
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]

end Rv64mc.Proof.Layout.BuildLayoutF
