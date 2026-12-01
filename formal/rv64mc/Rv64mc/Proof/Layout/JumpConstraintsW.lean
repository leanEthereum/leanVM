/-
  Rv64mc.Proof.Layout.JumpConstraintsW

  `jump_constraints(columns)` returns `Model.jumpConstraintsRust columns`: a total contract with the two constraints
  in its postcondition (`JumpF`), from which the windowed partial contract follows (`specW`). Beside
  `JumpConstraintsT`'s precondition it asks the columns to hold `cs` (`EListAt`, the length in `a2`); the result is a
  new vector of the two constraints' limbs (`NewVecE`). The run is `JumpConstraintsT`'s: every column is loaded before
  the first call, so nothing needs keeping across `alloc` and the two products.

  ## Main definitions

  * `jumpLimbs`, `PreF`, `PostF`, `JumpF`, `specW`

  ## Main results

  * `jumpLimbs_eq`, `total`, `ofT`
-/

import Rv64mc.Proof.Layout.JumpConstraintsT
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Model.Layout
import Rv64mc.Proof.Layout.KeccakCellLanesW

namespace Rv64mc.Proof.Layout.JumpConstraintsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Layout.JumpConstraintsT (PreT PostT)
open Rv64mc.Gen.Verifier.Layout.JumpConstraints (Link tmpl)

/-- `jumpConstraintsRust` in limbs. -/
def jumpLimbs (cs : List Model.Limbs) : List Model.Limbs :=
  [Model.eAdd (cs.getD 13 Model.eZero) (Model.eMul (cs.getD 5 Model.eZero) (cs.getD 12 Model.eZero)),
    Model.eMul (cs.getD 5 Model.eZero) (Model.eAdd (cs.getD 13 Model.eZero) Model.eOne)]

theorem jumpLimbs_eq (cs : List E) :
    jumpLimbs (cs.map Model.limbs) = (Model.jumpConstraintsRust cs).map Model.limbs := by
  have g : ∀ k, (cs.map Model.limbs).getD k Model.eZero = Model.limbs (cs.getD k 0) := fun k => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases cs[k]? <;> simp [Model.limbs_zero]
  simp only [jumpLimbs, Model.jumpConstraintsRust, List.map, g, Model.JumpCol.vCond, Model.JumpCol.w,
    Model.JumpCol.b, Model.eMul_eq, ← Model.limbs_one, Model.eAdd_eq]

/-- The functional precondition: `JumpConstraintsT`'s, and the columns holding `cs`. -/
def PreF (env : Env) (cs : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ EListAt m (regs .x11) cs ∧ (regs .x12).toNat = cs.length ∧
    env.Owned m (regs .x2) (regs .x11) (16 * cs.length)

/-- The two constraints, a new vector at `sret`. -/
def PostF (env : Env) (cs : List Model.Limbs) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NewVecE env m m' (regs .x10) (jumpLimbs cs)

/-- **The functional total contract**, or the guest's abort. -/
def JumpF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs, HoldsT env p i need (PreF env cs) (PostF env cs) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs, HoldsW env p i need (PreF env cs) (PostF env cs) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : JumpF env p i need) : specW env p i need :=
  fun cs => (h cs).holds_abort_code

/-- Column `k`'s limbs, read at `16 k` and `16 k + 8`. -/
theorem col_val {m : MachineState} {q : Word} {cs : List Model.Limbs} {k : Nat} (h : EListAt m q cs)
    (hk : k < cs.length) :
    m.getMem (q + BitVec.ofNat 64 (16 * k)) = (cs.getD k Model.eZero).1 ∧
      m.getMem (q + BitVec.ofNat 64 (16 * k + 8)) = (cs.getD k Model.eZero).2 := by
  have h' := h.2 k hk
  rw [List.getD_eq_getElem _ _ hk]
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero] at h'
  refine ⟨h'.1, ?_⟩
  rw [← h'.2, BitVec.add_assoc, BitVec.ofNat_add]

/-- A two-element vector written by the code's seven stores: the elements at `q`, then the header at `s`. -/
theorem vec2_at {M : MachineState} {s q v1 v2 v3 v4 : Word} (hq : q.toNat + 32 < 2 ^ 64)
    (hs : s.toNat + 24 < 2 ^ 64) (hap : s.toNat + 24 ≤ q.toNat ∨ q.toNat + 32 ≤ s.toNat) :
    VecAt EListAt (((((((M.setMem q v1).setMem (q + 8#64) v2).setMem (q + 16#64) v3).setMem (q + 24#64) v4).setMem
      s 2#64).setMem (s + 8#64) q).setMem (s + 16#64) 2#64) s q 2 [(v1, v2), (v3, v4)] := by
  have t8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have u8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have u16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  have u24 : (q + 24#64).toNat = q.toNat + 24 := toNat_add_ofNat (by omega)
  have hd : ∀ x : Word, x.toNat < q.toNat + 32 → q.toNat ≤ x.toNat →
      (((((((M.setMem q v1).setMem (q + 8#64) v2).setMem (q + 16#64) v3).setMem (q + 24#64) v4).setMem
        s 2#64).setMem (s + 8#64) q).setMem (s + 16#64) 2#64).getMem x =
      ((((M.setMem q v1).setMem (q + 8#64) v2).setMem (q + 16#64) v3).setMem (q + 24#64) v4).getMem x :=
    fun x h1 h2 => by
      rw [KeccakCellLanesW.getMem_setMem_toNat (by omega), KeccakCellLanesW.getMem_setMem_toNat (by omega),
        KeccakCellLanesW.getMem_setMem_toNat (by omega)]
  refine ⟨?_, ?_, ?_, le_rfl, by decide, ⟨by simp only [List.length]; omega, fun k hk => ?_⟩⟩
  · simp only [vecPtr, Layouts.Vec.ptr]
    rw [KeccakCellLanesW.getMem_setMem_toNat (by rw [t16, t8]; omega), MachineState.getMem_setMem_eq]
  · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
    rw [KeccakCellLanesW.getMem_setMem_toNat (by omega), KeccakCellLanesW.getMem_setMem_toNat (by omega),
      MachineState.getMem_setMem_eq]
  · simp only [vecLen, Layouts.Vec.len]
    rw [MachineState.getMem_setMem_eq]; rfl
  · simp only [List.length] at hk
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp only [BitVec.add_zero, Nat.mul_zero, List.getElem_cons_zero]
      rw [hd _ (by omega) (by omega), hd _ (by rw [u8]; omega) (by rw [u8]; omega)]
      refine ⟨?_, ?_⟩
      · rw [KeccakCellLanesW.getMem_setMem_toNat (by omega), KeccakCellLanesW.getMem_setMem_toNat (by omega),
          KeccakCellLanesW.getMem_setMem_toNat (by omega), MachineState.getMem_setMem_eq]
      · rw [KeccakCellLanesW.getMem_setMem_toNat (by omega), KeccakCellLanesW.getMem_setMem_toNat (by omega),
          MachineState.getMem_setMem_eq]
    · simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero]
      have e16 : q + BitVec.ofNat 64 16 + BitVec.ofNat 64 0 = q + 16#64 := by simp
      have e24 : q + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = q + 24#64 := by rw [BitVec.add_assoc]; rfl
      rw [e16, e24, hd _ (by omega) (by omega), hd _ (by omega) (by omega)]
      refine ⟨?_, MachineState.getMem_setMem_eq⟩
      rw [KeccakCellLanesW.getMem_setMem_toNat (by omega), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`jump_constraints` returns `jumpConstraintsRust columns`**, with 80 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM needF needP : Nat} (hnA : 80 + needA ≤ need) (hnM : 80 + needM ≤ need)
    (hnF : 80 + needF ≤ need) (hnP : 80 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpf : Runtime.Aborts env p L.panicNounwindFmt.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) :
    JumpF env p i need := by
  intro cs
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hmul, hpf, hpb]
  all_goals
    have h14 : 14 ≤ (regs .x12).toNat := by
      have h1 := BitVec.le_def.1 hc_2
      have h2 : (regs .x12).toNat ≠ 13 := fun h => by
        first | exact hc_3 (BitVec.eq_of_toNat_eq h) | exact hc (BitVec.eq_of_toNat_eq h)
      simp only [BitVec.toNat_ofNat] at h1
      omega
  · exact (JumpConstraintsT.word_ok (o := 208) hpre_16 hpre_10 (by omega) rfl).1
  · exact (JumpConstraintsT.word_ok (o := 216) hpre_16 hpre_10 (by omega) rfl).1
  have c5 := col_val hpre_11 (k := 5) (by omega)
  have c12 := col_val hpre_11 (k := 12) (by omega)
  have c13 := col_val hpre_11 (k := 13) (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at c5 c12 c13
  have hl : jumpLimbs cs = [((Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
      (m.getMem (regs .x11 + 192#64), m.getMem (regs .x11 + 200#64))).1 ^^^ m.getMem (regs .x11 + 208#64),
      (Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
      (m.getMem (regs .x11 + 192#64), m.getMem (regs .x11 + 200#64))).2 ^^^ m.getMem (regs .x11 + 216#64)),
      Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
        (m.getMem (regs .x11 + 208#64) ^^^ 1#64, m.getMem (regs .x11 + 216#64))] := by
    rw [c5.1, c5.2, c12.1, c12.2, c13.1, c13.2]
    simp only [jumpLimbs, Model.eAdd, Model.eOne, BitVec.xor_zero, Prod.mk.eta]
    ac_rfl
  have hnx := hpre_16.heapEnd_le
  have hly := env.layout
  have hl1 := hret6_14.1
  have hl2 := hret7_14.1
  have hl3 := hret7_14.2.1
  have hq32 : (r4 .x10).toNat + 32 = (env.next m4).toNat := hret4_18
  have hsn : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
    rw [← hpre_2]; exact hpre_6
  have hsn' : (env.next m).toNat ≤ env.heapEnd.toNat := hpre_5
  have hv := vec2_at (M := m7) (s := regs .x10) (q := r4 .x10)
    (v1 := (Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
      (m.getMem (regs .x11 + 192#64), m.getMem (regs .x11 + 200#64))).1 ^^^ m.getMem (regs .x11 + 208#64))
    (v2 := (Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
      (m.getMem (regs .x11 + 192#64), m.getMem (regs .x11 + 200#64))).2 ^^^ m.getMem (regs .x11 + 216#64))
    (v3 := (Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
        (m.getMem (regs .x11 + 208#64) ^^^ 1#64, m.getMem (regs .x11 + 216#64))).1)
    (v4 := (Model.eMul (m.getMem (regs .x11 + 80#64), m.getMem (regs .x11 + 88#64))
        (m.getMem (regs .x11 + 208#64) ^^^ 1#64, m.getMem (regs .x11 + 216#64))).2)
    (by omega) (by omega) (by omega)
  rw [hl]
  refine ⟨r4 .x10, hv, .inr ⟨hret4_16, ?_⟩⟩
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have t8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have u8 : (r4 .x10 + 8#64).toNat = (r4 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have u16 : (r4 .x10 + 16#64).toNat = (r4 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have u24 : (r4 .x10 + 24#64).toNat = (r4 .x10).toNat + 24 := toNat_add_ofNat (by omega)
  simp only [Env.next] at hl1 hl2 hl3 hq32 ⊢
  simp only [List.length, Layouts.E.byteSize]
  repeat rw [KeccakCellLanesW.getMem_setMem_toNat (by omega)]
  omega

end Rv64mc.Proof.Layout.JumpConstraintsW
