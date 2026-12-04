/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmVals

  **`table_sumcheck`'s terminal loop, the forms' values** (labels 1292 to 1336): from `TA k` (label 1292) through
  `fm_alloc` (the values' buffer, or none for no form), `ev_loop` (`Form::evaluate` per form) and `fp_dot` (or
  `fp_dot0`) to label 1337 with `TV k`: the values' `dot` with the form powers in `a0`, `a1`.

  ## Main definitions

  * `vals`, `TV`, `EvI`, `tcost_eq`

  ## Main results

  * `tm_vals`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmPre

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ESliceH DotC EListAtH)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- Table `k`'s forms' values. -/
def vals (c : Tf) (k : Nat) (hk : k < c.X.length) : List E :=
  c.X[k].1.2.map fun f => Model.formEvaluateRust f c.X[k].1.1.2.2

/-- **After the values' `dot`** (label 1337), at table `k`: `TA k`'s registers, the `dot` `v` in `a0`, `a1`, the
forms' count `c` in `s1` and `16 c` in `s3`; `Mx` with the values' buffer at `s4` in use when `c > 0`, the top past
the table's cost, the entry memory kept, the spills. -/
def TV (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Tf) (k : Nat) (hk : k < c.X.length) (v : E) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x24 = BitVec.ofNat 64 k ∧ r .x27 = (Model.limbs (summ c k hk)).1 ∧
    r .x18 = (Model.limbs (summ c k hk)).2 ∧ r .x25 = (Model.limbs c.X[k].2).1 ∧ r .x26 = (Model.limbs c.X[k].2).2 ∧
    r .x10 = (Model.limbs v).1 ∧ r .x11 = (Model.limbs v).2 ∧ r .x9 = BitVec.ofNat 64 c.X[k].1.2.length ∧
    r .x19 = BitVec.ofNat 64 c.X[k].1.2.length <<< 4 ∧
    (c.X[k].1.2.length = 0 → Mx env Out live c.lv0 (ttau c k + tcost c.X[k]) top ret regs m M) ∧
    (0 < c.X[k].1.2.length →
      (⟨(r .x20).toNat, alignSize (16 * c.X[k].1.2.length)⟩ : Hole) ∉ c.lv0 ∧
      Mx env Out live (⟨(r .x20).toNat, alignSize (16 * c.X[k].1.2.length)⟩ :: c.lv0) (ttau c k + tcost c.X[k])
        top ret regs m M) ∧
    Kt env top Out c M ∧
    M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 ((tacc c k).2 + c.X[k].1.1.1.nConstraints) ∧
    M.getMem (top + 18446744073709551432#64) = (Model.limbs (tacc c k).1).1 ∧
    M.getMem (top + 18446744073709551440#64) = (Model.limbs (tacc c k).1).2

/-- **The evaluation loop's invariant**: `Mx` with the values' buffer `vb` in use, the entry memory kept, the
spills. -/
def EvI (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Tf) (vb : Hole) (τ : Nat) (s0 s1 s2 : Word) (M : MachineState) : Prop :=
  Mx env Out live (vb :: c.lv0) τ top ret regs m M ∧ Kt env top Out c M ∧
    M.getMem (top + 18446744073709551424#64) = s0 ∧ M.getMem (top + 18446744073709551432#64) = s1 ∧
    M.getMem (top + 18446744073709551440#64) = s2

theorem tcost_eq (x : ((Model.TableRust × (List E × List E)) × List Form) × E) (r : Reg → Word) (M : MachineState) :
    tcost x = Layout.TableConstraints.constraintsP x.1.1.1 r M + allocP (16 * x.1.2.length) := rfl

/-- **Labels 1292 to 1336**: from `TA k` through the values' buffer, the evaluation loop and the values' `dot` to
label 1337 with `TV k`. The stops are the allocation's, `Form::evaluate`'s and the `dot`'s. -/
theorem tm_vals (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_8.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {nD nE : Nat} (hD : DotC env p L.dot.idx nD) (hE : FormEvalC env p L.evaluate.idx nE)
    (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (hroomE : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Tf}
    (hc : TmH env top Out live c) (hx2 : regs .x2 = top) {k : Nat} (hk : k < c.X.length) {r : Reg → Word}
    {M : MachineState} (hT : TA env Out live top ret regs m c k hk r M)
    (hstopA : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < c.X[k].1.2.length ∧ ¬ Room env.alloc (ttau c k +
      (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0)) (alignSize (16 * c.X[k].1.2.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopE : ∀ fr st r' m', r' .x10 = 2 → (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopD : ∀ fr st r' m', r' .x10 = 2 → Model.dotRust c.fps (vals c k hk) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hnext : ∀ r' M' v, (∀ j (hj : j < c.X[k].1.2.length), ¬ FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
      Model.dotRust c.fps (vals c k hk) = some v →
      TV env Out live top ret regs m c k hk v r' M' → At p i Q ret top rest 2674 r' M') :
    At p i Q ret top rest 2584 r M := by
  obtain ⟨r2, r24, r20, r8, r27, r18, r25, r26, hMx, hK, s0, s1, s2⟩ := hT
  have hW := hMx.2.2.2.2.1
  have hst := hMx.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have hr := hc.room
  have hz := hc.z58
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t424 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have R := hc.rd M hK hst
  obtain ⟨fal, wf8, wf16, mc, hcn, mF, hFl, hfs⟩ := R.fm k hk
  have hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000 := by
    rw [hae]; exact ⟨by decide, by decide⟩
  have hfa : M.getMem (top + 18446744073709551136#64) + (r .x20 + r .x24 <<< 3) = c.FP + BitVec.ofNat 64 (24 * k) := by
    rw [R.mFP, r20, r24, ofNat_shl, ← BitVec.ofNat_add, show 16 * k + k * 2 ^ 3 = 24 * k by
      simp only [Nat.reducePow]; omega]
  refine fm_alloc hp hL hae hDA hF hH (by omega) hc.h16 hMx hx2 (fun b hb => hc.hl0 b hb) r2 hfa fal wf8 wf16 mc hcn
    hstopA ?_ ?_
  · -- no form: the empty values
    intro hc0 r' e2 e8 e9 e18 e19 e24 e25 e26 e27
    have hfs0 : c.X[k].1.2 = [] := List.length_eq_zero_iff.1 hc0
    have hv0 : vals c k hk = [] := by simp [vals, hfs0]
    refine fp_dot0 hp hL hD hroomD hc.h16 hW hst e2 R.mPP R.mPN R.fps (vals := vals c k hk)
      ⟨by rw [e9, hv0]; rfl, ⟨by simp [hv0], fun j hj => by simp [hv0] at hj⟩, .inl hv0⟩ hstopD ?_
    intro r3 M3 v hv f2 f10 f11 f8 f9 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 hup hfr3 hst3 hcode3
    refine hnext r3 M3 v (fun j hj => absurd hj (by omega)) hv ⟨f2, by rw [f24, e24, r24], by rw [f27, e27, r27],
      by rw [f18, e18, r18],
      by rw [f25, e25, r25], by rw [f26, e26, r26], f10, f11, by rw [f9, e9, hc0],
      by rw [f19, e19, hc0]; rfl, fun _ => ?_, fun h => absurd hc0 (by omega), ?_, ?_, ?_, ?_⟩
    · rw [tcost_eq _ r M, hc0, Nat.mul_zero, show allocP 0 = 0 from rfl, Nat.add_zero]
      exact hMx.keep hx2 (by omega) (fun y hy => hfr3 y (by
        rintro (⟨h1, h2⟩ | h)
        · exact hy ⟨h1, by omega⟩
        · exact h)) hst3 hcode3
    · exact hK.trans fun y hy => hfr3 y fun h => hy (by
        rcases h with h | h
        · exact .inl (.inl (.inl h))
        · exact h.elim)
    · rw [hup _ (by rw [BitVec.le_def, t040, t424]; omega), s0]
    · rw [hup _ (by rw [BitVec.le_def, t040, t432]; omega), s1]
    · rw [hup _ (by rw [BitVec.le_def, t040, t440]; omega), s2]
  · -- the values' buffer and the evaluation loop
    intro fp r' M' hc0 e2 e8 e9 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 fal' fbot ftop hMxA hkA
    have hwf : env.alloc.top ≤ env.staticLo.toNat := by have := hW.winFacts; unfold WinFacts at this; omega
    have hal := le_alignSize (16 * c.X[k].1.2.length)
    have hnd := hMxA.nodup
    have hvb : (⟨fp.toNat, alignSize (16 * c.X[k].1.2.length)⟩ : Hole) ∉ c.lv0 := (List.nodup_cons.1 hnd).1
    obtain ⟨⟨gA, hAA, -⟩, -⟩ := id hMxA
    -- a word of the values' buffer is the loop's
    have hvY : ∀ y : Word, fp.toNat ≤ y.toNat → y.toNat < fp.toNat + 16 * c.X[k].1.2.length →
        StepW env c.lv0 (top + 18446744073709551040#64) y := fun y h1 h2 =>
      StepW.of_new (b := ⟨fp.toNat, alignSize (16 * c.X[k].1.2.length)⟩) fbot ftop
        (fun b hb => Layout.live_disj hAA (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb)
          fun e => hvb (e ▸ hb)) (by simp only [Hole.Mem, Hole.stop]; omega)
    have hKA : Kt env top Out c M' := hK.trans fun y hy => hkA y fun h => hy (by
      rcases h with h | ⟨h1, h2⟩
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨by omega, by omega⟩))
    have hsA : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
        ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M'.getMem y = M.getMem y :=
      fun y h1 h2 h3 => hkA y fun h => by
        rcases h with h | h
        · exact frame_nStep hW hr h1 h2 h
        · exact h3 h
    have e16j : ∀ j, j < c.X[k].1.2.length → (fp + BitVec.ofNat 64 (16 * j)).toNat = fp.toNat + 16 * j :=
      fun j hj => toNat_add_ofNat (by omega)
    have e16j8 : ∀ j, j < c.X[k].1.2.length → (fp + BitVec.ofNat 64 (16 * j + 8)).toNat = fp.toNat + 16 * j + 8 :=
      fun j hj => by rw [toNat_add_ofNat (by omega)]; omega
    obtain ⟨wr0, ar0, wr1, ar1, -⟩ := R.row k hk
    refine ev_loop hp hL hE hroomE hc.h16 (bss := c.bss k) (V := fp) (r0 := r')
      (I := EvI env Out live top ret regs m c ⟨fp.toNat, alignSize (16 * c.X[k].1.2.length)⟩
        (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0) + alignSize (16 * c.X[k].1.2.length))
        (BitVec.ofNat 64 ((tacc c k).2 + c.X[k].1.1.1.nConstraints)) (Model.limbs (tacc c k).1).1
        (Model.limbs (tacc c k).1).2)
      hFl (by omega) fal' (fun j hj => ⟨inWindow_iff.2 (.inl ⟨by rw [e16j j hj]; omega, by rw [e16j j hj]; omega⟩),
        inWindow_iff.2 (.inl ⟨by rw [e16j8 j hj]; omega, by rw [e16j8 j hj]; omega⟩)⟩) wr0 wr1 ar0 ar1
      ?_ ?_ ?_ hstopE ?_ c.X[k].1.2.length 0 r' M' (by omega) hc0 e2 (by rw [e8, r8]) rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [e21, mF]; exact (BitVec.add_zero _).symm) (by rw [e22])
      (by rw [e23, mF, ofNat_shl2, show c.X[k].1.2.length * 2 ^ 4 + c.X[k].1.2.length * 2 ^ 3 =
        24 * c.X[k].1.2.length by simp only [Nat.reducePow]; omega])
      ⟨hMxA, hKA, by rw [hsA _ (by omega) (by omega) (by omega), s0],
        by rw [hsA _ (by omega) (by omega) (by omega), s1],
        by rw [hsA _ (by omega) (by omega) (by omega), s2]⟩ (fun j _ h => absurd h (by omega))
      (fun j _ h => absurd h (by omega))
    · -- the invariant's reads
      rintro M1 ⟨hMx1, hK1, -⟩
      have R1 := hc.rd M1 hK1 hMx1.2.2.2.1
      obtain ⟨-, -, -, -, m32, m40, hl64, -, hrd, hce⟩ := R1.row k hk
      obtain ⟨-, -, -, -, -, -, -, hfs1⟩ := R1.fm k hk
      refine ⟨hMx1.2.2.2.2.1, hMx1.2.2.2.1, by rw [m40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64],
        by rw [m32]; exact hrd, by rw [m32]; exact hce, hfs1⟩
    · -- a callee's run keeps it
      rintro M1 M2 ⟨hMx1, hK1, a0, a1, a2⟩ hfr hs hcd
      have hf : ∀ y : Word, top.toNat - 576 ≤ y.toNat → M2.getMem y = M1.getMem y := fun y hy => hfr y (by
        rintro (⟨-, h⟩ | h)
        · rw [t040] at h; omega
        · exact h)
      refine ⟨hMx1.keep hx2 (by omega) (fun y hy => hfr y (by
          rintro (⟨h1, h2⟩ | h)
          · exact hy ⟨h1, by omega⟩
          · exact h)) hs hcd, hK1.trans fun y hy => hfr y fun h => hy (by
          rcases h with h | h
          · exact .inl (.inl (.inl h))
          · exact h.elim), by rw [hf _ (by omega), a0], by rw [hf _ (by omega), a1], by rw [hf _ (by omega), a2]⟩
    · -- a value's store keeps it
      rintro M1 j v hj ⟨hMx1, hK1, a0, a1, a2⟩
      have ea : fp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = fp + BitVec.ofNat 64 (16 * j) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, e16j8 j hj, e16j j hj, show (18446744073709551608#64).toNat = 2 ^ 64 - 8 from rfl]
        have := fp.isLt
        omega
      have hne : ∀ y : Word, ¬ (fp.toNat ≤ y.toNat ∧ y.toNat < fp.toNat + 16 * c.X[k].1.2.length) →
          (evM M1 (fp + BitVec.ofNat 64 (16 * j + 8)) v).getMem y = M1.getMem y := fun y hy => by
        rw [evM, ea, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16j8 j hj]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16j j hj]; omega))]
      have hsv : env.Static (evM M1 (fp + BitVec.ofNat 64 (16 * j + 8)) v) := by
        rw [evM, ea]
        exact EnvH.static_setMem (EnvH.static_setMem hMx1.2.2.2.1 (.inl (by rw [e16j j hj]; omega)))
          (.inl (by rw [e16j8 j hj]; omega))
      refine ⟨hMx1.write hx2 (by omega) (fun b hb => List.mem_cons_of_mem _ (hc.hl0 b hb)) hc.hOs
        (W := fun y => fp.toNat ≤ y.toNat ∧ y.toNat < fp.toNat + 16 * c.X[k].1.2.length)
        (fun y hy => .inr (.inr ⟨_, List.mem_cons_self .., fun h => hvb (hc.hl0 _ h),
          by simp only [Hole.Mem, Hole.stop]; omega⟩)) hne hsv
        (by rw [evM, MachineState.code_setMem, MachineState.code_setMem]),
        hK1.trans fun y hy => hne y fun h => hy (.inl (.inl (hvY y h.1 h.2))),
        by rw [hne _ (by rw [t424]; omega), a0], by rw [hne _ (by rw [t432]; omega), a1],
        by rw [hne _ (by rw [t440]; omega), a2]⟩
    · -- the values' `dot`
      rintro r5 M5 hnf x2 x8 x9 x18 x19 x20 x24 x25 x26 x27 ⟨hMx5, hK5, a0, a1, a2⟩ hEv
      have R5 := hc.rd M5 hK5 hMx5.2.2.2.1
      have hvl : (vals c k hk).length = c.X[k].1.2.length := by simp [vals]
      have hV : ESliceH env (top + 18446744073709551040#64) (r5 .x20) (r5 .x9) (vals c k hk) M5 := by
        rw [x20, e20, x9, e9]
        refine ⟨by rw [hvl], ⟨?_, fun j hj => ?_⟩, .inr ⟨fal', ?_, .inl ?_⟩⟩
        · simp only [List.length_map, hvl, GenF.Layouts.E.byteSize]; omega
        · rw [List.length_map, hvl] at hj
          obtain ⟨h0, h8⟩ := hEv j hj hj
          simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.getElem_map, vals,
            BitVec.add_zero]
          refine ⟨h0, ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h8
        · simp only [hvl, GenF.Layouts.E.byteSize]; exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
        · simp only [hvl, GenF.Layouts.E.byteSize]; omega
      refine fp_dot hp hL hD hroomD hc.h16 hMx5.2.2.2.2.1 hMx5.2.2.2.1 x2 R5.mPP R5.mPN R5.fps hV hstopD ?_
      intro r6 M6 v hv y2 y10 y11 y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 hup hfr6 hst6 hcode6
      have hτe : ttau c k + tcost c.X[k] = ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0) +
          alignSize (16 * c.X[k].1.2.length) := by
        rw [tcost, Nat.add_assoc]
        simp only [allocP, GenF.Layouts.E.byteSize, show 16 * c.X[k].1.2.length ≠ 0 by omega, ↓reduceIte]
      refine hnext r6 M6 v hnf hv ⟨y2, by rw [y24, x24, e24, r24], by rw [y27, x27, e27, r27],
        by rw [y18, x18, e18, r18], by rw [y25, x25, e25, r25], by rw [y26, x26, e26, r26], y10, y11,
        by rw [y9, x9, e9], by rw [y19, x19, e19], fun h => absurd h (by omega), fun _ => ⟨?_, ?_⟩,
        hK5.trans fun y hy => hfr6 y fun h => hy (by
          rcases h with h | h
          · exact .inl (.inl (.inl h))
          · exact h.elim), ?_, ?_, ?_⟩
      · rw [y20, x20, e20]; exact hvb
      · rw [y20, x20, e20, hτe]
        exact hMx5.keep hx2 (by omega) (fun y hy => hfr6 y (by
          rintro (⟨h1, h2⟩ | h)
          · exact hy ⟨h1, by omega⟩
          · exact h)) hst6 hcode6
      · rw [hup _ (by rw [BitVec.le_def, t040, t424]; omega), a0]
      · rw [hup _ (by rw [BitVec.le_def, t040, t432]; omega), a1]
      · rw [hup _ (by rw [BitVec.le_def, t040, t440]; omega), a2]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_vals

end Rv64mc.ProofF.Bus.TableSumcheck
